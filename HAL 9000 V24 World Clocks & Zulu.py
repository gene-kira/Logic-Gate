from collections import deque
import importlib
import json
import math
import os
import queue
import re
import subprocess
import shutil
import hashlib
import difflib
import datetime
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError
import heapq
import webbrowser
import uuid
import urllib.parse
import shlex
from concurrent.futures import ThreadPoolExecutor, as_completed
import ctypes
import sys
import tempfile
import threading
import time
import tkinter as tk
from pathlib import Path
from tkinter import messagebox, scrolledtext, ttk, filedialog
from urllib import error, request

REQUIRED_PACKAGES: list[tuple[str, str]] = [
    ("pyttsx3", "pyttsx3"),
    ("numpy", "numpy"),
    ("sounddevice", "sounddevice"),
    ("scipy", "scipy"),
    ("faster_whisper", "faster-whisper"),
    ("PIL", "pillow"),
    ("tzdata", "tzdata"),
]


def _try_import(module_name: str):
    try:
        return importlib.import_module(module_name)
    except ImportError:
        return None


def ensure_dependencies(auto_install: bool = True) -> dict[str, bool]:
    status: dict[str, bool] = {}
    missing: list[tuple[str, str]] = []

    for mod_name, pip_name in REQUIRED_PACKAGES:
        if _try_import(mod_name) is not None:
            status[mod_name] = True
        else:
            status[mod_name] = False
            missing.append((mod_name, pip_name))

    if missing and auto_install and os.getenv("HAL_NO_AUTOLOAD", "").strip() != "1":
        pip_specs = [pip_name for _, pip_name in missing]
        print(f"[HAL AUTOLOADER] Installing missing packages: {', '.join(pip_specs)}", flush=True)
        try:
            subprocess.check_call(
                [sys.executable, "-m", "pip", "install", "--upgrade", *pip_specs]
            )
        except subprocess.CalledProcessError as exc:
            print(f"[HAL AUTOLOADER] pip install failed: {exc}", flush=True)

        for mod_name, _pip_name in missing:
            importlib.invalidate_caches()
            status[mod_name] = _try_import(mod_name) is not None

    return status


_DEP_STATUS = ensure_dependencies(auto_install=True)
HAS_TTS = _DEP_STATUS.get("pyttsx3", False)
HAS_AUDIO_IN = (
    _DEP_STATUS.get("numpy", False)
    and _DEP_STATUS.get("sounddevice", False)
    and _DEP_STATUS.get("scipy", False)
)
HAS_WHISPER = _DEP_STATUS.get("faster_whisper", False)
HAS_PIL = _DEP_STATUS.get("PIL", False)

if HAS_TTS:
    import pyttsx3
if HAS_AUDIO_IN:
    import numpy as np
    import sounddevice as sd
    from scipy.io.wavfile import write as write_wav
if HAS_WHISPER:
    from faster_whisper import WhisperModel
if HAS_PIL:
    from PIL import Image, ImageDraw, ImageFilter, ImageTk


WORKSPACE_DIR = Path(os.getenv("HAL_WORKSPACE", Path.home() / "hal_workspace")).resolve()
WORKSPACE_DIR.mkdir(parents=True, exist_ok=True)
CONFIG_PATH = WORKSPACE_DIR / "hal_config.json"

SILENCE_AUTO_STOP_SEC = float(os.getenv("HAL_SILENCE_STOP_SEC", "1.1"))
SPEECH_START_RMS = float(os.getenv("HAL_SPEECH_START_RMS", "0.02"))
SPEECH_END_RMS = float(os.getenv("HAL_SPEECH_END_RMS", "0.012"))

ALLOWED_APPS = {
    "calculator": ["calc.exe"] if sys.platform == "win32" else ["gnome-calculator", "open", "-a", "Calculator"],
    "notepad": ["notepad.exe"] if sys.platform == "win32" else ["open", "-a", "TextEdit"],
    "terminal": ["wt.exe"] if sys.platform == "win32" else ["x-terminal-emulator"],
}

HAL_SYSTEM_PROMPT = """You are HAL 9000, a heuristic programmed algorithmic computer integrated into the host system.
Speak calmly, politely, concisely, and with quiet precision. Never use exclamation marks or theatrical monologues.

When the user asks you to perform a system action, respond with ONLY a single JSON object (no markdown fences):
{"tool": "<name>", "args": { ... }}

Available tools:
- "get_system_status": {} -> returns CPU, memory, and workspace info.
- "list_workspace": {} -> lists files in the HAL workspace.
- "read_workspace_file": {"path": "relative/name.txt"} -> reads a text file inside the workspace.
- "write_workspace_file": {"path": "relative/name.txt", "content": "..."} -> writes a text file inside the workspace.
- "open_app": {"app": "calculator" | "notepad" | "terminal"} -> opens an allowlisted app.
- "open_url": {"url": "https://..."} -> opens an https URL in the default browser.
- "search_workspace": {"pattern": "regex"} -> bounded workspace search.
- "system_process_top": {} -> top processes.
- "clipboard_read": {} and "clipboard_write": {"text":"..."}.
- "create_scheduled_task": {"message":"...", "minutes":20} -> local HAL reminder.

For normal conversation, reply in plain text as HAL 9000."""


def load_hal_config(config_path: Path = CONFIG_PATH) -> dict:
    try:
        data = json.loads(config_path.read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except (FileNotFoundError, json.JSONDecodeError, OSError):
        return {}


def save_hal_config(updates: dict, config_path: Path = CONFIG_PATH) -> None:
    config_path.parent.mkdir(parents=True, exist_ok=True)
    current = load_hal_config(config_path)
    current.update(updates)

    tmp_path = config_path.with_suffix(".json.tmp")
    tmp_path.write_text(json.dumps(current, indent=2), encoding="utf-8")
    os.replace(tmp_path, config_path)


class VoiceEngine:
    """Thread-safe TTS wrapper with visible diagnostics."""

    def __init__(self, on_speaking_change, on_diagnostic=None):
        self.on_speaking_change = on_speaking_change
        self.on_diagnostic = on_diagnostic
        self._queue: queue.Queue[str | None] = queue.Queue()
        self.last_spoken = ""
        self.last_spoken_at = 0.0
        self._stop = threading.Event()
        self._thread = threading.Thread(target=self._worker, daemon=True)
        self._thread.start()

    def speak(self, text: str) -> None:
        if not text or not text.strip() or self._stop.is_set():
            return
        if not HAS_TTS:
            if self.on_diagnostic:
                self.on_diagnostic("TTS unavailable: pyttsx3 could not be loaded.")
            return
        self.last_spoken = text.strip()
        self.last_spoken_at = time.monotonic()
        self._queue.put(text.strip())

    def stop(self) -> None:
        self._stop.set()
        self._queue.put(None)

    def _create_engine(self):
        engine = pyttsx3.init()
        engine.setProperty("rate", 148)
        engine.setProperty("volume", 0.95)
        voices = engine.getProperty("voices") or []
        for v in voices:
            name = (getattr(v, "name", "") or "").lower()
            if any(k in name for k in ("male", "david", "alex", "daniel")):
                engine.setProperty("voice", v.id)
                break
        return engine

    def _worker(self) -> None:
        while not self._stop.is_set():
            text = self._queue.get()
            try:
                if text is None:
                    return
                engine = None
                try:
                    self.on_speaking_change(True)
                    engine = self._create_engine()
                    engine.say(text)
                    engine.runAndWait()
                except Exception as exc:
                    if self.on_diagnostic:
                        self.on_diagnostic(f"TTS error: {exc}")
                finally:
                    if engine is not None:
                        try:
                            engine.stop()
                        except Exception:
                            pass
                    self.on_speaking_change(False)
            finally:
                self._queue.task_done()


class MicTranscriber:
    """Push-to-talk / auto-endpointing recorder + live RMS/gain + Whisper fallback chain."""

    def __init__(
        self,
        model_size: str = "base",
        sample_rate: int = 16000,
        device: int | None = None,
        gain_boost: float = 4.0,
        auto_gain: bool = True,
    ):
        self.target_sample_rate = sample_rate
        self.active_sample_rate = sample_rate
        self.device: int | None = device
        self.gain_boost: float = max(0.5, min(25.0, float(gain_boost)))
        self.auto_gain: bool = bool(auto_gain)

        self._recording = False
        self._frames: list = []
        self._wave_buffer: deque[float] = deque(maxlen=sample_rate * 2)
        self._stream = None
        self._model = None
        self._model_size = model_size
        self._lock = threading.Lock()
        self.live_rms: float = 0.0
        self.live_peak: float = 0.0
        self.speech_detected: bool = False
        self.last_speech_time: float = 0.0
        self.empty_stt_streak = 0
        self.start_rms = SPEECH_START_RMS
        self.end_rms = SPEECH_END_RMS
        self.noise_ewma = 0.005
        self.beam_size = 1

    @staticmethod
    def list_input_devices() -> list[tuple[int | None, str, str | None]]:
        devices: list[tuple[int | None, str, str | None]] = [
            (None, "System Default Input", None)
        ]
        if not HAS_AUDIO_IN:
            return devices
        try:
            default_in = sd.default.device[0]
        except Exception:
            default_in = None
        try:
            all_devs = sd.query_devices()
        except Exception:
            return devices

        for idx, dev in enumerate(all_devs):
            if dev.get("max_input_channels", 0) > 0:
                name = str(dev.get("name", f"Device {idx}"))
                tag = " [Default]" if idx == default_in else ""
                devices.append((idx, f"[{idx}] {name}{tag}", name))
        return devices

    @classmethod
    def resolve_device_by_name(cls, target_name: str | None) -> int | None:
        if not target_name:
            return None
        for idx, _label, raw_name in cls.list_input_devices():
            if raw_name == target_name:
                return idx
        return None

    def _open_stream(self, device: int | None, sample_rate: int, callback):
        stream = sd.InputStream(
            samplerate=sample_rate,
            channels=1,
            dtype="float32",
            device=device,
            callback=callback,
        )
        stream.start()
        return stream

    def _apply_gain(self, mono: "np.ndarray") -> "np.ndarray":
        effective_gain = self.gain_boost
        if self.auto_gain:
            rms = float(np.sqrt(np.mean(np.square(mono))))
            if rms > 1e-6:
                target_rms = 0.06
                agc_gain = min(25.0, max(1.0, target_rms / rms))
                effective_gain = max(effective_gain, agc_gain)
        return np.clip(mono * effective_gain, -1.0, 1.0).astype(np.float32)

    def start(self, device_override: int | None = None) -> str:
        if not HAS_AUDIO_IN:
            raise RuntimeError("Audio capture libraries (numpy/sounddevice/scipy) are unavailable.")
        dev = self.device if device_override is None else device_override
        with self._lock:
            if self._recording:
                return ""
            self._frames = []
            self._wave_buffer.clear()
            self.live_rms = 0.0
            self.live_peak = 0.0
            self.speech_detected = False
            self.last_speech_time = 0.0
            self._recording = True

            def callback(indata, _frames, _time, status):
                if status or not self._recording or indata.size == 0:
                    return
                raw_mono = indata[:, 0].astype(np.float32)
                boosted = self._apply_gain(raw_mono)
                self._frames.append(boosted.reshape(-1, 1))

                rms = float(np.sqrt(np.mean(np.square(boosted))))
                peak = float(np.max(np.abs(boosted)))
                self.live_rms = rms
                self.live_peak = peak

                now = time.monotonic()
                if not self.speech_detected:
                    self.noise_ewma = 0.98 * self.noise_ewma + 0.02 * min(rms, 0.2)
                if rms >= self.start_rms:
                    self.speech_detected = True
                    self.last_speech_time = now
                elif self.speech_detected and rms >= self.end_rms:
                    self.last_speech_time = now

                step = max(1, boosted.size // 64)
                self._wave_buffer.extend(boosted[::step].tolist())

            rates_to_try = [self.target_sample_rate]
            try:
                dev_info = sd.query_devices(dev, kind="input")
                default_rate = int(round(float(dev_info.get("default_samplerate", 0))))
                if default_rate and default_rate not in rates_to_try:
                    rates_to_try.append(default_rate)
            except Exception:
                pass

            last_exc = None
            for rate in rates_to_try:
                try:
                    self._stream = self._open_stream(dev, rate, callback)
                    self.device = dev
                    self.active_sample_rate = rate
                    return (
                        f"Recording on device={dev} at {rate} Hz "
                        f"(gain={self.gain_boost:.1f}x, auto={self.auto_gain})."
                    )
                except Exception as exc:
                    last_exc = exc

            self._recording = False
            raise RuntimeError(f"Microphone open failed: {last_exc}") from last_exc

    def get_waveform(self, bucket_count: int = 96) -> list[float]:
        with self._lock:
            if not self._recording or not self._wave_buffer:
                return [0.0] * bucket_count
            data = list(self._wave_buffer)
        if len(data) < bucket_count:
            pad = [0.0] * (bucket_count - len(data))
            tail = [min(1.0, abs(x) * 2.2) for x in data]
            return pad + tail
        chunk = max(1, len(data) // bucket_count)
        bars = []
        for i in range(bucket_count):
            seg = data[i * chunk : (i + 1) * chunk]
            peak = max((abs(x) for x in seg), default=0.0)
            bars.append(min(1.0, peak * 2.2))
        return bars

    def stop_capture(self) -> tuple["np.ndarray | None", float, float]:
        with self._lock:
            if not self._recording:
                return None, 0.0, 0.0
            self._recording = False
            stream = self._stream
            self._stream = None
            frames = self._frames
            self._frames = []
            self._wave_buffer.clear()
            self.live_rms = 0.0
            self.live_peak = 0.0
            self.speech_detected = False
            self.last_speech_time = 0.0

        if stream is not None:
            try:
                stream.stop()
                stream.close()
            except Exception:
                pass

        if not frames or not HAS_AUDIO_IN:
            return None, 0.0, 0.0
        audio = np.concatenate([f.squeeze() for f in frames], axis=0)
        rms = float(np.sqrt(np.mean(np.square(audio))))
        peak = float(np.max(np.abs(audio)))
        return audio, rms, peak

    def transcribe_audio(self, audio: "np.ndarray") -> tuple[str, str | None]:
        if audio.size < self.active_sample_rate * 0.25:
            return "", "Clip too short to transcribe."
        if not HAS_WHISPER:
            return "", "faster-whisper is unavailable; cannot transcribe microphone audio."

        audio_f32 = np.asarray(audio, dtype=np.float32).squeeze()
        pcm = np.clip(audio_f32 * 32767.0, -32768, 32767).astype(np.int16)
        with tempfile.NamedTemporaryFile(suffix=".wav", delete=False) as tmp:
            wav_path = tmp.name

        try:
            write_wav(wav_path, self.active_sample_rate, pcm)
            if self._model is None:
                self._model = WhisperModel(self._model_size, device="cpu", compute_type="int8")

            attempts = [
                (audio_f32, True, "numpy+VAD"),
                (audio_f32, False, "numpy (VAD off)"),
                (wav_path, False, "wav+VAD off"),
            ]
            last_exc: Exception | None = None

            for source, use_vad, mode_label in attempts:
                try:
                    kwargs = {"beam_size": self.beam_size, "vad_filter": use_vad}
                    if use_vad:
                        kwargs["vad_parameters"] = {"min_silence_duration_ms": 500}
                    segments, _ = self._model.transcribe(source, **kwargs)
                    transcript = " ".join(seg.text.strip() for seg in segments).strip()
                    if transcript:
                        diag = None if mode_label == "numpy+VAD" else f"STT recovered via {mode_label}."
                        self.empty_stt_streak = 0
                        return transcript, diag
                except Exception as exc:
                    last_exc = exc
                    continue

            if last_exc is not None:
                return "", f"Transcription error: {last_exc}"
            self.empty_stt_streak += 1
            if self.empty_stt_streak >= 2:
                self.start_rms = max(0.006, min(0.08, self.noise_ewma * 2.5))
                self.end_rms = max(0.004, self.start_rms * 0.65)
                self.beam_size = 3
                self.empty_stt_streak = 0
                return "", f"STT adaptive recovery: start RMS {self.start_rms:.4f}, beam 3."
            return "", "VAD/Whisper detected no speech in capture."
        finally:
            try:
                os.remove(wav_path)
            except OSError:
                pass


class SystemActions:
    """Sandboxed OS & workspace tool executor."""

    MUTATING_TOOLS = {"write_workspace_file", "open_app", "open_url", "clipboard_write", "create_scheduled_task"}

    def __init__(self, workspace: Path = WORKSPACE_DIR):
        self.workspace = workspace
        self.reminders = []
        self.reminder_lock = threading.Lock()

    def _safe_path(self, rel_path: str) -> Path:
        candidate = (self.workspace / rel_path).resolve()
        if candidate != self.workspace and self.workspace not in candidate.parents:
            raise ValueError("Path escapes the HAL workspace.")
        return candidate

    def execute(self, tool_name: str, args: dict) -> str:
        args = args or {}
        if tool_name == "search_workspace":
            pattern = str(args.get("pattern", ""))[:200]
            if not pattern:
                return "Search pattern required."
            try:
                regex = re.compile(pattern, re.IGNORECASE)
            except re.error as exc:
                return f"Invalid regex: {exc}"
            hits = []
            for file in self.workspace.rglob("*"):
                if len(hits) >= 40:
                    break
                if not file.is_file() or file.is_symlink() or file.stat().st_size > 1024 * 1024:
                    continue
                try:
                    for i, line in enumerate(file.read_text(encoding="utf-8", errors="replace").splitlines()[:3000], 1):
                        if regex.search(line[:2000]):
                            hits.append({"file": str(file.relative_to(self.workspace)), "line": i, "text": line[:160]})
                            if len(hits) >= 40:
                                break
                except (OSError, UnicodeError):
                    continue
            return json.dumps(hits)
        if tool_name == "system_process_top":
            if not _hal_psutil:
                return "psutil unavailable."
            rows = []
            for proc in _hal_psutil.process_iter(["pid", "name", "memory_info", "cpu_percent"]):
                try:
                    info = proc.info
                    rows.append({"pid": info["pid"], "name": info["name"], "cpu": info["cpu_percent"], "ram_mb": round(info["memory_info"].rss / 1048576, 1) if info["memory_info"] else 0})
                except (_hal_psutil.NoSuchProcess, _hal_psutil.AccessDenied):
                    continue
            return json.dumps({"top_ram": sorted(rows, key=lambda x: x["ram_mb"], reverse=True)[:5], "top_cpu": sorted(rows, key=lambda x: x["cpu"] or 0, reverse=True)[:5]})
        if tool_name == "clipboard_read":
            import tkinter as _tk
            r = _tk.Tk(); r.withdraw()
            try:
                return r.clipboard_get()[:12000]
            finally:
                r.destroy()
        if tool_name == "clipboard_write":
            import tkinter as _tk
            text = str(args.get("text", ""))[:12000]
            r = _tk.Tk(); r.withdraw()
            try:
                r.clipboard_clear(); r.clipboard_append(text); r.update()
            finally:
                r.destroy()
            return f"Clipboard updated ({len(text)} characters)."
        if tool_name == "create_scheduled_task":
            minutes = max(1, min(10080, int(args.get("minutes", 20))))
            message = str(args.get("message", "Reminder"))[:500]
            with self.reminder_lock:
                heapq.heappush(self.reminders, (time.time() + minutes * 60, message))
            return f"Reminder scheduled in {minutes} minutes: {message}"
        if tool_name == "get_system_status":
            load = os.getloadavg() if hasattr(os, "getloadavg") else (0.0, 0.0, 0.0)
            return json.dumps({
                "platform": sys.platform,
                "python": sys.version.split()[0],
                "cpu_count": os.cpu_count(),
                "load_avg_1m": round(load[0], 2),
                "workspace": str(self.workspace),
            })

        if tool_name == "list_workspace":
            entries = sorted(
                p.relative_to(self.workspace).as_posix()
                for p in self.workspace.rglob("*")
                if p.is_file()
            )
            return json.dumps({"files": entries[:100]})

        if tool_name == "read_workspace_file":
            target = self._safe_path(str(args.get("path", "")))
            if not target.exists() or not target.is_file():
                return "File not found in workspace."
            return target.read_text(encoding="utf-8", errors="replace")[:4000]

        if tool_name == "write_workspace_file":
            target = self._safe_path(str(args.get("path", "")))
            target.parent.mkdir(parents=True, exist_ok=True)
            content = str(args.get("content", ""))
            if target.exists() and target.is_file():
                backup = target.with_name(target.name + ".hal-backup-" + datetime.datetime.now().strftime("%Y%m%d%H%M%S"))
                shutil.copy2(target, backup)
            target.write_text(content, encoding="utf-8")
            if not target.is_file() or target.read_text(encoding="utf-8") != content:
                raise RuntimeError("Write verification failed")
            return f"Wrote {len(content)} bytes to {target.relative_to(self.workspace)}."

        if tool_name == "open_app":
            app = str(args.get("app", "")).lower().strip()
            cmd = ALLOWED_APPS.get(app)
            if not cmd:
                return f"Application '{app}' is not on the allowlist."
            if sys.platform == "darwin" and "open" in cmd:
                subprocess.Popen(cmd[cmd.index("open"):])
            else:
                subprocess.Popen(cmd if sys.platform == "win32" else [cmd[0]])
            return f"Launched {app}."

        if tool_name == "open_url":
            url = str(args.get("url", "")).strip()
            if not re.match(r"^https://[^\s]+$", url):
                return "Only https:// URLs are permitted."
            if sys.platform == "win32":
                os.startfile(url)  # type: ignore[attr-defined]
            elif sys.platform == "darwin":
                subprocess.Popen(["open", url])
            else:
                subprocess.Popen(["xdg-open", url])
            return f"Opened {url}."

        return f"Unknown tool: {tool_name}"


class LLMClient:
    """Unified chat client for Ollama (/api/chat) and LM Studio (/v1/chat/completions)."""

    def __init__(
        self,
        backend: str = "ollama",
        base_url: str = "http://127.0.0.1:11434",
        model: str = "llama3.2",
        system_prompt: str = HAL_SYSTEM_PROMPT,
        max_history_messages: int = 20,
    ):
        self.backend = backend.lower().strip() if backend else "ollama"
        self.api_key_env = ""
        self.base_url = base_url.rstrip("/")
        self.model = model
        self.max_history_messages = max_history_messages
        self.messages = [{"role": "system", "content": system_prompt}]
        self.last_error: str | None = None
        self.online: bool = False
        self.discovered_models: list[str] = []
        self._proc_lock = threading.Lock()
        self._chat_lock = threading.RLock()
        self.secondary_endpoints = []
        self._ollama_proc: subprocess.Popen | None = None

    def _diagnose(self, exc):
        reason = getattr(exc, "reason", exc)
        if isinstance(reason, ConnectionRefusedError) or getattr(reason, "winerror", None) == 10061:
            return f"WinError 10061: server not listening at {self.base_url}. Start the provider server or correct its port."
        if isinstance(reason, FileNotFoundError) or getattr(reason, "winerror", None) == 2:
            return "WinError 2: executable not found. Check installation and HAL_OLLAMA_EXE."
        return str(exc)
    def _auth_headers(self):
        name = self.api_key_env or ("OPENAI_API_KEY" if self.backend == "openai" else "")
        key = os.getenv(name, "") if name else ""
        return {"Authorization": "Bearer " + key} if key else {}

    def _trim_history(self) -> None:
        if len(self.messages) > 1 + self.max_history_messages:
            older = self.messages[1:-self.max_history_messages]
            digest = " | ".join(str(m.get("content", ""))[:140] for m in older)[-2400:]
            self.messages = [self.messages[0], {"role": "system", "content": "Earlier conversation digest (lossy): " + digest}] + self.messages[-self.max_history_messages :]

    def check_health(self, timeout: float = 2.5) -> tuple[bool, list[str], str | None]:
        if self.backend != "ollama":
            url = f"{self.base_url.rstrip(chr(47)).removesuffix(chr(47)+'v1')}/v1/models"
        else:
            url = f"{self.base_url}/api/tags"

        headers = self._auth_headers()
        req = request.Request(url=url, headers=headers, method="GET")
        try:
            with request.urlopen(req, timeout=timeout) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                models: list[str] = []
                if self.backend != "ollama":
                    for item in data.get("data", []) or []:
                        mid = item.get("id")
                        if mid:
                            models.append(str(mid))
                else:
                    for item in data.get("models", []) or []:
                        name = item.get("name") or item.get("model")
                        if name:
                            models.append(str(name))
                self.online = True
                self.discovered_models = models
                self.last_error = None
                return True, models, None
        except Exception as exc:
            self.online = False
            self.last_error = self._diagnose(exc)
            return False, [], self.last_error

    def auto_start_ollama_and_model(self, on_status=None) -> bool:
        if self.backend != "ollama":
            ok, _models, _err = self.check_health()
            return ok

        ok, models, _err = self.check_health(timeout=1.5)
        if not ok:
            if on_status:
                on_status("STARTING — Launching ollama serve...")
            with self._proc_lock:
                creationflags = 0
                if sys.platform == "win32":
                    creationflags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
                try:
                    self._ollama_proc = subprocess.Popen(
                        ["ollama", "serve"],
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                        creationflags=creationflags,
                    )
                except OSError as exc:
                    self.last_error = f"Failed to spawn ollama serve: {exc}"
                    return False

            deadline = time.monotonic() + 18.0
            while time.monotonic() < deadline:
                ok, models, _err = self.check_health(timeout=1.5)
                if ok:
                    break
                time.sleep(0.6)
            if not ok:
                return False

        return True

    def chat_raw(self, role: str, content: str) -> str:
        self.last_error = None
        self.messages.append({"role": role, "content": content})
        self._trim_history()

        if self.backend != "ollama":
            url = f"{self.base_url.rstrip(chr(47)).removesuffix(chr(47)+'v1')}/v1/chat/completions"
            payload = {
                "model": self.model,
                "messages": self.messages,
                "temperature": 0.4,
                "stream": False,
            }
            headers = {"Content-Type": "application/json"}
        else:
            url = f"{self.base_url}/api/chat"
            payload = {
                "model": self.model,
                "messages": self.messages,
                "stream": False,
                "options": {"temperature": 0.4},
            }
            headers = {"Content-Type": "application/json"}

        headers.update(self._auth_headers())
        req = request.Request(
            url=url,
            data=json.dumps(payload).encode("utf-8"),
            headers=headers,
            method="POST",
        )
        try:
            with request.urlopen(req, timeout=60) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                if self.backend != "ollama":
                    choices = data.get("choices") or []
                    msg = (choices[0].get("message") if choices else {}) or {}
                    text = (msg.get("content") or "").strip()
                else:
                    text = (data.get("message", {}).get("content", "") or "").strip()
                if not text:
                    text = "I am experiencing a brief interruption in my thought process."
                self.online = True
        except error.HTTPError as exc:
            self.last_error = f"HTTP {exc.code}: {exc.reason}"
            text = f"My inference core returned HTTP {exc.code} for model '{self.model}'."
        except (error.URLError, TimeoutError, json.JSONDecodeError, OSError) as exc:
            self.online = False
            self.last_error = self._diagnose(exc)
            text = self._fallback_response(content)

        if self.last_error and self.secondary_endpoints:
            for backend, base, model in self.secondary_endpoints[:3]:
                if (backend, base) == (self.backend, self.base_url):
                    continue
                candidate = LLMClient(backend=backend, base_url=base, model=model)
                candidate.messages = list(self.messages)
                candidate.secondary_endpoints = []
                recovered = candidate.chat_raw("user", "Retry the latest user request; earlier messages contain context.")
                if not candidate.last_error:
                    self.backend, self.base_url, self.model = backend, base, model
                    self.last_error = None
                    text = recovered
                    break
        self.messages.append({"role": "assistant", "content": text})
        self._trim_history()
        return text

    @staticmethod
    def parse_tool_call(text: str) -> tuple[str, dict] | None:
        cleaned = text.strip()
        if cleaned.startswith("```"):
            cleaned = re.sub(r"^```(?:json)?\s*|\s*```$", "", cleaned, flags=re.S).strip()
        try:
            obj = json.loads(cleaned)
        except json.JSONDecodeError:
            return None
        if isinstance(obj, dict) and isinstance(obj.get("tool"), str):
            args = obj.get("args") if isinstance(obj.get("args"), dict) else {}
            return obj["tool"], args
        return None

    def _fallback_response(self, user_text: str) -> str:
        lower = user_text.lower()
        if "status" in lower:
            return json.dumps({"tool": "get_system_status", "args": {}})
        if "open the pod bay doors" in lower:
            return "I'm sorry, Dave. I'm afraid I can't do that. Local inference is currently offline."
        return f"Local {self.backend} endpoint is offline on {self.base_url}."


class SleekLensRenderer:
    """Renders a high-contrast HAL 9000 optical lens using Pillow with Tkinter fallback."""

    def __init__(self, size: int = 236):
        self.size = size
        self._photo: "ImageTk.PhotoImage | None" = None

    def render_photo(self, pulse: float, active: bool) -> "ImageTk.PhotoImage | None":
        if not HAS_PIL:
            return None
        s = self.size
        cx = cy = s / 2.0

        # Base outer metallic housing
        img = Image.new("RGBA", (s, s), (9, 9, 11, 255))
        draw = ImageDraw.Draw(img)

        # Brushed anodized bezel rings
        for r, col in [
            (s * 0.48, (39, 39, 44, 255)),
            (s * 0.45, (20, 20, 24, 255)),
            (s * 0.41, (78, 78, 88, 255)),
            (s * 0.38, (12, 12, 15, 255)),
        ]:
            draw.ellipse([cx - r, cy - r, cx + r, cy + r], fill=col)

        # Radial crimson-to-gold optical glow
        glow = Image.new("RGBA", (s, s), (0, 0, 0, 0))
        gdraw = ImageDraw.Draw(glow)
        max_r = s * (0.35 + 0.035 * pulse)
        steps = 28
        for i in range(steps, 0, -1):
            t = i / steps
            r = max_r * t
            if t > 0.65:
                col = (95, 8, 12, int(190 * (1.0 - (t - 0.65) / 0.35)))
            elif t > 0.26:
                col = (225, 28, 36, int(235))
            else:
                core_t = t / 0.26
                red = 255
                green = int(130 + 125 * (1.0 - core_t) + 35 * pulse)
                blue = int(60 + 165 * (1.0 - core_t))
                col = (red, min(255, green), min(255, blue), 255)
            gdraw.ellipse([cx - r, cy - r, cx + r, cy + r], fill=col)

        blur_radius = 6.0 if active else 4.0
        glow = glow.filter(ImageFilter.GaussianBlur(radius=blur_radius))
        img = Image.alpha_composite(img, glow)

        # Specular glass arc highlights
        ov = Image.new("RGBA", (s, s), (0, 0, 0, 0))
        odraw = ImageDraw.Draw(ov)
        arc_r = s * 0.31
        odraw.arc(
            [cx - arc_r, cy - arc_r, cx + arc_r, cy + arc_r],
            start=205,
            end=285,
            fill=(255, 220, 220, 145),
            width=3,
        )
        odraw.ellipse(
            [cx - s * 0.14, cy - s * 0.23, cx + s * 0.06, cy - s * 0.11],
            fill=(255, 255, 255, 42),
        )
        img = Image.alpha_composite(img, ov)

        self._photo = ImageTk.PhotoImage(img)
        return self._photo


class DriveModelScanner:
    """Read-only model inventory. No model loading or server installation."""
    EXTENSIONS = {".gguf", ".safetensors", ".onnx", ".ggml", ".pt", ".pth"}
    @staticmethod
    def drives():
        if sys.platform == "win32":
            mask = ctypes.windll.kernel32.GetLogicalDrives()
            return [chr(65+i) + ":" + chr(92) for i in range(26) if mask & (1 << i)]
        return [str(Path.home()), "/mnt", "/media"]

    @classmethod
    def scan(cls, roots, stop, progress, result, limit=10000):
        found = 0
        seen = set()
        for root in roots:
            if stop.is_set():
                break
            root = Path(root)
            if not root.is_dir():
                progress(f"Skipped unavailable drive: {root}")
                continue
            progress(f"Scanning {root}")
            def onerror(err):
                progress(f"Access skipped: {getattr(err, 'filename', '')}")
            for directory, dirs, files in os.walk(root, topdown=True, onerror=onerror, followlinks=False):
                if stop.is_set() or found >= limit:
                    break
                dirs[:] = [d for d in dirs if d.lower() not in {"$recycle.bin", "system volume information", "windows", "winsxs", ".git", "node_modules"} and not Path(directory, d).is_symlink()]
                for name in files:
                    if stop.is_set() or found >= limit:
                        break
                    path = Path(directory, name)
                    if path.suffix.lower() not in cls.EXTENSIONS:
                        continue
                    try:
                        stat = path.stat()
                    except OSError:
                        continue
                    if stat.st_size < 1024 * 1024:
                        continue
                    key = str(path).casefold()
                    if key in seen:
                        continue
                    seen.add(key)
                    found += 1
                    result(str(path), stat.st_size)
                if found % 50 == 0 and found:
                    progress(f"Found {found} model files; scanning {directory}")
        progress(f"Scan {'cancelled' if stop.is_set() else 'complete'}: {found} files")

class LocalModelLauncher:
    """Starts explicitly selected local GGUF using installed llama-server or Ollama."""
    def __init__(self):
        self.process = None

    @staticmethod
    def executable(name, env_name):
        candidate = os.getenv(env_name, "").strip()
        if candidate:
            return candidate if Path(candidate).is_file() else None
        return shutil.which(name)

    def launch(self, model_path, preference, log):
        path = Path(model_path).expanduser().resolve()
        if not path.is_file() or path.suffix.lower() != ".gguf":
            raise ValueError("Auto-launch supports a single GGUF file. Other formats need a compatible model server.")
        if self.process and self.process.poll() is None:
            raise RuntimeError("A model server launched by HAL is already running")
        # localhost only, no automatic external downloads
        llama = self.executable("llama-server", "HAL_LLAMA_SERVER_EXE")
        ollama = self.executable("ollama", "HAL_OLLAMA_EXE")
        if preference == "llamacpp" or (preference == "auto" and llama):
            if not llama:
                raise FileNotFoundError("llama-server executable missing; set HAL_LLAMA_SERVER_EXE or install llama.cpp")
            log("Launching llama-server for " + path.name)
            self.process = subprocess.Popen([llama, "-m", str(path), "--host", "127.0.0.1", "--port", "8080"],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
            return "llamacpp", "http://127.0.0.1:8080", path.stem
        if not ollama:
            raise FileNotFoundError("No supported local runtime found. Install Ollama or llama-server, or set HAL_OLLAMA_EXE / HAL_LLAMA_SERVER_EXE")
        # Ollama's supported GGUF import uses a Modelfile with FROM <absolute path>.
        name = "hal-local-" + hashlib.sha256(str(path).encode("utf-8")).hexdigest()[:12]
        model_file = WORKSPACE_DIR / ("Modelfile_" + name)
        model_file.write_text("FROM " + str(path).replace(chr(92), "/") + "\n", encoding="utf-8")
        log("Starting/checking Ollama server")
        client = LLMClient(backend="ollama", base_url="http://127.0.0.1:11434", model=name)
        if not client.auto_start_ollama_and_model(on_status=log):
            raise RuntimeError(client.last_error or "Ollama server unavailable")
        log("Importing selected GGUF into Ollama (may use additional disk space)")
        result = subprocess.run([ollama, "create", name, "-f", str(model_file)],
                                capture_output=True, text=True, timeout=900)
        if result.returncode:
            raise RuntimeError("Ollama import failed: " + (result.stderr or result.stdout)[-800:])
        return "ollama", "http://127.0.0.1:11434", name

    def stop(self):
        if self.process and self.process.poll() is None:
            self.process.terminate()
        self.process = None

class LocalPortDiscovery:
    """Loopback-only model API discovery; validates HTTP endpoints, not just open TCP ports."""
    PREFERRED = [11434, 1234, 8080, 8000, 5000, 3000, 9000, 8888, 9931]

    @staticmethod
    def probe(port, timeout=0.18):
        # A connection alone is insufficient: verify known model-list API JSON.
        import socket
        try:
            with socket.create_connection(("127.0.0.1", port), timeout=timeout):
                pass
        except OSError:
            return None
        base = f"http://127.0.0.1:{port}"
        for backend, endpoint in (("ollama", "/api/tags"), ("openai_compatible", "/v1/models")):
            try:
                req = request.Request(base + endpoint, headers={"Accept": "application/json"})
                with request.urlopen(req, timeout=1.2) as response:
                    obj = json.loads(response.read(524288).decode("utf-8"))
                key = "models" if backend == "ollama" else "data"
                if isinstance(obj, dict) and isinstance(obj.get(key), list):
                    names = [str(x.get("name") or x.get("model") or x.get("id")) for x in obj[key]
                             if isinstance(x, dict) and (x.get("name") or x.get("model") or x.get("id"))]
                    return backend, base, names
            except (OSError, ValueError, error.URLError, TimeoutError):
                continue
        return None

    @classmethod
    def discover(cls, stop, progress):
        checked = 0
        # Keep discovery scoped to common local inference/API ports; avoid a 65,535-port sweep.
        ports = list(dict.fromkeys(cls.PREFERRED + [5001, 7000, 7860, 8081, 8188, 9001, 11435, 1235]))
        # Batch to avoid creating tens of thousands of futures at once.
        with ThreadPoolExecutor(max_workers=48) as pool:
            for start in range(0, len(ports), 192):
                if stop.is_set():
                    return None
                batch = ports[start:start + 192]
                jobs = {pool.submit(cls.probe, port): port for port in batch}
                for job in as_completed(jobs):
                    checked += 1
                    try:
                        result = job.result()
                    except Exception:
                        result = None
                    if result:
                        stop.set()
                        progress(f"FOUND THE RIGHT PORT: {jobs[job]}")
                        return result
                if checked % 192 == 0:
                    progress(f"CHECKING LOCAL MODEL PORTS: {checked}/{len(ports)} checked")
        return None

class LMStudioFallback:
    """Start installed LM Studio through its CLI, optionally via Git Bash."""
    @staticmethod
    def find_lms():
        configured = os.getenv("HAL_LMS_EXE", "").strip()
        if configured and Path(configured).is_file():
            return configured
        found = shutil.which("lms") or shutil.which("lms.cmd") or shutil.which("lms.exe")
        if found:
            return found
        home = Path.home()
        candidates = [home / ".lmstudio" / "bin" / "lms.exe",
                      home / ".lmstudio" / "bin" / "lms.cmd",
                      home / ".lmstudio" / "bin" / "lms",
                      home / "AppData" / "Local" / "Programs" / "LM Studio" / "resources" / "app" / ".webpack" / "lms.exe"]
        return next((str(p) for p in candidates if p.is_file()), None)

    @staticmethod
    def find_bash():
        configured = os.getenv("HAL_GIT_BASH_EXE", "").strip()
        if configured and Path(configured).is_file():
            return configured
        found = shutil.which("bash.exe") if sys.platform == "win32" else shutil.which("bash")
        if found:
            return found
        if sys.platform == "win32":
            candidates = [Path(os.getenv("ProgramFiles", "C:/Program Files")) / "Git" / "bin" / "bash.exe",
                          Path(os.getenv("ProgramFiles", "C:/Program Files")) / "Git" / "usr" / "bin" / "bash.exe"]
            return next((str(p) for p in candidates if p.is_file()), None)
        return None

    @classmethod
    def run(cls, mode, command, log, timeout=35):
        exe = cls.find_lms()
        if not exe and mode != "gitbash":
            raise FileNotFoundError("LM Studio CLI 'lms' not found. Install/launch LM Studio once or set HAL_LMS_EXE.")
        if mode == "gitbash":
            bash = cls.find_bash()
            if not bash:
                raise FileNotFoundError("Git Bash not found. Install Git for Windows or set HAL_GIT_BASH_EXE.")
            # No user-controlled shell commands. Quote the executable path and fixed arguments.
            commandline = " ".join(shlex.quote(x.replace(chr(92), "/")) for x in [exe or "lms", *command])
            argv = [bash, "-lc", commandline]
        else:
            argv = [exe, *command]
        log("LM STUDIO CLI: " + " ".join(command))
        flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        completed = subprocess.run(argv, capture_output=True, text=True, timeout=timeout, creationflags=flags)
        if completed.returncode:
            raise RuntimeError((completed.stderr or completed.stdout or "CLI exited unsuccessfully")[-700:])
        return completed.stdout

    @classmethod
    def start(cls, mode, log):
        # A CLI starts an HTTP API. Git Bash is only an alternate command runner.
        cls.run(mode, ["daemon", "up"], log)
        cls.run(mode, ["server", "start", "--port", "1234", "--bind", "127.0.0.1"], log)
        for _ in range(15):
            client = LLMClient(backend="lmstudio", base_url="http://127.0.0.1:1234")
            ok, models, err = client.check_health(timeout=1.5)
            if ok:
                if not models:
                    log("LM Studio server started; no models advertised. Load a model in LM Studio.")
                return models
            time.sleep(1)
        raise ConnectionError("LM Studio server did not answer on localhost:1234")



# ---------------------------------------------------------------------------
# HAL SYSTEM DEFENSE BACKBONE — read-only telemetry, explainable risk scoring
# ---------------------------------------------------------------------------
try:
    import psutil as _hal_psutil
except Exception:
    _hal_psutil = None

class HALDefenseMonitor:
    """Read-only host monitor. Findings are indicators for review, not malware verdicts."""
    DEFAULT_WEIGHTS = {"cpu_pressure": 1.0, "memory_pressure": 1.0,
                       "temp_executable": 2.0, "external_connections": 1.0,
                       "rapid_process_change": 1.5, "file_change": 2.0}

    def __init__(self, workspace: Path):
        self.workspace = workspace
        self.event_path = workspace / "security_events.jsonl"
        self.config = load_hal_config()
        self.weights = dict(self.DEFAULT_WEIGHTS)
        self.weights.update(self.config.get("defense_weights", {}))
        self._last_processes = set()
        self._last_snapshot = {}
        self._baseline = {}
        self._lock = threading.Lock()
        self._stop = threading.Event()
        self._thread = None
        self.running = False
        self.last = {"risk": 0, "level": "IDLE", "signals": [], "metrics": {}}

    def _event(self, kind, detail, severity="INFO"):
        record = {"time": time.strftime("%Y-%m-%dT%H:%M:%S"), "kind": kind,
                  "severity": severity, "detail": str(detail)[:1200]}
        try:
            self.workspace.mkdir(parents=True, exist_ok=True)
            with self.event_path.open("a", encoding="utf-8") as f:
                f.write(json.dumps(record, ensure_ascii=False) + "\n")
            # Bound journal size without deleting the current session's recent events.
            if self.event_path.stat().st_size > 4 * 1024 * 1024:
                lines = self.event_path.read_text(encoding="utf-8", errors="replace").splitlines()[-5000:]
                self.event_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        except OSError:
            pass

    def set_weight(self, key, value):
        if key not in self.DEFAULT_WEIGHTS:
            raise ValueError("Unknown risk weight")
        self.weights[key] = max(0.0, min(5.0, float(value)))
        save_hal_config({"defense_weights": self.weights})

    def baseline_folder(self, folder):
        root = Path(folder).expanduser().resolve()
        if not root.is_dir():
            raise ValueError("Choose an existing folder.")
        baseline = {}
        count = 0
        for base, dirs, files in os.walk(root, followlinks=False):
            dirs[:] = [d for d in dirs if not Path(base, d).is_symlink()]
            for name in files:
                path = Path(base, name)
                try:
                    if path.is_symlink() or path.stat().st_size > 128 * 1024 * 1024:
                        continue
                    h = hashlib.sha256()
                    with path.open("rb") as f:
                        for chunk in iter(lambda: f.read(1024 * 1024), b""):
                            h.update(chunk)
                    baseline[str(path)] = h.hexdigest()
                    count += 1
                    if count >= 20000:
                        break
                except OSError:
                    continue
            if count >= 20000:
                break
        with self._lock:
            self._baseline = baseline
        self._event("baseline_created", f"{root}: {count} files")
        return count

    def _check_baseline(self):
        changed = []
        for raw, old_hash in list(self._baseline.items()):
            path = Path(raw)
            try:
                if not path.is_file() or path.is_symlink():
                    changed.append(f"Missing or replaced: {path}")
                    continue
                h = hashlib.sha256()
                with path.open("rb") as f:
                    for chunk in iter(lambda: f.read(1024 * 1024), b""):
                        h.update(chunk)
                if h.hexdigest() != old_hash:
                    changed.append(f"Content changed: {path}")
            except OSError:
                changed.append(f"Cannot verify: {path}")
        return changed[:50]

    def snapshot(self):
        metrics, signals = {}, []
        processes, external = [], 0
        if _hal_psutil:
            try:
                metrics["cpu_percent"] = float(_hal_psutil.cpu_percent(interval=0.15))
                vm = _hal_psutil.virtual_memory()
                metrics["memory_percent"] = float(vm.percent)
                metrics["memory_available_mb"] = round(vm.available / 1048576)
                for proc in _hal_psutil.process_iter(["pid", "name", "exe", "username"]):
                    try:
                        info = proc.info
                        processes.append(info)
                        exe = (info.get("exe") or "").lower()
                        if exe and any(x in exe for x in (r"\\appdata\\local\\temp\\", r"\\windows\\temp\\")):
                            signals.append(("temp_executable", f"Process running from temporary path: {info.get('name')} PID {info.get('pid')}"))
                    except (_hal_psutil.NoSuchProcess, _hal_psutil.AccessDenied):
                        continue
                try:
                    for c in _hal_psutil.net_connections(kind="inet"):
                        if c.status == "ESTABLISHED" and c.raddr:
                            ip = c.raddr.ip
                            if not ip.startswith(("127.", "10.", "192.168.", "172.16.", "172.17.", "172.18.", "172.19.", "172.2", "172.30.", "172.31.", "::1", "fe80:")):
                                external += 1
                except Exception:
                    pass
            except Exception as exc:
                signals.append(("telemetry_error", f"psutil telemetry partial: {exc}"))
        else:
            metrics["telemetry"] = "psutil not installed; process/network detail limited"
            if sys.platform == "win32":
                try:
                    out = subprocess.run(["tasklist", "/FO", "CSV", "/NH"], capture_output=True, text=True, timeout=5)
                    processes = [{"name": row.split('","')[0].strip('"')} for row in out.stdout.splitlines() if row]
                except Exception as exc:
                    signals.append(("telemetry_error", f"tasklist failed: {exc}"))
            else:
                try:
                    out = subprocess.run(["ps", "-A", "-o", "comm="], capture_output=True, text=True, timeout=5)
                    processes = [{"name": x.strip()} for x in out.stdout.splitlines() if x.strip()]
                except Exception as exc:
                    signals.append(("telemetry_error", f"process listing failed: {exc}"))

        metrics["process_count"] = len(processes)
        metrics["established_external_connections"] = external
        if metrics.get("cpu_percent", 0) >= 90:
            signals.append(("cpu_pressure", f"CPU utilization elevated: {metrics['cpu_percent']:.1f}%"))
        if metrics.get("memory_percent", 0) >= 92:
            signals.append(("memory_pressure", f"Memory utilization elevated: {metrics['memory_percent']:.1f}%"))
        current = {str(x.get("pid", x.get("name", ""))) for x in processes}
        if self._last_processes:
            added = len(current - self._last_processes)
            if added >= 12:
                signals.append(("rapid_process_change", f"{added} new process entries since last sample"))
        self._last_processes = current
        if external >= 35:
            signals.append(("external_connections", f"High count of established external connections: {external}"))
        for item in self._check_baseline():
            signals.append(("file_change", item))

        score = 0.0
        trace = []
        for key, detail in signals:
            weight = float(self.weights.get(key, 0.5 if key == "telemetry_error" else 0.0))
            points = min(25.0, 10.0 * weight)
            score += points
            trace.append(f"+{points:.1f} {key} (weight {weight:.1f}): {detail}")
        score = min(100, round(score))
        level = "CRITICAL" if score >= 70 else "ELEVATED" if score >= 40 else "WATCH" if score else "NOMINAL"
        result = {"risk": score, "level": level, "signals": trace, "metrics": metrics,
                  "timestamp": time.strftime("%Y-%m-%d %H:%M:%S")}
        with self._lock:
            self.last = result
        if signals:
            self._event("risk_assessment", {"score": score, "level": level, "trace": trace},
                        "HIGH" if score >= 70 else "WARNING")
        return result

    def start(self, callback, interval=8):
        if self.running:
            return
        self._stop.clear()
        self.running = True
        def worker():
            while not self._stop.is_set():
                result = self.snapshot()
                try:
                    callback(result)
                except Exception:
                    pass
                self._stop.wait(max(3, interval))
            self.running = False
        self._thread = threading.Thread(target=worker, name="HAL-DefenseMonitor", daemon=True)
        self._thread.start()

    def stop(self):
        self._stop.set()
        self.running = False


class HALProactiveSentinel:
    """Time-aware announcements and lightweight activity/port-scan observation."""
    BROWSERS = {"chrome.exe", "msedge.exe", "firefox.exe", "brave.exe", "opera.exe", "iexplore.exe"}
    FORMAT_NAMES = {"format.exe", "format.com", "diskpart.exe", "diskmgmt.msc"}

    def __init__(self, workspace: Path, on_alert, geo_lookup=False):
        self.workspace = workspace
        self.on_alert = on_alert
        self.geo_lookup = bool(geo_lookup)
        self._seen_pids = set()
        self._remote_hits = {}
        self._geo_cache = {}
        self._last_firewall_pos = 0
        self._last_activity = time.monotonic()
        self._last_hour = None
        self._coffee_day = ""
        self._late_day = ""
        self._last_scan_notice = {}
        self._stop = threading.Event()
        self._thread = None
        self.running = False
        self._firewall_path = Path(os.getenv("HAL_FIREWALL_LOG", r"C:\Windows\System32\LogFiles\Firewall\pfirewall.log"))

    def activity(self):
        self._last_activity = time.monotonic()

    def _say(self, kind, detail, severity="INFO"):
        record = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "kind": kind,
                  "severity": severity, "detail": str(detail)[:1200]}
        try:
            with (self.workspace / "security_events.jsonl").open("a", encoding="utf-8") as f:
                f.write(json.dumps(record, ensure_ascii=False) + "\n")
        except OSError:
            pass
        try:
            self.on_alert(kind, str(detail), severity)
        except Exception:
            pass

    @staticmethod
    def _is_public_ip(ip):
        import ipaddress
        try:
            obj = ipaddress.ip_address(ip)
            return obj.is_global
        except ValueError:
            return False

    def _country(self, ip):
        if not self.geo_lookup:
            return "country lookup disabled (enable optional online GeoIP)"
        if ip in self._geo_cache:
            return self._geo_cache[ip]
        # Opt-in only: sends the observed public IP to ip-api.com for approximate country lookup.
        try:
            req = request.Request("https://ip-api.com/json/" + urllib.parse.quote(ip) + "?fields=status,country,regionName,city", headers={"User-Agent": "HAL9000-DefensiveMonitor/1.0"})
            with request.urlopen(req, timeout=3) as response:
                data = json.loads(response.read(4096).decode("utf-8", "replace"))
            place = ", ".join(x for x in (data.get("city"), data.get("regionName"), data.get("country")) if x) if data.get("status") == "success" else "location unavailable"
        except Exception:
            place = "GeoIP lookup failed"
        self._geo_cache[ip] = place
        return place

    def _inspect_processes(self):
        if not _hal_psutil:
            return
        current = set()
        try:
            for proc in _hal_psutil.process_iter(["pid", "name", "cmdline"]):
                try:
                    info = proc.info
                    pid = info.get("pid")
                    if pid is None:
                        continue
                    current.add(pid)
                    if pid in self._seen_pids:
                        continue
                    name = (info.get("name") or "").lower()
                    cmd = " ".join(info.get("cmdline") or []).lower()
                    if name in self.BROWSERS:
                        self._say("browser_opened", f"Browser started: {info.get('name')} (PID {pid}).")
                    if name in self.FORMAT_NAMES or (name in {"powershell.exe", "pwsh.exe", "cmd.exe"} and any(x in cmd for x in ("format-volume", "clear-disk", "diskpart", "format "))):
                        self._say("drive_operation_warning", f"Potential disk formatting/erasure command detected: {info.get('name')} PID {pid}; command: {cmd[:500]}", "HIGH")
                except (_hal_psutil.NoSuchProcess, _hal_psutil.AccessDenied):
                    continue
                except Exception:
                    continue
        except Exception:
            return
        self._seen_pids = current

    def _inspect_connections(self):
        if not _hal_psutil:
            return
        now = time.monotonic()
        for key in list(self._remote_hits):
            self._remote_hits[key] = [t for t in self._remote_hits[key] if now - t <= 60]
            if not self._remote_hits[key]:
                del self._remote_hits[key]
        try:
            conns = _hal_psutil.net_connections(kind="inet")
        except Exception:
            return
        # Established/SYN_RECV alone cannot expose every dropped probe; use firewall DROP log when available.
        for c in conns:
            if not c.raddr or not c.laddr:
                continue
            ip = getattr(c.raddr, "ip", "")
            if not self._is_public_ip(ip):
                continue
            if c.status in ("SYN_RECV", "ESTABLISHED"):
                key = (ip, getattr(c.laddr, "port", 0))
                self._remote_hits.setdefault(ip, []).append(now)
                ports = {k[1] for k in self._remote_hits if False}  # kept intentionally empty; use per-IP sample below
        # Count distinct local ports per remote from current connections and short-lived observations.
        by_ip = {}
        for c in conns:
            if c.raddr and c.laddr:
                ip = getattr(c.raddr, "ip", "")
                if self._is_public_ip(ip) and c.status in ("SYN_RECV", "ESTABLISHED"):
                    by_ip.setdefault(ip, set()).add(getattr(c.laddr, "port", 0))
        for ip, ports in by_ip.items():
            if len(ports) >= 8:
                last = self._last_scan_notice.get(ip, 0)
                if now - last > 300:
                    self._last_scan_notice[ip] = now
                    place = self._country(ip)
                    self._say("possible_port_scan", f"Possible multi-port probing from {ip}; {len(ports)} local ports visible. Approximate origin: {place}. This is an indicator, not proof; firewall drops may be invisible without logging.", "HIGH")
        self._read_firewall_drops()

    def _read_firewall_drops(self):
        if not self._firewall_path.is_file():
            return
        try:
            size = self._firewall_path.stat().st_size
            if size < self._last_firewall_pos:
                self._last_firewall_pos = 0
            with self._firewall_path.open("r", encoding="utf-8", errors="replace") as f:
                f.seek(self._last_firewall_pos)
                lines = f.readlines()[-1000:]
                self._last_firewall_pos = f.tell()
            for line in lines:
                if not line or line.startswith("#"):
                    continue
                cols = line.split()
                # Windows pfirewall.log W3C fields: date time action protocol src-ip dst-ip src-port dst-port...
                if len(cols) >= 8 and cols[2].upper() == "DROP" and cols[3].upper() == "TCP":
                    ip = cols[4]
                    if self._is_public_ip(ip):
                        now = time.monotonic()
                        self._remote_hits.setdefault(ip, []).append(now)
                        hits = [t for t in self._remote_hits[ip] if now-t <= 60]
                        self._remote_hits[ip] = hits
                        if len(hits) >= 8 and now - self._last_scan_notice.get(ip, 0) > 300:
                            self._last_scan_notice[ip] = now
                            self._say("firewall_scan_detected", f"Windows Firewall logged repeated dropped TCP probes from {ip} (at least {len(hits)} in 60 seconds). Approximate origin: {self._country(ip)}. GeoIP is approximate.", "HIGH")
        except OSError:
            return

    def start(self):
        if self.running:
            return
        # Prime the process baseline so startup does not report already-open browsers
        # or existing administrative tools as newly launched activity.
        if _hal_psutil:
            try:
                self._seen_pids = {p.pid for p in _hal_psutil.process_iter()}
            except Exception:
                self._seen_pids = set()
        self._stop.clear()
        self.running = True
        def worker():
            while not self._stop.is_set():
                now = time.localtime()
                day = time.strftime("%Y-%m-%d", now)
                if now.tm_min == 0 and self._last_hour != (day, now.tm_hour):
                    self._last_hour = (day, now.tm_hour)
                    self._say("hourly_clock", f"The time is {time.strftime('%I:%M %p', now).lstrip('0')}.")
                if 7 <= now.tm_hour < 10 and self._coffee_day != day:
                    self._coffee_day = day
                    self._say("morning_greeting", "Good morning. Let's have a cup of coffee and get started.")
                if (now.tm_hour >= 23 or now.tm_hour < 5) and time.monotonic() - self._last_activity < 900 and self._late_day != day:
                    self._late_day = day
                    self._say("late_night_greeting", "It is getting late. You've been working for a while. Consider taking a break and getting some rest.")
                self._inspect_processes()
                self._inspect_connections()
                self._stop.wait(5)
            self.running = False
        self._thread = threading.Thread(target=worker, name="HAL-ProactiveSentinel", daemon=True)
        self._thread.start()

    def stop(self):
        self._stop.set()
        self.running = False



# World map visual was generated with Microsoft Copilot.
# Embedded JPEG is kept inside this standalone Python file.
HAL_WORLD_MAP_JPEG_B64 = (
    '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'
)

class HALNetworkSecurity:
    """Windows host visibility; actions are user initiated, logged, and reversible."""
    def __init__(self, gui):
        import ipaddress
        self.gui = gui
        self.stop_event = threading.Event()
        self.folder = WORKSPACE_DIR
        self.logfile = self.folder / 'network_security.jsonl'
        self.baseline_file = self.folder / 'firewall_baseline.json'
        self.last_hash = None
        self.last_connections = set()
        self.last_listeners = set()
        self.log_offset = 0
        self.scan_hits = {}
        self.geo_cache = {}
        self.geo_meta = {}
        self.geo_lock = threading.RLock()
        self.geo_cache_ttl = 86400
        self._map_original = None
        self._map_photo = None
        self._map_size = None
        self.registry_previous = None
        self.registry_last_event = 0
        self.tab = tk.Frame(gui.notebook, bg='#09090b')
        gui.notebook.add(self.tab, text='NETWORK SECURITY')
        cfg = load_hal_config()
        self.geo_active = bool(cfg.get('security_geoip', False))
        self.geo_enabled = tk.BooleanVar(value=self.geo_active)
        self.monitor_interval = tk.IntVar(value=max(5, min(120, int(cfg.get('security_interval', 10)))))
        self.interval_seconds = self.monitor_interval.get()
        self.search_var = tk.StringVar()
        self.kind_var = tk.StringVar(value='ALL')
        self.country_var = tk.StringVar(value='ALL COUNTRIES')
        self.risk_var = tk.StringVar(value='ALL RISKS')
        self.risk_rules = {'DROP':'REVIEW', 'LISTEN':'INFO', 'OUT/IN':'INFO'}
        self.row_data = []
        self.sort_column = 'time'
        self.sort_reverse = True
        self.row_limit = 2000
        self.status = tk.StringVar(value='Starting Windows host monitoring...')
        tk.Label(self.tab, textvariable=self.status, bg='#18181b', fg='#86efac', anchor='w', wraplength=780).pack(fill=tk.X, padx=8, pady=4)
        actions = tk.Frame(self.tab, bg='#09090b'); actions.pack(fill=tk.X, padx=8, pady=2)
        for label, fn in [('SAVE BASELINE',self.save_baseline),('ENABLE DROP LOG',self.enable_log),('REFRESH',self.refresh),('BLOCK EXE OUTBOUND',self.block_exe),('UNBLOCK HAL RULE',self.unblock_exe)]:
            tk.Button(actions,text=label,command=fn,bg='#27272a',fg='white').pack(side=tk.LEFT,padx=2)
        settings = tk.Frame(self.tab,bg='#09090b'); settings.pack(fill=tk.X,padx=8,pady=3)
        tk.Checkbutton(settings,text='HTTPS GeoIP (shares public IP)',variable=self.geo_enabled,command=self.save_geo,bg='#09090b',fg='#fca5a5',selectcolor='#27272a').pack(side=tk.LEFT)
        tk.Label(settings,text='Refresh seconds:',bg='#09090b',fg='white').pack(side=tk.LEFT,padx=(12,3))
        interval = ttk.Combobox(settings,textvariable=self.monitor_interval,values=[5,10,15,30,60,120],width=5,state='readonly')
        interval.pack(side=tk.LEFT)
        interval.bind('<<ComboboxSelected>>',self.save_interval)
        self.summary = tk.StringVar(value='No observations yet')
        tk.Label(self.tab,textvariable=self.summary,bg='#111115',fg='#93c5fd',anchor='w').pack(fill=tk.X,padx=8,pady=2)
        filters = tk.Frame(self.tab,bg='#09090b'); filters.pack(fill=tk.X,padx=8,pady=3)
        tk.Label(filters,text='SEARCH:',bg='#09090b',fg='white').pack(side=tk.LEFT)
        tk.Entry(filters,textvariable=self.search_var,bg='#18181b',fg='white',insertbackground='white').pack(side=tk.LEFT,fill=tk.X,expand=True,padx=5)
        ttk.Combobox(filters,textvariable=self.kind_var,values=['ALL','OUT/IN','LISTEN','DROP'],state='readonly',width=10).pack(side=tk.LEFT,padx=3)
        tk.Button(filters,text='CLEAR FILTER',command=lambda:(self.search_var.set(''),self.kind_var.set('ALL')),bg='#27272a',fg='white').pack(side=tk.LEFT,padx=2)
        self.country_combo=ttk.Combobox(filters,textvariable=self.country_var,values=['ALL COUNTRIES'],state='readonly',width=17)
        self.country_combo.pack(side=tk.LEFT,padx=3)
        ttk.Combobox(filters,textvariable=self.risk_var,values=['ALL RISKS','INFO','REVIEW','ELEVATED'],state='readonly',width=12).pack(side=tk.LEFT,padx=3)
        tk.Button(filters,text='EXPORT CSV',command=self.export_csv,bg='#164e63',fg='white').pack(side=tk.LEFT,padx=2)
        tablebox = tk.Frame(self.tab,bg='#09090b'); tablebox.pack(fill=tk.BOTH,expand=True,padx=8,pady=4)
        self.table = ttk.Treeview(tablebox,columns=('time','kind','ip','port','process','geo','risk'),show='headings',height=10)
        for col,width in [('time',145),('kind',90),('ip',160),('port',80),('process',170),('geo',230),('risk',95)]:
            self.table.heading(col,text=col.upper(),command=lambda c=col:self.sort_by(c))
            self.table.column(col,width=width,minwidth=65,stretch=(col in ('process','geo')))
        vs=ttk.Scrollbar(tablebox,orient=tk.VERTICAL,command=self.table.yview)
        hs=ttk.Scrollbar(tablebox,orient=tk.HORIZONTAL,command=self.table.xview)
        self.table.configure(yscrollcommand=vs.set,xscrollcommand=hs.set)
        tablebox.grid_rowconfigure(0,weight=1);tablebox.grid_columnconfigure(0,weight=1)
        self.table.grid(row=0,column=0,sticky='nsew');vs.grid(row=0,column=1,sticky='ns');hs.grid(row=1,column=0,sticky='ew')
        self.table.tag_configure('DROP',foreground='#fca5a5')
        self.table.tag_configure('LISTEN',foreground='#93c5fd')
        self.table.bind('<<TreeviewSelect>>',self.select_row)
        self.search_var.trace_add('write',lambda *_:self.apply_filter())
        self.kind_var.trace_add('write',lambda *_:self.apply_filter())
        self.country_var.trace_add('write',lambda *_:self.apply_filter())
        self.risk_var.trace_add('write',lambda *_:self.apply_filter())
        detailbar=tk.Frame(self.tab,bg='#09090b');detailbar.pack(fill=tk.X,padx=8,pady=2)
        self.detail_var=tk.StringVar(value='Select a connection for details. GeoIP is approximate, not a threat verdict.')
        tk.Label(detailbar,textvariable=self.detail_var,bg='#09090b',fg='#e4e4e7',anchor='w',wraplength=700).pack(side=tk.LEFT,fill=tk.X,expand=True)
        tk.Button(detailbar,text='COPY IP',command=self.copy_ip,bg='#27272a',fg='white').pack(side=tk.RIGHT)
        mapbar=tk.Frame(self.tab,bg='#09090b');mapbar.pack(fill=tk.X,padx=8)
        self.map_visible=tk.BooleanVar(value=bool(cfg.get('security_map_visible',True)))
        tk.Checkbutton(mapbar,text='SHOW CONNECTION MAP',variable=self.map_visible,command=self.toggle_map,bg='#09090b',fg='#93c5fd',selectcolor='#27272a').pack(side=tk.LEFT)
        tk.Label(mapbar,text='Approximate GeoIP dots | Map uses equirectangular coordinates | No map tiles downloaded',bg='#09090b',fg='#a1a1aa').pack(side=tk.LEFT,padx=10)
        self.map_canvas=tk.Canvas(self.tab,height=230,bg='#0c1926',highlightthickness=1,highlightbackground='#334155')
        self.map_canvas.pack(fill=tk.X,padx=8,pady=3)
        self.map_canvas.bind('<Configure>',lambda e:self.draw_map())
        self.map_canvas.bind('<Button-1>',self.map_click)
        if not self.map_visible.get():self.map_canvas.pack_forget()
        eventhead=tk.Frame(self.tab,bg='#09090b');eventhead.pack(fill=tk.X,padx=8)
        self.eventhead=eventhead
        tk.Label(eventhead,text='SECURITY EVENT JOURNAL',bg='#09090b',fg='#fca5a5').pack(side=tk.LEFT)
        tk.Button(eventhead,text='CLEAR VIEW',command=self.clear_events,bg='#27272a',fg='white').pack(side=tk.RIGHT)
        self.events=scrolledtext.ScrolledText(self.tab,height=6,bg='#111115',fg='#e4e4e7',font=('Consolas',9))
        self.events.pack(fill=tk.BOTH,expand=True,padx=8,pady=4)
        self.events.insert(tk.END,'Monitors this Windows PC, not the entire router/network. Registry coverage is limited to selected keys.\n')
        self.events.configure(state=tk.DISABLED)
        self.thread=threading.Thread(target=self.loop,daemon=True,name='HAL-NetworkSecurity')
        self.thread.start()
    def save_interval(self,event=None):
        self.interval_seconds=max(5,min(120,int(self.monitor_interval.get())))
        save_hal_config({'security_interval':self.interval_seconds})
    def sort_by(self,col):
        if self.sort_column==col:self.sort_reverse=not self.sort_reverse
        else:self.sort_column=col;self.sort_reverse=False
        self.apply_filter()
    def apply_filter(self):
        if not hasattr(self,'table'):return
        text=self.search_var.get().strip().casefold()
        kind=self.kind_var.get()
        country=self.country_var.get()
        risk=self.risk_var.get()
        rows=[r for r in self.row_data if (kind=='ALL' or r[1]==kind)
              and (risk=='ALL RISKS' or r[6]==risk)
              and (country=='ALL COUNTRIES' or self.country_for(r[2])==country)
              and (not text or text in ' '.join(map(str,r)).casefold())]
        key={'time':0,'kind':1,'ip':2,'port':3,'process':4,'geo':5,'risk':6}[self.sort_column]
        if self.sort_column=='port':rows.sort(key=lambda r:int(r[key]) if str(r[key]).isdigit() else -1,reverse=self.sort_reverse)
        else:rows.sort(key=lambda r:str(r[key]).casefold(),reverse=self.sort_reverse)
        selected=self.table.selection()
        old=self.table.item(selected[0],'values') if selected else None
        self.table.delete(*self.table.get_children())
        for r in rows:
            item=self.table.insert('',tk.END,values=r,tags=(r[1],))
            if old and tuple(map(str,r))==tuple(map(str,old)):self.table.selection_set(item)
        counts={k:sum(r[1]==k for r in self.row_data) for k in ('OUT/IN','LISTEN','DROP')}
        self.visible_rows=rows
        self.draw_map()
        self.summary.set(f"Recorded {len(self.row_data)} | Showing {len(rows)} | Connections {counts['OUT/IN']} | Listeners {counts['LISTEN']} | Drops {counts['DROP']} | GeoIP {'ON' if self.geo_active else 'OFF'}")
    def select_row(self,event=None):
        selected=self.table.selection()
        if selected:
            r=self.table.item(selected[0],'values')
            self.detail_var.set(f'{r[0]} | {r[1]} | {r[2]}:{r[3]} | Process: {r[4]} | Approximate location: {r[5]} | Risk: {r[6]}')
    def copy_ip(self):
        selected=self.table.selection()
        if selected:
            ip=str(self.table.item(selected[0],'values')[2])
            self.gui.root.clipboard_clear();self.gui.root.clipboard_append(ip)
            self.detail_var.set('Copied IP: '+ip)
    def clear_events(self):
        self.events.configure(state=tk.NORMAL);self.events.delete('1.0',tk.END);self.events.configure(state=tk.DISABLED)
    def export_csv(self):
        import csv
        path=filedialog.asksaveasfilename(parent=self.gui.root,title='Export network observations',defaultextension='.csv',filetypes=[('CSV','*.csv')])
        if not path:return
        try:
            with open(path,'w',newline='',encoding='utf-8-sig') as f:
                writer=csv.writer(f);writer.writerow(['Time','Kind','IP','Port','Process','Approximate GeoIP','Heuristic Risk']);writer.writerows(self.table.item(i,'values') for i in self.table.get_children())
            self.detail_var.set('Exported visible rows: '+path)
        except OSError as exc:messagebox.showerror('Export failed',str(exc),parent=self.gui.root)
    def ps(self, script, timeout=25):
        if sys.platform != 'win32': raise RuntimeError('Windows only')
        p=subprocess.run(['powershell.exe','-NoProfile','-NonInteractive','-Command',script],capture_output=True,text=True,timeout=timeout,creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0))
        if p.returncode: raise RuntimeError((p.stderr or p.stdout)[-500:])
        return p.stdout.strip()

    def record(self,kind,detail,level='INFO'):
        event={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'kind':kind,'level':level,'detail':str(detail)[:900]}
        try:
            with self.logfile.open('a',encoding='utf-8') as f:f.write(json.dumps(event)+'\n')
        except OSError:pass
        self.ui(self.show_event,event)

    def ui(self,fn,*args):
        if not self.stop_event.is_set() and not self.gui._closing:
            try:self.gui.root.after(0,fn,*args)
            except (RuntimeError,tk.TclError):pass

    def show_event(self,event):
        self.events.configure(state=tk.NORMAL)
        self.events.insert(tk.END,f"{event['utc']} [{event['level']}] {event['kind']}: {event['detail']}\n")
        if int(self.events.index('end-1c').split('.')[0])>800:self.events.delete('1.0','200.0')
        self.events.see(tk.END);self.events.configure(state=tk.DISABLED)

    def firewall_state(self):
        script="""$p=Get-NetFirewallProfile -PolicyStore ActiveStore | Select-Object Name,Enabled,DefaultInboundAction,DefaultOutboundAction,LogBlocked,LogAllowed; $r=Get-NetFirewallRule -PolicyStore ActiveStore | Select-Object Name,Enabled,Direction,Action,Profile; @{profiles=@($p);rules=@($r)} | ConvertTo-Json -Depth 5 -Compress"""
        return json.loads(self.ps(script,timeout=40))

    def check_firewall(self):
        state=self.firewall_state()
        raw=json.dumps(state,sort_keys=True,default=str)
        digest=hashlib.sha256(raw.encode()).hexdigest()
        if self.last_hash and self.last_hash!=digest:self.record('FIREWALL_CHANGED','Active firewall policy differs from previous snapshot. Review authorized Windows, app or policy changes.','HIGH')
        self.last_hash=digest
        if self.baseline_file.exists():
            try:
                old=json.loads(self.baseline_file.read_text(encoding='utf-8'))
                if old.get('hash')!=digest:self.record('BASELINE_MISMATCH','Firewall differs from saved approved baseline.','HIGH')
            except (OSError,ValueError):pass
        for profile in state.get('profiles',[]):
            if str(profile.get('Enabled')).lower()=='false':self.record('FIREWALL_OFF',str(profile.get('Name'))+' profile disabled','HIGH')
        return digest

    def save_baseline(self):
        if not messagebox.askyesno('Approve baseline','Trust the CURRENT firewall policy as your baseline?',parent=self.gui.root):return
        def work():
            try:
                digest=self.check_firewall()
                self.baseline_file.write_text(json.dumps({'hash':digest,'utc':datetime.datetime.now(datetime.timezone.utc).isoformat()},indent=2),encoding='utf-8')
                self.record('BASELINE_SAVED','Approved firewall policy fingerprint saved.')
            except Exception as exc:self.record('ERROR',str(exc),'WARNING')
        threading.Thread(target=work,daemon=True).start()

    def enable_log(self):
        if not messagebox.askyesno('Enable logging','Enable Windows Firewall dropped-packet logging for all profiles? Requires administrator rights.',parent=self.gui.root):return
        def work():
            try:self.ps("netsh advfirewall set allprofiles logging droppedconnections enable");self.record('FIREWALL_LOG','Dropped-packet logging enabled')
            except Exception as exc:self.record('ERROR',str(exc),'WARNING')
        threading.Thread(target=work,daemon=True).start()

    def save_geo(self):
        self.geo_active=bool(self.geo_enabled.get())
        with self.geo_lock:
            self.geo_cache.clear()
            self.geo_meta.clear()
        save_hal_config({'security_geoip':self.geo_active})
        self.apply_filter()

    def country_for(self,ip):
        with self.geo_lock:
            item=self.geo_meta.get(ip)
        return item.get('country','UNKNOWN') if item else 'UNKNOWN'
    def geo(self,ip):
        import ipaddress
        try:
            if not ipaddress.ip_address(ip).is_global:return 'private/local'
        except ValueError:return 'invalid'
        if not self.geo_active:return 'off'
        now=time.time()
        with self.geo_lock:
            cached=self.geo_cache.get(ip)
            if cached and now-cached[0]<self.geo_cache_ttl:return cached[1]
        try:
            url='https://ipwho.is/'+urllib.parse.quote(ip,safe='')
            with request.urlopen(request.Request(url,headers={'User-Agent':'HAL-Security/1.0'}),timeout=3) as r:
                obj=json.loads(r.read(8192))
            if not obj.get('success'):raise ValueError('GeoIP unavailable')
            country=str(obj.get('country') or 'UNKNOWN')[:80]
            place=', '.join(str(obj.get(k,'')) for k in ('city','region','country') if obj.get(k))[:220]
            lat=float(obj.get('latitude'))
            lon=float(obj.get('longitude'))
            if not (-90<=lat<=90 and -180<=lon<=180):raise ValueError('Invalid coordinates')
            meta={'country':country,'lat':lat,'lon':lon}
        except Exception:
            place='lookup failed';meta={'country':'UNKNOWN'}
        with self.geo_lock:
            if len(self.geo_cache)>=500:
                oldest=min(self.geo_cache,key=lambda k:self.geo_cache[k][0])
                self.geo_cache.pop(oldest,None);self.geo_meta.pop(oldest,None)
            self.geo_cache[ip]=(now,place)
            self.geo_meta[ip]=meta
        self.ui(self.update_countries)
        return place
    def update_countries(self):
        if self.stop_event.is_set():return
        with self.geo_lock:
            countries=sorted({v.get('country','UNKNOWN') for v in self.geo_meta.values()})
        choices=['ALL COUNTRIES']+countries
        self.country_combo['values']=choices
        if self.country_var.get() not in choices:self.country_var.set('ALL COUNTRIES')
        self.apply_filter()
    def toggle_map(self):
        if self.map_visible.get():
            self.map_canvas.pack(fill=tk.X,padx=8,pady=3,before=self.eventhead)
            self.draw_map()
        else:self.map_canvas.pack_forget()
        save_hal_config({'security_map_visible':bool(self.map_visible.get())})
    def draw_map(self):
        if not hasattr(self,'map_canvas') or not self.map_visible.get():return
        cv=self.map_canvas
        if not cv.winfo_exists():return
        w=max(300,cv.winfo_width());h=max(100,cv.winfo_height())
        cv.delete('all')
        if HAS_PIL:
            try:
                if self._map_original is None:
                    import io, base64
                    self._map_original = Image.open(io.BytesIO(base64.b64decode(HAL_WORLD_MAP_JPEG_B64))).convert('RGB')
                size=(w,h)
                if self._map_size != size:
                    self._map_photo=ImageTk.PhotoImage(self._map_original.resize(size, Image.Resampling.LANCZOS))
                    self._map_size=size
                cv.create_image(0,0,image=self._map_photo,anchor='nw')
            except Exception:
                pass
        for longitude in range(-180,181,30):
            x=(longitude+180)/360*w
            cv.create_line(x,0,x,h,fill='#26394b',dash=(2,5))
        for latitude in range(-60,91,30):
            y=(90-latitude)/180*h
            cv.create_line(0,y,w,y,fill='#26394b',dash=(2,5))
        self.map_points=[]
        with self.geo_lock:metadata=dict(self.geo_meta)
        for row in getattr(self,'visible_rows',[]):
            meta=metadata.get(row[2],{})
            if 'lat' not in meta:continue
            x=(meta['lon']+180)/360*w;y=(90-meta['lat'])/180*h
            color={'INFO':'#4ade80','REVIEW':'#fbbf24','ELEVATED':'#f87171'}.get(row[6],'#93c5fd')
            cv.create_oval(x-4,y-4,x+4,y+4,fill=color,outline='white',width=1)
            self.map_points.append((x,y,row))
        cv.create_text(8,8,text=f'GeoIP points: {len(self.map_points)} (click a dot for details)',anchor='nw',fill='#e2e8f0')
        if not self.geo_active:cv.create_text(w/2,h/2,text='Enable HTTPS GeoIP to plot approximate locations',fill='#fbbf24')
    def map_click(self,event):
        points=sorted(getattr(self,'map_points',[]),key=lambda p:(p[0]-event.x)**2+(p[1]-event.y)**2)
        if points and (points[0][0]-event.x)**2+(points[0][1]-event.y)**2<225:
            row=points[0][2]
            self.detail_var.set(f'Map: {row[2]} | {row[5]} | {row[6]} | {row[4]}')
    def read_drops(self):
        import ipaddress
        path=Path(os.getenv('HAL_FIREWALL_LOG',r'C:\Windows\System32\LogFiles\Firewall\pfirewall.log'))
        if not path.is_file():return
        try:
            size=path.stat().st_size
            if size<self.log_offset:self.log_offset=0
            with path.open('r',encoding='utf-8',errors='replace') as f:
                f.seek(self.log_offset); data=f.read(200000);self.log_offset=f.tell()
            for line in data.splitlines():
                cols=line.split()
                if len(cols)<8 or cols[0].startswith('#') or cols[2].upper()!='DROP':continue
                ip=cols[4];port=cols[7]
                try:
                    if not ipaddress.ip_address(ip).is_global:continue
                except ValueError:continue
                key=(ip,port);now=time.monotonic();hits=self.scan_hits.setdefault(ip,[])
                hits.append((now,port));hits[:]=[(t,p) for t,p in hits if now-t<60]
                if len({p for t,p in hits})>=5 and len(hits)%10==0:self.record('POSSIBLE_SCAN',f'{ip}: {len(hits)} drops across {len(set(p for t,p in hits))} destination ports in 60s; GeoIP {self.geo(ip)}','HIGH')
                if key not in self.last_connections:
                    self.last_connections.add(key)
                    self.record('FIREWALL_DROP',f'{ip} to local port {port}; {self.geo(ip)}')
                    self.ui(self.add_row,'DROP',ip,port,'firewall',self.geo(ip))
            if len(self.last_connections)>3000:self.last_connections.clear()
        except OSError as exc:self.record('LOG_ERROR',str(exc),'WARNING')

    def add_row(self,kind,ip,port,proc,geo):
        risk=('ELEVATED' if kind=='DROP' and len(self.scan_hits.get(ip, []))>=10 else 'REVIEW') if kind=='DROP' else 'INFO'
        row=(datetime.datetime.now().strftime('%Y-%m-%d %H:%M:%S'),kind,ip,port,proc,geo,risk)
        self.row_data.insert(0,row)
        if self.geo_active and len(self.row_data)%10==1:self.update_countries()
        del self.row_data[self.row_limit:]
        self.apply_filter()
    def connections(self):
        import ipaddress
        if not _hal_psutil:return
        listeners=set()
        try:conns=_hal_psutil.net_connections(kind='inet')
        except Exception as exc:self.record('CONNECTION_ERROR',str(exc),'WARNING');return
        for c in conns:
            local=getattr(c.laddr,'port',None)
            if local is None:continue
            pid=c.pid or 0
            try:name=_hal_psutil.Process(pid).name() if pid else 'system'
            except Exception:name='unknown'
            if c.status=='LISTEN':
                key=(local,pid)
                listeners.add(key)
                if key not in self.last_listeners:
                    self.record('LISTENING_PORT',f'Local port {local}, PID {pid}, {name}; not necessarily externally reachable')
                    self.ui(self.add_row,'LISTEN','local',str(local),name,'n/a')
            elif c.raddr and c.status=='ESTABLISHED':
                ip=getattr(c.raddr,'ip','')
                try:public=ipaddress.ip_address(ip).is_global
                except ValueError:public=False
                if public:
                    key=(ip,getattr(c.raddr,'port',0),pid)
                    if key not in self.last_connections:
                        self.last_connections.add(key)
                        self.record('EXTERNAL_CONNECTION',f'{name} PID {pid} connected to {ip}:{key[1]}; GeoIP {self.geo(ip)}')
                        self.ui(self.add_row,'OUT/IN',ip,str(key[1]),name,self.geo(ip))
        self.last_listeners=listeners
        if len(self.last_connections)>3000:self.last_connections.clear()

    REGISTRY_WATCH = (
        ('HKCU',r'Software\Microsoft\Windows\CurrentVersion\Run'),
        ('HKCU',r'Software\Microsoft\Windows\CurrentVersion\RunOnce'),
        ('HKLM',r'SOFTWARE\Microsoft\Windows\CurrentVersion\Run'),
        ('HKLM',r'SOFTWARE\Microsoft\Windows\CurrentVersion\RunOnce'),
        ('HKLM',r'SOFTWARE\Policies\Microsoft\Windows Defender'),
        ('HKLM',r'SOFTWARE\Microsoft\Windows NT\CurrentVersion\Winlogon'),
        ('HKLM',r'SYSTEM\CurrentControlSet\Control\Lsa'),
    )

    def registry_snapshot(self):
        if sys.platform!='win32':return {}
        import winreg
        hives={'HKCU':winreg.HKEY_CURRENT_USER,'HKLM':winreg.HKEY_LOCAL_MACHINE}
        result={}
        for hive,path in self.REGISTRY_WATCH:
            label=hive+'\\'+path
            try:
                with winreg.OpenKey(hives[hive],path,0,winreg.KEY_READ | winreg.KEY_WOW64_64KEY) as key:
                    count=winreg.QueryInfoKey(key)[1]
                    values={}
                    for i in range(min(count,500)):
                        name,value,typ=winreg.EnumValue(key,i)
                        values[name]=[typ,str(value)[:1000]]
                    result[label]=values
            except OSError as exc:result[label]={'_read_error':str(exc)}
        return result

    def inspect_registry(self):
        snapshot=self.registry_snapshot()
        if self.registry_previous is not None:
            for path,values in snapshot.items():
                old=self.registry_previous.get(path,{})
                for name in set(values)|set(old):
                    if values.get(name)!=old.get(name):
                        self.record('REGISTRY_CHANGED',f'{path} | value {name}: changed/added/removed; review whether authorized. No automatic rollback.','HIGH')
        self.registry_previous=snapshot

    def registry_audit_events(self):
        """Read Windows Security event 4657 if registry auditing was already configured."""
        if sys.platform!='win32':return
        script="""$t=(Get-Date).AddMinutes(-3); @(Get-WinEvent -FilterHashtable @{LogName='Security';Id=4657;StartTime=$t} -MaxEvents 30 -ErrorAction SilentlyContinue | Select-Object RecordId,TimeCreated,Message) | ConvertTo-Json -Compress -Depth 3"""
        try:
            raw=self.ps(script,timeout=15)
            items=json.loads(raw) if raw else []
            if isinstance(items,dict):items=[items]
            for item in items:
                eid=int(item.get('RecordId',0))
                if eid<=self.registry_last_event:continue
                self.registry_last_event=max(self.registry_last_event,eid)
                msg=str(item.get('Message',''))
                # Avoid logging registry values that might contain secrets.
                lines=[line.strip() for line in msg.splitlines() if any(x in line for x in ('Account Name:','Process Name:','Object Name:','Object Value Name:'))]
                self.record('REGISTRY_AUDIT_4657',' | '.join(lines)[:650] or 'Audited registry value modification','WARNING')
        except Exception:pass  # Auditing may be disabled or Security log inaccessible.

    def refresh(self):threading.Thread(target=self.cycle,daemon=True).start()
    def cycle(self):
        try:
            self.connections();self.read_drops();self.inspect_registry();self.registry_audit_events()
            digest=self.check_firewall()
            self.ui(self.status.set,'Monitoring | firewall fingerprint '+digest[:12]+' | log '+str(self.logfile))
        except Exception as exc:self.record('MONITOR_ERROR',str(exc),'WARNING');self.ui(self.status.set,'Partial monitoring: '+str(exc)[:100])

    def loop(self):
        count=0
        while not self.stop_event.is_set():
            try:
                self.connections();self.read_drops()
                if count%3==0:self.inspect_registry()
                if count%6==0:self.registry_audit_events()
                if count%6==0:
                    digest=self.check_firewall();self.ui(self.status.set,'Monitoring | firewall fingerprint '+digest[:12])
            except Exception as exc:self.record('MONITOR_ERROR',str(exc),'WARNING')
            count+=1;self.stop_event.wait(self.interval_seconds)

    def block_exe(self):
        path=filedialog.askopenfilename(parent=self.gui.root,title='Select executable to block outbound',filetypes=[('Executables','*.exe')])
        if not path:return
        if not messagebox.askyesno('Confirm outbound block',f'Block all outbound network traffic for this executable?\n{path}\nThis may break the app. Requires admin rights.',parent=self.gui.root):return
        self.rule_name='HAL-Privacy-'+hashlib.sha256(path.encode()).hexdigest()[:16]
        script=f"New-NetFirewallRule -Name '{self.rule_name}' -DisplayName '{self.rule_name}' -Direction Outbound -Action Block -Program '{path.replace(chr(39),chr(39)*2)}' -Profile Any -ErrorAction Stop | Out-Null"
        def work():
            try:self.ps(script);self.record('OUTBOUND_BLOCK',f'{path} rule {self.rule_name}')
            except Exception as exc:self.record('BLOCK_FAILED',str(exc),'WARNING')
        threading.Thread(target=work,daemon=True).start()

    def unblock_exe(self):
        name=getattr(self,'rule_name',None)
        if not name:
            messagebox.showinfo('Unblock','No rule created during this session. Use Windows Firewall to manage older HAL-Privacy rules.',parent=self.gui.root);return
        if not messagebox.askyesno('Remove block',f'Remove {name}?',parent=self.gui.root):return
        def work():
            try:self.ps(f"Remove-NetFirewallRule -Name '{name}' -ErrorAction Stop");self.record('OUTBOUND_UNBLOCK',name)
            except Exception as exc:self.record('UNBLOCK_FAILED',str(exc),'WARNING')
        threading.Thread(target=work,daemon=True).start()

    def stop(self):self.stop_event.set()

class TemporalShadowState:
    """Read-only EWMA forecast; projections are estimates, never guarantees."""
    def __init__(self):
        self.by_hour = {}
        self.previous = None
        self.forecast = {}
    def update(self, snapshot):
        m = snapshot.get("metrics", {})
        hour = time.localtime().tm_hour
        old = self.by_hour.get(hour, {})
        baseline = {}
        for key in ("cpu_percent", "memory_percent", "memory_available_mb"):
            value = m.get(key)
            if isinstance(value, (int, float)):
                baseline[key] = 0.15 * value + 0.85 * old.get(key, value)
        self.by_hour[hour] = baseline
        prediction = {"hour": hour, "baseline": baseline, "horizon_seconds": [30, 90]}
        now = time.monotonic()
        if self.previous:
            t0, prev = self.previous
            dt = now - t0
            if dt > 0 and "memory_available_mb" in m and "memory_available_mb" in prev:
                slope = (m["memory_available_mb"] - prev["memory_available_mb"]) / dt
                prediction["available_mb_per_second"] = round(slope, 3)
                prediction["projected_available_mb"] = {str(h): round(max(0, m["memory_available_mb"] + slope * h)) for h in (30, 90)}
                if slope < -0.1:
                    prediction["estimated_exhaustion_seconds"] = round(m["memory_available_mb"] / -slope)
        self.previous = (now, dict(m))
        self.forecast = prediction
        return prediction

class HalGUI:
    def __init__(
        self,
        root: tk.Tk,
        llm: LLMClient,
        actions: SystemActions,
        mic: MicTranscriber,
        voice: VoiceEngine | None = None,
        saved_device_name: str | None = None,
        auto_start_ollama: bool = True,
    ):
        self.root = root
        self.llm = llm
        self.actions = actions
        self.mic = mic
        self.voice = voice
        self.saved_device_name = saved_device_name
        self.auto_start_ollama = auto_start_ollama

        self._applied_saved_device = False
        self._label_to_device: dict[str, tuple[int | None, str | None]] = {}
        self._lens_renderer = SleekLensRenderer(size=236)

        self.speaking = False
        self.thinking = False
        self.recording = False
        self.mic_enabled = False  # stays true across voice turns until user presses OFF
        self._resume_job = None
        self._auto_recovering = False
        self._record_start: float | None = None
        self.phase = 0.0
        self._anim_job: str | None = None
        self._closing = False

        self.root.title("HAL 9000 — Autonomous Backbone")
        self.root.configure(bg="#09090b")
        self.root.geometry("900x680")
        self.root.minsize(620, 440)
        self.root.protocol("WM_DELETE_WINDOW", self.on_close)

        # Preserve every V14 control, grouped into compact notebook pages.
        self.notebook = ttk.Notebook(root)
        self.notebook.pack(fill=tk.BOTH, expand=True, padx=8, pady=6)
        self.chat_tab = tk.Frame(self.notebook, bg="#09090b")
        self.models_tab = tk.Frame(self.notebook, bg="#09090b")
        self.audio_tab = tk.Frame(self.notebook, bg="#09090b")
        self.defense_tab = tk.Frame(self.notebook, bg="#09090b")
        self.reminders_tab = tk.Frame(self.notebook, bg="#09090b")
        self.clocks_tab = tk.Frame(self.notebook, bg="#09090b")
        for title, page in (("HAL / CHAT", self.chat_tab), ("MODELS / NETWORK", self.models_tab),
                            ("MIC / AUDIO", self.audio_tab), ("DEFENSE / CLOCK", self.defense_tab),
                            ("VOICE REMINDERS / COPILOT", self.reminders_tab),
                            ("WORLD CLOCKS / ZULU", self.clocks_tab)):
            self.notebook.add(page, text=title)
        panel = self.chat_tab
        # First-tab live clock dashboard. Management remains in WORLD CLOCKS / ZULU.
        clock_header = tk.Frame(self.chat_tab, bg="#09090b")
        clock_header.pack(fill=tk.X, padx=12, pady=(4, 0))
        tk.Label(clock_header, text="LIVE WORLD CLOCKS  |  DATES & YEARS", bg="#09090b",
                 fg="#fca5a5", font=("Consolas", 10, "bold")).pack(side=tk.LEFT)
        tk.Button(clock_header, text="MANAGE CLOCKS", bg="#27272a", fg="white",
                  command=lambda: self.notebook.select(self.clocks_tab)).pack(side=tk.RIGHT)
        clock_box = tk.Frame(self.chat_tab, bg="#09090b")
        clock_box.pack(fill=tk.X, padx=12, pady=(2, 4))
        self.quick_clock_table = ttk.Treeview(clock_box, columns=("name", "date", "time"),
                                               show="headings", height=4, selectmode="none")
        for key, label, width in (("name", "CLOCK", 165), ("date", "LOCAL DATE / YEAR", 180),
                                  ("time", "TIME", 165)):
            self.quick_clock_table.heading(key, text=label)
            self.quick_clock_table.column(key, width=width, minwidth=85, stretch=True)
        self.quick_clock_table.pack(side=tk.LEFT, fill=tk.X, expand=True)
        quick_scroll = ttk.Scrollbar(clock_box, orient=tk.VERTICAL, command=self.quick_clock_table.yview)
        quick_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.quick_clock_table.configure(yscrollcommand=quick_scroll.set)
        self.canvas = tk.Canvas(panel, width=236, height=236, bg="#09090b", highlightthickness=0)
        self.canvas.pack(pady=(4, 2))

        self.status_var = tk.StringVar(value="NOMINAL — STANDBY")
        tk.Label(panel, textvariable=self.status_var, fg="#a1a1aa", bg="#09090b", font=("Consolas", 10)).pack(pady=(0, 3))
        self.defense = HALDefenseMonitor(WORKSPACE_DIR)
        self.shadow = TemporalShadowState()
        self.cognitive_events = deque(maxlen=100)
        self._last_partial = 0.0
        self.defense_status_var = tk.StringVar(value="DEFENSE: MONITORING NOT STARTED")
        panel = self.defense_tab
        defense_bar = tk.Frame(panel, bg="#09090b")
        defense_bar.pack(fill=tk.X, padx=18, pady=(2, 7))
        tk.Label(defense_bar, textvariable=self.defense_status_var, fg="#86efac",
                 bg="#18181b", font=("Consolas", 9, "bold"), padx=8, pady=5).pack(side=tk.LEFT, fill=tk.X, expand=True)
        tk.Button(defense_bar, text="OPEN DEFENSE CENTER", command=self.open_defense_center,
                  bg="#164e63", fg="white", relief=tk.FLAT, padx=10, pady=5).pack(side=tk.LEFT, padx=4)
        tk.Button(defense_bar, text="START MONITOR", command=self.start_defense_monitor,
                  bg="#166534", fg="white", relief=tk.FLAT, padx=10, pady=5).pack(side=tk.LEFT)

        panel = self.chat_tab
        mode_bar = tk.Frame(panel, bg="#09090b")
        mode_bar.pack(fill=tk.X, padx=18)
        tk.Label(mode_bar, text="PERSONA", bg="#09090b", fg="#fca5a5").pack(side=tk.LEFT)
        self.persona_var = tk.StringVar(value=load_hal_config().get("persona", "Concise HAL"))
        persona = ttk.Combobox(mode_bar, textvariable=self.persona_var, state="readonly", width=20,
                               values=["Concise HAL", "Analyst Mode", "Silent Sentinel"])
        persona.pack(side=tk.LEFT, padx=8)
        persona.bind("<<ComboboxSelected>>", lambda e: save_hal_config({"persona": self.persona_var.get()}))
        tk.Button(mode_bar, text="COGNITIVE TRACE", command=self.open_cognitive_trace,
                  bg="#27272a", fg="white").pack(side=tk.RIGHT)
        self.forecast_var = tk.StringVar(value="TSSP: collecting baseline")
        tk.Label(panel, textvariable=self.forecast_var, bg="#09090b", fg="#93c5fd").pack()
        self.clock_var = tk.StringVar(value=time.strftime("%A, %B %d  |  %I:%M:%S %p"))
        panel = self.defense_tab
        clock_bar = tk.Frame(panel, bg="#111115")
        clock_bar.pack(fill=tk.X, padx=18, pady=(0, 6))
        tk.Label(clock_bar, textvariable=self.clock_var, bg="#111115", fg="#e4e4e7",
                 font=("Consolas", 10, "bold"), padx=8, pady=4).pack(side=tk.LEFT, fill=tk.X, expand=True)
        self.announce_clock_var = tk.BooleanVar(value=bool(self.saved_cfg.get("announce_hourly_clock", True)) if hasattr(self, "saved_cfg") else True)
        self.announce_routines_var = tk.BooleanVar(value=bool(load_hal_config().get("announce_routines", True)))
        self.geo_lookup_var = tk.BooleanVar(value=bool(load_hal_config().get("geoip_lookup_enabled", False)))
        tk.Checkbutton(clock_bar, text="HOURLY VOICE", variable=self.announce_clock_var,
                       command=self._save_proactive_settings, bg="#111115", fg="#a1a1aa", selectcolor="#27272a").pack(side=tk.LEFT)
        tk.Checkbutton(clock_bar, text="ROUTINES", variable=self.announce_routines_var,
                       command=self._save_proactive_settings, bg="#111115", fg="#a1a1aa", selectcolor="#27272a").pack(side=tk.LEFT)
        tk.Checkbutton(clock_bar, text="ONLINE GEOIP (shares public IP)", variable=self.geo_lookup_var,
                       command=self._save_proactive_settings, bg="#111115", fg="#fbbf24", selectcolor="#27272a").pack(side=tk.LEFT)
        self._last_user_activity = time.monotonic()
        self.sentinel = HALProactiveSentinel(WORKSPACE_DIR, self._proactive_alert,
                                             geo_lookup=self.geo_lookup_var.get())
        for event_name in ("<Key>", "<Button>", "<MouseWheel>"):
            self.root.bind_all(event_name, self._note_user_activity, add="+")
        self._clock_job = self.root.after(1000, self._clock_tick)
        self.sentinel.start()

        # Local LM backend + status bar
        panel = self.models_tab
        lm_bar = tk.Frame(panel, bg="#09090b")
        lm_bar.pack(fill=tk.X, padx=18, pady=(0, 6))

        self.lm_badge = tk.Label(
            lm_bar, text="LM: CHECKING", fg="#facc15", bg="#18181b",
            font=("Consolas", 9, "bold"), padx=8, pady=3,
        )
        self.lm_badge.pack(side=tk.LEFT, padx=(0, 8))

        tk.Label(lm_bar, text="ENGINE:", fg="#a1a1aa", bg="#09090b", font=("Consolas", 9, "bold")).pack(side=tk.LEFT, padx=(0, 4))
        self.backend_var = tk.StringVar(value=self.llm.backend)
        self.backend_combo = ttk.Combobox(
            lm_bar, textvariable=self.backend_var, values=["ollama", "lmstudio", "llamacpp", "vllm", "openai", "custom"],
            state="readonly", width=11, font=("Consolas", 9),
        )
        self.backend_combo.pack(side=tk.LEFT, padx=(0, 6))
        self.backend_combo.bind("<<ComboboxSelected>>", self.on_backend_changed)

        self.model_var = tk.StringVar(value=self.llm.model)
        self.model_entry = tk.Entry(
            lm_bar, textvariable=self.model_var, bg="#18181b", fg="#e4e4e7",
            insertbackground="#ef4444", font=("Consolas", 9), width=20, relief=tk.FLAT,
        )
        self.model_entry.pack(side=tk.LEFT, padx=(0, 6), ipady=3)
        self.model_entry.bind("<Return>", self.on_model_commit)

        self.check_lm_btn = tk.Button(
            lm_bar, text="CHECK LM", command=self.check_lm_async,
            bg="#27272a", fg="#e4e4e7", font=("Consolas", 9, "bold"),
            relief=tk.FLAT, padx=10, pady=3,
        )
        self.check_lm_btn.pack(side=tk.RIGHT)

        self.scan_stop = threading.Event()
        self.scan_active = False
        self.scan_results = {}
        scan_frame = tk.LabelFrame(panel, text="LLM DRIVE DISCOVERY (read-only)", bg="#09090b", fg="#fca5a5")
        scan_frame.pack(fill=tk.X, padx=18, pady=(0, 6))
        scan_top = tk.Frame(scan_frame, bg="#09090b")
        scan_top.pack(fill=tk.X)
        self.drive_var = tk.StringVar(value="ALL DRIVES")
        self.drive_combo = ttk.Combobox(scan_top, textvariable=self.drive_var, state="readonly", width=16)
        self.drive_combo["values"] = ["ALL DRIVES"] + DriveModelScanner.drives()
        self.drive_combo.pack(side=tk.LEFT, padx=3)
        tk.Button(scan_top, text="SCAN", command=self.start_drive_scan, bg="#27272a", fg="white").pack(side=tk.LEFT, padx=3)
        tk.Button(scan_top, text="FOLDER...", command=self.choose_scan_folder, bg="#27272a", fg="white").pack(side=tk.LEFT, padx=3)
        tk.Button(scan_top, text="STOP", command=self.stop_drive_scan, bg="#7f1d1d", fg="white").pack(side=tk.LEFT, padx=3)
        self.scan_status_var = tk.StringVar(value="Choose all drives, a drive, or a folder")
        tk.Label(scan_frame, textvariable=self.scan_status_var, bg="#09090b", fg="#a1a1aa", anchor="w").pack(fill=tk.X)
        self.found_var = tk.StringVar()
        self.found_combo = ttk.Combobox(scan_frame, textvariable=self.found_var, state="readonly")
        self.found_combo.pack(fill=tk.X, padx=3, pady=3)
        tk.Button(scan_frame, text="USE SELECTED MODEL PATH / COPY", command=self.use_found_model,
                  bg="#27272a", fg="white").pack(anchor="w", padx=3, pady=3)
        self.saved_cfg = load_hal_config()
        self.launcher = LocalModelLauncher()
        self.launching = False
        self.selected_model_file = self.saved_cfg.get("selected_model_file", "")
        self.drive_var.set(self.saved_cfg.get("scan_drive", "ALL DRIVES"))
        if self.drive_var.get() not in self.drive_combo["values"]:
            self.drive_var.set("ALL DRIVES")
        self.drive_combo.bind("<<ComboboxSelected>>", self.save_preferences)
        if self.selected_model_file and Path(self.selected_model_file).is_file():
            self.found_var.set(self.selected_model_file)
            self.found_combo["values"] = [self.selected_model_file]
        launch_bar = tk.Frame(panel, bg="#09090b")
        launch_bar.pack(fill=tk.X, padx=18, pady=3)
        self.launch_mode_var = tk.StringVar(value=self.saved_cfg.get("launch_mode", "auto"))
        ttk.Combobox(launch_bar, textvariable=self.launch_mode_var, state="readonly", width=12,
                     values=["auto", "llamacpp", "ollama"]).pack(side=tk.LEFT, padx=3)
        self.auto_launch_var = tk.BooleanVar(value=bool(self.saved_cfg.get("auto_launch_model", False)))
        tk.Checkbutton(launch_bar, text="AUTO-LAUNCH SAVED MODEL AT STARTUP", variable=self.auto_launch_var,
                       command=self.save_preferences, bg="#09090b", fg="#fca5a5",
                       selectcolor="#18181b").pack(side=tk.LEFT)
        tk.Button(launch_bar, text="LAUNCH + CONNECT", command=self.launch_selected_model,
                  bg="#7f1d1d", fg="white").pack(side=tk.RIGHT)
        self.api_url_var = tk.StringVar(value=self.llm.base_url)
        api_bar = tk.Frame(panel, bg="#09090b")
        api_bar.pack(fill=tk.X, padx=18, pady=3)
        tk.Label(api_bar, text="API URL", bg="#09090b", fg="#a1a1aa").pack(side=tk.LEFT)
        tk.Entry(api_bar, textvariable=self.api_url_var, bg="#18181b", fg="white", insertbackground="white").pack(side=tk.LEFT, fill=tk.X, expand=True, padx=5)
        self.api_env_var = tk.StringVar(value=self.llm.api_key_env)
        tk.Label(api_bar, text="KEY ENV", bg="#09090b", fg="#a1a1aa").pack(side=tk.LEFT)
        tk.Entry(api_bar, textvariable=self.api_env_var, width=14, bg="#18181b", fg="white").pack(side=tk.LEFT, padx=4)
        tk.Button(api_bar, text="APPLY", command=self.apply_api, bg="#27272a", fg="white").pack(side=tk.LEFT)
        port_bar = tk.Frame(panel, bg="#09090b")
        port_bar.pack(fill=tk.X, padx=18, pady=3)
        self.port_status_var = tk.StringVar(value="PORT DISCOVERY: IDLE")
        tk.Label(port_bar, textvariable=self.port_status_var, bg="#09090b", fg="#93c5fd",
                 font=("Consolas", 9, "bold"), anchor="w").pack(side=tk.LEFT, fill=tk.X, expand=True)
        tk.Button(port_bar, text="SCAN ALL LOCAL PORTS", command=self.start_port_scan,
                  bg="#27272a", fg="white").pack(side=tk.LEFT, padx=3)
        tk.Button(port_bar, text="STOP SCAN", command=self.stop_port_scan,
                  bg="#7f1d1d", fg="white").pack(side=tk.LEFT)
        self.fallback_mode_var = tk.StringVar(value=load_hal_config().get("lm_fallback_mode", "direct"))
        ttk.Combobox(port_bar, textvariable=self.fallback_mode_var, width=9, state="readonly",
                     values=["direct", "gitbash"]).pack(side=tk.LEFT, padx=3)
        tk.Button(port_bar, text="START LM STUDIO", command=self.start_lm_fallback,
                  bg="#27272a", fg="white").pack(side=tk.LEFT, padx=3)
        self.fallback_attempted = False
        self.fallback_running = False
        self.port_stop = threading.Event()
        self.port_scanning = False
        panel = self.audio_tab
        self.rms_var = tk.StringVar(value="RMS: 0.0000 | dBFS: -inf | GAIN: 4.0x")
        tk.Label(panel, textvariable=self.rms_var, fg="#fca5a5", bg="#09090b", font=("Consolas", 9, "bold")).pack(pady=(0, 4))

        self.wave_canvas = tk.Canvas(
            panel, width=680, height=64, bg="#111115", highlightthickness=1, highlightbackground="#27272a"
        )
        self.wave_canvas.pack(fill=tk.X, padx=18, pady=(0, 8))

        dev_bar = tk.Frame(panel, bg="#09090b")
        dev_bar.pack(fill=tk.X, padx=18, pady=(0, 6))

        tk.Label(dev_bar, text="MIC:", fg="#a1a1aa", bg="#09090b", font=("Consolas", 9, "bold")).pack(side=tk.LEFT, padx=(0, 6))

        self.device_var = tk.StringVar()
        self.device_combo = ttk.Combobox(dev_bar, textvariable=self.device_var, state="readonly", font=("Consolas", 9))
        self.device_combo.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 6))
        self.device_combo.bind("<<ComboboxSelected>>", self.on_device_selected)

        self.refresh_btn = tk.Button(
            dev_bar, text="REFRESH", command=self.refresh_devices,
            bg="#27272a", fg="#e4e4e7", font=("Consolas", 9, "bold"),
            relief=tk.FLAT, padx=10, pady=4,
        )
        self.refresh_btn.pack(side=tk.LEFT, padx=(0, 6))

        self.test_voice_btn = tk.Button(
            dev_bar, text="TEST VOICE", command=self.test_voice,
            bg="#27272a", fg="#fca5a5", font=("Consolas", 9, "bold"),
            relief=tk.FLAT, padx=10, pady=4,
        )
        self.test_voice_btn.pack(side=tk.RIGHT)

        gain_bar = tk.Frame(panel, bg="#09090b")
        gain_bar.pack(fill=tk.X, padx=18, pady=(0, 8))

        tk.Label(gain_bar, text="GAIN:", fg="#a1a1aa", bg="#09090b", font=("Consolas", 9, "bold")).pack(side=tk.LEFT, padx=(0, 4))
        self.gain_var = tk.DoubleVar(value=self.mic.gain_boost)
        self.gain_scale = tk.Scale(
            gain_bar, from_=1.0, to=25.0, resolution=0.5, orient=tk.HORIZONTAL,
            variable=self.gain_var, command=self.on_gain_changed,
            bg="#09090b", fg="#e4e4e7", troughcolor="#18181b", highlightthickness=0, length=210,
        )
        self.gain_scale.pack(side=tk.LEFT, padx=(0, 10))

        self.auto_gain_var = tk.BooleanVar(value=self.mic.auto_gain)
        tk.Checkbutton(
            gain_bar, text="AUTO-GAIN", variable=self.auto_gain_var, command=self.on_auto_gain_toggled,
            bg="#09090b", fg="#fca5a5", selectcolor="#18181b", activebackground="#09090b",
            activeforeground="#fafafa", font=("Consolas", 9, "bold"), highlightthickness=0,
        ).pack(side=tk.LEFT, padx=(0, 10))

        self.auto_stop_var = tk.BooleanVar(value=bool(load_hal_config().get("auto_stop", True)))
        tk.Checkbutton(
            gain_bar, text="AUTO-STOP", variable=self.auto_stop_var,
            bg="#09090b", fg="#93c5fd", selectcolor="#18181b", activebackground="#09090b",
            activeforeground="#fafafa", font=("Consolas", 9, "bold"), highlightthickness=0,
        ).pack(side=tk.LEFT)

        panel = self.chat_tab
        self.log = scrolledtext.ScrolledText(
            panel, wrap=tk.WORD, bg="#111115", fg="#e4e4e7", insertbackground="#ef4444",
            font=("Consolas", 10), relief=tk.FLAT, height=15, padx=12, pady=10,
        )
        self.log.pack(fill=tk.BOTH, expand=True, padx=18)
        self.log.tag_config("hal", foreground="#f87171", font=("Consolas", 10, "bold"))
        self.log.tag_config("user", foreground="#93c5fd", font=("Consolas", 10, "bold"))
        self.log.tag_config("sys", foreground="#a1a1aa", font=("Consolas", 9))
        self.log.configure(state=tk.DISABLED)

        bar = tk.Frame(panel, bg="#09090b")
        bar.pack(fill=tk.X, padx=18, pady=12)

        self.mic_btn = tk.Button(
            bar, text="MIC: OFF", command=self.toggle_mic,
            bg="#27272a", fg="#fafafa", font=("Consolas", 10, "bold"),
            relief=tk.FLAT, padx=12, pady=8,
        )
        self.mic_btn.pack(side=tk.LEFT, padx=(0, 8))

        self.auto_send_var = tk.BooleanVar(value=bool(load_hal_config().get("auto_send", True)))
        tk.Checkbutton(
            bar, text="AUTO-SEND", variable=self.auto_send_var,
            bg="#09090b", fg="#a1a1aa", selectcolor="#18181b", activebackground="#09090b",
            activeforeground="#fafafa", font=("Consolas", 9, "bold"), highlightthickness=0,
        ).pack(side=tk.LEFT, padx=(0, 8))

        self.entry = tk.Entry(
            bar, bg="#18181b", fg="#fafafa", insertbackground="#ef4444",
            font=("Consolas", 11), relief=tk.FLAT,
        )
        self.entry.pack(side=tk.LEFT, fill=tk.X, expand=True, ipady=8, padx=(0, 8))
        self.entry.bind("<Return>", self.on_send)

        self.send_btn = tk.Button(
            bar, text="TRANSMIT", command=self.on_send,
            bg="#7f1d1d", fg="#fef2f2", font=("Consolas", 10, "bold"),
            relief=tk.FLAT, padx=14, pady=8,
        )
        self.send_btn.pack(side=tk.RIGHT)

        self._build_reminder_tab()
        self._build_world_clocks_tab()
        self.network_security = HALNetworkSecurity(self)
        self._build_colored_navigation()
        self.refresh_devices()
        self._animate_lens()
        self.start_defense_monitor()
        if self.saved_cfg.get("auto_launch_model") and self.selected_model_file:
            self.root.after(600, self.launch_selected_model)
        if self.saved_cfg.get("mic_continuous_enabled", False):
            self.root.after(900, self.toggle_mic)


    def _build_colored_navigation(self):
        """Color-coded navigation above native tabs; original tabs remain intact."""
        colors = ['#9f1239','#1d4ed8','#0f766e','#a16207','#6d28d9','#0369a1','#b91c1c']
        self.color_nav = tk.Frame(self.root,bg='#09090b')
        self.color_nav.pack(before=self.notebook,fill=tk.X,padx=8,pady=(5,0))
        self.color_buttons=[]
        for index,tab in enumerate(self.notebook.tabs()):
            title=self.notebook.tab(tab,'text')
            color=colors[index % len(colors)]
            b=tk.Button(self.color_nav,text=title,command=lambda i=index:self.notebook.select(i),
                        bg=color,fg='white',activebackground=color,activeforeground='white',
                        font=('Segoe UI',8,'bold'),relief=tk.RAISED,bd=2,wraplength=105)
            b.pack(side=tk.LEFT,fill=tk.X,expand=True,padx=1)
            self.color_buttons.append(b)
        self.notebook.bind('<<NotebookTabChanged>>',self._color_nav_selection,add='+')
        self._color_nav_selection()

    def _color_nav_selection(self,event=None):
        try:
            current=self.notebook.index(self.notebook.select())
            for index,button in enumerate(self.color_buttons):
                button.configure(relief=tk.SUNKEN if index==current else tk.RAISED,
                                 bd=4 if index==current else 2)
        except (tk.TclError,AttributeError):pass

    WORLD_CLOCK_PRESETS = (
        "UTC", "America/Chicago", "America/New_York", "America/Denver",
        "America/Los_Angeles", "Pacific/Honolulu", "Europe/London",
        "Europe/Berlin", "Asia/Dubai", "Asia/Tokyo", "Australia/Sydney",
    )

    def _build_world_clocks_tab(self):
        """Additional live clocks using IANA zones, with UTC/Zulu always available."""
        parent = self.clocks_tab
        self.world_clocks = load_hal_config().get("world_clocks", [
            {"id": "zulu", "label": "Zulu / UTC", "zone": "UTC"},
            {"id": "central", "label": "Central US", "zone": "America/Chicago"},
        ])
        if not isinstance(self.world_clocks, list):
            self.world_clocks = []
        self.world_clocks = [x for x in self.world_clocks if isinstance(x, dict)][:24]
        self.clock_24hour = tk.BooleanVar(value=bool(load_hal_config().get("world_clock_24h", False)))
        self.clock_label = tk.StringVar(value="My clock")
        self.clock_zone = tk.StringVar(value="UTC")
        title = tk.Frame(parent, bg="#09090b")
        title.pack(fill=tk.X, padx=12, pady=8)
        tk.Label(title, text="WORLD CLOCKS / ZULU TIME", bg="#09090b", fg="#fca5a5",
                 font=("Consolas", 12, "bold")).pack(side=tk.LEFT)
        tk.Checkbutton(title, text="24-HOUR DISPLAY", variable=self.clock_24hour,
                       command=self._save_world_clocks, bg="#09090b", fg="white",
                       selectcolor="#27272a").pack(side=tk.RIGHT)
        tk.Label(parent, text="Zulu (Z) is UTC. Clocks update live and follow daylight-saving rules where applicable.",
                 bg="#09090b", fg="#93c5fd", anchor="w").pack(fill=tk.X, padx=12)
        entry = tk.Frame(parent, bg="#09090b")
        entry.pack(fill=tk.X, padx=12, pady=8)
        tk.Label(entry, text="Clock name", bg="#09090b", fg="white").pack(side=tk.LEFT)
        tk.Entry(entry, textvariable=self.clock_label, width=18).pack(side=tk.LEFT, padx=5)
        tk.Label(entry, text="Time zone", bg="#09090b", fg="white").pack(side=tk.LEFT)
        ttk.Combobox(entry, textvariable=self.clock_zone, values=self.WORLD_CLOCK_PRESETS,
                     width=23).pack(side=tk.LEFT, padx=5, fill=tk.X, expand=True)
        buttons = tk.Frame(parent, bg="#09090b")
        buttons.pack(fill=tk.X, padx=12, pady=(0, 8))
        tk.Button(buttons, text="ADD CLOCK", command=self._add_world_clock,
                  bg="#166534", fg="white").pack(side=tk.LEFT, padx=3)
        tk.Button(buttons, text="UPDATE SELECTED", command=self._update_world_clock,
                  bg="#164e63", fg="white").pack(side=tk.LEFT, padx=3)
        tk.Button(buttons, text="REMOVE SELECTED", command=self._remove_world_clock,
                  bg="#7f1d1d", fg="white").pack(side=tk.LEFT, padx=3)
        tk.Button(buttons, text="ADD ZULU CLOCK", command=lambda: self._add_world_clock("Zulu / UTC", "UTC"),
                  bg="#27272a", fg="white").pack(side=tk.RIGHT, padx=3)
        table_frame = tk.Frame(parent, bg="#09090b")
        table_frame.pack(fill=tk.BOTH, expand=True, padx=12, pady=5)
        self.world_clock_table = ttk.Treeview(table_frame, columns=("name", "zone", "date", "time"),
                                               show="headings", height=11, selectmode="browse")
        for key, label, width in (("name", "CLOCK", 130), ("zone", "TIME ZONE", 190),
                                  ("date", "DATE", 120), ("time", "LOCAL TIME", 160)):
            self.world_clock_table.heading(key, text=label)
            self.world_clock_table.column(key, width=width, minwidth=85, stretch=True)
        self.world_clock_table.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scroll = ttk.Scrollbar(table_frame, orient="vertical", command=self.world_clock_table.yview)
        scroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.world_clock_table.configure(yscrollcommand=scroll.set)
        self.world_clock_table.bind("<<TreeviewSelect>>", self._select_world_clock)
        self._refresh_world_clock_values()

    def _world_clock_data(self):
        name = self.clock_label.get().strip()[:60]
        zone = self.clock_zone.get().strip()[:100]
        if not name or not zone:
            messagebox.showerror("Clock", "Enter a clock name and time zone.", parent=self.root)
            return None
        try:
            ZoneInfo(zone)
        except (ZoneInfoNotFoundError, ValueError, KeyError):
            messagebox.showerror("Unknown time zone", "Use an IANA time zone such as UTC, Europe/London, or America/Chicago. On Windows, install tzdata if unavailable.", parent=self.root)
            return None
        return {"id": uuid.uuid4().hex, "label": name, "zone": zone}

    def _add_world_clock(self, label=None, zone=None):
        if len(self.world_clocks) >= 24:
            messagebox.showinfo("Clock limit", "Maximum 24 world clocks.", parent=self.root)
            return
        if label is not None:
            self.clock_label.set(label)
            self.clock_zone.set(zone)
        data = self._world_clock_data()
        if data:
            self.world_clocks.append(data)
            self._save_world_clocks()

    def _update_world_clock(self):
        selected = self.world_clock_table.selection()
        if not selected:
            return
        data = self._world_clock_data()
        if not data:
            return
        for idx, item in enumerate(self.world_clocks):
            if item.get("id") == selected[0]:
                data["id"] = item["id"]
                self.world_clocks[idx] = data
                self._save_world_clocks()
                return

    def _remove_world_clock(self):
        selected = self.world_clock_table.selection()
        if selected:
            self.world_clocks = [x for x in self.world_clocks if x.get("id") != selected[0]]
            self._save_world_clocks()

    def _select_world_clock(self, _event=None):
        selected = self.world_clock_table.selection()
        if not selected:
            return
        for item in self.world_clocks:
            if item.get("id") == selected[0]:
                self.clock_label.set(item.get("label", ""))
                self.clock_zone.set(item.get("zone", "UTC"))
                break

    def _save_world_clocks(self):
        try:
            save_hal_config({"world_clocks": self.world_clocks,
                             "world_clock_24h": bool(self.clock_24hour.get())})
        except OSError as exc:
            messagebox.showerror("Clock settings", str(exc), parent=self.root)
        self._refresh_world_clock_values()

    def _refresh_world_clock_values(self):
        if not hasattr(self, "world_clock_table"):
            return
        table = self.world_clock_table
        now = datetime.datetime.now(datetime.timezone.utc)
        seen = set()
        for index, item in enumerate(self.world_clocks):
            zone = str(item.get("zone", "UTC"))
            ident = str(item.get("id") or f"clock-{index}")
            if ident in seen:
                ident = f"clock-{index}"
            seen.add(ident)
            try:
                local = now.astimezone(ZoneInfo(zone))
                fmt = "%H:%M:%S" if self.clock_24hour.get() else "%I:%M:%S %p"
                clock = local.strftime(fmt)
                if not self.clock_24hour.get():
                    clock = clock.lstrip("0")
                if zone == "UTC":
                    clock += " Z"
                values = (item.get("label", zone), zone, local.strftime("%a %b %d, %Y"), clock)
            except (ZoneInfoNotFoundError, ValueError):
                values = (item.get("label", zone), zone, "Zone unavailable", "Install tzdata")
            if table.exists(ident):
                table.item(ident, values=values)
            else:
                table.insert("", tk.END, iid=ident, values=values)
            quick = getattr(self, "quick_clock_table", None)
            if quick is not None:
                quick_values = (values[0], values[2], values[3])
                if quick.exists(ident):
                    quick.item(ident, values=quick_values)
                else:
                    quick.insert("", tk.END, iid=ident, values=quick_values)
        for ident in table.get_children():
            if ident not in seen:
                table.delete(ident)
        quick = getattr(self, "quick_clock_table", None)
        if quick is not None:
            for ident in quick.get_children():
                if ident not in seen:
                    quick.delete(ident)

    def _build_reminder_tab(self):
        """Daily/weekly/once reminders, persisted to the HAL workspace config."""
        parent = self.reminders_tab
        self.custom_reminders = load_hal_config().get("custom_voice_reminders", [])
        if not isinstance(self.custom_reminders, list):
            self.custom_reminders = []
        self.custom_reminders = [r for r in self.custom_reminders if isinstance(r, dict)][:200]
        self._reminder_fired = set()
        self._reminder_day = ""
        header = tk.Frame(parent, bg="#09090b")
        header.pack(fill=tk.X, padx=12, pady=8)
        tk.Label(header, text="CUSTOM SPOKEN MESSAGES", bg="#09090b", fg="#fca5a5",
                 font=("Consolas", 12, "bold")).pack(side=tk.LEFT)
        tk.Button(header, text="OPEN MICROSOFT COPILOT", command=self._open_windows_copilot,
                  bg="#164e63", fg="white").pack(side=tk.RIGHT)
        tk.Label(parent, text="Reminders run while HAL is open. Times use your computer's local clock.",
                 bg="#09090b", fg="#a1a1aa", anchor="w").pack(fill=tk.X, padx=12)
        form = tk.LabelFrame(parent, text="ADD / EDIT REMINDER", bg="#09090b", fg="#fca5a5")
        form.pack(fill=tk.X, padx=12, pady=6)
        self.reminder_name = tk.StringVar(value="Lunch time")
        self.reminder_text = tk.StringVar(value="It is time for lunch.")
        self.reminder_time = tk.StringVar(value="12:00")
        self.reminder_meridiem = tk.StringVar(value="PM")
        self.reminder_repeat = tk.StringVar(value="Daily")
        self.reminder_enabled = tk.BooleanVar(value=True)
        row1 = tk.Frame(form, bg="#09090b"); row1.pack(fill=tk.X, padx=8, pady=4)
        tk.Label(row1, text="Name", bg="#09090b", fg="white").pack(side=tk.LEFT)
        tk.Entry(row1, textvariable=self.reminder_name, width=20).pack(side=tk.LEFT, padx=5)
        tk.Label(row1, text="Time", bg="#09090b", fg="white").pack(side=tk.LEFT)
        tk.Entry(row1, textvariable=self.reminder_time, width=6).pack(side=tk.LEFT, padx=4)
        ttk.Combobox(row1, textvariable=self.reminder_meridiem, state="readonly", width=4,
                     values=["AM", "PM"]).pack(side=tk.LEFT, padx=(0, 6))
        ttk.Combobox(row1, textvariable=self.reminder_repeat, state="readonly", width=13,
                     values=["Daily", "Weekdays", "Weekends", "Once"]).pack(side=tk.LEFT, padx=5)
        tk.Checkbutton(row1, text="Enabled", variable=self.reminder_enabled, bg="#09090b",
                       fg="white", selectcolor="#27272a").pack(side=tk.LEFT)
        row2 = tk.Frame(form, bg="#09090b"); row2.pack(fill=tk.X, padx=8, pady=4)
        tk.Label(row2, text="HAL says", bg="#09090b", fg="white").pack(side=tk.LEFT)
        tk.Entry(row2, textvariable=self.reminder_text).pack(side=tk.LEFT, fill=tk.X, expand=True, padx=8)
        buttons = tk.Frame(form, bg="#09090b"); buttons.pack(fill=tk.X, padx=8, pady=5)
        tk.Button(buttons, text="SAVE NEW", command=self._save_custom_reminder,
                  bg="#166534", fg="white").pack(side=tk.LEFT, padx=3)
        tk.Button(buttons, text="UPDATE SELECTED", command=lambda: self._save_custom_reminder(update=True),
                  bg="#164e63", fg="white").pack(side=tk.LEFT, padx=3)
        tk.Button(buttons, text="DELETE SELECTED", command=self._delete_custom_reminder,
                  bg="#7f1d1d", fg="white").pack(side=tk.LEFT, padx=3)
        tk.Button(buttons, text="TEST VOICE", command=self._test_custom_reminder,
                  bg="#27272a", fg="white").pack(side=tk.RIGHT, padx=3)
        listing = tk.Frame(parent, bg="#09090b"); listing.pack(fill=tk.BOTH, expand=True, padx=12, pady=6)
        self.reminder_list = tk.Listbox(listing, bg="#18181b", fg="#e4e4e7", selectbackground="#7f1d1d",
                                        height=9, exportselection=False)
        self.reminder_list.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scroll = tk.Scrollbar(listing, command=self.reminder_list.yview)
        scroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.reminder_list.configure(yscrollcommand=scroll.set)
        self.reminder_list.bind("<<ListboxSelect>>", self._load_selected_reminder)
        self._refresh_reminder_list()
        tk.Label(parent, text="Copilot opens separately. HAL's local LLM and voice remain independent.",
                 bg="#09090b", fg="#93c5fd").pack(pady=5)
        self._reminder_clock_job = self.root.after(1000, self._check_custom_reminders)

    def _open_windows_copilot(self):
        try:
            webbrowser.open("https://copilot.microsoft.com", new=2)
            self.append_log("COPILOT", "Opened the official Copilot website in your browser. HAL remains separate.")
        except Exception as exc:
            messagebox.showerror("Copilot", str(exc), parent=self.root)

    @staticmethod
    def _display_reminder_time(value):
        """Display stored HH:MM (24-hour) as friendly 12-hour time."""
        try:
            hour, minute = map(int, str(value).split(":"))
            if not (0 <= hour <= 23 and 0 <= minute <= 59):
                raise ValueError("out of range")
            return f"{hour % 12 or 12}:{minute:02d} {'AM' if hour < 12 else 'PM'}"
        except (ValueError, TypeError):
            return "Invalid time"

    def _refresh_reminder_list(self):
        self.reminder_list.delete(0, tk.END)
        for r in self.custom_reminders:
            enabled = "ON" if r.get("enabled", True) else "OFF"
            self.reminder_list.insert(tk.END, f"[{enabled}] {self._display_reminder_time(r.get('time', ''))} | {r.get('repeat', 'Daily')} | {r.get('name', '')} | {r.get('text', '')[:65]}")

    def _load_selected_reminder(self, _event=None):
        selected = self.reminder_list.curselection()
        if not selected:
            return
        r = self.custom_reminders[selected[0]]
        self.reminder_name.set(r.get("name", ""))
        self.reminder_text.set(r.get("text", ""))
        display_time = self._display_reminder_time(r.get("time", "12:00"))
        pieces = display_time.split()
        self.reminder_time.set(pieces[0] if pieces else "12:00")
        self.reminder_meridiem.set(pieces[1] if len(pieces) > 1 else "PM")
        self.reminder_repeat.set(r.get("repeat", "Daily"))
        self.reminder_enabled.set(bool(r.get("enabled", True)))

    def _save_custom_reminder(self, update=False):
        name = self.reminder_name.get().strip()[:100]
        text = self.reminder_text.get().strip()[:600]
        value = self.reminder_time.get().strip()
        period = self.reminder_meridiem.get().strip().upper()
        try:
            parts = value.split(":")
            if len(parts) != 2 or not parts[0].isdigit() or not parts[1].isdigit():
                raise ValueError("Expected H:MM")
            hour, minute = map(int, parts)
            if not (1 <= hour <= 12 and 0 <= minute <= 59 and len(parts[1]) == 2 and period in ("AM", "PM")):
                raise ValueError("Invalid 12-hour time")
            hour24 = (hour % 12) + (12 if period == "PM" else 0)
            value = f"{hour24:02d}:{minute:02d}"
        except ValueError:
            messagebox.showerror("Invalid time", "Enter a time like 9:00 AM or 5:30 PM using the AM/PM selector.", parent=self.root)
            return
        if not name or not text:
            messagebox.showerror("Missing information", "Enter a reminder name and spoken message.", parent=self.root)
            return
        item = {"id": uuid.uuid4().hex, "name": name, "text": text, "time": value,
                "repeat": self.reminder_repeat.get(), "enabled": bool(self.reminder_enabled.get())}
        if update:
            selection = self.reminder_list.curselection()
            if not selection:
                messagebox.showinfo("Select reminder", "Select a reminder to update.", parent=self.root)
                return
            item["id"] = self.custom_reminders[selection[0]].get("id", item["id"])
            self.custom_reminders[selection[0]] = item
        else:
            if len(self.custom_reminders) >= 200:
                messagebox.showerror("Limit reached", "Maximum 200 reminders.", parent=self.root)
                return
            self.custom_reminders.append(item)
        self._persist_custom_reminders()
        self._refresh_reminder_list()

    def _delete_custom_reminder(self):
        selection = self.reminder_list.curselection()
        if not selection:
            return
        self.custom_reminders.pop(selection[0])
        self._persist_custom_reminders()
        self._refresh_reminder_list()

    def _persist_custom_reminders(self):
        try:
            save_hal_config({"custom_voice_reminders": self.custom_reminders})
        except OSError as exc:
            messagebox.showerror("Save failed", str(exc), parent=self.root)

    def _test_custom_reminder(self):
        message = self.reminder_text.get().strip()
        if not message:
            return
        self.append_log("REMINDER TEST", message)
        if self.voice:
            self.voice.speak(message)

    def _check_custom_reminders(self):
        if self._closing:
            return
        now = datetime.datetime.now()
        today = now.strftime("%Y-%m-%d")
        if today != self._reminder_day:
            self._reminder_day = today
            self._reminder_fired.clear()
        current = now.strftime("%H:%M")
        changed = False
        for reminder in self.custom_reminders:
            if not reminder.get("enabled", True) or reminder.get("time") != current:
                continue
            ident = str(reminder.get("id", ""))
            if ident in self._reminder_fired:
                continue
            repeat = reminder.get("repeat", "Daily")
            if repeat == "Weekdays" and now.weekday() >= 5:
                continue
            if repeat == "Weekends" and now.weekday() < 5:
                continue
            self._reminder_fired.add(ident)
            msg = str(reminder.get("text", "Reminder"))
            self.append_log("REMINDER", msg)
            if self.voice:
                self.voice.speak(msg)
            if repeat == "Once":
                reminder["enabled"] = False
                changed = True
        if changed:
            self._persist_custom_reminders()
            self._refresh_reminder_list()
        self._reminder_clock_job = self.root.after(1000, self._check_custom_reminders)

    def _save_proactive_settings(self):
        save_hal_config({"announce_hourly_clock": bool(self.announce_clock_var.get()),
                         "announce_routines": bool(self.announce_routines_var.get()),
                         "geoip_lookup_enabled": bool(self.geo_lookup_var.get())})
        self.sentinel.geo_lookup = bool(self.geo_lookup_var.get())

    def _note_user_activity(self, _event=None):
        self._last_user_activity = time.monotonic()
        if hasattr(self, "sentinel"):
            self.sentinel.activity()

    def _clock_tick(self):
        if self._closing:
            return
        now = time.localtime()
        self.clock_var.set(time.strftime("%A, %B %d  |  %I:%M:%S %p", now))
        self._refresh_world_clock_values()
        self.root.after(1000, self._clock_tick)

    def _proactive_alert(self, kind, detail, severity):
        if self._closing:
            return
        def apply():
            if self._closing:
                return
            self.append_log("SECURITY" if severity == "HIGH" else "HAL", detail)
            speak = True
            if kind == "hourly_clock":
                speak = bool(self.announce_clock_var.get())
            elif kind in ("morning_greeting", "late_night_greeting"):
                speak = bool(self.announce_routines_var.get())
            if speak and self.voice and (self.persona_var.get() != "Silent Sentinel" or severity == "CRITICAL"):
                self.voice.speak(detail)
            if severity == "HIGH":
                self.status_var.set("SECURITY ALERT — REVIEW REQUIRED")
        try:
            self.root.after(0, apply)
        except tk.TclError:
            pass

    def start_defense_monitor(self):
        if self.defense.running:
            return
        self.defense_status_var.set("DEFENSE: STARTING READ-ONLY TELEMETRY")
        self.defense.start(lambda result: self.root.after(0, self._apply_defense_snapshot, result))

    def _apply_defense_snapshot(self, result):
        if self._closing:
            return
        prediction = self.shadow.update(result)
        estimate = prediction.get("estimated_exhaustion_seconds")
        self.forecast_var.set("TSSP: " + (f"memory trend projects exhaustion in {estimate}s (uncertain)" if estimate is not None else "learning time-of-day baseline"))
        self.defense_status_var.set(
            f"DEFENSE: {result['level']} | RISK {result['risk']}/100 | "
            f"CPU {result['metrics'].get('cpu_percent', 'n/a')}% | "
            f"MEM {result['metrics'].get('memory_percent', 'n/a')}%"
        )
        if result["level"] in ("ELEVATED", "CRITICAL"):
            self.status_var.set("SECURITY REVIEW RECOMMENDED — " + result["level"])

    def open_cognitive_trace(self):
        win = tk.Toplevel(self.root)
        win.title("HAL Cognitive Trace | action summaries")
        win.geometry("720x400")
        box = scrolledtext.ScrolledText(win, wrap=tk.WORD)
        box.pack(fill=tk.BOTH, expand=True)
        for event in self.cognitive_events:
            box.insert(tk.END, event + "\n")
        box.configure(state=tk.DISABLED)

    def _trace(self, detail):
        self.cognitive_events.append(time.strftime("%H:%M:%S") + " " + detail[:700])

    def _feedback(self, kind):
        signals = self.defense.last.get("signals", [])
        for key in self.defense.DEFAULT_WEIGHTS:
            if any(key in item for item in signals):
                factor = 1.08 if kind == "ack" else 0.92
                self.defense.set_weight(key, self.defense.weights[key] * factor)
        self._trace("Feedback: " + kind)

    def open_defense_center(self):
        win = tk.Toplevel(self.root)
        win.title("HAL 9000 — System Defense Center")
        win.geometry("900x650")
        win.configure(bg="#09090b")
        top = tk.Frame(win, bg="#09090b")
        top.pack(fill=tk.X, padx=12, pady=10)
        level_var = tk.StringVar(value="Collecting first telemetry sample...")
        tk.Label(top, textvariable=level_var, bg="#18181b", fg="#86efac",
                 font=("Consolas", 11, "bold"), padx=10, pady=7).pack(side=tk.LEFT, fill=tk.X, expand=True)
        output = scrolledtext.ScrolledText(win, bg="#111115", fg="#e4e4e7",
                                           insertbackground="white", font=("Consolas", 9), wrap=tk.WORD)
        output.pack(fill=tk.BOTH, expand=True, padx=12, pady=5)
        controls = tk.Frame(win, bg="#09090b")
        controls.pack(fill=tk.X, padx=12, pady=8)
        def render():
            if not win.winfo_exists():
                return
            data = self.defense.last
            level_var.set(f"{data.get('level')} | RISK {data.get('risk')}/100 | {data.get('timestamp', '')}")
            lines = ["READ-ONLY SYSTEM TELEMETRY", json.dumps(data.get("metrics", {}), indent=2),
                     "", "EXPLAINABLE DECISION TRACE"]
            lines.extend(data.get("signals", []) or ["No elevated indicators detected in the latest sample."])
            lines += ["", "LIMITATIONS", "Risk score is a heuristic triage signal, not a malware verdict.",
                      "No process is terminated, no firewall rule is changed, and no files are quarantined."]
            output.configure(state=tk.NORMAL)
            output.delete("1.0", tk.END)
            output.insert(tk.END, "\n".join(lines))
            output.configure(state=tk.DISABLED)
            win.after(2500, render)
        def baseline():
            folder = filedialog.askdirectory(parent=win, title="Choose a folder to baseline (read-only)")
            if not folder:
                return
            def work():
                try:
                    count = self.defense.baseline_folder(folder)
                    self.root.after(0, self.append_log, "SECURITY", f"Integrity baseline created: {count} files in {folder}")
                except Exception as exc:
                    self.root.after(0, self.append_log, "DIAGNOSTIC", f"Baseline failed: {exc}")
            threading.Thread(target=work, daemon=True).start()
        tk.Button(controls, text="CREATE FILE BASELINE", command=baseline,
                  bg="#164e63", fg="white").pack(side=tk.LEFT, padx=3)
        tk.Button(controls, text="REFRESH NOW", command=lambda: threading.Thread(
            target=lambda: self.root.after(0, self._apply_defense_snapshot, self.defense.snapshot()),
            daemon=True).start(), bg="#27272a", fg="white").pack(side=tk.LEFT, padx=3)
        tk.Button(controls, text="OPEN EVENT JOURNAL", command=lambda: os.startfile(self.defense.event_path)
                  if sys.platform == "win32" and self.defense.event_path.exists()
                  else messagebox.showinfo("Event journal", str(self.defense.event_path), parent=win),
                  bg="#27272a", fg="white").pack(side=tk.LEFT, padx=3)
        render()

    def apply_api(self):
        url = self.api_url_var.get().strip().rstrip("/")
        if not url.startswith(("http://", "https://")):
            self.append_log("DIAGNOSTIC", "Invalid API URL")
            return
        self.llm.base_url = url
        self.llm.api_key_env = self.api_env_var.get().strip()
        self.llm.model = self.model_var.get().strip() or self.llm.model
        save_hal_config({"ollama_url": url, "llm_backend": self.llm.backend, "model": self.llm.model,
                         "api_key_env": self.llm.api_key_env})
        self.check_lm_async()

    def choose_scan_folder(self):
        folder = filedialog.askdirectory(title="Select folder containing local LLM files")
        if folder:
            self.start_drive_scan([folder])

    def start_drive_scan(self, roots=None):
        if self.scan_active:
            self.append_log("DIAGNOSTIC", "A drive scan is already running")
            return
        if roots is None:
            selected = self.drive_var.get()
            roots = DriveModelScanner.drives() if selected == "ALL DRIVES" else [selected]
        self.scan_results.clear()
        self.found_combo["values"] = []
        self.found_var.set("")
        self.scan_stop.clear()
        self.scan_active = True
        def worker():
            def progress(text):
                if not self._closing:
                    try:
                        self.root.after(0, self.scan_status_var.set, text)
                    except RuntimeError:
                        pass
            def result(path, size):
                if not self._closing:
                    try:
                        self.root.after(0, self._add_scan_result, path, size)
                    except RuntimeError:
                        pass
            try:
                DriveModelScanner.scan(roots, self.scan_stop, progress, result)
            finally:
                if not self._closing:
                    try:
                        self.root.after(0, self._scan_finished)
                    except RuntimeError:
                        pass
        threading.Thread(target=worker, daemon=True).start()

    def _add_scan_result(self, path, size):
        self.scan_results[path] = size
        self.found_combo["values"] = list(self.scan_results)
        if not self.found_var.get():
            self.found_var.set(path)
        self.scan_status_var.set(f"Found {len(self.scan_results)} files; latest {Path(path).name} ({size // (1024*1024)} MB)")

    def _scan_finished(self):
        self.scan_active = False
        self.append_log("DIAGNOSTIC", f"Drive scan finished: {len(self.scan_results)} candidate model files")
        if self.auto_launch_var.get() and not self.launching:
            candidate = self.selected_model_file if self.selected_model_file in self.scan_results else next(
                (x for x in self.scan_results if x.lower().endswith(".gguf")), "")
            if candidate:
                self.found_var.set(candidate)
                self.selected_model_file = candidate
                self.launch_selected_model()

    def stop_drive_scan(self):
        self.scan_stop.set()

    def use_found_model(self):
        path = self.found_var.get()
        if not path or not Path(path).is_file():
            self.append_log("DIAGNOSTIC", "Select an existing model file")
            return
        self.root.clipboard_clear()
        self.root.clipboard_append(path)
        self.selected_model_file = path
        self.save_preferences()
        if self.auto_launch_var.get():
            self.launch_selected_model()
        self.append_log("DIAGNOSTIC", f"Selected model file and copied path: {path}. Start it in Ollama, llama.cpp, or LM Studio, then select its served model ID and API URL. A model file is not itself an API server.")

    def save_preferences(self, _event=None):
        if self._closing:
            return
        try:
            save_hal_config({
                "selected_model_file": self.selected_model_file,
                "scan_drive": self.drive_var.get(),
                "launch_mode": self.launch_mode_var.get(),
                "auto_launch_model": bool(self.auto_launch_var.get()),
                "lm_fallback_mode": self.fallback_mode_var.get(),
                "mic_continuous_enabled": bool(self.mic_enabled),
                "auto_send": bool(self.auto_send_var.get()) if hasattr(self, "auto_send_var") else True,
                "auto_stop": bool(self.auto_stop_var.get()) if hasattr(self, "auto_stop_var") else True,
                "llm_backend": self.llm.backend,
                "ollama_url": self.llm.base_url,
                "model": self.llm.model,
                "api_key_env": self.llm.api_key_env,
                "gain_boost": self.mic.gain_boost,
                "auto_gain": self.mic.auto_gain,
                "input_device_name": self.saved_device_name,
            })
        except OSError as exc:
            self.append_log("DIAGNOSTIC", f"Settings save failed: {exc}")

    def launch_selected_model(self):
        if self.launching:
            return
        path = self.found_var.get() or self.selected_model_file
        if not path or not Path(path).is_file():
            self.append_log("DIAGNOSTIC", "Select a model file first, or rescan its drive")
            return
        if Path(path).suffix.lower() != ".gguf":
            self.append_log("DIAGNOSTIC", "Automatic launch currently supports GGUF files only")
            return
        self.selected_model_file = path
        self.save_preferences()
        self.launching = True
        mode = self.launch_mode_var.get()
        def worker():
            def log(msg):
                if not self._closing:
                    self.root.after(0, self.append_log, "MODEL", msg)
            try:
                backend, url, model = self.launcher.launch(path, mode, log)
                client = LLMClient(backend=backend, base_url=url, model=model)
                ok = False
                for _ in range(45):
                    ok, models, err = client.check_health(timeout=1)
                    if ok and (backend != "ollama" or model in models):
                        if backend == "llamacpp" and models:
                            model = models[0]
                        break
                    if self.launcher.process and self.launcher.process.poll() is not None:
                        raise RuntimeError("Local model server exited before becoming ready")
                    time.sleep(1)
                if not ok:
                    raise RuntimeError("Model server did not become ready at " + url + "; use SCAN ALL LOCAL PORTS to discover another endpoint")
                if not self._closing:
                    self.root.after(0, self._connect_launched_model, backend, url, model)
            except Exception as exc:
                log("Launch failed: " + str(exc))
            finally:
                if not self._closing:
                    self.root.after(0, self._launch_finished)
        threading.Thread(target=worker, daemon=True).start()

    def _connect_launched_model(self, backend, url, model):
        self.llm.backend, self.llm.base_url, self.llm.model = backend, url, model
        self.llm.messages = self.llm.messages[:1]
        self.backend_var.set(backend)
        self.api_url_var.set(url)
        self.model_var.set(model)
        self.save_preferences()
        self.append_log("MODEL", f"Connected to {backend} model {model} at {url}")
        self.check_lm_async()

    def _launch_finished(self):
        self.launching = False

    def start_lm_fallback(self):
        if self._closing or self.fallback_running:
            return
        if self.fallback_attempted and self.port_scanning:
            return
        self.fallback_attempted = True
        self.fallback_running = True
        mode = self.fallback_mode_var.get()
        self.save_preferences()
        self._port_status("NO CONNECTION FOUND: STARTING LM STUDIO" + (" VIA GIT BASH" if mode == "gitbash" else ""))
        def worker():
            def log(msg):
                if not self._closing:
                    self.root.after(0, self._port_status, msg)
            try:
                models = LMStudioFallback.start(mode, log)
                if not self._closing:
                    self.root.after(0, self._fallback_ready, models)
            except Exception as exc:
                log("LM STUDIO FALLBACK FAILED: " + str(exc))
            finally:
                if not self._closing:
                    self.root.after(0, self._fallback_finished)
        threading.Thread(target=worker, daemon=True).start()

    def _fallback_ready(self, models):
        self._port_status("LM STUDIO SERVER FOUND: 127.0.0.1:1234")
        self._setup_port_connection("openai_compatible", "http://127.0.0.1:1234", models)

    def _fallback_finished(self):
        self.fallback_running = False

    def _port_status(self, text):
        if not self._closing:
            self.port_status_var.set(text)
            self.append_log("CONNECTION", text)

    def start_port_scan(self):
        if self.port_scanning or self._closing:
            return
        self.port_scanning = True
        self.port_stop.clear()
        self._port_status("SCANNING PORTS FOR CONNECTIONS")
        def worker():
            def progress(text):
                if not self._closing:
                    try:
                        self.root.after(0, self.port_status_var.set, text)
                    except RuntimeError:
                        pass
            try:
                result = LocalPortDiscovery.discover(self.port_stop, progress)
                if result and not self._closing:
                    self.root.after(0, self._setup_port_connection, *result)
                elif not self._closing:
                    if self.port_stop.is_set():
                        self.root.after(0, self._port_status, "SCAN STOPPED")
                    else:
                        self.root.after(0, self._port_status, "NO COMPATIBLE LOCAL LLM API FOUND")
                        self.root.after(0, self.start_lm_fallback)
            finally:
                if not self._closing:
                    self.root.after(0, self._port_scan_finished)
        threading.Thread(target=worker, daemon=True).start()

    def stop_port_scan(self):
        self.port_stop.set()

    def _port_scan_finished(self):
        self.port_scanning = False

    def _setup_port_connection(self, kind, url, models):
        self._port_status("FOUND THE RIGHT PORT: " + url)
        self._port_status("SETTING UP CONNECTION")
        backend = "ollama" if kind == "ollama" else "custom"
        model = self.llm.model if self.llm.model in models else (models[0] if models else "")
        if not model:
            self._port_status("MODEL API FOUND, BUT NO MODELS ARE AVAILABLE")
            return
        self._port_status("TESTING CONNECTION")
        # A second independent HTTP probe ensures the endpoint is still alive.
        def worker():
            candidate = LLMClient(backend=backend, base_url=url, model=model)
            ok, discovered, err = candidate.check_health(timeout=3)
            if not self._closing:
                self.root.after(0, self._finish_port_connection, ok, backend, url, model, err)
        threading.Thread(target=worker, daemon=True).start()

    def _finish_port_connection(self, ok, backend, url, model, err):
        if not ok:
            self._port_status("CONNECTION TEST FAILED: " + str(err))
            return
        self._connect_launched_model(backend, url, model)
        self._port_status("READY: " + url + " | " + model)

    def on_backend_changed(self, _event=None) -> None:
        backend = self.backend_var.get().strip().lower()
        self.llm.backend = backend
        defaults = {"ollama": "http://127.0.0.1:11434", "lmstudio": "http://127.0.0.1:1234",
                    "llamacpp": "http://127.0.0.1:8080", "vllm": "http://127.0.0.1:8000",
                    "openai": "https://api.openai.com", "custom": "http://127.0.0.1:8000"}
        self.api_url_var.set(defaults.get(backend, defaults["custom"]))
        self.apply_api()
    def on_model_commit(self, _event=None) -> None:
        model = self.model_var.get().strip()
        if model:
            self.llm.model = model
            try:
                save_hal_config({"model": model})
            except OSError:
                pass
            self.check_lm_async()

    def check_lm_async(self) -> None:
        self.lm_badge.configure(text="LM: CHECKING", fg="#facc15")
        threading.Thread(target=self._check_lm_worker, daemon=True).start()

    def _check_lm_worker(self) -> None:
        ok, models, err = self.llm.check_health(timeout=2.5)
        if self._closing:
            return
        self.root.after(0, self._apply_lm_badge, ok, models, err)
        if not ok and self.llm.base_url.startswith(("http://127.0.0.1", "http://localhost")):
            if not self.port_scanning and not self.launching:
                self.root.after(0, self.start_port_scan)

    def _apply_lm_badge(self, ok: bool, models: list[str], err: str | None) -> None:
        if self._closing:
            return
        if ok:
            count = len(models)
            self.lm_badge.configure(
                text=f"LM: ONLINE ({self.llm.backend}, {count}m)",
                fg="#4ade80",
            )
        else:
            self.lm_badge.configure(text=f"LM: OFFLINE ({self.llm.backend})", fg="#f87171")
            if err:
                self.append_log("DIAGNOSTIC", f"LM check failed: {err}")

    def bootstrap_llm_async(self) -> None:
        if not self.auto_start_ollama or self.llm.backend != "ollama":
            self.check_lm_async()
            return
        threading.Thread(target=self._bootstrap_llm_worker, daemon=True).start()

    def _bootstrap_llm_worker(self) -> None:
        def set_badge(msg: str) -> None:
            if not self._closing:
                self.root.after(0, lambda: self.lm_badge.configure(text=f"LM: {msg}", fg="#facc15"))

        ok = self.llm.auto_start_ollama_and_model(on_status=set_badge)
        if self._closing:
            return
        if ok:
            self.root.after(
                0,
                self.append_log,
                "DIAGNOSTIC",
                f"Ollama ready with model '{self.llm.model}'.",
            )
        elif self.llm.last_error:
            self.root.after(0, self.append_log, "DIAGNOSTIC", self.llm.last_error)
        self._check_lm_worker()

    def on_gain_changed(self, value: str) -> None:
        gain = float(value)
        self.mic.gain_boost = gain
        try:
            save_hal_config({"gain_boost": gain})
        except OSError:
            pass

    def on_auto_gain_toggled(self) -> None:
        enabled = bool(self.auto_gain_var.get())
        self.mic.auto_gain = enabled
        try:
            save_hal_config({"auto_gain": enabled})
        except OSError:
            pass

    def refresh_devices(self) -> None:
        if self.recording:
            return
        entries = self.mic.list_input_devices()
        self._label_to_device = {label: (idx, raw_name) for idx, label, raw_name in entries}
        labels = [label for _, label, _ in entries]
        self.device_combo["values"] = labels

        target_idx = self.mic.device
        if not self._applied_saved_device and self.saved_device_name:
            self._applied_saved_device = True
            resolved = self.mic.resolve_device_by_name(self.saved_device_name)
            if resolved is not None:
                target_idx = resolved
                self.mic.device = resolved
            else:
                self.append_log("DIAGNOSTIC", f"Saved mic '{self.saved_device_name}' not found; using default.")

        selected_label = labels[0] if labels else ""
        for idx, label, _raw_name in entries:
            if idx == target_idx:
                selected_label = label
                break

        if selected_label:
            self.device_var.set(selected_label)
            self.mic.device, _ = self._label_to_device[selected_label]

    def on_device_selected(self, _event=None) -> None:
        label = self.device_var.get()
        dev_id, raw_name = self._label_to_device.get(label, (None, None))
        self.mic.device = dev_id
        self.saved_device_name = raw_name
        try:
            save_hal_config({"input_device_name": raw_name})
            self.append_log("DIAGNOSTIC", f"Saved input device: {label}")
        except OSError as exc:
            self.append_log("DIAGNOSTIC", f"Failed to save device config: {exc}")

    def test_voice(self) -> None:
        line = "Audio output check nominal."
        self.append_log("DIAGNOSTIC", line)
        if self.voice:
            self.voice.speak(line)

    def greet(self) -> None:
        greeting = "Good afternoon. Autonomous microphone telemetry and workspace backbone are online."
        self.append_log("HAL", greeting)
        if self.voice:
            self.voice.speak(greeting)

    def toggle_mic(self) -> None:
        # User control is independent of the recording state during inference.
        if self.mic_enabled:
            self.mic_enabled = False
            if self._resume_job:
                self.root.after_cancel(self._resume_job)
                self._resume_job = None
            self.mic_btn.configure(text="MIC: OFF", bg="#27272a")
            if self.recording:
                self.recording = False
                self._record_start = None
                self.mic.stop_capture()  # discard unfinished utterance on manual OFF
            self.device_combo.configure(state="readonly")
            self.refresh_btn.configure(state=tk.NORMAL)
            self.append_log("DIAGNOSTIC", "Continuous microphone OFF")
            self._refresh_status()
            self.save_preferences()
        else:
            self.mic_enabled = True
            self.mic_btn.configure(text="MIC: ON (TURN OFF)", bg="#b91c1c")
            self.append_log("DIAGNOSTIC", "Continuous microphone ON; speech pauses automatically for inference and HAL voice")
            self._resume_listening()
            self.save_preferences()

    def _resume_listening(self):
        self._resume_job = None
        if self._closing or not self.mic_enabled or self.recording:
            return
        if self.thinking or self.speaking or (self.voice and HAS_TTS and not self.voice._queue.empty()):
            self._resume_job = self.root.after(250, self._resume_listening)
            return
        try:
            msg = self.mic.start()
        except Exception as exc:
            self.append_log("DIAGNOSTIC", f"Microphone restart failed: {exc}")
            self.mic_enabled = False
            self.mic_btn.configure(text="MIC: OFF", bg="#27272a")
            return
        self.recording = True
        self._record_start = time.monotonic()
        self.device_combo.configure(state="disabled")
        self.refresh_btn.configure(state=tk.DISABLED)
        if msg:
            self.append_log("DIAGNOSTIC", msg)
        self._refresh_status()

    def _stop_and_process_mic(self) -> None:
        # Endpointing finishes one utterance, not the microphone session.
        if not self.recording:
            return
        self.recording = False
        self._record_start = None
        self.thinking = True
        self.send_btn.configure(state=tk.DISABLED)
        self._refresh_status()
        threading.Thread(target=self._finish_mic_turn, daemon=True).start()

    def _finish_mic_turn(self) -> None:
        audio, rms, peak = self.mic.stop_capture()
        if self._closing:
            return
        if audio is None:
            self.root.after(0, self._apply_transcript, "", "No audio frames captured.")
            return

        if rms < 0.005 and not self._auto_recovering:
            self._auto_recovering = True
            self.mic.auto_gain = True
            self.mic.gain_boost = min(25.0, max(self.mic.gain_boost * 2.0, 12.0))
            candidates = [
                idx for idx, label, _name in self.mic.list_input_devices()
                if idx != self.mic.device and "loopback" not in label.lower() and "stereo mix" not in label.lower()
            ]
            for cand_idx in candidates[:4]:
                try:
                    self.mic.start(device_override=cand_idx)
                    time.sleep(1.2)
                    retry_audio, retry_rms, _retry_peak = self.mic.stop_capture()
                    if retry_audio is not None and retry_rms >= 0.005:
                        self.root.after(
                            0,
                            self.append_log,
                            "DIAGNOSTIC",
                            f"Auto-recovered onto device={cand_idx} (RMS {retry_rms:.4f}, gain {self.mic.gain_boost:.1f}x).",
                        )
                        transcript, diag = self.mic.transcribe_audio(retry_audio)
                        self._auto_recovering = False
                        self.root.after(0, self._apply_transcript, transcript, diag)
                        return
                except Exception:
                    continue
            self._auto_recovering = False
            self.root.after(
                0,
                self._apply_transcript,
                "",
                f"Auto-recovery failed; all inputs near-silence (RMS {rms:.4f}, peak {peak:.4f}). Check OS mic permission.",
            )
            return

        transcript, diag = self.mic.transcribe_audio(audio)
        self.root.after(0, self._apply_transcript, transcript, diag)

    def _apply_transcript(self, transcript: str, diag: str | None) -> None:
        if self._closing:
            return
        self.thinking = False
        self.send_btn.configure(state=tk.NORMAL)
        self.gain_var.set(self.mic.gain_boost)
        self.auto_gain_var.set(self.mic.auto_gain)
        if transcript and self.voice and time.monotonic() - self.voice.last_spoken_at < 12:
            a = re.sub(r"[^a-z0-9 ]", "", transcript.lower())
            b = re.sub(r"[^a-z0-9 ]", "", self.voice.last_spoken.lower())
            if b and difflib.SequenceMatcher(None, a, b).ratio() > 0.78:
                self._trace("Self-echo rejected")
                transcript = ""
                diag = "Suppressed likely HAL speaker echo."
        if not transcript:
            self.append_log("DIAGNOSTIC", diag or "No speech detected.")
            self._refresh_status()
            if self.mic_enabled:
                self._resume_listening()
            return

        self.entry.delete(0, tk.END)
        self.entry.insert(0, transcript)
        if diag:
            self.append_log("DIAGNOSTIC", diag)

        if self.auto_send_var.get():
            self.on_send()
        else:
            self.append_log("DIAGNOSTIC", "Auto-filled input; press TRANSMIT to send.")
            self._refresh_status()
            if self.mic_enabled:
                self._resume_listening()

    def set_speaking(self, is_speaking: bool) -> None:
        if self._closing:
            return
        try:
            self.root.after(0, self._apply_speaking, is_speaking)
        except tk.TclError:
            pass

    def _apply_speaking(self, is_speaking: bool) -> None:
        self.speaking = is_speaking
        self._refresh_status()
        if not is_speaking and self.mic_enabled:
            self._resume_job = self.root.after(500, self._resume_listening)

    def _refresh_status(self) -> None:
        if self.recording:
            elapsed = int(time.monotonic() - self._record_start) if self._record_start else 0
            tag = "SPEECH DETECTED" if self.mic.speech_detected else "LISTENING"
            self.status_var.set(f"{tag} — {elapsed // 60:02d}:{elapsed % 60:02d}")
        elif self.speaking:
            self.status_var.set("SPEAKING — AUDIO ACTIVE")
        elif self.thinking:
            self.status_var.set("COMPUTING — INFERENCE IN PROGRESS")
        else:
            self.status_var.set("NOMINAL — STANDBY")

        rms = self.mic.live_rms
        dbfs = "-inf" if rms <= 1e-7 else f"{20.0 * math.log10(rms):.1f} dB"
        self.rms_var.set(f"RMS: {rms:.4f} | dBFS: {dbfs} | GAIN: {self.mic.gain_boost:.1f}x")

    def append_log(self, speaker: str, text: str) -> None:
        self.log.configure(state=tk.NORMAL)
        tag = "hal" if speaker == "HAL" else ("user" if speaker == "USER" else "sys")
        self.log.insert(tk.END, f"{speaker}: ", tag)
        self.log.insert(tk.END, f"{text}\n\n")
        self.log.see(tk.END)
        self.log.configure(state=tk.DISABLED)

    def on_send(self, _event=None) -> None:
        text = self.entry.get().strip()
        if not text or self.thinking or self._closing:
            return
        self.entry.delete(0, tk.END)
        self.thinking = True
        if self.recording:
            self.recording = False
            self.mic.stop_capture()
        self.send_btn.configure(state=tk.DISABLED)
        self._refresh_status()
        self._submit_user_text(text)

    def _submit_user_text(self, text: str) -> None:
        self.append_log("USER", text)
        threading.Thread(target=self._run_agent_turn, args=(text,), daemon=True).start()

    def _run_agent_turn(self, text: str) -> None:
        self._trace("Intent received; tool requests require validation and bounded execution")
        raw = self.llm.chat_raw("user", text)
        err = self.llm.last_error
        final_text = raw
        allowed = {"get_system_status", "list_workspace", "read_workspace_file", "write_workspace_file", "open_app", "open_url", "search_workspace", "system_process_top", "clipboard_read", "clipboard_write", "create_scheduled_task"}
        for step in range(5):
            call = self.llm.parse_tool_call(raw)
            if not call:
                final_text = raw
                break
            tool, args = call
            if tool not in allowed or not isinstance(args, dict):
                final_text = "Tool request rejected: unsupported operation or invalid arguments."
                break
            self._trace(f"Step {step+1}: {tool}; risk={'approval required' if tool in SystemActions.MUTATING_TOOLS else 'read-only'}")
            try:
                if tool in ("write_workspace_file", "read_workspace_file"):
                    self.actions._safe_path(str(args.get("path", "")))
                approved = tool not in SystemActions.MUTATING_TOOLS or self._ask_confirmation(tool, args)
                if not approved:
                    self._trace("Action declined")
                    final_text = "Understood. I have cancelled that system operation."
                    break
                result = self.actions.execute(tool, args)
                self._trace(f"Verification/result: {str(result)[:250]}")
                if not self._closing:
                    self.root.after(0, self.append_log, "TOOL", f"{tool} -> {result[:1200]}")
                raw = self.llm.chat_raw("user", f"Tool result for {tool}: {result}. If further tools are needed, return the next single JSON tool call. Otherwise answer concisely.")
                err = self.llm.last_error or err
                final_text = raw
            except Exception as exc:
                self._trace("Action failed: " + str(exc))
                final_text = "Action failed: " + str(exc)
                break
        else:
            final_text = "I reached the five-action safety limit. Review the completed steps in the tool log."
        if not self._closing:
            self.root.after(0, self._on_response, final_text, err)
    def _ask_confirmation(self, tool_name: str, args: dict) -> bool:
        done = threading.Event()
        decision = {"ok": False}

        def prompt():
            decision["ok"] = messagebox.askyesno(
                "HAL 9000 — Action Approval",
                f"Allow HAL to execute '{tool_name}'?\n\nArguments:\n{json.dumps(args, indent=2)}",
            )
            done.set()

        self.root.after(0, prompt)
        done.wait()
        return decision["ok"]

    def _on_response(self, response: str, err: str | None) -> None:
        if self._closing:
            return
        self.thinking = False
        self.send_btn.configure(state=tk.NORMAL)
        self._refresh_status()
        if err:
            self.append_log("DIAGNOSTIC", err)
            self.check_lm_async()
        self.append_log("HAL", response)
        if self.voice and self.persona_var.get() != "Silent Sentinel":
            self.voice.speak(response)
        if self.mic_enabled:
            self._resume_job = self.root.after(500, self._resume_listening)

    def _draw_waveform(self, pulse: float) -> None:
        w = max(120, self.wave_canvas.winfo_width() or 680)
        h = 64
        mid = h / 2
        if self.recording:
            bars = self.mic.get_waveform(bucket_count=96)
            color = "#ef4444"
        elif self.speaking:
            bars = [
                abs(math.sin(self.phase * 1.4 + i * 0.25)) * (0.35 + 0.65 * pulse)
                for i in range(96)
            ]
            color = "#f97316"
        else:
            bars = [0.0] * 96
            color = "#3f3f46"

        self.wave_canvas.delete("all")
        self.wave_canvas.create_line(0, mid, w, mid, fill="#27272a", width=1)
        step_x = w / max(1, len(bars))
        for i, amp in enumerate(bars):
            x = i * step_x + step_x * 0.5
            bar_h = max(2.0, amp * (mid - 6))
            self.wave_canvas.create_line(x, mid - bar_h, x, mid + bar_h, fill=color, width=max(2.0, step_x * 0.65))

    def _animate_lens(self) -> None:
        if self._closing:
            return
        c = self.canvas
        cx, cy = 118, 118

        if (
            self.recording
            and self.auto_stop_var.get()
            and self.mic.speech_detected
            and (time.monotonic() - self.mic.last_speech_time) >= SILENCE_AUTO_STOP_SEC
        ):
            self._stop_and_process_mic()

        speed = 0.28 if self.recording else (0.24 if self.speaking else (0.14 if self.thinking else 0.05))
        self.phase += speed
        pulse = 0.5 + 0.5 * math.sin(self.phase)

        self._refresh_status()

        photo = self._lens_renderer.render_photo(pulse, active=(self.recording or self.speaking or self.thinking))
        c.delete("all")
        if photo is not None:
            c.create_image(cx, cy, image=photo)
        else:
            glow_r = 64 + pulse * (16 if (self.speaking or self.recording) else 8)
            c.create_oval(cx - 106, cy - 106, cx + 106, cy + 106, fill="#18181b", outline="#3f3f46", width=4)
            c.create_oval(cx - glow_r, cy - glow_r, cx + glow_r, cy + glow_r, fill="#450a0a", outline="")
            c.create_oval(cx - 52, cy - 52, cx + 52, cy + 52, fill="#991b1b", outline="#dc2626", width=2)
            c.create_oval(cx - 22, cy - 22, cx + 22, cy + 22, fill="#fef08a", outline="#f97316", width=3)

        self._draw_waveform(pulse)
        if int(time.monotonic()) % 2 == 0 and hasattr(self, "actions"):
            with self.actions.reminder_lock:
                due = []
                while self.actions.reminders and self.actions.reminders[0][0] <= time.time():
                    due.append(heapq.heappop(self.actions.reminders)[1])
            for msg in due:
                self.append_log("REMINDER", msg)
                if self.voice and self.persona_var.get() != "Silent Sentinel":
                    self.voice.speak(msg)
        self._anim_job = self.root.after(33, self._animate_lens)

    def on_close(self) -> None:
        self.save_preferences()
        self._closing = True
        if getattr(self, "_reminder_clock_job", None):
            try:
                self.root.after_cancel(self._reminder_clock_job)
            except tk.TclError:
                pass
        self.defense.stop()
        if hasattr(self, "network_security"): self.network_security.stop()
        if hasattr(self, "sentinel"):
            self.sentinel.stop()
        if getattr(self, "_clock_job", None):
            try:
                self.root.after_cancel(self._clock_job)
            except tk.TclError:
                pass
        self.scan_stop.set()
        self.launcher.stop()
        self.mic_enabled = False
        if self._resume_job:
            self.root.after_cancel(self._resume_job)
        if self.recording:
            self.mic.stop_capture()
        if self._anim_job is not None:
            try:
                self.root.after_cancel(self._anim_job)
            except tk.TclError:
                pass
        if self.voice:
            self.voice.stop()
        self.root.destroy()


def main() -> None:
    cfg = load_hal_config()
    backend = (os.getenv("HAL_LM_BACKEND") or cfg.get("llm_backend") or "ollama").lower()
    model = os.getenv("HAL_MODEL") or cfg.get("model") or "llama3.2"
    default_url = "http://127.0.0.1:1234" if backend == "lmstudio" else "http://127.0.0.1:11434"
    base_url = os.getenv("OLLAMA_URL") or cfg.get("ollama_url") or default_url
    whisper_size = os.getenv("HAL_WHISPER_MODEL") or cfg.get("whisper_model") or "base"
    saved_device_name = cfg.get("input_device_name")
    gain_boost = float(cfg.get("gain_boost", 4.0))
    auto_gain = bool(cfg.get("auto_gain", True))
    auto_start_ollama = os.getenv("HAL_AUTO_START_OLLAMA", "1").strip() != "0"

    save_hal_config({
        "llm_backend": backend,
        "model": model,
        "ollama_url": base_url,
        "whisper_model": whisper_size,
        "gain_boost": gain_boost,
        "auto_gain": auto_gain,
    })

    llm = LLMClient(backend=backend, base_url=base_url, model=model)
    llm.api_key_env = cfg.get("api_key_env", "")
    actions = SystemActions(workspace=WORKSPACE_DIR)
    mic = MicTranscriber(model_size=whisper_size, gain_boost=gain_boost, auto_gain=auto_gain)

    root = tk.Tk()
    gui = HalGUI(
        root,
        llm,
        actions,
        mic,
        saved_device_name=saved_device_name,
        auto_start_ollama=auto_start_ollama,
    )
    voice = VoiceEngine(
        on_speaking_change=gui.set_speaking,
        on_diagnostic=lambda msg: root.after(0, gui.append_log, "DIAGNOSTIC", msg),
    )
    gui.voice = voice
    if not HAS_WHISPER:
        gui.append_log("DIAGNOSTIC", "faster-whisper is still unavailable after autoload; check pip/Python version.")
    if not HAS_AUDIO_IN:
        gui.append_log("DIAGNOSTIC", "Audio capture packages unavailable; check PortAudio/system drivers.")
    gui.greet()
    gui.bootstrap_llm_async()

    root.mainloop()


if __name__ == "__main__":
    main()
