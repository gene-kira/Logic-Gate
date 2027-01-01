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
        tk.Button(filters,text='EXPORT CSV',command=self.export_csv,bg='#164e63',fg='white').pack(side=tk.LEFT,padx=2)
        tablebox = tk.Frame(self.tab,bg='#09090b'); tablebox.pack(fill=tk.BOTH,expand=True,padx=8,pady=4)
        self.table = ttk.Treeview(tablebox,columns=('time','kind','ip','port','process','geo'),show='headings',height=10)
        for col,width in [('time',145),('kind',90),('ip',160),('port',80),('process',170),('geo',230)]:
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
        detailbar=tk.Frame(self.tab,bg='#09090b');detailbar.pack(fill=tk.X,padx=8,pady=2)
        self.detail_var=tk.StringVar(value='Select a connection for details. GeoIP is approximate, not a threat verdict.')
        tk.Label(detailbar,textvariable=self.detail_var,bg='#09090b',fg='#e4e4e7',anchor='w',wraplength=700).pack(side=tk.LEFT,fill=tk.X,expand=True)
        tk.Button(detailbar,text='COPY IP',command=self.copy_ip,bg='#27272a',fg='white').pack(side=tk.RIGHT)
        eventhead=tk.Frame(self.tab,bg='#09090b');eventhead.pack(fill=tk.X,padx=8)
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
        rows=[r for r in self.row_data if (kind=='ALL' or r[1]==kind) and (not text or text in ' '.join(map(str,r)).casefold())]
        key={'time':0,'kind':1,'ip':2,'port':3,'process':4,'geo':5}[self.sort_column]
        if self.sort_column=='port':rows.sort(key=lambda r:int(r[key]) if str(r[key]).isdigit() else -1,reverse=self.sort_reverse)
        else:rows.sort(key=lambda r:str(r[key]).casefold(),reverse=self.sort_reverse)
        selected=self.table.selection()
        old=self.table.item(selected[0],'values') if selected else None
        self.table.delete(*self.table.get_children())
        for r in rows:
            item=self.table.insert('',tk.END,values=r,tags=(r[1],))
            if old and tuple(map(str,r))==tuple(map(str,old)):self.table.selection_set(item)
        counts={k:sum(r[1]==k for r in self.row_data) for k in ('OUT/IN','LISTEN','DROP')}
        self.summary.set(f"Recorded {len(self.row_data)} | Showing {len(rows)} | Connections {counts['OUT/IN']} | Listeners {counts['LISTEN']} | Drops {counts['DROP']} | GeoIP {'ON' if self.geo_active else 'OFF'}")
    def select_row(self,event=None):
        selected=self.table.selection()
        if selected:
            r=self.table.item(selected[0],'values')
            self.detail_var.set(f'{r[0]} | {r[1]} | {r[2]}:{r[3]} | Process: {r[4]} | Approximate location: {r[5]}')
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
                writer=csv.writer(f);writer.writerow(['Time','Kind','IP','Port','Process','Approximate GeoIP']);writer.writerows(self.table.item(i,'values') for i in self.table.get_children())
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
        self.geo_cache.clear()
        save_hal_config({'security_geoip':self.geo_active})
        self.apply_filter()

    def geo(self,ip):
        import ipaddress
        try:
            if not ipaddress.ip_address(ip).is_global:return 'private/local'
        except ValueError:return 'invalid'
        if not self.geo_active:return 'off'
        if ip in self.geo_cache:return self.geo_cache[ip]
        try:
            url='https://ipwho.is/'+urllib.parse.quote(ip,safe='')
            with request.urlopen(request.Request(url,headers={'User-Agent':'HAL-Security/1.0'}),timeout=3) as r:
                obj=json.loads(r.read(8192))
            place=', '.join(str(obj.get(k,'')) for k in ('city','region','country') if obj.get(k)) if obj.get('success') else 'unavailable'
        except Exception:place='lookup failed'
        if len(self.geo_cache)>500:self.geo_cache.clear()
        self.geo_cache[ip]=place
        return place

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
        row=(datetime.datetime.now().strftime('%Y-%m-%d %H:%M:%S'),kind,ip,port,proc,geo)
        self.row_data.insert(0,row)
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
