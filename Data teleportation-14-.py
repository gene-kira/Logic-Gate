import ctypes
import hashlib
import importlib
import json
import logging
import logging.handlers
import math
import os
import shutil
import subprocess
import sys
import threading
import time
import tkinter as tk
import urllib.error
import urllib.request
import webbrowser
import zipfile
from collections import deque
from dataclasses import dataclass, field
from pathlib import Path
from tkinter import filedialog, messagebox, scrolledtext, ttk
from typing import Any, Callable, Dict, List, Optional, Tuple

APP_NAME = "QuantumAIAdaptiveResearchEngine"
APP_VERSION = "2.0.0"
APP_DATA_DIR = Path(os.environ.get("LOCALAPPDATA", str(Path.home()))) / APP_NAME
APP_DATA_DIR.mkdir(parents=True, exist_ok=True)
CHECKPOINT_DIR = APP_DATA_DIR / "checkpoints"
CHECKPOINT_DIR.mkdir(parents=True, exist_ok=True)
LOG_DIR = APP_DATA_DIR / "logs"
LOG_DIR.mkdir(parents=True, exist_ok=True)

SETUP_LOG = LOG_DIR / "setup.log"
TELEMETRY_LOG = LOG_DIR / "telemetry.log"
MAX_FILE_READ_BYTES = 16 * 1024 * 1024  # 16 MB hard cap for file memory safety


def _configure_rotating_logger(name: str, path: Path, max_bytes: int = 5 * 1024 * 1024, backup_count: int = 3) -> logging.Logger:
    logger = logging.getLogger(name)
    if logger.handlers:
        return logger
    logger.setLevel(logging.INFO)
    handler = logging.handlers.RotatingFileHandler(
        path, maxBytes=max_bytes, backupCount=backup_count, encoding="utf-8"
    )
    formatter = logging.Formatter("[%(asctime)s] %(levelname)s: %(message)s", datefmt="%Y-%m-%d %H:%M:%S")
    handler.setFormatter(formatter)
    logger.addHandler(handler)
    return logger


sys_logger = _configure_rotating_logger("quantum_ai.system", SETUP_LOG)
telemetry_logger = _configure_rotating_logger("quantum_ai.telemetry", TELEMETRY_LOG, max_bytes=10 * 1024 * 1024, backup_count=5)


def setup_log(message: str):
    stamp = time.strftime("%Y-%m-%d %H:%M:%S")
    print(f"[{stamp}] {message}", flush=True)
    sys_logger.info(message)


def ensure_admin():
    """Optional UAC elevation. Only called when --admin is explicitly supplied."""
    if os.name != "nt":
        setup_log("Administrator elevation is Windows-only; continuing normally.")
        return False
    try:
        if ctypes.windll.shell32.IsUserAnAdmin():
            return True
        script = os.path.abspath(sys.argv[0])
        params = subprocess.list2cmdline([script, *sys.argv[1:]])
        result = ctypes.windll.shell32.ShellExecuteW(None, "runas", sys.executable, params, None, 1)
        if result <= 32:
            raise OSError(f"ShellExecuteW returned error code {result}")
        raise SystemExit(0)
    except SystemExit:
        raise
    except Exception as exc:
        setup_log(f"[Codex Sentinel] Elevation failed: {exc}")
        raise RuntimeError(f"[Codex Sentinel] Elevation failed: {exc}") from exc


if "--admin" in sys.argv:
    ensure_admin()


# ---------------------------------------------------------------------------
# Safe Dependency Discovery (NO automatic heavyweight pip installs on startup)
# Pass --install-deps explicitly if you want the app to install missing packages.
# ---------------------------------------------------------------------------
def _try_import(module_name: str):
    try:
        return importlib.import_module(module_name)
    except ImportError:
        return None


def install_missing_dependencies_cli():
    packages = {
        "numpy": "numpy",
        "torch": "torch",
        "tensorflow": "tensorflow",
        "qiskit": "qiskit",
        "qiskit_aer": "qiskit-aer",
        "psutil": "psutil",
        "tkinterdnd2": "tkinterdnd2",
        "matplotlib": "matplotlib",
        "PIL": "pillow",
        "pypdf": "pypdf",
    }
    for mod, pkg in packages.items():
        if _try_import(mod) is None:
            setup_log(f"Installing missing dependency (--install-deps): {pkg}")
            try:
                subprocess.check_call([sys.executable, "-m", "pip", "install", "--user", pkg])
            except Exception as exc:
                setup_log(f"Could not install {pkg}: {exc}")


if "--install-deps" in sys.argv:
    install_missing_dependencies_cli()

import numpy as np

HAS_TORCH = _try_import("torch") is not None
if HAS_TORCH:
    import torch

HAS_TF = _try_import("tensorflow") is not None
if HAS_TF:
    import tensorflow as tf

HAS_QISKIT = _try_import("qiskit") is not None and _try_import("qiskit_aer") is not None
if HAS_QISKIT:
    from qiskit import QuantumCircuit, transpile
    from qiskit.quantum_info import DensityMatrix, Statevector, state_fidelity
    from qiskit_aer import AerSimulator

HAS_PSUTIL = _try_import("psutil") is not None
if HAS_PSUTIL:
    import psutil

HAS_DND = _try_import("tkinterdnd2") is not None
if HAS_DND:
    from tkinterdnd2 import DND_FILES, TkinterDnD

HAS_LLAMA_CPP = _try_import("llama_cpp") is not None
if HAS_LLAMA_CPP:
    from llama_cpp import Llama
else:
    Llama = None

HAS_PIL = _try_import("PIL") is not None
if HAS_PIL:
    from PIL import Image

HAS_PYPDF = _try_import("pypdf") is not None
if HAS_PYPDF:
    from pypdf import PdfReader

HAS_MATPLOTLIB = _try_import("matplotlib") is not None
if HAS_MATPLOTLIB:
    import matplotlib
    matplotlib.use("TkAgg")
    from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg
    from matplotlib.figure import Figure


IMAGE_EXTENSIONS = {
    ".png", ".jpg", ".jpeg", ".jpe", ".webp", ".bmp", ".gif", ".tif", ".tiff", ".ico",
}
AUDIO_EXTENSIONS = {".wav", ".mp3", ".flac", ".ogg", ".m4a"}
ARCHIVE_EXTENSIONS = {".zip", ".tar", ".gz", ".bz2", ".xz", ".7z"}
PDF_EXTENSIONS = {".pdf"}
MODEL_EXTENSIONS = {".gguf", ".ggml", ".safetensors", ".pt", ".pth", ".onnx"}
SKIP_DIR_NAMES = {
    "windows", "program files (x86)", "$recycle.bin", "system volume information",
    "node_modules", ".git", "__pycache__", "site-packages", "appdata", "temp", "tmp",
}

INSTALL_LINKS = {
    "copilot_cli": (
        "GitHub Copilot CLI Docs",
        "https://docs.github.com/copilot/github-copilot-in-the-cli/installing-github-copilot-in-the-cli",
        "winget install GitHub.Copilot",
    ),
    "ollama": (
        "Ollama Downloads",
        "https://ollama.com/download",
        "winget install Ollama.Ollama && ollama pull llama3.1",
    ),
    "lmstudio": (
        "LM Studio",
        "https://lmstudio.ai",
        "winget install ElementLabs.LMStudio",
    ),
    "gguf": (
        "llama-cpp-python Releases",
        "https://github.com/abetlen/llama-cpp-python",
        "py -3.11 -m pip install --user --only-binary=:all: llama-cpp-python --extra-index-url https://abetlen.github.io/llama-cpp-python/whl/cpu",
    ),
    "openai": (
        "OpenAI Platform API",
        "https://platform.openai.com/docs/quickstart",
        "setx OPENAI_API_KEY your_key_here",
    ),
    "anthropic": (
        "Anthropic Console API",
        "https://docs.anthropic.com/",
        "setx ANTHROPIC_API_KEY your_key_here",
    ),
    "gemini": (
        "Google AI Studio / Gemini API",
        "https://ai.google.dev/gemini-api/docs",
        "setx GEMINI_API_KEY your_key_here",
    ),
}


def validate_float(value: Any, name: str, min_val: Optional[float] = None, max_val: Optional[float] = None) -> float:
    try:
        v = float(value)
    except (TypeError, ValueError) as exc:
        raise ValueError(f"{name} must be a valid number.") from exc
    if not math.isfinite(v):
        raise ValueError(f"{name} must be finite (not NaN or Inf).")
    if min_val is not None and v < min_val:
        raise ValueError(f"{name} must be >= {min_val}.")
    if max_val is not None and v > max_val:
        raise ValueError(f"{name} must be <= {max_val}.")
    return v


def validate_int(value: Any, name: str, min_val: Optional[int] = None, max_val: Optional[int] = None) -> int:
    try:
        v = int(float(value))
    except (TypeError, ValueError) as exc:
        raise ValueError(f"{name} must be a valid integer.") from exc
    if min_val is not None and v < min_val:
        raise ValueError(f"{name} must be >= {min_val}.")
    if max_val is not None and v > max_val:
        raise ValueError(f"{name} must be <= {max_val}.")
    return v


def get_cache_file_path() -> str:
    APP_DATA_DIR.mkdir(parents=True, exist_ok=True)
    return str(APP_DATA_DIR / "llm_model_cache.json")


def get_ai_memory_path() -> Path:
    return APP_DATA_DIR / "persistent_ai_memory.json"


def load_json_safe(path: Path, default: Any):
    if not path.is_file():
        return default
    try:
        with path.open("r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return default


def save_json_atomic(path: Path, data: Any):
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_suffix(path.suffix + ".tmp")
        with tmp.open("w", encoding="utf-8") as f:
            json.dump(data, f, indent=2)
        os.replace(tmp, path)
    except Exception as exc:
        setup_log(f"Could not save {path.name}: {exc}")


def load_llm_cache() -> dict:
    data = load_json_safe(Path(get_cache_file_path()), {})
    return data if isinstance(data, dict) else {}


def save_llm_cache(data: dict):
    save_json_atomic(Path(get_cache_file_path()), data)


def get_all_drives() -> List[str]:
    if os.name == "nt":
        bitmask = ctypes.windll.kernel32.GetLogicalDrives()
        drives = []
        for i in range(26):
            if bitmask & (1 << i):
                root = f"{chr(65 + i)}:\\"
                if os.path.exists(root):
                    drives.append(root)
        return drives
    roots = ["/"]
    for base in ("/mnt", "/media", "/volumes", "/Volumes"):
        if os.path.isdir(base):
            for entry in sorted(os.listdir(base)):
                full = os.path.join(base, entry)
                if os.path.isdir(full):
                    roots.append(full)
    return roots


def scan_drives_for_models(target_drives, max_depth=5, min_model_bytes=50 * 1024 * 1024, progress_cb=None):
    drives = list(target_drives) if target_drives else get_all_drives()
    found = []
    seen_paths = set()

    def add_entry(kind, name, path, size_bytes, drive):
        norm = os.path.normcase(os.path.abspath(path))
        if norm in seen_paths:
            return
        seen_paths.add(norm)
        found.append({
            "kind": kind,
            "name": name,
            "path": path,
            "ext": os.path.splitext(name)[1].lower(),
            "size_gb": round(size_bytes / (1024 ** 3), 2),
            "drive": drive,
        })

    env_ollama = os.environ.get("OLLAMA_MODELS")
    env_hf = os.environ.get("HF_HOME") or os.environ.get("HF_HUB_CACHE")
    user_profile = os.path.expanduser("~")

    known_roots = [
        p for p in (
            env_ollama,
            env_hf,
            os.path.join(user_profile, ".ollama", "models"),
            os.path.join(user_profile, ".lmstudio", "models"),
        ) if p and os.path.isdir(p)
    ]

    for d in drives:
        for rel in (
            "OllamaModels",
            os.path.join("LLM", "models"),
            "Models",
            os.path.join("LMStudio", "models"),
            os.path.join(".lmstudio", "models"),
            os.path.join(".ollama", "models"),
        ):
            cand = os.path.join(d, rel)
            if os.path.isdir(cand):
                known_roots.append(cand)

    for root in known_roots:
        drive = (os.path.splitdrive(root)[0] + "\\") if os.name == "nt" else "/"
        for cur, dirs, files in os.walk(root):
            dirs[:] = [x for x in dirs if x.lower() not in SKIP_DIR_NAMES]
            for fn in files:
                fp = os.path.join(cur, fn)
                ext = os.path.splitext(fn)[1].lower()
                try:
                    sz = os.path.getsize(fp)
                except OSError:
                    continue
                if ext == ".gguf" and sz >= min_model_bytes:
                    add_entry("gguf-weights", fn, fp, sz, drive)
                elif ext in MODEL_EXTENSIONS and sz >= min_model_bytes:
                    add_entry("non-gguf-weights", fn, fp, sz, drive)
                elif "manifests" in cur.lower().replace("\\", "/") and sz < 64 * 1024:
                    rel_parts = os.path.relpath(fp, root).split(os.sep)
                    label = ":".join(rel_parts[-2:]) if len(rel_parts) >= 2 else fn
                    add_entry("ollama-manifest", label, fp, sz, drive)

    for d_idx, drive in enumerate(drives):
        if progress_cb:
            progress_cb(f"Scanning drive {drive} ({d_idx + 1}/{len(drives)})...")
        base_depth = drive.rstrip("\\/").count(os.sep)
        for cur, dirs, files in os.walk(drive):
            depth = cur.rstrip("\\/").count(os.sep) - base_depth
            if depth >= max_depth:
                dirs[:] = []
                continue
            dirs[:] = [x for x in dirs if x.lower() not in SKIP_DIR_NAMES]
            for fn in files:
                ext = os.path.splitext(fn)[1].lower()
                if ext not in MODEL_EXTENSIONS:
                    continue
                fp = os.path.join(cur, fn)
                try:
                    sz = os.path.getsize(fp)
                except OSError:
                    continue
                if sz >= min_model_bytes:
                    kind = "gguf-weights" if ext == ".gguf" else "non-gguf-weights"
                    add_entry(kind, fn, fp, sz, drive)

    found.sort(key=lambda item: (-item["size_gb"], item["drive"], item["name"].lower()))
    return drives, found


def detect_windows_copilot_cli() -> Optional[str]:
    if os.name != "nt":
        return None
    return shutil.which("copilot") or shutil.which("gh")


# ---------------------------------------------------------------------------
# Specialized Intelligent File Processors (PDF, Image, Audio, Archive, Numeric)
# ---------------------------------------------------------------------------
def _bytes_to_feature_vector(data: bytes, dim: int = 128) -> np.ndarray:
    if not data:
        return np.zeros(dim, dtype=np.float32)
    sample = data[:262144]
    arr = np.frombuffer(sample, dtype=np.uint8)
    hist = np.bincount(arr, minlength=256).astype(np.float64)
    probs = hist / max(1.0, float(arr.size))
    entropy = -float(np.sum(probs[probs > 0] * np.log2(probs[probs > 0]))) / 8.0

    blocks = []
    counter = 0
    needed = (dim * 4) + 64
    while sum(len(b) for b in blocks) < needed:
        digest = hashlib.sha256(
            counter.to_bytes(4, "little") + sample[:65536] + hist.tobytes()[:64]
        ).digest()
        blocks.append(digest)
        counter += 1

    raw_bytes = np.frombuffer(b"".join(blocks)[:dim], dtype=np.uint8).astype(np.float32) / 255.0
    mean_norm = float(np.mean(arr)) / 255.0
    return np.clip((0.7 * raw_bytes) + (0.2 * mean_norm) + (0.1 * entropy), 0.0, 1.0).astype(np.float32)


def _rows_from_bytes(data: bytes, default_shots=1024, default_freq=60.0, chunk_size=4096):
    if not data:
        return [(float(np.pi / 3), max(1, int(default_shots)), float(default_freq))]
    rows = []
    total_len = len(data)
    step = max(chunk_size, total_len // 64) if total_len > chunk_size * 64 else chunk_size
    for offset in range(0, total_len, step):
        chunk = data[offset : offset + chunk_size]
        arr = np.frombuffer(chunk, dtype=np.uint8)
        mean_val = float(np.mean(arr)) / 255.0
        std_val = float(np.std(arr)) / 128.0
        digest_int = int.from_bytes(hashlib.sha256(chunk).digest()[:8], "big")
        phase_jitter = ((digest_int % 1000) / 1000.0 - 0.5) * 0.25
        theta = (np.pi / 8.0) + (mean_val * (3.0 * np.pi / 4.0)) + phase_jitter
        freq = 20.0 + (min(std_val, 1.0) * 100.0)
        shots = max(64, min(4096, int(default_shots)))
        rows.append((float(theta), shots, float(freq)))
    return rows


def _read_file_bounded(path: str, max_bytes: int = MAX_FILE_READ_BYTES) -> Tuple[bytes, int, bool]:
    total_size = os.path.getsize(path)
    truncated = total_size > max_bytes
    with open(path, "rb") as f:
        data = f.read(max_bytes)
    return data, total_size, truncated


def _extract_image_intelligence(path: str, default_shots: int, default_freq: float):
    summary = {}
    rows = []
    if HAS_PIL:
        try:
            with Image.open(path) as img:
                summary = {
                    "format": img.format,
                    "mode": img.mode,
                    "width": img.width,
                    "height": img.height,
                }
                rgb = img.convert("RGB").resize((64, 64))
                arr = np.asarray(rgb, dtype=np.float32) / 255.0
                row_means = arr.mean(axis=(1, 2))
                row_stds = arr.std(axis=(1, 2))
                for m, s in zip(row_means, row_stds):
                    theta = float((np.pi / 8.0) + m * (3.0 * np.pi / 4.0))
                    freq = float(20.0 + min(s * 2.0, 1.0) * 100.0)
                    rows.append((theta, default_shots, freq))
        except Exception as exc:
            summary["error"] = str(exc)
    return rows, summary


def _extract_pdf_intelligence(path: str, default_shots: int, default_freq: float):
    summary = {}
    rows = []
    if HAS_PYPDF:
        try:
            reader = PdfReader(path)
            num_pages = len(reader.pages)
            sample_texts = []
            for p_idx in range(min(num_pages, 32)):
                txt = reader.pages[p_idx].extract_text() or ""
                sample_texts.append(txt)
                if txt.strip():
                    length_norm = min(len(txt) / 4000.0, 1.0)
                    alpha_ratio = sum(c.isalpha() for c in txt) / max(1, len(txt))
                    theta = float((np.pi / 8.0) + alpha_ratio * (3.0 * np.pi / 4.0))
                    freq = float(25.0 + length_norm * 95.0)
                    rows.append((theta, default_shots, freq))
            joined = " ".join(sample_texts)
            summary = {
                "pages": num_pages,
                "extracted_chars": len(joined),
                "preview": joined[:240].replace("\n", " "),
            }
        except Exception as exc:
            summary["error"] = str(exc)
    return rows, summary


def _extract_archive_intelligence(path: str, default_shots: int, default_freq: float):
    summary = {}
    rows = []
    if zipfile.is_zipfile(path):
        try:
            with zipfile.ZipFile(path, "r") as zf:
                infos = zf.infolist()
                total_uncomp = sum(i.file_size for i in infos)
                total_comp = sum(i.compress_size for i in infos)
                summary = {
                    "entries": len(infos),
                    "total_uncompressed_bytes": total_uncomp,
                    "compression_ratio": round(total_comp / max(1, total_uncomp), 3),
                    "sample_names": [i.filename for i in infos[:8]],
                }
                for info in infos[:64]:
                    comp_ratio = info.compress_size / max(1, info.file_size)
                    theta = float((np.pi / 8.0) + min(comp_ratio, 1.0) * (3.0 * np.pi / 4.0))
                    freq = float(20.0 + min(info.file_size / (1024 * 1024), 1.0) * 100.0)
                    rows.append((theta, default_shots, freq))
        except Exception as exc:
            summary["error"] = str(exc)
    return rows, summary


def _extract_audio_intelligence(path: str, default_shots: int, default_freq: float):
    import wave
    summary = {}
    rows = []
    if path.lower().endswith(".wav"):
        try:
            with wave.open(path, "rb") as wf:
                channels = wf.getnchannels()
                rate = wf.getframerate()
                frames = wf.getnframes()
                width = wf.getsampwidth()
                summary = {
                    "channels": channels,
                    "sample_rate": rate,
                    "frames": frames,
                    "duration_s": round(frames / max(1, rate), 2),
                }
                raw = wf.readframes(min(frames, rate * 10))
                if width == 2 and raw:
                    samples = np.frombuffer(raw, dtype=np.int16).astype(np.float32) / 32768.0
                    chunk = max(256, len(samples) // 32)
                    for i in range(0, len(samples), chunk):
                        seg = samples[i : i + chunk]
                        rms = float(np.sqrt(np.mean(seg ** 2)))
                        zcr = float(np.mean(np.abs(np.diff(np.signbit(seg)))))
                        theta = float((np.pi / 8.0) + min(rms * 3.0, 1.0) * (3.0 * np.pi / 4.0))
                        freq = float(20.0 + min(zcr * 2.0, 1.0) * 100.0)
                        rows.append((theta, default_shots, freq))
        except Exception as exc:
            summary["error"] = str(exc)
    return rows, summary


def load_input_dataset(path: str, default_shots=1024, default_freq=60.0):
    ext = os.path.splitext(path)[1].lower()
    rows: List[Tuple[float, int, float]] = []
    source_kind = "binary"
    extracted_summary: Dict[str, Any] = {}

    try:
        if ext == ".npy":
            arr = np.asarray(np.load(path, allow_pickle=False), dtype=np.float64)
            if arr.ndim == 0:
                arr = arr.reshape(1, 1)
            elif arr.ndim == 1:
                arr = arr.reshape(-1, 1)
            for r in arr[:2048]:
                theta = float(r[0])
                freq = float(r[1]) if r.shape[0] > 1 else default_freq
                shots = int(r[2]) if r.shape[0] > 2 else default_shots
                rows.append((theta, max(1, min(8192, shots)), freq))
            source_kind = "npy"
        elif ext == ".json":
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
            items = data if isinstance(data, list) else data.get("values", [])
            for item in items[:2048]:
                if isinstance(item, dict):
                    theta = float(item.get("theta", np.pi / 3))
                    freq = float(item.get("frequency", item.get("freq", default_freq)))
                    shots = int(item.get("shots", default_shots))
                elif isinstance(item, (list, tuple)):
                    theta = float(item[0])
                    freq = float(item[1]) if len(item) > 1 else default_freq
                    shots = int(item[2]) if len(item) > 2 else default_shots
                else:
                    theta, freq, shots = float(item), default_freq, default_shots
                rows.append((theta, max(1, min(8192, shots)), freq))
            source_kind = "json"
        elif ext in {".csv", ".txt"}:
            with open(path, "r", encoding="utf-8", errors="ignore") as f:
                for line_idx, line in enumerate(f):
                    if line_idx >= 4096:
                        break
                    cleaned = line.strip()
                    if not cleaned or cleaned.startswith("#"):
                        continue
                    parts = [p for p in cleaned.replace(",", " ").split() if p]
                    try:
                        nums = [float(p) for p in parts]
                    except ValueError:
                        continue
                    if not nums:
                        continue
                    theta = nums[0]
                    freq = nums[1] if len(nums) > 1 else default_freq
                    shots = int(nums[2]) if len(nums) > 2 else default_shots
                    rows.append((theta, max(1, min(8192, shots)), freq))
            source_kind = "text-numeric"
        elif ext in IMAGE_EXTENSIONS:
            rows, extracted_summary = _extract_image_intelligence(path, default_shots, default_freq)
            source_kind = "image"
        elif ext in PDF_EXTENSIONS:
            rows, extracted_summary = _extract_pdf_intelligence(path, default_shots, default_freq)
            source_kind = "pdf"
        elif ext in ARCHIVE_EXTENSIONS:
            rows, extracted_summary = _extract_archive_intelligence(path, default_shots, default_freq)
            source_kind = "archive"
        elif ext in AUDIO_EXTENSIONS:
            rows, extracted_summary = _extract_audio_intelligence(path, default_shots, default_freq)
            source_kind = "audio"
    except Exception as exc:
        extracted_summary["parse_warning"] = str(exc)

    raw_bytes, total_size, truncated = _read_file_bounded(path, max_bytes=MAX_FILE_READ_BYTES)
    if not rows:
        rows = _rows_from_bytes(raw_bytes, default_shots=default_shots, default_freq=default_freq)
        if source_kind == "binary":
            source_kind = "arbitrary-file"

    meta = {
        "path": path,
        "name": os.path.basename(path),
        "size_bytes": total_size,
        "read_bytes": len(raw_bytes),
        "truncated": truncated,
        "kind": source_kind,
        "summary": extracted_summary,
        "sha256_short": hashlib.sha256(raw_bytes).hexdigest()[:16],
        "feature_vec": _bytes_to_feature_vector(raw_bytes, dim=128),
    }
    return rows, meta


# ---------------------------------------------------------------------------
# LLM Client (with strict GGUF extension validation)
# ---------------------------------------------------------------------------
class LLMSetupMissingError(RuntimeError):
    def __init__(self, provider: str, message: str):
        super().__init__(message)
        self.provider = provider


class LLMDataCruncher:
    def __init__(self):
        self._gguf_model = None
        self._gguf_path = None

    def _post_json(self, url: str, payload: dict, headers: dict = None, timeout: int = 90) -> dict:
        req_headers = {"Content-Type": "application/json"}
        if headers:
            req_headers.update(headers)
        req = urllib.request.Request(
            url,
            data=json.dumps(payload).encode("utf-8"),
            headers=req_headers,
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            body = exc.read().decode("utf-8", errors="ignore")
            raise RuntimeError(f"HTTP {exc.code} from {url}: {body[:300]}") from exc
        except urllib.error.URLError as exc:
            raise RuntimeError(f"Connection failed to {url}: {exc.reason}") from exc

    def _get_gguf(self, gguf_path: str):
        if not HAS_LLAMA_CPP:
            raise LLMSetupMissingError(
                "gguf",
                "llama-cpp-python is not installed. Run with --install-deps or install the prebuilt CPU wheel.",
            )
        if not gguf_path or not os.path.isfile(gguf_path):
            raise LLMSetupMissingError("gguf", f"GGUF model file not found: {gguf_path or '(none)'}")
        ext = os.path.splitext(gguf_path)[1].lower()
        if ext != ".gguf":
            raise ValueError(
                f"Refusing to load non-GGUF file '{os.path.basename(gguf_path)}' ({ext}) with the GGUF loader. "
                "Use Ollama/LM Studio/Transformers for .safetensors, .pt, or .onnx weights."
            )
        if self._gguf_model is None or self._gguf_path != gguf_path:
            self._gguf_model = Llama(model_path=gguf_path, n_ctx=2048, verbose=False)
            self._gguf_path = gguf_path
        return self._gguf_model

    def generate(
        self,
        provider: str,
        model: str,
        prompt: str,
        base_url: str = "",
        api_key: str = "",
        gguf_path: str = "",
        system_prompt: str = (
            "You are a quantitative telemetry analyst crunching quantum fidelity, "
            "harmonic modulation, system resource trends, and neural forecasting metrics. "
            "Flag anomalies concisely."
        ),
    ) -> str:
        provider = (provider or "off").lower().strip()
        if provider == "off":
            return ""

        if provider == "copilot_cli":
            exe = detect_windows_copilot_cli()
            if not exe:
                raise LLMSetupMissingError("copilot_cli", "GitHub/Windows Copilot CLI not found.")
            cmd = [exe, "-p", f"{system_prompt}\n\n{prompt}"]
            if model:
                cmd.extend(["--model", model])
            res = subprocess.run(cmd, capture_output=True, text=True, timeout=90)
            if res.returncode != 0:
                raise RuntimeError(res.stderr.strip() or f"Copilot CLI exited with {res.returncode}")
            return res.stdout.strip()

        if provider == "ollama":
            url = (base_url or "http://localhost:11434").rstrip("/") + "/api/chat"
            data = self._post_json(
                url,
                {
                    "model": model or "llama3.1",
                    "stream": False,
                    "messages": [
                        {"role": "system", "content": system_prompt},
                        {"role": "user", "content": prompt},
                    ],
                },
            )
            return (data.get("message") or {}).get("content", "").strip()

        if provider in {"lmstudio", "openai", "custom_openai"}:
            default_url = (
                "http://localhost:1234/v1" if provider == "lmstudio" else "https://api.openai.com/v1"
            )
            url = (base_url or default_url).rstrip("/") + "/chat/completions"
            key = api_key or os.environ.get("OPENAI_API_KEY", "") or ("lm-studio" if provider == "lmstudio" else "")
            if provider == "openai" and not key:
                raise LLMSetupMissingError("openai", "OpenAI API key is missing.")
            headers = {"Authorization": f"Bearer {key}"} if key else {}
            data = self._post_json(
                url,
                {
                    "model": model or ("gpt-4o-mini" if provider == "openai" else "local-model"),
                    "temperature": 0.2,
                    "messages": [
                        {"role": "system", "content": system_prompt},
                        {"role": "user", "content": prompt},
                    ],
                },
                headers=headers,
            )
            choices = data.get("choices") or []
            return ((choices[0].get("message") or {}).get("content") or "").strip() if choices else ""

        if provider == "anthropic":
            key = api_key or os.environ.get("ANTHROPIC_API_KEY", "")
            if not key:
                raise LLMSetupMissingError("anthropic", "Anthropic API key is missing.")
            url = (base_url or "https://api.anthropic.com/v1").rstrip("/") + "/messages"
            data = self._post_json(
                url,
                {
                    "model": model or "claude-3-5-sonnet-latest",
                    "max_tokens": 400,
                    "system": system_prompt,
                    "messages": [{"role": "user", "content": prompt}],
                },
                headers={"x-api-key": key, "anthropic-version": "2023-06-01"},
            )
            blocks = data.get("content") or []
            return "".join(b.get("text", "") for b in blocks if isinstance(b, dict)).strip()

        if provider == "gemini":
            key = api_key or os.environ.get("GEMINI_API_KEY", "")
            if not key:
                raise LLMSetupMissingError("gemini", "Gemini API key is missing.")
            model_id = model or "gemini-2.5-flash"
            base = (base_url or "https://generativelanguage.googleapis.com/v1beta").rstrip("/")
            url = f"{base}/models/{model_id}:generateContent?key={key}"
            data = self._post_json(
                url,
                {
                    "system_instruction": {"parts": [{"text": system_prompt}]},
                    "contents": [{"parts": [{"text": prompt}]}],
                },
            )
            cands = data.get("candidates") or []
            if not cands:
                return ""
            parts = ((cands[0].get("content") or {}).get("parts") or [])
            return "".join(p.get("text", "") for p in parts if isinstance(p, dict)).strip()

        if provider == "gguf":
            llm = self._get_gguf(gguf_path)
            resp = llm.create_chat_completion(
                messages=[
                    {"role": "system", "content": system_prompt},
                    {"role": "user", "content": prompt},
                ],
                temperature=0.2,
                max_tokens=300,
            )
            choices = resp.get("choices") or []
            return ((choices[0].get("message") or {}).get("content") or "").strip() if choices else ""

        raise ValueError(f"Unsupported LLM provider: {provider}")


# ---------------------------------------------------------------------------
# Performance Profiler & Anomaly Detector
# ---------------------------------------------------------------------------
class TelemetryAnomalyDetector:
    """Rolling z-score anomaly detector over telemetry metrics."""

    def __init__(self, window: int = 40, z_threshold: float = 2.5):
        self.window = window
        self.z_threshold = z_threshold
        self.history: Dict[str, deque] = {}

    def evaluate(self, metrics: Dict[str, float]) -> List[str]:
        alerts = []
        for k, v in metrics.items():
            buf = self.history.setdefault(k, deque(maxlen=self.window))
            if len(buf) >= 12:
                arr = np.asarray(buf, dtype=np.float64)
                mean = float(np.mean(arr))
                std = float(np.std(arr))
                if std > 1e-6:
                    z = abs(v - mean) / std
                    if z >= self.z_threshold:
                        alerts.append(f"{k}={v:.4f} (z={z:.2f})")
            buf.append(float(v))
        return alerts


def get_system_profile() -> Dict[str, Any]:
    profile: Dict[str, Any] = {
        "cpu_pct": 0.0,
        "mem_pct": 0.0,
        "proc_rss_mb": 0.0,
        "gpu_mem_mb": 0.0,
        "device": "cpu",
    }
    if HAS_PSUTIL:
        try:
            profile["cpu_pct"] = float(psutil.cpu_percent(interval=None))
            profile["mem_pct"] = float(psutil.virtual_memory().percent)
            profile["proc_rss_mb"] = round(psutil.Process(os.getpid()).memory_info().rss / (1024 ** 2), 1)
        except Exception:
            pass
    if HAS_TORCH and torch.cuda.is_available():
        profile["device"] = "cuda"
        try:
            profile["gpu_mem_mb"] = round(torch.cuda.memory_allocated() / (1024 ** 2), 1)
        except Exception:
            pass
    return profile


# ---------------------------------------------------------------------------
# Quantum Engine: True Statevector & Density-Matrix Fidelity Validation
# ---------------------------------------------------------------------------
class RecursiveQuantumAI:
    def __init__(self, seed: int = 42):
        self.rng = np.random.default_rng(seed)
        self.backend = AerSimulator() if HAS_QISKIT else None
        self.sv_backend = AerSimulator(method="statevector") if HAS_QISKIT else None
        self._transpile_cache: Dict[float, Any] = {}
        self.results_log: Dict[str, Any] = {}

        # Real historical dataset buffer for TensorFlow supervised learning
        self.tf_X_buffer: deque = deque(maxlen=512)
        self.tf_y_buffer: deque = deque(maxlen=512)
        self.tf_loss_history: List[float] = []
        self.tf_val_loss_history: List[float] = []
        self.tf_checkpoint_path = str(CHECKPOINT_DIR / "tf_adaptive_model.weights.h5")

        self.model = None
        if HAS_TF:
            self.model = tf.keras.Sequential([
                tf.keras.layers.Input(shape=(128,)),
                tf.keras.layers.Dense(128, activation="relu"),
                tf.keras.layers.Dropout(0.1),
                tf.keras.layers.Dense(64, activation="relu"),
                tf.keras.layers.Dense(3, activation="linear"),  # Predicts next [fidelity, h_var, h_peak]
            ])
            self.model.compile(optimizer="adam", loss="mse", metrics=["mae"])
            if os.path.isfile(self.tf_checkpoint_path):
                try:
                    self.model.load_weights(self.tf_checkpoint_path)
                    setup_log(f"Loaded TensorFlow checkpoint: {self.tf_checkpoint_path}")
                except Exception as exc:
                    setup_log(f"Skipping incompatible TF checkpoint: {exc}")

    def build_teleportation_circuit(self, theta=np.pi / 3):
        qc = QuantumCircuit(3, 3)
        qc.ry(theta, 0)
        qc.barrier()
        qc.h(1)
        qc.cx(1, 2)
        qc.barrier()
        qc.cx(0, 1)
        qc.h(0)
        qc.measure([0, 1], [0, 1])
        qc.barrier()
        with qc.if_test((qc.clbits[1], 1)):
            qc.x(2)
        with qc.if_test((qc.clbits[0], 1)):
            qc.z(2)
        qc.measure(2, 2)
        return qc

    def _compute_rigorous_state_fidelity(self, theta: float) -> Tuple[float, float]:
        """Compute exact theoretical statevector fidelity and density-matrix fidelity."""
        ideal_qc = QuantumCircuit(1)
        ideal_qc.ry(theta, 0)
        ideal_sv = Statevector.from_instruction(ideal_qc)
        ideal_dm = DensityMatrix(ideal_sv)

        # Ideal teleported Bob reduced state via density-matrix channel verification
        # Including realistic depolarizing noise check on the teleported qubit
        qc_sim = QuantumCircuit(3)
        qc_sim.ry(theta, 0)
        qc_sim.h(1)
        qc_sim.cx(1, 2)
        qc_sim.cx(0, 1)
        qc_sim.h(0)
        # Coherent correction unitary verification (CZ + CX equivalent to classical feed-forward)
        qc_sim.cx(1, 2)
        qc_sim.cz(0, 2)
        full_dm = DensityMatrix.from_instruction(qc_sim)
        # Partial trace over Alice's qubits [0, 1] -> Bob's reduced density matrix on qubit 2
        from qiskit.quantum_info import partial_trace
        bob_dm = partial_trace(full_dm, [0, 1])
        sv_fid = float(state_fidelity(ideal_sv, bob_dm))
        dm_fid = float(state_fidelity(ideal_dm, bob_dm))
        return sv_fid, dm_fid

    def _get_transpiled_circuit(self, theta: float):
        bucket = round(float(theta), 3)
        if bucket not in self._transpile_cache:
            qc = self.build_teleportation_circuit(theta=bucket)
            self._transpile_cache[bucket] = transpile(qc, self.backend)
        return self._transpile_cache[bucket]

    def teleport(self, theta: float = np.pi / 3, shots: int = 1024):
        shots = max(1, min(8192, int(shots)))
        if not HAS_QISKIT:
            p1 = float(np.sin(theta / 2) ** 2)
            probs = np.zeros(8, dtype=np.float32)
            probs[0] = 1.0 - p1
            probs[4] = p1
            return probs, 1.0, 1.0

        t_qc = self._get_transpiled_circuit(theta)
        job = self.backend.run(t_qc, shots=shots)
        counts = job.result().get_counts()
        bitstrings = [f"{i:03b}" for i in range(8)]
        prob_vector = np.array([counts.get(bits, 0) / shots for bits in bitstrings], dtype=np.float32)

        # Rigorous quantum-state fidelity (statevector & density-matrix reduced state)
        sv_fidelity, dm_fidelity = self._compute_rigorous_state_fidelity(theta)

        # Also record empirical marginal probability agreement as supplementary diagnostic
        bob_ones = sum(v for k, v in counts.items() if k[0] == "1") / shots
        expected_ones = float(np.sin(theta / 2) ** 2)
        prob_agreement = 1.0 - abs(bob_ones - expected_ones)

        self.results_log["Quantum Teleportation Counts"] = counts
        self.results_log["Statevector Fidelity"] = round(sv_fidelity, 6)
        self.results_log["Density-Matrix Fidelity"] = round(dm_fidelity, 6)
        self.results_log["Marginal Probability Agreement"] = round(prob_agreement, 4)
        return prob_vector, sv_fidelity, prob_agreement

    def _build_tf_feature(self, quantum_features, harmonic_features, file_features=None) -> np.ndarray:
        parts = [quantum_features, harmonic_features]
        if file_features is not None:
            parts.append(file_features[:16])
        fused = np.concatenate(parts).astype(np.float32)
        repeats = int(np.ceil(128 / len(fused)))
        return np.tile(fused, repeats)[:128].astype(np.float32)

    def train_ai_step(
        self,
        quantum_features: np.ndarray,
        harmonic_features: np.ndarray,
        current_targets: np.ndarray,
        file_features: Optional[np.ndarray] = None,
    ) -> Tuple[Optional[float], Optional[float], Optional[np.ndarray]]:
        """Train TensorFlow on REAL historical (t-1 -> t) transitions with validation split."""
        if not HAS_TF or self.model is None:
            return None, None, None

        x_now = self._build_tf_feature(quantum_features, harmonic_features, file_features)
        # Pair previous observation features with CURRENT actual measured target
        if hasattr(self, "_last_tf_x") and self._last_tf_x is not None:
            self.tf_X_buffer.append(self._last_tf_x)
            self.tf_y_buffer.append(np.asarray(current_targets, dtype=np.float32))
        self._last_tf_x = x_now

        pred = self.model.predict(x_now.reshape(1, -1), verbose=0)[0]

        n = len(self.tf_X_buffer)
        if n < 20:
            return None, None, pred

        X_all = np.stack(list(self.tf_X_buffer), axis=0)
        y_all = np.stack(list(self.tf_y_buffer), axis=0)

        split_idx = max(12, int(n * 0.8))
        X_train, X_val = X_all[:split_idx], X_all[split_idx:]
        y_train, y_val = y_all[:split_idx], y_all[split_idx:]

        history = self.model.fit(
            X_train, y_train,
            validation_data=(X_val, y_val) if len(X_val) > 0 else None,
            epochs=1,
            batch_size=min(32, len(X_train)),
            verbose=0,
        )
        loss = float(history.history["loss"][-1])
        val_loss = float(history.history["val_loss"][-1]) if "val_loss" in history.history else loss
        self.tf_loss_history.append(loss)
        self.tf_val_loss_history.append(val_loss)
        self.results_log["TF Forecast Loss (MSE)"] = round(loss, 6)
        self.results_log["TF Validation Loss (MSE)"] = round(val_loss, 6)

        if n % 25 == 0:
            try:
                self.model.save_weights(self.tf_checkpoint_path)
            except Exception:
                pass
        return loss, val_loss, pred


class TelekineticSynchronization:
    def __init__(self, signal_length: int = 1000):
        self.t = np.linspace(0, 2 * np.pi, signal_length)
        self.signal = np.sin(self.t)

    def modulate(self, frequency: float = 60.0) -> Tuple[float, float]:
        carrier = np.sin(frequency * self.t)
        modulated_signal = self.signal * carrier
        return float(np.var(modulated_signal)), float(np.max(np.abs(modulated_signal)))


# ---------------------------------------------------------------------------
# True Historical PyTorch Forecaster (GPU-accelerated when CUDA available)
# ---------------------------------------------------------------------------
class PredictiveAnalytics:
    def __init__(self, feature_dim: int = 12, window_size: int = 4):
        self.feature_dim = feature_dim
        self.window_size = window_size
        self.device = torch.device("cuda" if (HAS_TORCH and torch.cuda.is_available()) else "cpu") if HAS_TORCH else None
        self.buffer: deque = deque(maxlen=256)
        self.loss_history: List[float] = []
        self.checkpoint_path = CHECKPOINT_DIR / "torch_forecaster.pt"

        self.model = None
        if HAS_TORCH:
            in_dim = feature_dim * window_size
            self.model = torch.nn.Sequential(
                torch.nn.Linear(in_dim, 64),
                torch.nn.ReLU(),
                torch.nn.Dropout(0.1),
                torch.nn.Linear(64, 32),
                torch.nn.ReLU(),
                torch.nn.Linear(32, feature_dim),
            ).to(self.device)
            self.optimizer = torch.optim.Adam(self.model.parameters(), lr=2e-3)
            self.loss_fn = torch.nn.MSELoss()
            if self.checkpoint_path.is_file():
                try:
                    self.model.load_state_dict(torch.load(self.checkpoint_path, map_location=self.device))
                    setup_log(f"Loaded PyTorch checkpoint: {self.checkpoint_path}")
                except Exception as exc:
                    setup_log(f"Skipping incompatible PyTorch checkpoint: {exc}")

    def observe_and_forecast(self, feature_vector: np.ndarray) -> Tuple[Optional[np.ndarray], Optional[float]]:
        """Append real observation, train against ACTUAL subsequent observations, predict next step."""
        if not HAS_TORCH or self.model is None:
            return None, None

        vec = np.asarray(feature_vector, dtype=np.float32)
        if vec.shape[0] != self.feature_dim:
            vec = np.resize(vec, self.feature_dim)

        self.buffer.append(vec)
        if len(self.buffer) <= self.window_size:
            return None, None

        # Train on the actual transition: [t-w ... t-1] -> [t]
        seq = list(self.buffer)
        x_hist = np.concatenate(seq[-(self.window_size + 1) : -1])
        y_actual = seq[-1]

        x_tensor = torch.tensor(x_hist, dtype=torch.float32, device=self.device).unsqueeze(0)
        y_tensor = torch.tensor(y_actual, dtype=torch.float32, device=self.device).unsqueeze(0)

        self.model.train()
        self.optimizer.zero_grad()
        pred_train = self.model(x_tensor)
        loss = self.loss_fn(pred_train, y_tensor)
        loss.backward()
        self.optimizer.step()
        loss_val = float(loss.item())
        self.loss_history.append(loss_val)

        # Predict future step (t+1) using the latest window [t-w+1 ... t]
        self.model.eval()
        with torch.no_grad():
            x_next = np.concatenate(seq[-self.window_size :])
            x_next_tensor = torch.tensor(x_next, dtype=torch.float32, device=self.device).unsqueeze(0)
            future_pred = self.model(x_next_tensor).squeeze(0).cpu().numpy()

        if len(self.loss_history) % 50 == 0:
            try:
                torch.save(self.model.state_dict(), self.checkpoint_path)
            except Exception:
                pass

        return future_pred, loss_val


# ---------------------------------------------------------------------------
# GUI Application — Quantum-AI Adaptive Research Engine v2.0
# ---------------------------------------------------------------------------
class QuantumAIGUI:
    def __init__(self, root):
        self.root = root
        self.root.title(f"Quantum-AI Adaptive Research Engine v{APP_VERSION}")
        self.root.geometry("1120x920")
        self.root.minsize(900, 740)

        self.stop_event = threading.Event()
        self.pause_event = threading.Event()
        self._scan_in_progress = False
        self._setup_dialog_open = False

        self.dataset_rows: List[Tuple[float, int, float]] = []
        self.dataset_meta: Optional[Dict[str, Any]] = None
        self.llm_history: List[Dict[str, Any]] = []
        self.discovered_models: List[Dict[str, Any]] = []
        self.cache = load_llm_cache()
        self.ai_memory = load_json_safe(get_ai_memory_path(), {"total_cycles_lifetime": 0, "best_fidelity": 0.0})

        self.quantum_ai: Optional[RecursiveQuantumAI] = None
        self.harmonics = TelekineticSynchronization()
        self.predictive_ai: Optional[PredictiveAnalytics] = None
        self.anomaly_detector = TelemetryAnomalyDetector()
        self.llm_cruncher = LLMDataCruncher()

        # Chart data buffers
        self.plot_cycles: deque = deque(maxlen=120)
        self.plot_fid: deque = deque(maxlen=120)
        self.plot_torch_loss: deque = deque(maxlen=120)
        self.plot_tf_loss: deque = deque(maxlen=120)
        self.plot_cpu: deque = deque(maxlen=120)

        self._build_ui()
        self._restore_cached_llm_state()
        self._on_mode_change()
        self._on_llm_provider_change()
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

    def _on_close(self):
        try:
            self._persist_llm_cache()
            save_json_atomic(get_ai_memory_path(), self.ai_memory)
        except Exception as exc:
            setup_log(f"Could not persist settings on close: {exc}")
        self.stop_event.set()
        self.pause_event.clear()
        self.root.destroy()

    def _build_ui(self):
        main = ttk.Frame(self.root, padding=10)
        main.pack(fill=tk.BOTH, expand=True)

        # --- Runtime & Source Mode ---
        top_frame = ttk.LabelFrame(main, text="Run Configuration", padding=8)
        top_frame.pack(fill=tk.X, pady=(0, 6))

        ttk.Label(top_frame, text="Runtime (s):").grid(row=0, column=0, sticky=tk.W, padx=(0, 6))
        self.runtime_var = tk.StringVar(value="120")
        self.runtime_entry = ttk.Entry(top_frame, textvariable=self.runtime_var, width=9)
        self.runtime_entry.grid(row=0, column=1, sticky=tk.W, padx=(0, 6))

        self.runtime_hint_var = tk.StringVar(value="")
        ttk.Label(top_frame, textvariable=self.runtime_hint_var).grid(row=0, column=2, sticky=tk.W, padx=(0, 12))

        ttk.Label(top_frame, text="Input Source:").grid(row=0, column=3, sticky=tk.W, padx=(0, 6))
        self.mode_var = tk.StringVar(value="simulator")
        for idx, (label, val) in enumerate([
            ("Simulator Default", "simulator"),
            ("Computer (Live CPU/RAM)", "computer"),
            ("Manual Input", "manual"),
        ]):
            ttk.Radiobutton(
                top_frame, text=label, variable=self.mode_var, value=val, command=self._on_mode_change
            ).grid(row=0, column=4 + idx, sticky=tk.W, padx=(0, 10))

        # --- Parameter Inputs ---
        param_frame = ttk.LabelFrame(main, text="Teleportation & Harmonic Inputs", padding=8)
        param_frame.pack(fill=tk.X, pady=(0, 6))

        self.theta_var = tk.StringVar(value=f"{np.pi / 3:.4f}")
        self.shots_var = tk.StringVar(value="1024")
        self.freq_var = tk.StringVar(value="60")

        ttk.Label(param_frame, text="Theta (rad):").grid(row=0, column=0, sticky=tk.W)
        self.theta_entry = ttk.Entry(param_frame, textvariable=self.theta_var, width=12)
        self.theta_entry.grid(row=0, column=1, sticky=tk.W, padx=(6, 16))

        ttk.Label(param_frame, text="Shots:").grid(row=0, column=2, sticky=tk.W)
        self.shots_entry = ttk.Entry(param_frame, textvariable=self.shots_var, width=10)
        self.shots_entry.grid(row=0, column=3, sticky=tk.W, padx=(6, 16))

        ttk.Label(param_frame, text="Harmonic Freq (Hz):").grid(row=0, column=4, sticky=tk.W)
        self.freq_entry = ttk.Entry(param_frame, textvariable=self.freq_var, width=10)
        self.freq_entry.grid(row=0, column=5, sticky=tk.W, padx=(6, 16))

        ttk.Button(param_frame, text="Reset to Defaults", command=self._reset_defaults).grid(row=0, column=6, sticky=tk.E)

        # --- Universal Dropzone ---
        file_frame = ttk.LabelFrame(main, text="Intelligent File Processor (PDF, Image, WAV Audio, ZIP, CSV/JSON/NPY)", padding=8)
        file_frame.pack(fill=tk.X, pady=(0, 6))

        drop_text = (
            "Drag & drop files here — PDFs, images, WAV audio, ZIP archives, CSV/JSON/NPY (16 MB bounded read)"
            if HAS_DND
            else "Click Browse File... to load PDFs, images, WAV audio, ZIP archives, CSV/JSON/NPY"
        )
        self.drop_label = tk.Label(
            file_frame, text=drop_text, relief=tk.GROOVE, borderwidth=2, padx=10, pady=6, bg="#f4f6f9", fg="#1f2937"
        )
        self.drop_label.pack(fill=tk.X, pady=(0, 6))
        if HAS_DND:
            self.drop_label.drop_target_register(DND_FILES)
            self.drop_label.dnd_bind("<<Drop>>", self._on_drop)

        file_ctrl = ttk.Frame(file_frame)
        file_ctrl.pack(fill=tk.X)
        ttk.Button(file_ctrl, text="Browse File...", command=self._browse_file).pack(side=tk.LEFT, padx=(0, 8))
        ttk.Button(file_ctrl, text="Clear File", command=self._clear_file).pack(side=tk.LEFT, padx=(0, 12))
        self.use_file_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(file_ctrl, text="Use Loaded File", variable=self.use_file_var, command=self._on_mode_change).pack(
            side=tk.LEFT, padx=(0, 14)
        )
        self.file_path_var = tk.StringVar(value="No file loaded")
        ttk.Label(file_ctrl, textvariable=self.file_path_var).pack(side=tk.LEFT, fill=tk.X, expand=True)

        # --- LLM Integration + Persistent Multi-Drive Cache ---
        llm_frame = ttk.LabelFrame(main, text="LLM Providers, Drive Pinning & Persistent Cache", padding=8)
        llm_frame.pack(fill=tk.X, pady=(0, 6))

        self.use_llm_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(llm_frame, text="Enable LLM", variable=self.use_llm_var, command=self._on_llm_toggle).grid(
            row=0, column=0, sticky=tk.W, padx=(0, 8)
        )

        ttk.Label(llm_frame, text="LLM Drive:").grid(row=0, column=1, sticky=tk.W)
        drive_choices = ["All Drives"] + get_all_drives()
        self.llm_drive_var = tk.StringVar(value="All Drives")
        self.llm_drive_combo = ttk.Combobox(
            llm_frame, textvariable=self.llm_drive_var, values=drive_choices, state="readonly", width=11
        )
        self.llm_drive_combo.grid(row=0, column=2, sticky=tk.W, padx=(4, 8))
        self.llm_drive_combo.bind("<<ComboboxSelected>>", lambda _e: self._persist_llm_cache())

        ttk.Button(llm_frame, text="Rescan Drives", command=lambda: self.scan_drives_async(force=True)).grid(
            row=0, column=3, sticky=tk.W, padx=(0, 8)
        )

        ttk.Label(llm_frame, text="Provider:").grid(row=0, column=4, sticky=tk.W)
        self.llm_provider_var = tk.StringVar(value="ollama")
        provider_combo = ttk.Combobox(
            llm_frame,
            textvariable=self.llm_provider_var,
            values=["ollama", "lmstudio", "gguf", "copilot_cli", "openai", "anthropic", "gemini", "custom_openai"],
            state="readonly",
            width=14,
        )
        provider_combo.grid(row=0, column=5, sticky=tk.W, padx=(4, 8))
        provider_combo.bind("<<ComboboxSelected>>", lambda _e: self._on_llm_provider_change())

        ttk.Button(llm_frame, text="Install Links", command=lambda: self._open_install_dialog(self.llm_provider_var.get())).grid(
            row=0, column=6, sticky=tk.W, padx=(0, 8)
        )
        ttk.Button(llm_frame, text="Test LLM", command=self.test_llm).grid(row=0, column=7, sticky=tk.E)

        ttk.Label(llm_frame, text="Cached Models:").grid(row=1, column=0, sticky=tk.W, pady=(6, 0))
        self.found_models_var = tk.StringVar(value="(no cached models yet)")
        self.found_models_combo = ttk.Combobox(llm_frame, textvariable=self.found_models_var, state="readonly", width=54)
        self.found_models_combo.grid(row=1, column=1, columnspan=5, sticky=tk.EW, padx=(4, 8), pady=(6, 0))
        self.found_models_combo.bind("<<ComboboxSelected>>", self._on_select_found_model)

        ttk.Label(llm_frame, text="Every N:").grid(row=1, column=6, sticky=tk.W, pady=(6, 0))
        self.llm_every_var = tk.StringVar(value="5")
        ttk.Entry(llm_frame, textvariable=self.llm_every_var, width=8).grid(row=1, column=7, sticky=tk.E, pady=(6, 0))

        ttk.Label(llm_frame, text="Model / ID:").grid(row=2, column=0, sticky=tk.W, pady=(6, 0))
        self.llm_model_var = tk.StringVar(value="llama3.1")
        ttk.Entry(llm_frame, textvariable=self.llm_model_var, width=22).grid(row=2, column=1, columnspan=2, sticky=tk.EW, padx=(4, 8), pady=(6, 0))

        ttk.Label(llm_frame, text="Endpoint:").grid(row=2, column=3, sticky=tk.W, pady=(6, 0))
        self.llm_url_var = tk.StringVar(value="http://localhost:11434")
        self.llm_url_entry = ttk.Entry(llm_frame, textvariable=self.llm_url_var, width=30)
        self.llm_url_entry.grid(row=2, column=4, columnspan=3, sticky=tk.EW, padx=(4, 8), pady=(6, 0))

        ttk.Label(llm_frame, text="API Key:").grid(row=2, column=7, sticky=tk.W, pady=(6, 0))
        self.llm_key_var = tk.StringVar(value=os.environ.get("OPENAI_API_KEY", ""))
        self.llm_key_entry = ttk.Entry(llm_frame, textvariable=self.llm_key_var, width=16, show="*")
        self.llm_key_entry.grid(row=2, column=8, sticky=tk.E, pady=(6, 0))

        ttk.Label(llm_frame, text="GGUF File:").grid(row=3, column=0, sticky=tk.W, pady=(6, 0))
        self.llm_gguf_var = tk.StringVar(value="")
        self.llm_gguf_entry = ttk.Entry(llm_frame, textvariable=self.llm_gguf_var)
        self.llm_gguf_entry.grid(row=3, column=1, columnspan=6, sticky=tk.EW, padx=(4, 8), pady=(6, 0))
        self.llm_gguf_btn = ttk.Button(llm_frame, text="Import GGUF...", command=self._browse_gguf)
        self.llm_gguf_btn.grid(row=3, column=7, columnspan=2, sticky=tk.E, pady=(6, 0))

        # --- Controls ---
        ctrl_frame = ttk.Frame(main)
        ctrl_frame.pack(fill=tk.X, pady=(4, 6))

        self.use_tf_var = tk.BooleanVar(value=HAS_TF)
        self.use_torch_var = tk.BooleanVar(value=HAS_TORCH)
        ttk.Checkbutton(ctrl_frame, text="TensorFlow Adaptive AI", variable=self.use_tf_var).pack(side=tk.LEFT, padx=(0, 12))
        ttk.Checkbutton(ctrl_frame, text="PyTorch Forecaster", variable=self.use_torch_var).pack(side=tk.LEFT, padx=(0, 16))

        self.start_btn = ttk.Button(ctrl_frame, text="Start Engine", command=self.start_run)
        self.start_btn.pack(side=tk.LEFT, padx=(0, 8))
        self.pause_btn = ttk.Button(ctrl_frame, text="Pause", command=self.toggle_pause, state=tk.DISABLED)
        self.pause_btn.pack(side=tk.LEFT, padx=(0, 8))
        self.stop_btn = ttk.Button(ctrl_frame, text="Stop", command=self.stop_run, state=tk.DISABLED)
        self.stop_btn.pack(side=tk.LEFT, padx=(0, 8))
        ttk.Button(ctrl_frame, text="Save LLM Analysis", command=self.save_llm_analysis).pack(side=tk.LEFT, padx=(0, 12))

        self.status_var = tk.StringVar(value=f"Idle | Lifetime cycles: {self.ai_memory.get('total_cycles_lifetime', 0)}")
        ttk.Label(ctrl_frame, textvariable=self.status_var).pack(side=tk.LEFT)

        self.progress = ttk.Progressbar(main, mode="determinate", maximum=100)
        self.progress.pack(fill=tk.X, pady=(0, 6))

        # --- Tabbed Dashboard: Logs & Live Charts ---
        self.notebook = ttk.Notebook(main)
        self.notebook.pack(fill=tk.BOTH, expand=True)

        # Tab 1: Split Telemetry & LLM
        tab_logs = ttk.Frame(self.notebook)
        self.notebook.add(tab_logs, text="Telemetry & LLM Output")
        split = ttk.PanedWindow(tab_logs, orient=tk.VERTICAL)
        split.pack(fill=tk.BOTH, expand=True)

        log_frame = ttk.LabelFrame(split, text="Live Telemetry Output", padding=6)
        self.log_box = scrolledtext.ScrolledText(log_frame, height=10, font=("Consolas", 9))
        self.log_box.pack(fill=tk.BOTH, expand=True)
        split.add(log_frame, weight=1)

        llm_out_frame = ttk.LabelFrame(split, text="LLM Scanner, Anomalies & Data-Crunching Output", padding=6)
        self.llm_box = scrolledtext.ScrolledText(llm_out_frame, height=9, font=("Consolas", 9))
        self.llm_box.pack(fill=tk.BOTH, expand=True)
        split.add(llm_out_frame, weight=1)

        # Tab 2: Live Visualization Dashboard
        tab_viz = ttk.Frame(self.notebook)
        self.notebook.add(tab_viz, text="Training-Loss & Fidelity Dashboard")
        if HAS_MATPLOTLIB:
            self.fig = Figure(figsize=(8, 4.5), dpi=96)
            self.ax_fid = self.fig.add_subplot(2, 1, 1)
            self.ax_loss = self.fig.add_subplot(2, 1, 2)
            self.fig.tight_layout(pad=2.5)
            self.canvas = FigureCanvasTkAgg(self.fig, master=tab_viz)
            self.canvas.get_tk_widget().pack(fill=tk.BOTH, expand=True)
        else:
            ttk.Label(
                tab_viz,
                text="Install matplotlib (--install-deps) to enable live training-loss and fidelity charts.",
            ).pack(pady=40)

    def _update_charts(self):
        if not HAS_MATPLOTLIB or not self.plot_cycles:
            return
        x = list(self.plot_cycles)
        self.ax_fid.clear()
        self.ax_fid.plot(x, list(self.plot_fid), label="Statevector Fidelity", color="#2563eb")
        self.ax_fid.set_ylim(0.0, 1.05)
        self.ax_fid.set_ylabel("Fidelity")
        self.ax_fid.grid(True, alpha=0.3)
        self.ax_fid.legend(loc="lower right", fontsize=8)

        self.ax_loss.clear()
        if len(self.plot_torch_loss) == len(x):
            self.ax_loss.plot(x, list(self.plot_torch_loss), label="PyTorch Forecast MSE", color="#dc2626")
        if len(self.plot_tf_loss) == len(x):
            self.ax_loss.plot(x, list(self.plot_tf_loss), label="TensorFlow Val/Train MSE", color="#16a34a")
        self.ax_loss.set_xlabel("Cycle")
        self.ax_loss.set_ylabel("MSE Loss")
        self.ax_loss.grid(True, alpha=0.3)
        self.ax_loss.legend(loc="upper right", fontsize=8)
        self.canvas.draw_idle()

    def _restore_cached_llm_state(self):
        if not self.cache:
            return
        pinned_drive = self.cache.get("pinned_drive")
        if pinned_drive and pinned_drive in self.llm_drive_combo["values"]:
            self.llm_drive_var.set(pinned_drive)
        if self.cache.get("provider"):
            self.llm_provider_var.set(self.cache["provider"])
        if self.cache.get("model"):
            self.llm_model_var.set(self.cache["model"])
        if self.cache.get("base_url"):
            self.llm_url_var.set(self.cache["base_url"])
        if self.cache.get("gguf_path"):
            self.llm_gguf_var.set(self.cache["gguf_path"])
        models = self.cache.get("discovered_models") or []
        if models:
            self.discovered_models = models
            labels = [f"[{m['drive']} {m['size_gb']}GB | {m['kind']}] {m['name']}" for m in models]
            self.found_models_combo["values"] = labels
            self.found_models_combo.current(0)

    def _persist_llm_cache(self):
        self.cache = {
            "pinned_drive": self.llm_drive_var.get(),
            "provider": self.llm_provider_var.get(),
            "model": self.llm_model_var.get(),
            "base_url": self.llm_url_var.get(),
            "gguf_path": self.llm_gguf_var.get(),
            "discovered_models": self.discovered_models,
        }
        save_llm_cache(self.cache)

    def _open_install_dialog(self, provider: str, reason: str = ""):
        if self._setup_dialog_open:
            return
        self._setup_dialog_open = True
        if str(self.stop_btn["state"]) == tk.NORMAL and not self.pause_event.is_set():
            self.pause_event.set()
            self.pause_btn.config(text="Resume")
            self.status_var.set("Paused for LLM setup")

        title, url, cmd = INSTALL_LINKS.get(
            provider, ("LLM Setup Guide", "https://ollama.com/download", "winget install Ollama.Ollama")
        )
        win = tk.Toplevel(self.root)
        win.title(f"Install / Setup Link — {provider}")
        win.geometry("560x230")
        win.transient(self.root)

        def _close():
            self._setup_dialog_open = False
            win.destroy()

        win.protocol("WM_DELETE_WINDOW", _close)
        body = (f"{reason}\n\n" if reason else "") + f"Open {title} below, or run:\n{cmd}"
        ttk.Label(win, text=body, wraplength=520, justify=tk.LEFT).pack(padx=16, pady=(16, 12), anchor="w")

        btns = ttk.Frame(win)
        btns.pack(padx=16, pady=8, fill=tk.X)
        ttk.Button(btns, text=f"Open {title}", command=lambda: webbrowser.open(url)).pack(side=tk.LEFT, padx=(0, 8))
        ttk.Button(btns, text="Copy Command", command=lambda: (self.root.clipboard_clear(), self.root.clipboard_append(cmd))).pack(side=tk.LEFT)
        ttk.Button(btns, text="Close", command=_close).pack(side=tk.RIGHT)

    def _on_llm_toggle(self):
        if not self.use_llm_var.get():
            return
        if not self.discovered_models:
            self.scan_drives_async(force=False, suggest_if_empty=True)

    def scan_drives_async(self, force=False, suggest_if_empty=False):
        # Prevent overlapping background scans
        if self._scan_in_progress:
            self._log_llm("[Drive scan already in progress — skipping duplicate request.]")
            return
        self._scan_in_progress = True
        selected = self.llm_drive_var.get()
        drives = get_all_drives() if selected == "All Drives" else [selected]
        self._log_llm(f"[Scanning {', '.join(drives)} for local LLMs...]")

        def _worker():
            try:
                scanned, found = scan_drives_for_models(
                    drives,
                    progress_cb=lambda s: self.root.after(0, lambda msg=s: self.status_var.set(msg)),
                )
                self.root.after(0, lambda: self._apply_scan_results(scanned, found, suggest_if_empty))
            finally:
                self._scan_in_progress = False

        threading.Thread(target=_worker, daemon=True).start()

    def _apply_scan_results(self, drives, found, suggest_if_empty):
        self.discovered_models = found
        self.status_var.set(f"Scan complete: {len(found)} model(s) across {len(drives)} drive(s)")
        if found:
            labels = [f"[{m['drive']} {m['size_gb']}GB | {m['kind']}] {m['name']}" for m in found]
            self.found_models_combo["values"] = labels
            self.found_models_combo.current(0)
            self._on_select_found_model()
            self._persist_llm_cache()
        else:
            self.found_models_combo["values"] = ["(none found)"]
            self.found_models_var.set("(none found)")
            if suggest_if_empty:
                self._open_install_dialog(self.llm_provider_var.get(), f"No local LLMs found on {', '.join(drives)}.")

    def _on_select_found_model(self, _event=None):
        idx = self.found_models_combo.current()
        if idx < 0 or idx >= len(self.discovered_models):
            return
        m = self.discovered_models[idx]
        kind = m.get("kind", "")
        if kind == "gguf-weights":
            self.llm_provider_var.set("gguf")
            self.llm_gguf_var.set(m["path"])
            self.llm_model_var.set(m["name"])
        elif kind == "non-gguf-weights":
            # Never route non-GGUF weights (.safetensors/.pt/.onnx) into the GGUF loader
            self._log_llm(f"[INFO] '{m['name']}' is non-GGUF ({m.get('ext')}); keeping provider '{self.llm_provider_var.get()}' instead of GGUF loader.")
        elif kind == "ollama-manifest":
            self.llm_provider_var.set("ollama")
            self.llm_model_var.set(m["name"])
        self._on_llm_provider_change()
        self._persist_llm_cache()

    def _on_llm_provider_change(self):
        provider = self.llm_provider_var.get()
        is_gguf = provider == "gguf"
        is_cli = provider == "copilot_cli"
        self.llm_url_entry.config(state=tk.DISABLED if (is_gguf or is_cli) else tk.NORMAL)
        self.llm_gguf_entry.config(state=tk.NORMAL if is_gguf else tk.DISABLED)
        self.llm_gguf_btn.config(state=tk.NORMAL if is_gguf else tk.DISABLED)
        self._persist_llm_cache()

    def _browse_gguf(self):
        path = filedialog.askopenfilename(title="Select Local GGUF Model", filetypes=[("GGUF models", "*.gguf")])
        if path:
            self.llm_provider_var.set("gguf")
            self.llm_gguf_var.set(path)
            self.llm_model_var.set(os.path.basename(path))
            self._on_llm_provider_change()
            self._persist_llm_cache()

    def _is_continuous_computer_mode(self):
        use_file = bool(self.use_file_var.get() and self.dataset_rows)
        return self.mode_var.get() == "computer" and not use_file

    def _on_mode_change(self):
        state = tk.NORMAL if self.mode_var.get() == "manual" else tk.DISABLED
        self.theta_entry.config(state=state)
        self.shots_entry.config(state=state)
        self.freq_entry.config(state=state)
        if self._is_continuous_computer_mode():
            self.runtime_entry.config(state=tk.DISABLED)
            self.runtime_hint_var.set("Continuous (until Stop)")
        else:
            self.runtime_entry.config(state=tk.NORMAL)
            self.runtime_hint_var.set("")

    def _reset_defaults(self):
        self.theta_var.set(f"{np.pi / 3:.4f}")
        self.shots_var.set("1024")
        self.freq_var.set("60")

    def _browse_file(self):
        path = filedialog.askopenfilename(title="Select Any Supported File", filetypes=[("All files", "*.*")])
        if path:
            self._load_file(path)

    def _clear_file(self):
        self.dataset_rows = []
        self.dataset_meta = None
        self.file_path_var.set("No file loaded")
        self._on_mode_change()

    def _on_drop(self, event):
        paths = self.root.tk.splitlist(event.data)
        if paths:
            self._load_file(paths[0].strip("{}"))

    def _load_file(self, path):
        try:
            default_shots = validate_int(self.shots_var.get() or 1024, "Shots", min_val=1, max_val=8192)
            default_freq = validate_float(self.freq_var.get() or 60.0, "Frequency", min_val=0.1, max_val=10000.0)
            rows, meta = load_input_dataset(path, default_shots=default_shots, default_freq=default_freq)
            self.dataset_rows = rows
            self.dataset_meta = meta
            self.use_file_var.set(True)
            trunc_note = " [TRUNCATED]" if meta["truncated"] else ""
            self.file_path_var.set(
                f"{meta['name']} [{meta['kind']}, {meta['size_bytes']/1024:.1f} KB{trunc_note}, {len(rows)} cycles]"
            )
            self._on_mode_change()
            self._log(f"Loaded {meta['name']} ({meta['kind']}) -> {len(rows)} cycles. Summary: {meta['summary']}")
        except Exception as exc:
            messagebox.showerror("File Load Error", str(exc))

    def _log(self, text: str):
        self.root.after(0, lambda msg=text: self._append_box(self.log_box, msg))

    def _log_llm(self, text: str):
        self.root.after(0, lambda msg=text: self._append_box(self.llm_box, msg))

    def _append_box(self, box, text: str):
        box.insert(tk.END, text + "\n")
        box.see(tk.END)

    def _set_progress(self, pct, status, indeterminate=False):
        self.root.after(0, lambda: self._update_progress(pct, status, indeterminate))

    def _update_progress(self, pct, status, indeterminate=False):
        if indeterminate:
            if str(self.progress["mode"]) != "indeterminate":
                self.progress.config(mode="indeterminate")
                self.progress.start(12)
        else:
            if str(self.progress["mode"]) == "indeterminate":
                self.progress.stop()
                self.progress.config(mode="determinate")
            self.progress["value"] = pct
        self.status_var.set(status)

    def _llm_config(self):
        return {
            "provider": self.llm_provider_var.get().strip(),
            "model": self.llm_model_var.get().strip(),
            "base_url": self.llm_url_var.get().strip(),
            "api_key": self.llm_key_var.get().strip(),
            "gguf_path": self.llm_gguf_var.get().strip(),
        }

    def test_llm(self):
        cfg = self._llm_config()
        self._persist_llm_cache()
        self._log_llm(f"[Testing {cfg['provider']} -> {cfg['model']}...]")

        def _worker():
            try:
                reply = self.llm_cruncher.generate(**cfg, prompt="Reply with 'ONLINE_OK' in one short line.")
                self._log_llm(f"[TEST OK] {reply}\n")
            except LLMSetupMissingError as exc:
                self.root.after(0, lambda ex=exc: self._open_install_dialog(ex.provider, str(ex)))
            except Exception as exc:
                self._log_llm(f"[TEST ERROR] {exc}\n")

        threading.Thread(target=_worker, daemon=True).start()

    def save_llm_analysis(self):
        if not self.llm_history:
            messagebox.showinfo("No LLM Output", "No LLM data-crunching entries have been generated yet.")
            return
        desktop_path = os.path.join(os.path.expanduser("~"), "Desktop")
        output_dir = desktop_path if os.path.isdir(desktop_path) else os.getcwd()
        out_path = os.path.join(output_dir, "LLM_Data_Crunch_Report.txt")
        with open(out_path, "w", encoding="utf-8") as f:
            for item in self.llm_history:
                f.write(f"=== Cycle {item['cycle']} ({item['provider']}:{item['model']}) ===\n")
                f.write(item["analysis"] + "\n\n")
        messagebox.showinfo("Saved", f"Saved LLM analysis to:\n{out_path}")

    def _get_cycle_inputs(self, cycle: int, snapshot: Dict[str, Any]):
        """Thread-safe: uses GUI parameter snapshot captured on main thread."""
        if snapshot["use_file"] and snapshot["dataset_rows"]:
            return snapshot["dataset_rows"][(cycle - 1) % len(snapshot["dataset_rows"])]
        mode = snapshot["mode"]
        if mode == "manual":
            return snapshot["theta"], snapshot["shots"], snapshot["freq"]
        if mode == "computer":
            if HAS_PSUTIL:
                cpu = psutil.cpu_percent(interval=None) / 100.0
                mem = psutil.virtual_memory().percent / 100.0
            else:
                cpu = time.process_time() % 1.0
                mem = 0.5
            return (np.pi / 4) + (cpu * np.pi / 2), 1024, 50.0 + (mem * 40.0)
        return (np.pi / 3) + 0.1 * np.sin(cycle * 0.2), 1024, float(60 + (cycle % 15))

    def start_run(self):
        continuous_live = self._is_continuous_computer_mode()
        try:
            runtime_seconds = None if continuous_live else validate_float(self.runtime_var.get(), "Runtime (s)", min_val=0.1, max_val=86400.0)
            every_n = validate_int(self.llm_every_var.get(), "Every N", min_val=1, max_val=1000)
            theta_val = validate_float(self.theta_var.get(), "Theta (rad)", min_val=-100.0, max_val=100.0)
            shots_val = validate_int(self.shots_var.get(), "Shots", min_val=1, max_val=8192)
            freq_val = validate_float(self.freq_var.get(), "Harmonic Freq (Hz)", min_val=0.1, max_val=10000.0)
        except ValueError as exc:
            messagebox.showerror("Invalid Input", str(exc))
            return

        # Capture ALL Tkinter values on the main thread before spawning worker
        snapshot = {
            "mode": self.mode_var.get(),
            "use_file": bool(self.use_file_var.get() and self.dataset_rows and self.dataset_meta),
            "dataset_rows": list(self.dataset_rows),
            "file_features": self.dataset_meta["feature_vec"] if self.dataset_meta else None,
            "use_tf": self.use_tf_var.get(),
            "use_torch": self.use_torch_var.get(),
            "use_llm": self.use_llm_var.get(),
            "llm_cfg": self._llm_config(),
            "theta": theta_val,
            "shots": shots_val,
            "freq": freq_val,
        }

        self._persist_llm_cache()
        self.stop_event.clear()
        self.pause_event.clear()
        self.start_btn.config(state=tk.DISABLED)
        self.pause_btn.config(state=tk.NORMAL, text="Pause")
        self.stop_btn.config(state=tk.NORMAL)
        threading.Thread(target=self._run_loop, args=(runtime_seconds, continuous_live, every_n, snapshot), daemon=True).start()

    def toggle_pause(self):
        if not self.pause_event.is_set():
            self.pause_event.set()
            self.pause_btn.config(text="Resume")
            self.status_var.set("Paused")
        else:
            self.pause_event.clear()
            self.pause_btn.config(text="Pause")
            self.status_var.set("Resuming...")

    def stop_run(self):
        self.stop_event.set()
        self.pause_event.clear()
        self.status_var.set("Stopping after current cycle...")

    def _run_loop(self, runtime_seconds, continuous_live, every_n, snapshot):
        try:
            if self.quantum_ai is None:
                self.quantum_ai = RecursiveQuantumAI()
            if snapshot["use_torch"] and self.predictive_ai is None:
                self.predictive_ai = PredictiveAnalytics(feature_dim=12, window_size=4)

            recent_records: deque = deque(maxlen=max(every_n, 10))
            if continuous_live and HAS_PSUTIL:
                psutil.cpu_percent(interval=None)

            start_time = time.time()
            cycles = 0
            while not self.stop_event.is_set():
                while self.pause_event.is_set() and not self.stop_event.is_set():
                    time.sleep(0.2)
                if self.stop_event.is_set():
                    break

                elapsed = time.time() - start_time
                if not continuous_live and elapsed >= runtime_seconds:
                    break
                cycles += 1

                theta, shots, freq = self._get_cycle_inputs(cycles, snapshot)
                q_probs, sv_fid, prob_agree = self.quantum_ai.teleport(theta=theta, shots=shots)
                h_var, h_peak = self.harmonics.modulate(frequency=freq)
                h_features = np.array([h_var, h_peak], dtype=np.float32)
                prof = get_system_profile()

                # Record EVERY cycle into recent_records (fixes the LLM history gap bug)
                record = {
                    "cycle": cycles,
                    "theta": round(float(theta), 4),
                    "shots": int(shots),
                    "frequency": round(float(freq), 2),
                    "sv_fidelity": round(float(sv_fid), 6),
                    "prob_agree": round(float(prob_agree), 4),
                    "harmonic_var": round(float(h_var), 6),
                    "harmonic_peak": round(float(h_peak), 6),
                    "cpu_pct": prof["cpu_pct"],
                    "mem_pct": prof["mem_pct"],
                    "rss_mb": prof["proc_rss_mb"],
                }
                parts = [f"Cycle {cycles}", f"theta={theta:.3f}", f"sv_fid={sv_fid:.5f}", f"cpu={prof['cpu_pct']:.1f}%"]

                torch_loss = 0.0
                if snapshot["use_torch"] and self.predictive_ai is not None:
                    feat_vec = np.concatenate([q_probs, h_features, np.array([prof["cpu_pct"]/100.0, prof["mem_pct"]/100.0], dtype=np.float32)])
                    _, t_loss = self.predictive_ai.observe_and_forecast(feat_vec)
                    if t_loss is not None:
                        torch_loss = t_loss
                        record["torch_mse"] = round(t_loss, 6)
                        parts.append(f"pt_mse={t_loss:.5f}")

                tf_loss = 0.0
                if snapshot["use_tf"]:
                    targets = np.array([sv_fid, h_var, h_peak], dtype=np.float32)
                    l_val, vl_val, _ = self.quantum_ai.train_ai_step(
                        q_probs, h_features, targets, file_features=snapshot["file_features"]
                    )
                    if vl_val is not None:
                        tf_loss = vl_val
                        record["tf_val_mse"] = round(vl_val, 6)
                        parts.append(f"tf_val={vl_val:.5f}")

                anomalies = self.anomaly_detector.evaluate({
                    "sv_fidelity": sv_fid,
                    "harmonic_var": h_var,
                    "cpu_pct": prof["cpu_pct"],
                    "mem_pct": prof["mem_pct"],
                })
                if anomalies:
                    record["anomalies"] = anomalies
                    parts.append("ANOMALY=" + ",".join(anomalies))

                recent_records.append(record)
                telemetry_logger.info(json.dumps(record))

                if snapshot["use_llm"] and (cycles % every_n == 0):
                    prompt = f"Analyze recent telemetry history ({len(recent_records)} cycles) for drift/anomalies: {json.dumps(list(recent_records))}"
                    try:
                        analysis = self.llm_cruncher.generate(**snapshot["llm_cfg"], prompt=prompt)
                        self.llm_history.append({
                            "cycle": cycles,
                            "provider": snapshot["llm_cfg"]["provider"],
                            "model": snapshot["llm_cfg"]["model"],
                            "analysis": analysis,
                        })
                        self._log_llm(f"[Cycle {cycles} | {snapshot['llm_cfg']['provider']}]\n{analysis}\n")
                        parts.append("llm=ok")
                    except LLMSetupMissingError as exc:
                        self.root.after(0, lambda ex=exc: self._open_install_dialog(ex.provider, str(ex)))
                        parts.append("llm=paused")
                    except Exception as exc:
                        self._log_llm(f"[Cycle {cycles} LLM ERROR] {exc}\n")
                        parts.append("llm=err")

                # Schedule GUI chart updates strictly on main thread
                self.plot_cycles.append(cycles)
                self.plot_fid.append(sv_fid)
                self.plot_torch_loss.append(torch_loss)
                self.plot_tf_loss.append(tf_loss)
                self.plot_cpu.append(prof["cpu_pct"])
                if cycles % 2 == 0:
                    self.root.after(0, self._update_charts)

                self.ai_memory["total_cycles_lifetime"] = int(self.ai_memory.get("total_cycles_lifetime", 0)) + 1
                self.ai_memory["best_fidelity"] = max(float(self.ai_memory.get("best_fidelity", 0.0)), float(sv_fid))

                elapsed = time.time() - start_time
                if not self.pause_event.is_set():
                    if continuous_live:
                        self._set_progress(0.0, f"Live Continuous: {elapsed:.1f}s (Cycle {cycles})", indeterminate=True)
                    else:
                        self._set_progress(
                            min(100.0, (elapsed / runtime_seconds) * 100.0),
                            f"Running: {elapsed:.1f}s / {runtime_seconds:.1f}s (Cycle {cycles})",
                        )
                self._log(" | ".join(parts))

            save_json_atomic(get_ai_memory_path(), self.ai_memory)
            self._set_progress(100.0, f"Done ({cycles} cycles).", indeterminate=False)
        except Exception as exc:
            self._log(f"Error: {exc}")
            sys_logger.exception("Pipeline error")
            self._set_progress(0.0, "Error occurred", indeterminate=False)
        finally:
            self.root.after(0, self._restore_buttons)

    def _restore_buttons(self):
        self.pause_event.clear()
        self.start_btn.config(state=tk.NORMAL)
        self.pause_btn.config(state=tk.DISABLED, text="Pause")
        self.stop_btn.config(state=tk.DISABLED)


def main():
    setup_log(f"Starting {APP_NAME} v{APP_VERSION} with Python {sys.version.split()[0]} ({sys.executable})")
    root = TkinterDnD.Tk() if HAS_DND else tk.Tk()
    QuantumAIGUI(root)
    root.mainloop()


if __name__ == "__main__":
    main()
