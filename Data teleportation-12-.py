import ctypes
import hashlib
import importlib
import json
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
from tkinter import filedialog, messagebox, scrolledtext, ttk

# 1. Pre-flight Dependency Autoloader (runs before third-party imports)
REQUIRED_PACKAGES = {
    "numpy": "numpy",
    "tensorflow": "tensorflow",
    "torch": "torch",
    "qiskit": "qiskit",
    "qiskit_aer": "qiskit-aer",
}

for module_name, pip_name in REQUIRED_PACKAGES.items():
    try:
        importlib.import_module(module_name)
    except ImportError:
        print(f"Installing missing dependency: {pip_name}...")
        subprocess.check_call([sys.executable, "-m", "pip", "install", pip_name])

import numpy as np
import tensorflow as tf
import torch
from qiskit import QuantumCircuit, transpile
from qiskit_aer import AerSimulator

try:
    import psutil

    HAS_PSUTIL = True
except ImportError:
    HAS_PSUTIL = False

try:
    from tkinterdnd2 import DND_FILES, TkinterDnD

    HAS_DND = True
except ImportError:
    HAS_DND = False

try:
    from llama_cpp import Llama

    HAS_LLAMA_CPP = True
except ImportError:
    Llama = None
    HAS_LLAMA_CPP = False

IMAGE_EXTENSIONS = {
    ".png", ".jpg", ".jpeg", ".jpe", ".webp", ".bmp", ".gif", ".tif", ".tiff", ".ico",
}
MODEL_EXTENSIONS = {".gguf", ".ggml", ".safetensors"}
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
        "pip install llama-cpp-python",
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


def get_cache_file_path():
    base_dir = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    try:
        test_path = os.path.join(base_dir, ".cache_write_test")
        with open(test_path, "w", encoding="utf-8") as f:
            f.write("ok")
        os.remove(test_path)
        return os.path.join(base_dir, "llm_model_cache.json")
    except OSError:
        desktop = os.path.join(os.path.expanduser("~"), "Desktop")
        out_dir = desktop if os.path.isdir(desktop) else os.getcwd()
        return os.path.join(out_dir, "llm_model_cache.json")


def load_llm_cache():
    path = get_cache_file_path()
    if not os.path.isfile(path):
        return {}
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}


def save_llm_cache(data: dict):
    path = get_cache_file_path()
    try:
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2)
    except Exception:
        pass


def get_all_drives():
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
            "size_gb": round(size_bytes / (1024 ** 3), 2),
            "drive": drive,
        })

    env_ollama = os.environ.get("OLLAMA_MODELS")
    env_hf = os.environ.get("HF_HOME") or os.environ.get("HF_HUB_CACHE")
    user_profile = os.path.expanduser("~")

    known_roots = []
    for p in (
        env_ollama,
        env_hf,
        os.path.join(user_profile, ".ollama", "models"),
        os.path.join(user_profile, ".lmstudio", "models"),
    ):
        if p and os.path.isdir(p):
            known_roots.append(p)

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
                low = fn.lower()
                try:
                    sz = os.path.getsize(fp)
                except OSError:
                    continue
                if os.path.splitext(low)[1] in MODEL_EXTENSIONS and sz >= min_model_bytes:
                    add_entry("weights", fn, fp, sz, drive)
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
                    add_entry("weights", fn, fp, sz, drive)

    found.sort(key=lambda item: (-item["size_gb"], item["drive"], item["name"].lower()))
    return drives, found


def detect_windows_copilot_cli():
    if os.name != "nt":
        return None
    return shutil.which("copilot") or shutil.which("gh")


def _bytes_to_feature_vector(data: bytes, dim: int = 128) -> np.ndarray:
    if not data:
        return np.zeros(dim, dtype=np.float32)
    arr = np.frombuffer(data, dtype=np.uint8)
    hist = np.bincount(arr, minlength=256).astype(np.float64)
    probs = hist / max(1.0, float(arr.size))
    entropy = -float(np.sum(probs[probs > 0] * np.log2(probs[probs > 0]))) / 8.0

    blocks = []
    counter = 0
    needed = (dim * 4) + 64
    while sum(len(b) for b in blocks) < needed:
        digest = hashlib.sha256(
            counter.to_bytes(4, "little") + data[:65536] + hist.tobytes()[:64]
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


def load_input_dataset(path, default_shots=1024, default_freq=60.0):
    ext = os.path.splitext(path)[1].lower()
    rows = []
    source_kind = "binary"

    try:
        if ext == ".npy":
            arr = np.asarray(np.load(path, allow_pickle=False), dtype=np.float64)
            if arr.ndim == 0:
                arr = arr.reshape(1, 1)
            elif arr.ndim == 1:
                arr = arr.reshape(-1, 1)
            for r in arr:
                theta = float(r[0])
                freq = float(r[1]) if r.shape[0] > 1 else default_freq
                shots = int(r[2]) if r.shape[0] > 2 else default_shots
                rows.append((theta, max(1, shots), freq))
            source_kind = "npy"
        elif ext == ".json":
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
            items = data if isinstance(data, list) else data.get("values", [])
            for item in items:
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
                rows.append((theta, max(1, shots), freq))
            source_kind = "json"
        elif ext in {".csv", ".txt"}:
            with open(path, "r", encoding="utf-8", errors="ignore") as f:
                for line in f:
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
                    rows.append((theta, max(1, shots), freq))
            source_kind = "text-numeric"
    except Exception:
        rows = []

    with open(path, "rb") as f:
        raw_bytes = f.read()

    if not rows:
        rows = _rows_from_bytes(raw_bytes, default_shots=default_shots, default_freq=default_freq)
        source_kind = "image" if ext in IMAGE_EXTENSIONS else "arbitrary-file"

    meta = {
        "path": path,
        "name": os.path.basename(path),
        "size_bytes": len(raw_bytes),
        "kind": source_kind,
        "sha256_short": hashlib.sha256(raw_bytes).hexdigest()[:16],
        "feature_vec": _bytes_to_feature_vector(raw_bytes, dim=128),
    }
    return rows, meta


class LLMSetupMissingError(RuntimeError):
    def __init__(self, provider: str, message: str):
        super().__init__(message)
        self.provider = provider


class LLMDataCruncher:
    """Pluggable LLM client supporting local & cloud providers."""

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
            raise LLMSetupMissingError("gguf", "llama-cpp-python is not installed.")
        if not gguf_path or not os.path.isfile(gguf_path):
            raise LLMSetupMissingError("gguf", f"GGUF model file not found: {gguf_path or '(none)'}")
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
            "You are a quantitative telemetry analyst crunching quantum simulation, "
            "harmonic signal, and neural-network training metrics. Be concise and structured."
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
                "http://localhost:1234/v1"
                if provider == "lmstudio"
                else "https://api.openai.com/v1"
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


class RecursiveQuantumAI:
    def __init__(self, seed=42):
        self.backend = AerSimulator()
        self.rng = np.random.default_rng(seed)
        self._transpile_cache = {}
        self.model = tf.keras.Sequential([
            tf.keras.layers.Input(shape=(128,)),
            tf.keras.layers.Dense(128, activation="relu"),
            tf.keras.layers.Dense(256, activation="relu"),
            tf.keras.layers.Dense(128, activation="softmax"),
        ])
        self.model.compile(
            optimizer="adam",
            loss="categorical_crossentropy",
            metrics=["accuracy"],
        )
        self.results_log = {}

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

    def _get_transpiled_circuit(self, theta):
        bucket = round(float(theta), 3)
        if bucket not in self._transpile_cache:
            qc = self.build_teleportation_circuit(theta=bucket)
            self._transpile_cache[bucket] = transpile(qc, self.backend)
        return self._transpile_cache[bucket]

    def teleport(self, theta=np.pi / 3, shots=1024):
        t_qc = self._get_transpiled_circuit(theta)
        job = self.backend.run(t_qc, shots=shots)
        counts = job.result().get_counts()
        bitstrings = [f"{i:03b}" for i in range(8)]
        prob_vector = np.array([counts.get(bits, 0) / shots for bits in bitstrings], dtype=np.float32)
        bob_ones = sum(v for k, v in counts.items() if k[0] == "1") / shots
        expected_ones = float(np.sin(theta / 2) ** 2)
        teleport_fidelity = 1.0 - abs(bob_ones - expected_ones)
        self.results_log["Quantum Teleportation Counts"] = counts
        self.results_log["Teleportation State Fidelity"] = round(teleport_fidelity, 4)
        return prob_vector, teleport_fidelity

    def train_ai(self, quantum_features, harmonic_features, file_features=None):
        parts = [quantum_features, harmonic_features]
        if file_features is not None:
            parts.append(file_features[:16])
        fused_seed = np.concatenate(parts)
        tile_repeats = int(np.ceil(128 / len(fused_seed)))
        base_vector = np.tile(fused_seed, tile_repeats)[:128]
        noise = self.rng.normal(0.0, 0.05, size=(256, 128)).astype(np.float32)
        X_batch = np.clip(base_vector + noise, 0.0, 1.0)
        y_batch = tf.nn.softmax(X_batch * 2.0).numpy()
        history = self.model.fit(X_batch, y_batch, epochs=3, batch_size=32, verbose=0)
        final_acc = float(history.history["accuracy"][-1])
        self.results_log["AI Training Accuracy"] = round(final_acc, 4)
        return final_acc


class TelekineticSynchronization:
    def __init__(self, signal_length=1000):
        self.t = np.linspace(0, 2 * np.pi, signal_length)
        self.signal = np.sin(self.t)

    def modulate(self, frequency=60):
        carrier = np.sin(frequency * self.t)
        modulated_signal = self.signal * carrier
        return float(np.var(modulated_signal)), float(np.max(np.abs(modulated_signal)))


class PredictiveAnalytics:
    def __init__(self):
        self.model = torch.nn.Sequential(
            torch.nn.Linear(10, 50),
            torch.nn.ReLU(),
            torch.nn.Linear(50, 10),
        )
        self.optimizer = torch.optim.Adam(self.model.parameters(), lr=1e-3)
        self.loss_fn = torch.nn.MSELoss()

    def forecast(self, feature_vector):
        x_tensor = torch.tensor(feature_vector, dtype=torch.float32).unsqueeze(0)
        target = torch.roll(x_tensor, shifts=1, dims=1)
        self.optimizer.zero_grad()
        prediction = self.model(x_tensor)
        loss = self.loss_fn(prediction, target)
        loss.backward()
        self.optimizer.step()
        return prediction.squeeze(0).detach().numpy(), float(loss.item())


class QuantumAIGUI:
    def __init__(self, root):
        self.root = root
        self.root.title("Quantum-AI Teleportation & Persistent Multi-Drive LLM Control Panel")
        self.root.geometry("1040x900")
        self.root.minsize(840, 700)

        self.stop_event = threading.Event()
        self.pause_event = threading.Event()
        self._setup_dialog_open = False

        self.dataset_rows = []
        self.dataset_meta = None
        self.llm_history = []
        self.discovered_models = []
        self.cache = load_llm_cache()

        self.quantum_ai = None
        self.harmonics = TelekineticSynchronization()
        self.predictive_ai = None
        self.llm_cruncher = LLMDataCruncher()

        self._build_ui()
        self._restore_cached_llm_state()
        self._on_mode_change()
        self._on_llm_provider_change()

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
        file_frame = ttk.LabelFrame(main, text="Universal Dropzone (Any File, Picture, Audio, Archive, or Dataset)", padding=8)
        file_frame.pack(fill=tk.X, pady=(0, 6))

        drop_text = (
            "Drag & drop ANYTHING here — images, files, zips, PDFs, CSVs (or click Browse File...)"
            if HAS_DND
            else "Drag-and-drop requires tkinterdnd2; click Browse File... to select any file"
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
        ttk.Checkbutton(file_ctrl, text="Use Dropped File", variable=self.use_file_var, command=self._on_mode_change).pack(
            side=tk.LEFT, padx=(0, 14)
        )
        self.file_path_var = tk.StringVar(value="No file loaded")
        ttk.Label(file_ctrl, textvariable=self.file_path_var).pack(side=tk.LEFT, fill=tk.X, expand=True)

        # --- LLM Integration + Persistent Multi-Drive Cache ---
        llm_frame = ttk.LabelFrame(main, text="LLM Providers, Drive Pinning & Reboot Cache", padding=8)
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

        # --- Neural AI Toggles & Controls ---
        ctrl_frame = ttk.Frame(main)
        ctrl_frame.pack(fill=tk.X, pady=(4, 6))

        self.use_tf_var = tk.BooleanVar(value=True)
        self.use_torch_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(ctrl_frame, text="TensorFlow AI", variable=self.use_tf_var).pack(side=tk.LEFT, padx=(0, 12))
        ttk.Checkbutton(ctrl_frame, text="PyTorch Forecaster", variable=self.use_torch_var).pack(side=tk.LEFT, padx=(0, 16))

        self.start_btn = ttk.Button(ctrl_frame, text="Start Pipeline", command=self.start_run)
        self.start_btn.pack(side=tk.LEFT, padx=(0, 8))
        self.pause_btn = ttk.Button(ctrl_frame, text="Pause", command=self.toggle_pause, state=tk.DISABLED)
        self.pause_btn.pack(side=tk.LEFT, padx=(0, 8))
        self.stop_btn = ttk.Button(ctrl_frame, text="Stop", command=self.stop_run, state=tk.DISABLED)
        self.stop_btn.pack(side=tk.LEFT, padx=(0, 8))
        ttk.Button(ctrl_frame, text="Save LLM Analysis", command=self.save_llm_analysis).pack(side=tk.LEFT, padx=(0, 12))

        self.status_var = tk.StringVar(value="Idle")
        ttk.Label(ctrl_frame, textvariable=self.status_var).pack(side=tk.LEFT)

        self.progress = ttk.Progressbar(main, mode="determinate", maximum=100)
        self.progress.pack(fill=tk.X, pady=(0, 6))

        # --- Split Telemetry & LLM Output ---
        split = ttk.PanedWindow(main, orient=tk.VERTICAL)
        split.pack(fill=tk.BOTH, expand=True)

        log_frame = ttk.LabelFrame(split, text="Live Telemetry Output", padding=6)
        self.log_box = scrolledtext.ScrolledText(log_frame, height=10, font=("Consolas", 9))
        self.log_box.pack(fill=tk.BOTH, expand=True)
        split.add(log_frame, weight=1)

        llm_out_frame = ttk.LabelFrame(split, text="LLM Scanner & Data-Crunching Output", padding=6)
        self.llm_box = scrolledtext.ScrolledText(llm_out_frame, height=10, font=("Consolas", 9))
        self.llm_box.pack(fill=tk.BOTH, expand=True)
        split.add(llm_out_frame, weight=1)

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
            self._log_llm(
                f"[CACHE RESTORED] {len(models)} model(s) loaded from {get_cache_file_path()} "
                f"(drive={self.llm_drive_var.get()}). No rescan needed unless you click Rescan Drives.\n"
            )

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

        # Automatically pause any active run so popups never stack or block Stop/Pause
        if str(self.stop_btn["state"]) == tk.NORMAL and not self.pause_event.is_set():
            self.pause_event.set()
            self.pause_btn.config(text="Resume")
            self.status_var.set("Paused for LLM setup — click Resume after install or Stop")

        title, url, cmd = INSTALL_LINKS.get(
            provider,
            ("LLM Setup Guide", "https://ollama.com/download", "winget install Ollama.Ollama"),
        )
        win = tk.Toplevel(self.root)
        win.title(f"Install / Setup Link — {provider}")
        win.geometry("580x250")
        win.transient(self.root)

        def _close_only():
            self._setup_dialog_open = False
            win.destroy()

        def _resume_and_close():
            self._setup_dialog_open = False
            self.pause_event.clear()
            self.pause_btn.config(text="Pause")
            self.status_var.set("Resuming...")
            win.destroy()

        def _stop_and_close():
            self._setup_dialog_open = False
            self.stop_run()
            win.destroy()

        win.protocol("WM_DELETE_WINDOW", _close_only)

        body = (f"{reason}\n\n" if reason else "") + (
            f"Pipeline is paused so you can download and install safely.\n"
            f"Open {title} below, or copy/run:\n{cmd}"
        )
        ttk.Label(win, text=body, wraplength=540, justify=tk.LEFT).pack(padx=16, pady=(16, 12), anchor="w")

        btns = ttk.Frame(win)
        btns.pack(padx=16, pady=8, fill=tk.X)
        ttk.Button(btns, text=f"Open {title}", command=lambda: webbrowser.open(url)).pack(side=tk.LEFT, padx=(0, 8))
        ttk.Button(
            btns,
            text="Copy Command",
            command=lambda: (self.root.clipboard_clear(), self.root.clipboard_append(cmd)),
        ).pack(side=tk.LEFT, padx=(0, 8))
        ttk.Button(btns, text="Resume", command=_resume_and_close).pack(side=tk.RIGHT)
        ttk.Button(btns, text="Stop Run", command=_stop_and_close).pack(side=tk.RIGHT, padx=(0, 8))

    def _on_llm_toggle(self):
        if not self.use_llm_var.get():
            return
        if self.discovered_models:
            self._log_llm(f"[LLM ACTIVE] Using cached models from {get_cache_file_path()}.\n")
            return
        self.scan_drives_async(force=False, suggest_if_empty=True)

    def scan_drives_async(self, force=False, suggest_if_empty=False):
        selected = self.llm_drive_var.get()
        drives = get_all_drives() if selected == "All Drives" else [selected]
        self._log_llm(f"[Scanning {', '.join(drives)} for local LLMs...]")

        def _worker():
            scanned, found = scan_drives_for_models(
                drives,
                progress_cb=lambda s: self.root.after(0, lambda msg=s: self.status_var.set(msg)),
            )
            self.root.after(0, lambda: self._apply_scan_results(scanned, found, suggest_if_empty))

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
            lines = [f"[DRIVE SCAN SAVED: {len(found)} model(s) in {get_cache_file_path()}]"]
            for m in found[:40]:
                lines.append(f"  - {m['drive']} | {m['kind']} | {m['size_gb']} GB | {m['path']}")
            self._log_llm("\n".join(lines) + "\n")
        else:
            self.found_models_combo["values"] = ["(none found)"]
            self.found_models_var.set("(none found)")
            if os.name == "nt" and detect_windows_copilot_cli():
                self.llm_provider_var.set("copilot_cli")
                self._on_llm_provider_change()
                self._persist_llm_cache()
                self._log_llm("[Windows Copilot CLI detected; switched Provider to copilot_cli.]\n")
            elif suggest_if_empty:
                self._open_install_dialog(
                    self.llm_provider_var.get(),
                    f"No local LLMs found on {', '.join(drives)}.",
                )

    def _on_select_found_model(self, _event=None):
        idx = self.found_models_combo.current()
        if idx < 0 or idx >= len(self.discovered_models):
            return
        m = self.discovered_models[idx]
        if m["kind"] == "weights":
            self.llm_provider_var.set("gguf")
            self.llm_gguf_var.set(m["path"])
            self.llm_model_var.set(m["name"])
        elif m["kind"] == "ollama-manifest":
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

        defaults = {
            "ollama": ("http://localhost:11434", "llama3.1", "OPENAI_API_KEY"),
            "lmstudio": ("http://localhost:1234/v1", "local-model", "OPENAI_API_KEY"),
            "openai": ("https://api.openai.com/v1", "gpt-4o-mini", "OPENAI_API_KEY"),
            "anthropic": ("https://api.anthropic.com/v1", "claude-3-5-sonnet-latest", "ANTHROPIC_API_KEY"),
            "gemini": ("https://generativelanguage.googleapis.com/v1beta", "gemini-2.5-flash", "GEMINI_API_KEY"),
            "custom_openai": ("http://localhost:8000/v1", "custom-model", "OPENAI_API_KEY"),
        }
        if provider in defaults:
            url, model, env_key = defaults[provider]
            if not self.llm_url_var.get().strip() or provider in {"openai", "anthropic", "gemini"}:
                self.llm_url_var.set(url)
            if not self.llm_model_var.get().strip():
                self.llm_model_var.set(model)
            if os.environ.get(env_key):
                self.llm_key_var.set(os.environ[env_key])
        self._persist_llm_cache()

    def _browse_gguf(self):
        path = filedialog.askopenfilename(title="Select Local GGUF Model", filetypes=[("GGUF models", "*.gguf"), ("All files", "*.*")])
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
        mode = self.mode_var.get()
        state = tk.NORMAL if mode == "manual" else tk.DISABLED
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
        path = filedialog.askopenfilename(title="Select Any File or Picture", filetypes=[("All files", "*.*")])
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
            default_shots = max(1, int(float(self.shots_var.get() or 1024)))
            default_freq = float(self.freq_var.get() or 60.0)
            rows, meta = load_input_dataset(path, default_shots=default_shots, default_freq=default_freq)
            self.dataset_rows = rows
            self.dataset_meta = meta
            self.use_file_var.set(True)
            self.file_path_var.set(f"{meta['name']} [{meta['kind']}, {meta['size_bytes']/1024:.1f} KB, {len(rows)} cycles]")
            self._on_mode_change()
            self._log(f"Loaded {meta['name']} ({meta['kind']}) -> {len(rows)} quantum cycles.")
        except Exception as exc:
            messagebox.showerror("File Load Error", str(exc))

    def _log(self, text):
        self.root.after(0, lambda: self._append_box(self.log_box, text))

    def _log_llm(self, text):
        self.root.after(0, lambda: self._append_box(self.llm_box, text))

    def _append_box(self, box, text):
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
                self.root.after(0, lambda: self._open_install_dialog(exc.provider, str(exc)))
                self._log_llm(f"[SETUP LINK OPENED] {exc}\n")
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

    def _get_cycle_inputs(self, cycle):
        if self.use_file_var.get() and self.dataset_rows:
            return self.dataset_rows[(cycle - 1) % len(self.dataset_rows)]
        mode = self.mode_var.get()
        if mode == "manual":
            return float(self.theta_var.get()), max(1, int(self.shots_var.get())), float(self.freq_var.get())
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
        runtime_seconds = None
        try:
            if not continuous_live:
                runtime_seconds = float(self.runtime_var.get())
                if runtime_seconds <= 0:
                    raise ValueError("Runtime must be > 0.")
            every_n = int(self.llm_every_var.get())
            if every_n < 1:
                raise ValueError("Every N must be >= 1.")
        except ValueError as exc:
            messagebox.showerror("Invalid Input", str(exc))
            return

        self._persist_llm_cache()
        self.stop_event.clear()
        self.pause_event.clear()
        self.start_btn.config(state=tk.DISABLED)
        self.pause_btn.config(state=tk.NORMAL, text="Pause")
        self.stop_btn.config(state=tk.NORMAL)
        threading.Thread(target=self._run_loop, args=(runtime_seconds, continuous_live, every_n), daemon=True).start()

    def toggle_pause(self):
        if not self.pause_event.is_set():
            self.pause_event.set()
            self.pause_btn.config(text="Resume")
            self.status_var.set("Paused — finish download/install, then click Resume (or Stop)")
            self._log("Pipeline paused.")
        else:
            self.pause_event.clear()
            self.pause_btn.config(text="Pause")
            self.status_var.set("Resuming...")
            self._log("Pipeline resumed.")

    def stop_run(self):
        self.stop_event.set()
        self.pause_event.clear()  # unblock pause wait immediately
        self.status_var.set("Stopping after current cycle...")

    def _write_summary_log(self, log_file, jsonl_file, continuous_live, elapsed):
        with open(log_file, "w", encoding="utf-8") as f:
            f.write("=== Quantum-AI Telemetry Log (Qiskit 1.0+ Verified) ===\n")
            for k, v in self.quantum_ai.results_log.items():
                f.write(f"{k}: {v}\n")
            f.write(f"Run Mode: {'Continuous Live CPU' if continuous_live else 'Timed'}\n")
            f.write(f"Elapsed Seconds: {elapsed:.1f}\n")
            f.write(f"Trajectory File: {jsonl_file}\n")

    def _run_loop(self, runtime_seconds, continuous_live, every_n):
        desktop_path = os.path.join(os.path.expanduser("~"), "Desktop")
        output_dir = desktop_path if os.path.isdir(desktop_path) else os.getcwd()
        log_file = os.path.join(output_dir, "AI_System_Log.txt")
        jsonl_file = os.path.join(output_dir, "AI_System_Telemetry.jsonl")
        try:
            if self.quantum_ai is None:
                self.quantum_ai = RecursiveQuantumAI()
            if self.use_torch_var.get() and self.predictive_ai is None:
                self.predictive_ai = PredictiveAnalytics()

            mode = self.mode_var.get()
            use_file = bool(self.use_file_var.get() and self.dataset_rows and self.dataset_meta)
            file_features = self.dataset_meta["feature_vec"] if use_file else None
            use_tf = self.use_tf_var.get()
            use_torch = self.use_torch_var.get()
            use_llm = self.use_llm_var.get()
            llm_cfg = self._llm_config()
            recent_records = []

            if continuous_live and HAS_PSUTIL:
                psutil.cpu_percent(interval=None)

            start_time = time.time()
            cycles = 0
            with open(jsonl_file, "w", encoding="utf-8") as telemetry_fh:
                while not self.stop_event.is_set():
                    while self.pause_event.is_set() and not self.stop_event.is_set():
                        time.sleep(0.2)
                    if self.stop_event.is_set():
                        break

                    elapsed = time.time() - start_time
                    if not continuous_live and elapsed >= runtime_seconds:
                        break
                    cycles += 1
                    theta, shots, freq = self._get_cycle_inputs(cycles)
                    q_probs, fidelity = self.quantum_ai.teleport(theta=theta, shots=shots)
                    h_var, h_peak = self.harmonics.modulate(frequency=freq)
                    h_features = np.array([h_var, h_peak], dtype=np.float32)

                    record = {
                        "cycle": cycles,
                        "theta": float(theta),
                        "shots": int(shots),
                        "frequency": float(freq),
                        "fidelity": round(float(fidelity), 6),
                        "harmonic_var": round(float(h_var), 6),
                        "harmonic_peak": round(float(h_peak), 6),
                    }
                    parts = [f"Cycle {cycles}", f"theta={theta:.3f}", f"freq={freq:.1f}Hz", f"fid={fidelity:.4f}"]

                    if use_torch:
                        _, forecast_loss = self.predictive_ai.forecast(np.concatenate([q_probs, h_features]))
                        record["forecast_mse"] = round(float(forecast_loss), 6)
                        parts.append(f"mse={forecast_loss:.5f}")
                    if use_tf:
                        acc = self.quantum_ai.train_ai(q_probs, h_features, file_features=file_features)
                        record["tf_accuracy"] = round(float(acc), 4)
                        parts.append(f"tf_acc={acc:.4f}")

                    if use_llm and (cycles % every_n == 0):
                        recent_records = (recent_records + [record])[-every_n:]
                        prompt = f"Summarize telemetry drift/anomalies: {json.dumps(recent_records)}"
                        try:
                            analysis = self.llm_cruncher.generate(**llm_cfg, prompt=prompt)
                            self.llm_history.append({"cycle": cycles, "provider": llm_cfg["provider"], "model": llm_cfg["model"], "analysis": analysis})
                            self.quantum_ai.results_log["Latest LLM Analysis"] = analysis[:500]
                            self._log_llm(f"[Cycle {cycles} | {llm_cfg['provider']}]\n{analysis}\n")
                            parts.append("llm=ok")
                        except LLMSetupMissingError as llm_setup_exc:
                            self.root.after(0, lambda ex=llm_setup_exc: self._open_install_dialog(ex.provider, str(ex)))
                            self._log_llm(f"[Cycle {cycles} PAUSED FOR SETUP] {llm_setup_exc}\n")
                            parts.append("llm=paused")
                        except Exception as llm_exc:
                            self._log_llm(f"[Cycle {cycles} LLM ERROR] {llm_exc}\n")
                            parts.append("llm=err")

                    self.quantum_ai.results_log["Completed Cycles"] = cycles
                    telemetry_fh.write(json.dumps(record) + "\n")
                    if continuous_live:
                        telemetry_fh.flush()
                        if cycles % 25 == 0:
                            self._write_summary_log(log_file, jsonl_file, continuous_live, time.time() - start_time)

                    elapsed = time.time() - start_time
                    if not self.pause_event.is_set():
                        if continuous_live:
                            self._set_progress(0.0, f"Live CPU Continuous: {elapsed:.1f}s (Cycle {cycles})", indeterminate=True)
                        else:
                            self._set_progress(min(100.0, (elapsed / runtime_seconds) * 100.0), f"Running: {elapsed:.1f}s / {runtime_seconds:.1f}s (Cycle {cycles})")
                    self._log(" | ".join(parts))

            elapsed = time.time() - start_time
            self._write_summary_log(log_file, jsonl_file, continuous_live, elapsed)
            self._set_progress(100.0, f"Done ({cycles} cycles).", indeterminate=False)
        except Exception as exc:
            self._log(f"Error: {exc}")
            self._set_progress(0.0, "Error occurred", indeterminate=False)
        finally:
            self.root.after(0, self._restore_buttons)

    def _restore_buttons(self):
        self.pause_event.clear()
        self.start_btn.config(state=tk.NORMAL)
        self.pause_btn.config(state=tk.DISABLED, text="Pause")
        self.stop_btn.config(state=tk.DISABLED)


def main():
    root = TkinterDnD.Tk() if HAS_DND else tk.Tk()
    QuantumAIGUI(root)
    root.mainloop()


if __name__ == "__main__":
    main()