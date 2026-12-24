import ast
import importlib.util
import json
import os
import shutil
import string
import subprocess
import sys
import threading
import time
import tkinter as tk
import urllib.parse
import urllib.request
import warnings
import webbrowser
from tkinter import filedialog, messagebox, scrolledtext, ttk

warnings.filterwarnings("ignore", message=".*pynvml.*deprecated.*", category=FutureWarning)


# ==============================================================================
# DEPENDENCY AUTOLOADER
# ==============================================================================
REQUIRED_PACKAGES = [
    ("torch", "torch"),
    ("transformers", "transformers"),
    ("accelerate", "accelerate"),
    ("safetensors", "safetensors"),
    ("huggingface_hub", "huggingface_hub"),
    ("tokenizers", "tokenizers"),
    ("sentencepiece", "sentencepiece"),
    ("protobuf", "protobuf"),
]


def _missing_packages() -> list[tuple[str, str]]:
    return [
        (mod_name, pip_spec)
        for mod_name, pip_spec in REQUIRED_PACKAGES
        if importlib.util.find_spec(mod_name) is None
    ]


def ensure_dependencies(auto_install: bool | None = None, log_fn=print) -> bool:
    """Ensure required libraries are installed; optionally installs missing ones via pip."""
    missing = _missing_packages()
    if not missing:
        return True

    specs = [spec for _, spec in missing]
    log_fn(f"[DEPS] Missing packages detected: {', '.join(specs)}")

    if auto_install is None:
        env_flag = os.environ.get("CODING_CARVER_AUTO_INSTALL", "").strip().lower()
        if env_flag in ("1", "true", "yes", "y"):
            auto_install = True
        elif env_flag in ("0", "false", "no", "n"):
            auto_install = False
        elif sys.stdin and sys.stdin.isatty():
            answer = input(f"Install missing packages ({', '.join(specs)}) now? [y/N]: ").strip().lower()
            auto_install = answer in ("y", "yes")
        else:
            auto_install = False

    if not auto_install:
        log_fn(f"[DEPS] Skipped auto-install. Run: {sys.executable} -m pip install {' '.join(specs)}")
        return False

    cmd = [sys.executable, "-m", "pip", "install", "--upgrade", *specs]
    log_fn(f"[DEPS] Running: {' '.join(cmd)}")
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if proc.returncode != 0:
            err_tail = (proc.stderr or proc.stdout or "").strip()[-600:]
            log_fn(f"[DEPS ERROR] pip failed (exit {proc.returncode}): {err_tail}")
            return False
        log_fn("[DEPS] Installation complete.")
        return len(_missing_packages()) == 0
    except Exception as exc:
        log_fn(f"[DEPS ERROR] {exc}")
        return False


ensure_dependencies()

try:
    import torch
    import torch.nn as nn
    import torch.nn.functional as F
    from transformers import AutoModel, AutoModelForCausalLM, AutoModelForSeq2SeqLM, AutoTokenizer
    HF_AVAILABLE = True
except ImportError:
    torch = None
    nn = None
    F = None
    AutoModel = None
    AutoModelForCausalLM = None
    AutoModelForSeq2SeqLM = None
    AutoTokenizer = None
    HF_AVAILABLE = False


# ==============================================================================
# CONTRASTIVE DATASETS (CODING VS. NON-CODING GENERAL CHAT)
# ==============================================================================
CODING_PROMPTS = [
    "Write a Python function `binary_search(arr, target)` that returns the index or -1:\n```python\n",
    "Implement a thread-safe LRU cache class in Python using OrderedDict:\n```python\n",
    "def merge_intervals(intervals: list[list[int]]) -> list[list[int]]:\n    \"\"\"Merge all overlapping intervals.\"\"\"\n",
    "Write an async Python function using asyncio to fetch multiple URLs with a semaphore limit:\n```python\n",
    "Implement Dijkstra's shortest path algorithm in Python using heapq:\n```python\n",
    "Write a SQL query using a CTE and window function ROW_NUMBER() to deduplicate rows by email:\n```sql\n",
    "Create a C++17 RAII wrapper class around a raw file descriptor with move semantics:\n```cpp\n",
    "def parse_cron_expression(expr: str) -> dict:\n    # Validate 5-field cron string and return parsed sets\n",
]

NON_CODING_PROMPTS = [
    "Tell me a short bedtime story about a sleepy dragon who lost his favorite blanket.",
    "What are five fun facts about ancient Egyptian pyramids and how they were built?",
    "Write a polite email declining a wedding invitation because of a prior family commitment.",
    "Describe the flavor profile of a medium-roast Ethiopian coffee with floral notes.",
    "Explain the rules of baseball to someone who has never watched a sports game before.",
    "Give me a 3-day travel itinerary for visiting museums and cafes in Paris.",
    "What is the history of jazz music in New Orleans during the early twentieth century?",
    "Write a motivational speech for a high school graduation ceremony.",
]

CODING_BENCHMARK_TASKS = [
    {
        "name": "Fibonacci Memoized",
        "prompt": "Complete this Python function accurately. Output only Python code.\ndef fib(n: int) -> int:\n",
        "func_name": "fib",
        "tests": [(0, 0), (1, 1), (7, 13), (10, 55)],
    },
    {
        "name": "Palindrome Check",
        "prompt": "Complete this Python function to return True if s is an alphanumeric palindrome ignoring case. Output only Python code.\ndef is_palindrome(s: str) -> bool:\n",
        "func_name": "is_palindrome",
        "tests": [("Racecar", True), ("A man, a plan, a canal: Panama", True), ("hello", False)],
    },
    {
        "name": "Two Sum Indices",
        "prompt": "Complete this Python function to return indices [i, j] where nums[i] + nums[j] == target. Output only Python code.\ndef two_sum(nums: list[int], target: int) -> list[int]:\n",
        "func_name": "two_sum",
        "tests": [(([2, 7, 11, 15], 9), [0, 1]), (([3, 2, 4], 6), [1, 2])],
    },
]

COMMON_LLM_HUBS = [
    ("Hugging Face", "https://huggingface.co/models?sort=downloads&search=coder"),
    ("Ollama Library", "https://ollama.com/library"),
    ("LM Studio", "https://lmstudio.ai/models"),
    ("ModelScope", "https://www.modelscope.cn/models"),
]


# ==============================================================================
# SETTINGS PERSISTENCE (JSON)
# ==============================================================================
def get_settings_candidate_paths(work_drive: str | None = None) -> list[str]:
    script_dir = os.path.dirname(os.path.abspath(__file__))
    paths = [os.path.join(script_dir, "coding_carver_settings.json")]
    if work_drive:
        paths.append(os.path.join(work_drive, "CodingModelCarver", "coding_carver_settings.json"))
    paths.append(os.path.join(os.path.expanduser("~"), ".coding_model_carver_settings.json"))
    deduped = []
    for p in paths:
        norm = os.path.abspath(p)
        if norm not in deduped:
            deduped.append(norm)
    return deduped


def load_saved_settings(work_drive: str | None = None) -> tuple[dict, str | None]:
    for path in get_settings_candidate_paths(work_drive):
        if os.path.isfile(path):
            try:
                with open(path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, dict):
                    return data, path
            except Exception:
                pass
    return {}, None


def save_settings_json(settings: dict, work_drive: str | None = None) -> str:
    payload = {
        "version": 1,
        "updated_at": time.strftime("%Y-%m-%d %H:%M:%S"),
        **settings,
    }
    last_err = None
    for path in get_settings_candidate_paths(work_drive):
        try:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            tmp_path = f"{path}.tmp"
            with open(tmp_path, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
            os.replace(tmp_path, path)
            return path
        except Exception as exc:
            last_err = exc
    raise OSError(f"Failed to save settings JSON: {last_err}")


def detect_available_drives() -> list[str]:
    """Return available drive roots (Windows A:-Z: letters or Unix mount roots)."""
    drives = []
    if os.name == "nt":
        for letter in string.ascii_uppercase:
            root = f"{letter}:\\"
            if os.path.exists(root):
                drives.append(root)
    else:
        for candidate in ("/", "/mnt", "/media", "/Volumes"):
            if os.path.isdir(candidate):
                drives.append(candidate)
    return drives or [os.getcwd()]


def detect_lm_studio_model_dirs(drives: list[str] | None = None) -> list[str]:
    """Return existing LM Studio default model directories across home and drives."""
    home = os.path.expanduser("~")
    candidates = [
        os.path.join(home, ".lmstudio", "models"),
        os.path.join(home, ".cache", "lm-studio", "models"),
    ]
    for drv in drives or detect_available_drives():
        candidates.extend([
            os.path.join(drv, ".lmstudio", "models"),
            os.path.join(drv, "LMStudio", "models"),
        ])
    seen = []
    for p in candidates:
        norm = os.path.abspath(p)
        if os.path.isdir(norm) and norm not in seen:
            seen.append(norm)
    return seen


def find_gguf_file(path: str) -> str | None:
    if os.path.isfile(path) and path.lower().endswith(".gguf"):
        return path
    if not os.path.isdir(path):
        return None
    for root, _, files in os.walk(path):
        for name in sorted(files):
            if name.lower().endswith(".gguf"):
                return os.path.join(root, name)
        if root.count(os.sep) - path.count(os.sep) >= 4:
            break
    return None


def resolve_hf_snapshot_dir(path: str) -> str:
    """If path is an HF hub cache repo folder (models--org--name), resolve latest snapshot."""
    snapshots = os.path.join(path, "snapshots")
    if os.path.isdir(snapshots):
        entries = [
            os.path.join(snapshots, d)
            for d in os.listdir(snapshots)
            if os.path.isdir(os.path.join(snapshots, d))
        ]
        if entries:
            entries.sort(key=lambda p: os.path.getmtime(p), reverse=True)
            return entries[0]
    return path


def directory_size_bytes(path: str) -> int:
    total = 0
    for root, _, files in os.walk(path):
        for name in files:
            fp = os.path.join(root, name)
            try:
                total += os.path.getsize(fp)
            except OSError:
                pass
    return total


def search_huggingface_models(query: str, limit: int = 30) -> list[dict]:
    """Query the public Hugging Face Hub REST API for models matching query."""
    params = urllib.parse.urlencode({
        "search": query.strip(),
        "sort": "downloads",
        "direction": "-1",
        "limit": str(limit),
    })
    url = f"https://huggingface.co/api/models?{params}"
    req = urllib.request.Request(url, headers={"User-Agent": "CodingModelCarver/1.0"})
    with urllib.request.urlopen(req, timeout=20) as resp:
        data = json.loads(resp.read().decode("utf-8"))

    results = []
    for item in data:
        model_id = item.get("id") or item.get("modelId") or ""
        if not model_id:
            continue
        tags = item.get("tags") or []
        fmt = "GGUF" if ("gguf" in model_id.lower() or any("gguf" in t.lower() for t in tags)) else (
            "Safetensors" if any("safetensors" in t.lower() for t in tags) else "PyTorch/Other"
        )
        results.append({
            "id": model_id,
            "downloads": int(item.get("downloads") or 0),
            "likes": int(item.get("likes") or 0),
            "format": fmt,
            "pipeline": item.get("pipeline_tag") or "-",
        })
    return results


# ==============================================================================
# CORE SURGICAL ANALYSIS & CARVING ENGINE
# ==============================================================================
class CodingModelCarverEngine:
    def __init__(self, log_fn, progress_fn=None):
        self.log = log_fn
        self.progress = progress_fn or (lambda pct, status, indeterminate=False: None)
        self.model = None
        self.tokenizer = None
        self.model_id = ""
        self.model_kind = "causal"  # causal | seq2seq | base | gguf
        self.is_local_model = False
        self.device = "cuda" if (HF_AVAILABLE and torch.cuda.is_available()) else "cpu"
        self.layer_stats = []
        self.mlp_neuron_scores = {}
        self.baseline_bench = None
        self.carved_bench = None
        self.is_carved = False
        self._layers_parent = None
        self._layers_attr = None

    def configure_work_drive(self, work_drive: str) -> dict[str, str]:
        """Configure HF cache, downloads, staging, and exports under a single drive."""
        root = os.path.join(work_drive, "CodingModelCarver")
        dirs = {
            "root": root,
            "cache": os.path.join(root, "hf_cache"),
            "downloads": os.path.join(root, "downloads"),
            "staging": os.path.join(root, "staging"),
            "exports": os.path.join(root, "exports"),
            "logs": os.path.join(root, "logs"),
        }
        for d in dirs.values():
            os.makedirs(d, exist_ok=True)

        os.environ["HF_HOME"] = dirs["cache"]
        os.environ["HF_HUB_CACHE"] = os.path.join(dirs["cache"], "hub")
        os.environ["TRANSFORMERS_CACHE"] = os.path.join(dirs["cache"], "hub")
        self.log(f"[WORK DRIVE] Active workspace rooted at {root}")
        return dirs

    def download_hf_model(self, repo_id: str, work_drive: str) -> str:
        """Download a Hugging Face repo directly into the chosen work drive."""
        if importlib.util.find_spec("huggingface_hub") is None:
            raise RuntimeError("huggingface_hub is not installed. Click 'Install Deps' first.")
        from huggingface_hub import snapshot_download

        dirs = self.configure_work_drive(work_drive)
        safe_name = repo_id.strip().replace("/", "__")
        target_dir = os.path.join(dirs["downloads"], safe_name)
        os.makedirs(target_dir, exist_ok=True)

        self.progress(3.0, f"Downloading HF model '{repo_id}' to {work_drive}...", indeterminate=True)
        self.log(f"[DOWNLOAD] Fetching '{repo_id}' -> '{target_dir}'...")
        local_path = snapshot_download(
            repo_id=repo_id.strip(),
            local_dir=target_dir,
            local_dir_use_symlinks=False,
        )
        self.log(f"[DOWNLOAD COMPLETE] Saved to {local_path}")
        self.progress(10.0, f"Downloaded '{repo_id}' to {work_drive}.")
        return local_path

    def download_direct_url(self, url: str, work_drive: str) -> str:
        """Stream a file from any direct HTTP/HTTPS URL into the work drive downloads folder."""
        cleaned_url = url.strip()
        if not cleaned_url.lower().startswith(("http://", "https://")):
            raise ValueError("URL must start with http:// or https://")

        dirs = self.configure_work_drive(work_drive)
        parsed = urllib.parse.urlparse(cleaned_url)
        filename = os.path.basename(parsed.path) or f"model_{int(time.time())}.bin"
        dest_folder = os.path.join(dirs["downloads"], "direct_urls")
        os.makedirs(dest_folder, exist_ok=True)
        dest_path = os.path.join(dest_folder, filename)

        self.log(f"[URL DOWNLOAD] '{cleaned_url}' -> '{dest_path}'")
        req = urllib.request.Request(cleaned_url, headers={"User-Agent": "CodingModelCarver/1.0"})
        with urllib.request.urlopen(req, timeout=60) as resp:
            total = int(resp.headers.get("Content-Length") or 0)
            downloaded = 0
            chunk_size = 1024 * 1024
            with open(dest_path, "wb") as out_f:
                while True:
                    chunk = resp.read(chunk_size)
                    if not chunk:
                        break
                    out_f.write(chunk)
                    downloaded += len(chunk)
                    if total > 0:
                        pct = (downloaded / total) * 100.0
                        self.progress(
                            min(99.0, pct),
                            f"Downloading {filename}: {downloaded / 1e6:.1f}/{total / 1e6:.1f} MB ({pct:.1f}%)",
                        )
                    else:
                        self.progress(5.0, f"Downloading {filename}: {downloaded / 1e6:.1f} MB", indeterminate=True)

        self.log(f"[URL DOWNLOAD COMPLETE] {dest_path} ({downloaded / 1e6:.1f} MB)")
        self.progress(10.0, f"Downloaded {filename} to {work_drive}.")
        return dest_path

    def stage_model_to_work_drive(self, source_path: str, work_drive: str) -> str:
        """Copy a local model folder/file onto the selected work drive before loading."""
        src = resolve_hf_snapshot_dir(os.path.abspath(os.path.expanduser(source_path)))
        if not os.path.exists(src):
            raise FileNotFoundError(f"Source model path not found: {src}")

        dirs = self.configure_work_drive(work_drive)
        src_drive = os.path.splitdrive(src)[0].upper()
        dst_drive = os.path.splitdrive(dirs["staging"])[0].upper()
        if os.name == "nt" and src_drive == dst_drive:
            self.log(f"[STAGE] Source already on {dst_drive}; using {src} directly.")
            return src

        folder_name = os.path.basename(src.rstrip("\\/")) or "model"
        if folder_name.startswith("models--"):
            folder_name = folder_name.replace("models--", "").replace("--", "_")
        dst = os.path.join(dirs["staging"], folder_name)

        needed_bytes = os.path.getsize(src) if os.path.isfile(src) else directory_size_bytes(src)
        free_bytes = shutil.disk_usage(dirs["staging"]).free
        if free_bytes < needed_bytes * 1.1:
            raise OSError(
                f"Insufficient space on {work_drive} "
                f"(need ~{needed_bytes / 1e9:.2f} GB, free {free_bytes / 1e9:.2f} GB)."
            )

        self.progress(4.0, f"Staging model to {work_drive}...", indeterminate=True)
        self.log(f"[STAGE] Copying {needed_bytes / 1e9:.2f} GB from '{src}' -> '{dst}'...")
        if os.path.isfile(src):
            os.makedirs(dst, exist_ok=True)
            shutil.copy2(src, os.path.join(dst, os.path.basename(src)))
        else:
            shutil.copytree(src, dst, dirs_exist_ok=True)
        self.log(f"[STAGE] Copy complete: {dst}")
        return dst

    def reload_hf_modules(self) -> bool:
        global torch, nn, F, AutoModel, AutoModelForCausalLM, AutoModelForSeq2SeqLM, AutoTokenizer, HF_AVAILABLE
        if _missing_packages():
            HF_AVAILABLE = False
            return False
        import torch as _torch
        import torch.nn as _nn
        import torch.nn.functional as _F
        from transformers import (
            AutoModel as _AutoModel,
            AutoModelForCausalLM as _AutoCausal,
            AutoModelForSeq2SeqLM as _AutoSeq2Seq,
            AutoTokenizer as _AutoTok,
        )

        torch = _torch
        nn = _nn
        F = _F
        AutoModel = _AutoModel
        AutoModelForCausalLM = _AutoCausal
        AutoModelForSeq2SeqLM = _AutoSeq2Seq
        AutoTokenizer = _AutoTok
        HF_AVAILABLE = True
        self.device = "cuda" if torch.cuda.is_available() else "cpu"
        return True

    def _locate_layer_container(self):
        candidates = [
            ("model.layers", lambda m: getattr(getattr(m, "model", None), "layers", None)),
            ("model.decoder.layers", lambda m: getattr(getattr(getattr(m, "model", None), "decoder", None), "layers", None)),
            ("transformer.h", lambda m: getattr(getattr(m, "transformer", None), "h", None)),
            ("gpt_neox.layers", lambda m: getattr(getattr(m, "gpt_neox", None), "layers", None)),
            ("encoder.layer", lambda m: getattr(getattr(m, "encoder", None), "layer", None)),
            ("model.encoder.layers", lambda m: getattr(getattr(getattr(m, "model", None), "encoder", None), "layers", None)),
        ]
        for label, getter in candidates:
            container = getter(self.model)
            if isinstance(container, nn.ModuleList) and len(container) > 0:
                parts = label.split(".")
                parent = self.model
                for p in parts[:-1]:
                    parent = getattr(parent, p)
                return parent, parts[-1], container

        best = None
        for _, module in self.model.named_modules():
            for attr, child in module.named_children():
                if isinstance(child, nn.ModuleList) and len(child) >= 2:
                    if best is None or len(child) > len(best[2]):
                        best = (module, attr, child)
        if best is not None:
            return best
        raise ValueError("Unsupported architecture: could not locate a transformer layer ModuleList.")

    def get_decoder_layers(self) -> nn.ModuleList:
        parent, attr, container = self._locate_layer_container()
        self._layers_parent = parent
        self._layers_attr = attr
        return container

    def _load_tokenizer_with_fallback(self, source: str, hf_kwargs: dict):
        try:
            return AutoTokenizer.from_pretrained(source, **hf_kwargs)
        except Exception as fast_exc:
            self.log(
                f"[TOKENIZER WARN] Fast tokenizer failed ({type(fast_exc).__name__}: {fast_exc}). "
                "Retrying with use_fast=False..."
            )
            try:
                return AutoTokenizer.from_pretrained(source, use_fast=False, **hf_kwargs)
            except Exception as slow_exc:
                raise RuntimeError(
                    f"Could not load tokenizer for '{source}'. "
                    "If this is a GGUF repo (such as *-GGUF), Hugging Face AutoTokenizer is not supported; "
                    "use a Safetensors/PyTorch model folder or 'llama-cpp-python'."
                ) from slow_exc

    def load_model(
        self,
        model_source: str,
        dtype_str: str = "auto",
        source_mode: str = "auto",
        model_type: str = "auto",
        work_drive: str | None = None,
        copy_to_work_drive: bool = False,
    ):
        if not HF_AVAILABLE and not self.reload_hf_modules():
            raise RuntimeError(
                "Missing ML libraries. Click 'Install Deps' or run: "
                f"{sys.executable} -m pip install torch transformers accelerate safetensors huggingface_hub tokenizers sentencepiece protobuf"
            )

        if work_drive:
            self.configure_work_drive(work_drive)

        cleaned = model_source.strip().strip('"').strip("'")
        if not cleaned:
            raise ValueError("Model ID or local path cannot be empty.")

        expanded = os.path.abspath(os.path.expanduser(cleaned))
        exists_locally = os.path.exists(expanded)

        if source_mode == "local" and not exists_locally:
            raise FileNotFoundError(f"Local model path not found: {expanded}")

        self.is_local_model = (source_mode == "local") or (source_mode == "auto" and exists_locally)
        if self.is_local_model:
            resolved = resolve_hf_snapshot_dir(expanded)
            if copy_to_work_drive and work_drive:
                resolved = self.stage_model_to_work_drive(resolved, work_drive)
            self.model_id = resolved
        else:
            self.model_id = cleaned

        gguf_path = find_gguf_file(self.model_id) if self.is_local_model else None
        has_hf_config = self.is_local_model and os.path.isfile(os.path.join(self.model_id, "config.json"))
        if model_type == "gguf" or (model_type == "auto" and gguf_path and not has_hf_config):
            if importlib.util.find_spec("llama_cpp") is None:
                raise RuntimeError(
                    f"Detected GGUF file ({gguf_path or self.model_id}). "
                    "GGUF models do not have Hugging Face tokenizer files and require 'llama-cpp-python' "
                    "for inference; PyTorch layer/MLP carving requires a Safetensors/PyTorch model folder."
                )
            from llama_cpp import Llama
            self.progress(10.0, "Loading GGUF model via llama-cpp-python...", indeterminate=True)
            self.model = Llama(model_path=gguf_path or self.model_id, n_gpu_layers=-1 if self.device == "cuda" else 0)
            self.tokenizer = None
            self.model_kind = "gguf"
            self.layer_stats = []
            self.mlp_neuron_scores = {}
            self.is_carved = False
            self.log(f"[LOADED GGUF] {gguf_path or self.model_id} (inference-only; PyTorch carving disabled).")
            self.progress(15.0, "GGUF model loaded.")
            return 0, 0

        location_label = "LOCAL DISK" if self.is_local_model else "HF HUB"
        self.progress(5.0, f"Step 1/7: Loading tokenizer ({location_label})...", indeterminate=True)
        self.log(f"[STEP 1] Loading tokenizer & model ({location_label}) '{self.model_id}' on {self.device.upper()}...")

        if dtype_str == "float16":
            torch_dtype = torch.float16
        elif dtype_str == "bfloat16":
            torch_dtype = torch.bfloat16
        elif dtype_str == "float32":
            torch_dtype = torch.float32
        else:
            torch_dtype = (
                torch.bfloat16
                if (self.device == "cuda" and torch.cuda.is_bf16_supported())
                else (torch.float16 if self.device == "cuda" else torch.float32)
            )

        hf_kwargs = {
            "trust_remote_code": True,
            "local_files_only": self.is_local_model,
        }

        self.tokenizer = self._load_tokenizer_with_fallback(self.model_id, hf_kwargs)
        if getattr(self.tokenizer, "pad_token", None) is None and getattr(self.tokenizer, "eos_token", None) is not None:
            self.tokenizer.pad_token = self.tokenizer.eos_token

        self.progress(10.0, f"Step 1/7: Loading weights ({location_label})...", indeterminate=True)
        load_kwargs = {
            "torch_dtype": torch_dtype,
            **hf_kwargs,
        }
        if self.device == "cuda":
            load_kwargs["device_map"] = "auto"

        if model_type == "causal":
            loaders = [("causal", AutoModelForCausalLM)]
        elif model_type == "seq2seq":
            loaders = [("seq2seq", AutoModelForSeq2SeqLM)]
        elif model_type == "base":
            loaders = [("base", AutoModel)]
        else:
            loaders = [
                ("causal", AutoModelForCausalLM),
                ("seq2seq", AutoModelForSeq2SeqLM),
                ("base", AutoModel),
            ]

        last_err = None
        self.model = None
        for kind, cls in loaders:
            try:
                self.model = cls.from_pretrained(self.model_id, **load_kwargs)
                self.model_kind = kind
                break
            except Exception as exc:
                last_err = exc
                self.log(f"[LOADER WARN] {cls.__name__} failed: {type(exc).__name__}: {exc}")

        if self.model is None:
            raise RuntimeError(f"Failed to load model '{self.model_id}' with any supported loader.") from last_err

        if self.device == "cpu":
            self.model.to("cpu")
        self.model.eval()

        self.layer_stats = []
        self.mlp_neuron_scores = {}
        self.is_carved = False

        layers = self.get_decoder_layers()
        total_params = sum(p.numel() for p in self.model.parameters())
        self.log(
            f"[LOADED:{self.model_kind.upper()}] {len(layers)} blocks | {total_params / 1e6:.1f}M params | dtype={torch_dtype}"
        )
        self.progress(15.0, "Step 1/7 Complete: Model loaded.")
        return len(layers), total_params

    @staticmethod
    def _find_mlp_down_module(layer: nn.Module):
        mlp = getattr(layer, "mlp", None) or getattr(layer, "feed_forward", None)
        if mlp is not None:
            for attr in ("down_proj", "c_proj", "dense_4h_to_h", "out_proj", "wo"):
                mod = getattr(mlp, attr, None)
                if isinstance(mod, nn.Module):
                    return mod
        output_mod = getattr(layer, "output", None)
        if output_mod is not None and isinstance(getattr(output_mod, "dense", None), nn.Module):
            return output_mod.dense
        return None

    def _collect_activations(self, prompts: list[str], label: str, start_pct: float, end_pct: float):
        layers = self.get_decoder_layers()
        num_layers = len(layers)

        layer_drift_accum = [0.0] * num_layers
        mlp_act_accum = {}
        hooks = []

        def make_layer_hook(idx):
            def hook(module, inputs, output):
                inp = inputs[0] if isinstance(inputs, tuple) and inputs else inputs
                out = output[0] if isinstance(output, tuple) else output
                if not isinstance(inp, torch.Tensor) or not isinstance(out, torch.Tensor):
                    return
                if inp.shape != out.shape:
                    return
                sim = F.cosine_similarity(inp.float(), out.float(), dim=-1).mean().item()
                layer_drift_accum[idx] += max(0.0, 1.0 - sim)
            return hook

        def make_mlp_hook(idx):
            def hook(module, inputs, output):
                x = inputs[0] if isinstance(inputs, tuple) and inputs else inputs
                if not isinstance(x, torch.Tensor):
                    return
                act = x.detach().float().abs().reshape(-1, x.shape[-1]).mean(dim=0).cpu()
                if idx not in mlp_act_accum:
                    mlp_act_accum[idx] = act
                else:
                    mlp_act_accum[idx] += act
            return hook

        for idx, layer in enumerate(layers):
            hooks.append(layer.register_forward_hook(make_layer_hook(idx)))
            down_mod = self._find_mlp_down_module(layer)
            if down_mod is not None:
                hooks.append(down_mod.register_forward_hook(make_mlp_hook(idx)))

        try:
            with torch.no_grad():
                total = max(1, len(prompts))
                for i, prompt in enumerate(prompts, start=1):
                    pct = start_pct + ((end_pct - start_pct) * (i / total))
                    self.progress(pct, f"Step 3/7: Probing {label} ({i}/{total})...")
                    enc = self.tokenizer(prompt, return_tensors="pt", truncation=True, max_length=256)
                    enc = {k: v.to(self.model.device) for k, v in enc.items()}
                    if self.model_kind == "seq2seq":
                        enc["decoder_input_ids"] = enc["input_ids"].clone()
                    self.model(**enc)
        finally:
            for h in hooks:
                h.remove()

        n = max(1, len(prompts))
        avg_drift = [d / n for d in layer_drift_accum]
        avg_mlp = {k: v / n for k, v in mlp_act_accum.items()}
        return avg_drift, avg_mlp

    def analyze_coding_circuits(self):
        if self.model is None or self.model_kind == "gguf":
            raise RuntimeError("Load a PyTorch/HuggingFace model first.")

        self.log("[STEP 3] Probing internal layers on Coding prompts...")
        code_drift, code_mlp = self._collect_activations(CODING_PROMPTS, "coding", 42.0, 56.0)

        self.log("[STEP 3] Probing internal layers on Non-Coding general chat prompts...")
        chat_drift, chat_mlp = self._collect_activations(NON_CODING_PROMPTS, "general chat", 56.0, 68.0)

        layers = self.get_decoder_layers()
        self.layer_stats = []
        self.mlp_neuron_scores = {}

        for idx in range(len(layers)):
            c_d = code_drift[idx]
            g_d = chat_drift[idx]
            differential = max(0.0, c_d - 0.5 * g_d)
            code_score = (0.65 * c_d) + (0.35 * differential)

            is_anchor = idx < 2 or idx >= len(layers) - 2
            if is_anchor:
                code_score += 1.0

            if idx in code_mlp and idx in chat_mlp:
                neuron_spec = code_mlp[idx] / (chat_mlp[idx] + 1e-5)
                combined_neuron = (0.6 * code_mlp[idx]) + (0.4 * neuron_spec * code_mlp[idx].mean())
                self.mlp_neuron_scores[idx] = combined_neuron

            self.layer_stats.append({
                "layer": idx,
                "code_drift": round(c_d, 5),
                "chat_drift": round(g_d, 5),
                "coding_score": round(code_score, 5),
                "anchor": is_anchor,
                "status": "KEEP (Anchor)" if is_anchor else "CANDIDATE",
            })

        ranked = sorted([s for s in self.layer_stats if not s["anchor"]], key=lambda x: x["coding_score"])
        for rank, item in enumerate(ranked):
            item["prune_rank"] = rank + 1
        for item in self.layer_stats:
            if item["anchor"]:
                item["prune_rank"] = 9999

        self.log(f"[STEP 3] Analysis complete across {len(layers)} layers.")
        self.progress(70.0, "Step 3/7 Complete: Circuits analyzed.")
        return self.layer_stats

    def get_planned_drop_indices(self, drop_layer_ratio: float) -> set[int]:
        removable = [s for s in self.layer_stats if not s["anchor"]]
        num_to_drop = min(len(removable), int(round(len(self.layer_stats) * drop_layer_ratio)))
        removable_sorted = sorted(removable, key=lambda x: x["coding_score"])
        return {item["layer"] for item in removable_sorted[:num_to_drop]}

    def carve_model(self, drop_layer_ratio: float = 0.20, prune_mlp_ratio: float = 0.0):
        if not self.layer_stats:
            raise RuntimeError("Run Step 3 Activation Analysis before carving.")
        if self.model_kind == "gguf":
            raise RuntimeError("GGUF models cannot be carved in-place with PyTorch.")
        if self.is_carved:
            raise RuntimeError("Model has already been carved. Reload the source model before carving again.")

        self.progress(72.0, "Step 4/7: Carving low-coding layers...")
        layers = self.get_decoder_layers()
        orig_count = len(layers)
        orig_params = sum(p.numel() for p in self.model.parameters())

        drop_indices = self.get_planned_drop_indices(drop_layer_ratio)
        kept_layers = nn.ModuleList([layer for idx, layer in enumerate(layers) if idx not in drop_indices])

        for new_idx, layer in enumerate(kept_layers):
            if hasattr(layer, "self_attn") and hasattr(layer.self_attn, "layer_idx"):
                layer.self_attn.layer_idx = new_idx

        setattr(self._layers_parent, self._layers_attr, kept_layers)
        if hasattr(self.model, "config") and hasattr(self.model.config, "num_hidden_layers"):
            self.model.config.num_hidden_layers = len(kept_layers)
        self.log(f"[STEP 4] Dropped {len(drop_indices)} low-coding layers: {sorted(drop_indices)}")

        mlp_sliced_layers = 0
        kept_intermediate_sizes = set()
        if prune_mlp_ratio > 0.0 and self.mlp_neuron_scores:
            kept_orig_indices = [idx for idx in range(orig_count) if idx not in drop_indices]
            total_kept = max(1, len(kept_orig_indices))
            for new_idx, old_idx in enumerate(kept_orig_indices):
                pct = 76.0 + (12.0 * ((new_idx + 1) / total_kept))
                self.progress(pct, f"Step 5/7: Slicing MLP neurons ({new_idx + 1}/{total_kept})...")
                layer = kept_layers[new_idx]
                mlp = getattr(layer, "mlp", None)
                if not (mlp is not None and all(hasattr(mlp, p) for p in ("gate_proj", "up_proj", "down_proj"))):
                    continue
                if old_idx not in self.mlp_neuron_scores:
                    continue

                scores = self.mlp_neuron_scores[old_idx]
                inter_size = scores.numel()
                raw_keep = int(inter_size * (1.0 - prune_mlp_ratio))
                keep_k = max(64, (raw_keep // 64) * 64)
                if keep_k >= inter_size:
                    kept_intermediate_sizes.add(inter_size)
                    continue

                old_gate = mlp.gate_proj
                old_up = mlp.up_proj
                old_down = mlp.down_proj
                target_device = old_gate.weight.device
                top_indices = torch.topk(scores, k=keep_k, largest=True).indices.sort().values.to(target_device)

                new_gate = nn.Linear(old_gate.in_features, keep_k, bias=old_gate.bias is not None, dtype=old_gate.weight.dtype, device=target_device)
                new_up = nn.Linear(old_up.in_features, keep_k, bias=old_up.bias is not None, dtype=old_up.weight.dtype, device=target_device)
                new_down = nn.Linear(keep_k, old_down.out_features, bias=old_down.bias is not None, dtype=old_down.weight.dtype, device=target_device)

                with torch.no_grad():
                    new_gate.weight.copy_(old_gate.weight[top_indices])
                    if old_gate.bias is not None:
                        new_gate.bias.copy_(old_gate.bias[top_indices])
                    new_up.weight.copy_(old_up.weight[top_indices])
                    if old_up.bias is not None:
                        new_up.bias.copy_(old_up.bias[top_indices])
                    new_down.weight.copy_(old_down.weight[:, top_indices])
                    if old_down.bias is not None:
                        new_down.bias.copy_(old_down.bias)

                mlp.gate_proj = new_gate
                mlp.up_proj = new_up
                mlp.down_proj = new_down
                kept_intermediate_sizes.add(keep_k)
                mlp_sliced_layers += 1

            if len(kept_intermediate_sizes) == 1 and hasattr(self.model.config, "intermediate_size"):
                self.model.config.intermediate_size = next(iter(kept_intermediate_sizes))

        if mlp_sliced_layers > 0:
            self.log(f"[STEP 5] Sliced MLP width across {mlp_sliced_layers} surviving layers (target keep {int((1 - prune_mlp_ratio) * 100)}%).")

        self.is_carved = True
        if self.device == "cuda":
            torch.cuda.empty_cache()

        new_params = sum(p.numel() for p in self.model.parameters())
        reduction_pct = (1.0 - (new_params / max(1, orig_params))) * 100.0
        self.log(
            f"[CARVED] Layers: {orig_count} -> {len(kept_layers)} | Params: {orig_params / 1e6:.1f}M -> {new_params / 1e6:.1f}M (-{reduction_pct:.1f}%)"
        )
        self.progress(88.0, "Steps 4-5 Complete: Model carved.")
        return {
            "orig_layers": orig_count,
            "new_layers": len(kept_layers),
            "dropped_layers": sorted(drop_indices),
            "orig_params": orig_params,
            "new_params": new_params,
            "reduction_pct": round(reduction_pct, 2),
        }

    @staticmethod
    def _extract_candidate_code(header_line: str, completion: str) -> str:
        text = completion.strip()
        if "```" in text:
            parts = text.split("```")
            text = parts[1] if len(parts) > 1 else parts[0]
            if text.startswith("python"):
                text = text[len("python"):].lstrip("\r\n")

        lines = text.splitlines()
        if lines and lines[0].lstrip().startswith("def "):
            return "\n".join(lines)

        body_lines = []
        for line in lines:
            if line.startswith("```") or (line and not line[0].isspace()):
                break
            body_lines.append(line)
        body = "\n".join(body_lines) if body_lines else "    return None"
        return f"{header_line}\n{body}"

    def run_coding_benchmark(self, tag: str = "BASELINE"):
        if self.model is None:
            raise RuntimeError("Load a model first.")
        if not hasattr(self.model, "generate"):
            raise RuntimeError(f"Model type '{self.model_kind}' does not support .generate() coding benchmarks.")

        step_label = "Step 2/7" if tag == "BASELINE" else "Step 6/7"
        start_pct, end_pct = (18.0, 40.0) if tag == "BASELINE" else (88.0, 96.0)
        self.log(f"[{step_label}] Running Coding Retention Benchmark ({tag})...")
        total_tests = 0
        passed_tests = 0
        syntax_valid = 0
        total_tokens = 0
        t0 = time.perf_counter()

        with torch.no_grad():
            total_tasks = max(1, len(CODING_BENCHMARK_TASKS))
            for i, task in enumerate(CODING_BENCHMARK_TASKS, start=1):
                pct = start_pct + ((end_pct - start_pct) * (i / total_tasks))
                self.progress(pct, f"{step_label}: {task['name']} ({i}/{total_tasks})...")
                enc = self.tokenizer(task["prompt"], return_tensors="pt")
                enc = {k: v.to(self.model.device) for k, v in enc.items()}
                out_ids = self.model.generate(
                    **enc,
                    max_new_tokens=96,
                    do_sample=False,
                    pad_token_id=self.tokenizer.pad_token_id,
                )
                gen_ids = out_ids[0][enc["input_ids"].shape[1]:] if self.model_kind == "causal" else out_ids[0]
                total_tokens += len(gen_ids)
                completion = self.tokenizer.decode(gen_ids, skip_special_tokens=True)

                header_line = next(l for l in task["prompt"].splitlines() if l.startswith("def "))
                candidate_code = self._extract_candidate_code(header_line, completion)

                total_tests += len(task["tests"])
                try:
                    ast.parse(candidate_code)
                    syntax_valid += 1
                    namespace = {}
                    exec(candidate_code, {}, namespace)
                    fn = namespace.get(task["func_name"])
                    if callable(fn):
                        for inp, expected in task["tests"]:
                            res = fn(*inp) if isinstance(inp, tuple) else fn(inp)
                            if res == expected:
                                passed_tests += 1
                except Exception as exc:
                    self.log(f"[BENCH WARN] {task['name']} failed: {type(exc).__name__}: {exc}")

        elapsed = max(1e-4, time.perf_counter() - t0)
        tok_per_sec = total_tokens / elapsed
        result = {
            "tag": tag,
            "syntax_passed": f"{syntax_valid}/{len(CODING_BENCHMARK_TASKS)}",
            "unit_tests_passed": f"{passed_tests}/{total_tests}",
            "pass_rate": round((passed_tests / max(1, total_tests)) * 100.0, 1),
            "tokens_per_sec": round(tok_per_sec, 1),
        }
        if tag == "BASELINE":
            self.baseline_bench = result
        else:
            self.carved_bench = result

        self.log(
            f"[BENCH {tag}] Syntax: {result['syntax_passed']} | Unit Tests: {result['unit_tests_passed']} ({result['pass_rate']}%) | Speed: {result['tokens_per_sec']} tok/s"
        )
        self.progress(end_pct, f"{step_label} Complete ({tag}).")
        return result

    def save_carved_model(self, output_dir: str, carve_summary: dict):
        if self.model is None or self.model_kind == "gguf":
            raise RuntimeError("No PyTorch model loaded to save.")
        os.makedirs(output_dir, exist_ok=True)
        self.progress(97.0, "Step 7/7: Saving weights & tokenizer...", indeterminate=True)
        self.log(f"[STEP 7] Saving carved coding model to '{output_dir}'...")
        self.model.save_pretrained(output_dir, safe_serialization=True)
        if self.tokenizer is not None:
            self.tokenizer.save_pretrained(output_dir)
        manifest = {
            "source_model": self.model_id,
            "model_kind": self.model_kind,
            "is_local_source": self.is_local_model,
            "carve_summary": carve_summary,
            "baseline_benchmark": self.baseline_bench,
            "carved_benchmark": self.carved_bench,
            "layer_analysis": self.layer_stats,
        }
        manifest_path = os.path.join(output_dir, "carve_manifest.json")
        with open(manifest_path, "w", encoding="utf-8") as f:
            json.dump(manifest, f, indent=2)
        self.log(f"[SAVED] Model + carve_manifest.json written to {output_dir}")
        self.progress(100.0, "Step 7/7 Complete: Pipeline finished.")


# ==============================================================================
# MODEL SEARCH & DOWNLOAD POPUP
# ==============================================================================
class ModelSearchDialog(tk.Toplevel):
    def __init__(self, parent: "CodingCarverGUI"):
        super().__init__(parent.root)
        self.parent = parent
        self.title("Search & Download LLMs")
        self.geometry("820x520")
        self.transient(parent.root)
        self._build()

    def _build(self):
        hub_frame = ttk.LabelFrame(self, text="Common LLM Hubs (Open in Browser)", padding=6)
        hub_frame.pack(fill="x", padx=10, pady=(8, 4))
        for label, url in COMMON_LLM_HUBS:
            ttk.Button(hub_frame, text=label, command=lambda u=url: webbrowser.open(u)).pack(side="left", padx=4)

        search_frame = ttk.LabelFrame(self, text="Search Hugging Face Hub", padding=8)
        search_frame.pack(fill="both", expand=True, padx=10, pady=4)

        top_row = ttk.Frame(search_frame)
        top_row.pack(fill="x", pady=(0, 6))
        ttk.Label(top_row, text="Query:").pack(side="left")
        self.query_var = tk.StringVar(value=self.parent.last_search_query or "Qwen2.5-Coder")
        entry = ttk.Entry(top_row, textvariable=self.query_var, width=42)
        entry.pack(side="left", padx=6, fill="x", expand=True)
        entry.bind("<Return>", lambda _e: self.on_search())
        ttk.Button(top_row, text="Search", command=self.on_search).pack(side="left", padx=4)
        ttk.Button(top_row, text="Download Selected", command=self.on_download_selected).pack(side="left", padx=4)
        ttk.Button(top_row, text="Use ID Only", command=self.on_use_selected).pack(side="left", padx=4)

        cols = ("id", "format", "pipeline", "downloads", "likes")
        self.tree = ttk.Treeview(search_frame, columns=cols, show="headings", height=12)
        for col, title, width, anchor in [
            ("id", "Model Repo ID", 360, "w"),
            ("format", "Format", 100, "center"),
            ("pipeline", "Pipeline", 120, "center"),
            ("downloads", "Downloads", 100, "e"),
            ("likes", "Likes", 70, "e"),
        ]:
            self.tree.heading(col, text=title)
            self.tree.column(col, width=width, anchor=anchor)
        sb = ttk.Scrollbar(search_frame, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        self.tree.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")

        url_frame = ttk.LabelFrame(self, text="Direct URL Download (Any Website)", padding=8)
        url_frame.pack(fill="x", padx=10, pady=(4, 10))
        self.url_var = tk.StringVar()
        ttk.Entry(url_frame, textvariable=self.url_var).pack(side="left", fill="x", expand=True, padx=(0, 6))
        ttk.Button(url_frame, text="Download URL to Work Drive", command=self.on_download_url).pack(side="left")

        self.status_lbl = ttk.Label(self, text="Enter a search term or paste a direct download URL.")
        self.status_lbl.pack(fill="x", padx=12, pady=(0, 6))

    def on_search(self):
        query = self.query_var.get().strip()
        if not query:
            return
        self.parent.last_search_query = query
        self.parent.persist_settings(silent=True)
        self.status_lbl.config(text=f"Searching Hugging Face for '{query}'...")

        def worker():
            try:
                rows = search_huggingface_models(query, limit=35)
                def _fill():
                    self.tree.delete(*self.tree.get_children())
                    for r in rows:
                        self.tree.insert(
                            "",
                            "end",
                            values=(r["id"], r["format"], r["pipeline"], f"{r['downloads']:,}", f"{r['likes']:,}"),
                        )
                    self.status_lbl.config(text=f"Found {len(rows)} models.")
                self.after(0, _fill)
            except Exception as exc:
                err = str(exc)
                self.after(0, lambda m=err: self.status_lbl.config(text=f"Search failed: {m}"))

        threading.Thread(target=worker, daemon=True).start()

    def _selected_repo(self) -> str | None:
        sel = self.tree.selection()
        if not sel:
            messagebox.showinfo("Select a Model", "Select a model row from the search results first.", parent=self)
            return None
        return self.tree.item(sel[0], "values")[0]

    def on_use_selected(self):
        repo_id = self._selected_repo()
        if not repo_id:
            return
        self.parent.model_var.set(repo_id)
        self.parent.source_mode_var.set("hf")
        self.parent.persist_settings(silent=True)
        self.parent.append_log(f"[SEARCH] Selected Hugging Face repo: {repo_id}")
        self.destroy()

    def on_download_selected(self):
        repo_id = self._selected_repo()
        if not repo_id:
            return
        work_drv = self.parent.work_drive_var.get()
        self.status_lbl.config(text=f"Queued download of '{repo_id}' to {work_drv}...")

        def task():
            local_path = self.parent.engine.download_hf_model(repo_id, work_drv)
            def _done():
                self.parent.model_var.set(local_path)
                self.parent.source_mode_var.set("local")
                self.parent.stage_var.set(False)
                self.parent.persist_settings(silent=True)
            self.parent.root.after(0, _done)

        self.parent._run_bg(task)
        self.destroy()

    def on_download_url(self):
        url = self.url_var.get().strip()
        if not url:
            return
        work_drv = self.parent.work_drive_var.get()

        def task():
            dest_path = self.parent.engine.download_direct_url(url, work_drv)
            target = os.path.dirname(dest_path) if dest_path.lower().endswith(".gguf") else dest_path
            def _done():
                self.parent.model_var.set(target)
                self.parent.source_mode_var.set("local")
                self.parent.stage_var.set(False)
                self.parent.persist_settings(silent=True)
            self.parent.root.after(0, _done)

        self.parent._run_bg(task)
        self.destroy()


# ==============================================================================
# TKINTER DESKTOP GUI
# ==============================================================================
class CodingCarverGUI:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("Surgical Coding Model Carver — Layer & MLP Circuit Extractor")
        self.root.geometry("1260x840")
        self.carve_summary = {}
        self.state_lock = threading.Lock()
        self.drives = detect_available_drives()
        self.lm_studio_dirs = detect_lm_studio_model_dirs(self.drives)
        self.saved_settings, self.settings_path = load_saved_settings()
        self.last_search_query = str(self.saved_settings.get("last_search_query") or "Qwen2.5-Coder")
        self.engine = CodingModelCarverEngine(self.append_log, self.update_progress)
        self._busy = False
        self._job_start = None
        self._action_buttons = []
        self._build_ui()
        self._apply_saved_settings_to_engine()
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)
        self._tick_timer()

    def _collect_settings(self) -> dict:
        return {
            "source_drive": self.drive_var.get(),
            "work_drive": self.work_drive_var.get(),
            "copy_to_work_drive": bool(self.stage_var.get()),
            "source_mode": self.source_mode_var.get(),
            "model_type": self.model_type_var.get(),
            "dtype": self.dtype_var.get(),
            "model_source": self.model_var.get(),
            "layer_drop_pct": float(self.layer_drop_var.get()),
            "mlp_drop_pct": float(self.mlp_drop_var.get()),
            "last_search_query": self.last_search_query,
        }

    def persist_settings(self, silent: bool = False):
        work_drv = self.work_drive_var.get()
        try:
            saved_path = save_settings_json(self._collect_settings(), work_drive=work_drv)
            self.settings_path = saved_path
            if not silent:
                self.append_log(f"[SETTINGS] Saved to {saved_path}")
        except Exception as exc:
            if not silent:
                self.append_log(f"[SETTINGS WARN] {exc}")

    def _apply_saved_settings_to_engine(self):
        work_drv = self.work_drive_var.get()
        if work_drv:
            self.engine.configure_work_drive(work_drv)
        if self.settings_path:
            self.append_log(f"[SETTINGS] Loaded saved config from {self.settings_path}")

    def _on_close(self):
        self.persist_settings(silent=True)
        self.root.destroy()

    def _build_ui(self):
        cfg_frame = ttk.LabelFrame(self.root, text="1. Source Drive, Work/Output Drive, Search & Carving Controls", padding=10)
        cfg_frame.pack(fill="x", padx=10, pady=6)

        default_source_drive = "I:\\" if "I:\\" in self.drives else self.drives[0]
        saved_source = self.saved_settings.get("source_drive")
        if saved_source in self.drives:
            default_source_drive = saved_source

        default_work_drive = "I:\\" if "I:\\" in self.drives else self.drives[0]
        saved_work = self.saved_settings.get("work_drive")
        if saved_work in self.drives:
            default_work_drive = saved_work

        ttk.Label(cfg_frame, text="Source Drive:").grid(row=0, column=0, sticky="w")
        self.drive_var = tk.StringVar(value=default_source_drive)
        self.drive_combo = ttk.Combobox(
            cfg_frame,
            textvariable=self.drive_var,
            values=self.drives,
            width=8,
            state="readonly",
        )
        self.drive_combo.grid(row=0, column=1, sticky="w", padx=(6, 0))
        self.drive_combo.bind("<<ComboboxSelected>>", self._on_drive_changed)

        ttk.Label(cfg_frame, text="Work/Out Drive:").grid(row=0, column=1, sticky="e", padx=(0, 4))
        self.work_drive_var = tk.StringVar(value=default_work_drive)
        self.work_drive_combo = ttk.Combobox(
            cfg_frame,
            textvariable=self.work_drive_var,
            values=self.drives,
            width=8,
            state="readonly",
        )
        self.work_drive_combo.grid(row=0, column=2, sticky="w", padx=4)
        self.work_drive_combo.bind("<<ComboboxSelected>>", self._on_work_drive_changed)

        self.stage_var = tk.BooleanVar(value=bool(self.saved_settings.get("copy_to_work_drive", True)))
        ttk.Checkbutton(
            cfg_frame,
            text="Copy to Work Drive",
            variable=self.stage_var,
            command=lambda: self.persist_settings(silent=True),
        ).grid(row=0, column=2, sticky="e", padx=(0, 4))

        ttk.Label(cfg_frame, text="Source:").grid(row=0, column=3, sticky="w", padx=(6, 0))
        self.source_mode_var = tk.StringVar(value=self.saved_settings.get("source_mode", "auto"))
        src_combo = ttk.Combobox(
            cfg_frame,
            textvariable=self.source_mode_var,
            values=["auto", "local", "hf"],
            width=7,
            state="readonly",
        )
        src_combo.grid(row=0, column=3, sticky="e", padx=2)
        src_combo.bind("<<ComboboxSelected>>", lambda _e: self.persist_settings(silent=True))

        ttk.Label(cfg_frame, text="Type:").grid(row=0, column=4, sticky="w", padx=(6, 0))
        self.model_type_var = tk.StringVar(value=self.saved_settings.get("model_type", "auto"))
        type_combo = ttk.Combobox(
            cfg_frame,
            textvariable=self.model_type_var,
            values=["auto", "causal", "seq2seq", "base", "gguf"],
            width=8,
            state="readonly",
        )
        type_combo.grid(row=0, column=4, sticky="e", padx=2)
        type_combo.bind("<<ComboboxSelected>>", lambda _e: self.persist_settings(silent=True))

        ttk.Label(cfg_frame, text="Model ID / Folder:").grid(row=1, column=0, sticky="w", pady=(8, 0))
        self.model_var = tk.StringVar(value=self.saved_settings.get("model_source", "Qwen/Qwen2.5-Coder-1.5B-Instruct"))
        ttk.Entry(cfg_frame, textvariable=self.model_var, width=54).grid(
            row=1, column=1, columnspan=3, padx=6, pady=(8, 0), sticky="ew"
        )
        browse_btns = ttk.Frame(cfg_frame)
        browse_btns.grid(row=1, column=4, padx=6, pady=(8, 0), sticky="w")
        ttk.Button(browse_btns, text="Browse...", command=self.on_browse_model).pack(side="left", padx=(0, 4))
        ttk.Button(browse_btns, text="LM Studio", command=self.on_select_lm_studio).pack(side="left", padx=(0, 4))
        ttk.Button(browse_btns, text="Search & Download", command=self.on_open_search).pack(side="left")

        ttk.Label(cfg_frame, text="Precision:").grid(row=2, column=0, sticky="w", pady=(8, 0))
        self.dtype_var = tk.StringVar(value=self.saved_settings.get("dtype", "auto"))
        dtype_combo = ttk.Combobox(
            cfg_frame,
            textvariable=self.dtype_var,
            values=["auto", "bfloat16", "float16", "float32"],
            width=10,
            state="readonly",
        )
        dtype_combo.grid(row=2, column=1, sticky="w", padx=6, pady=(8, 0))
        dtype_combo.bind("<<ComboboxSelected>>", lambda _e: self.persist_settings(silent=True))

        ttk.Label(cfg_frame, text="Drop Layers (%):").grid(row=2, column=1, sticky="e", padx=(0, 4), pady=(8, 0))
        self.layer_drop_var = tk.DoubleVar(value=float(self.saved_settings.get("layer_drop_pct", 20.0)))
        ttk.Scale(
            cfg_frame,
            from_=0.0,
            to=50.0,
            variable=self.layer_drop_var,
            orient="horizontal",
            length=150,
            command=self._update_slider_labels,
        ).grid(row=2, column=2, sticky="w", padx=4, pady=(8, 0))
        self.layer_drop_lbl = ttk.Label(cfg_frame, text=f"{int(self.layer_drop_var.get())}%")
        self.layer_drop_lbl.grid(row=2, column=2, sticky="e", padx=8, pady=(8, 0))

        ttk.Label(cfg_frame, text="Slice MLP (%):").grid(row=2, column=3, sticky="w", padx=(6, 0), pady=(8, 0))
        self.mlp_drop_var = tk.DoubleVar(value=float(self.saved_settings.get("mlp_drop_pct", 15.0)))
        ttk.Scale(
            cfg_frame,
            from_=0.0,
            to=50.0,
            variable=self.mlp_drop_var,
            orient="horizontal",
            length=150,
            command=self._update_slider_labels,
        ).grid(row=2, column=3, sticky="e", padx=2, pady=(8, 0))
        self.mlp_drop_lbl = ttk.Label(cfg_frame, text=f"{int(self.mlp_drop_var.get())}%")
        self.mlp_drop_lbl.grid(row=2, column=4, sticky="w", padx=6, pady=(8, 0))

        btn_frame = ttk.LabelFrame(self.root, text="2. 7-Step Extraction Pipeline", padding=8)
        btn_frame.pack(fill="x", padx=10, pady=4)
        self.btn_deps = ttk.Button(btn_frame, text="Install Deps", command=self.on_install_deps)
        self.btn_load = ttk.Button(btn_frame, text="Step 1: Load Model", command=self.on_load)
        self.btn_bench_base = ttk.Button(btn_frame, text="Step 2: Baseline Bench", command=lambda: self.on_bench("BASELINE"))
        self.btn_analyze = ttk.Button(btn_frame, text="Step 3: Analyze Circuits", command=self.on_analyze)
        self.btn_carve = ttk.Button(btn_frame, text="Step 4-5: Carve Smaller Model", command=self.on_carve)
        self.btn_bench_carved = ttk.Button(btn_frame, text="Step 6: Verify Coding", command=lambda: self.on_bench("CARVED"))
        self.btn_save = ttk.Button(btn_frame, text="Step 7: Save Model", command=self.on_save)
        self.btn_save_cfg = ttk.Button(btn_frame, text="Save Settings", command=lambda: self.persist_settings(silent=False))
        self._action_buttons = [
            self.btn_deps,
            self.btn_load,
            self.btn_bench_base,
            self.btn_analyze,
            self.btn_carve,
            self.btn_bench_carved,
            self.btn_save,
            self.btn_save_cfg,
        ]
        for btn in self._action_buttons:
            btn.pack(side="left", padx=4)

        prog_frame = ttk.LabelFrame(self.root, text="Overall Pipeline Progress", padding=8)
        prog_frame.pack(fill="x", padx=10, pady=4)
        prog_frame.columnconfigure(0, weight=1)

        self.progress_var = tk.DoubleVar(value=0.0)
        self.progress_bar = ttk.Progressbar(
            prog_frame,
            variable=self.progress_var,
            maximum=100.0,
            mode="determinate",
        )
        self.progress_bar.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 4))

        self.status_var = tk.StringVar(value="Idle — Ready to search, download, or load a model.")
        ttk.Label(prog_frame, textvariable=self.status_var).grid(row=1, column=0, sticky="w")

        self.pct_timer_var = tk.StringVar(value="0.0% | Ready")
        ttk.Label(prog_frame, textvariable=self.pct_timer_var).grid(row=1, column=1, sticky="e")

        table_frame = ttk.LabelFrame(self.root, text="3. Layer-by-Layer Coding Specificity Map", padding=8)
        table_frame.pack(fill="both", expand=True, padx=10, pady=4)
        cols = ("layer", "code_drift", "chat_drift", "coding_score", "prune_rank", "status")
        self.tree = ttk.Treeview(table_frame, columns=cols, show="headings", height=11)
        headings = {
            "layer": "Layer #",
            "code_drift": "Coding Drift",
            "chat_drift": "General Chat Drift",
            "coding_score": "Coding Specificity Score",
            "prune_rank": "Prune Order (1=First)",
            "status": "Action Status",
        }
        for c, title in headings.items():
            self.tree.heading(c, text=title)
            self.tree.column(c, width=155, anchor="center")
        scrollbar = ttk.Scrollbar(table_frame, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=scrollbar.set)
        self.tree.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")

        log_frame = ttk.LabelFrame(self.root, text="4. Pipeline Telemetry & Benchmark Log", padding=8)
        log_frame.pack(fill="both", expand=True, padx=10, pady=(4, 10))
        self.log_box = scrolledtext.ScrolledText(log_frame, height=10, font=("Consolas", 9), bg="#11161d", fg="#d8e2ec")
        self.log_box.pack(fill="both", expand=True)

    def _set_busy(self, busy: bool):
        self._busy = busy
        state = "disabled" if busy else "normal"
        for btn in self._action_buttons:
            btn.config(state=state)
        if busy:
            self._job_start = time.perf_counter()
        else:
            self._job_start = None
            self.progress_bar.stop()
            self.progress_bar.config(mode="determinate")

    def _tick_timer(self):
        pct = float(self.progress_var.get())
        if self._busy and self._job_start is not None:
            elapsed = int(time.perf_counter() - self._job_start)
            mins, secs = divmod(elapsed, 60)
            mode_tag = "BUSY" if str(self.progress_bar.cget("mode")) == "indeterminate" else f"{pct:.1f}%"
            self.pct_timer_var.set(f"{mode_tag} | {mins:02d}:{secs:02d}")
        else:
            self.pct_timer_var.set(f"{pct:.1f}% | Ready")
        self.root.after(250, self._tick_timer)

    def update_progress(self, pct: float, status: str, indeterminate: bool = False):
        clamped = max(0.0, min(100.0, float(pct)))

        def _apply():
            self.status_var.set(status)
            if indeterminate:
                if str(self.progress_bar.cget("mode")) != "indeterminate":
                    self.progress_bar.config(mode="indeterminate")
                    self.progress_bar.start(12)
            else:
                if str(self.progress_bar.cget("mode")) != "determinate":
                    self.progress_bar.stop()
                    self.progress_bar.config(mode="determinate")
                self.progress_var.set(clamped)
                self.pct_timer_var.set(f"{clamped:.1f}% | Running")

        self.root.after(0, _apply)

    def _on_drive_changed(self, _=None):
        self.append_log(f"[SOURCE DRIVE] Selected {self.drive_var.get()}.")
        self.persist_settings(silent=True)

    def _on_work_drive_changed(self, _=None):
        self.engine.configure_work_drive(self.work_drive_var.get())
        self.persist_settings(silent=True)

    def on_open_search(self):
        ModelSearchDialog(self)

    def on_select_lm_studio(self):
        self.lm_studio_dirs = detect_lm_studio_model_dirs(self.drives)
        if not self.lm_studio_dirs:
            default_guess = os.path.join(self.drive_var.get(), ".lmstudio", "models")
            messagebox.showinfo(
                "LM Studio Folder Not Found",
                f"No LM Studio models folder found yet.\nDefault path: {default_guess}",
            )
            return

        base_dir = self.lm_studio_dirs[0]
        selected = filedialog.askdirectory(
            title="Select Model Inside LM Studio Models Folder",
            initialdir=base_dir,
        )
        chosen = selected or base_dir
        self.model_var.set(chosen)
        self.source_mode_var.set("local")
        drive_root = os.path.splitdrive(chosen)[0] + "\\" if os.name == "nt" else "/"
        if drive_root in self.drives:
            self.drive_var.set(drive_root)
        self.persist_settings(silent=True)
        self.append_log(f"[LM STUDIO] Selected {chosen}")

    def on_browse_model(self):
        initial_dir = self.drive_var.get()
        current_val = self.model_var.get().strip().strip('"').strip("'")
        if os.path.isdir(current_val):
            initial_dir = current_val

        selected = filedialog.askdirectory(
            title="Select Local Model Folder",
            initialdir=initial_dir,
        )
        if not selected:
            return

        self.model_var.set(selected)
        self.source_mode_var.set("local")
        drive_root = os.path.splitdrive(selected)[0] + "\\" if os.name == "nt" else "/"
        if drive_root in self.drives:
            self.drive_var.set(drive_root)
        self.persist_settings(silent=True)
        self.append_log(f"[MODEL] Selected local folder: {selected}")

    def on_install_deps(self):
        def task():
            missing = [spec for _, spec in _missing_packages()]
            if not missing:
                self.append_log("[DEPS] All required packages are already installed.")
                self.update_progress(2.0, "Dependencies ready.")
                return
            self.update_progress(1.0, "Installing missing dependencies...", indeterminate=True)
            ok = ensure_dependencies(auto_install=True, log_fn=self.append_log)
            if ok and self.engine.reload_hf_modules():
                self.append_log("[DEPS] Loaded torch & transformers into current session.")
                self.update_progress(3.0, "Dependencies installed.")
            else:
                raise RuntimeError("Dependency installation did not complete. Check the log for details.")
        self._run_bg(task)

    def _update_slider_labels(self, _=None):
        self.layer_drop_lbl.config(text=f"{int(self.layer_drop_var.get())}%")
        self.mlp_drop_lbl.config(text=f"{int(self.mlp_drop_var.get())}%")

    def append_log(self, msg: str):
        def _write():
            self.log_box.insert(tk.END, msg + "\n")
            self.log_box.see(tk.END)
        self.root.after(0, _write)

    def _run_bg(self, fn):
        if self._busy:
            return
        self._set_busy(True)

        def wrapper():
            try:
                fn()
            except Exception as exc:
                err_msg = str(exc)
                self.append_log(f"[ERROR] {err_msg}")
                self.update_progress(float(self.progress_var.get()), f"Error: {err_msg}")
                self.root.after(0, lambda msg=err_msg: messagebox.showerror("Pipeline Error", msg))
            finally:
                self.root.after(0, lambda: self._set_busy(False))

        threading.Thread(target=wrapper, daemon=True).start()

    def on_load(self):
        self.persist_settings(silent=True)
        model_source = self.model_var.get()
        dtype = self.dtype_var.get()
        mode = self.source_mode_var.get()
        mtype = self.model_type_var.get()
        work_drv = self.work_drive_var.get()
        copy_first = bool(self.stage_var.get())
        self._run_bg(
            lambda: self.engine.load_model(
                model_source,
                dtype,
                mode,
                mtype,
                work_drive=work_drv,
                copy_to_work_drive=copy_first,
            )
        )

    def on_bench(self, tag: str):
        self._run_bg(lambda: self.engine.run_coding_benchmark(tag))

    def on_analyze(self):
        def task():
            stats = self.engine.analyze_coding_circuits()
            drop_ratio = self.layer_drop_var.get() / 100.0
            drop_indices = self.engine.get_planned_drop_indices(drop_ratio)

            def _populate():
                self.tree.delete(*self.tree.get_children())
                for s in stats:
                    if s["anchor"]:
                        status = "KEEP (Structural Anchor)"
                    elif s["layer"] in drop_indices:
                        status = "PRUNE (Low Coding Impact)"
                    else:
                        status = "KEEP (High Coding Core)"
                    self.tree.insert(
                        "",
                        "end",
                        values=(
                            f"Layer {s['layer']:02d}",
                            f"{s['code_drift']:.5f}",
                            f"{s['chat_drift']:.5f}",
                            f"{s['coding_score']:.5f}",
                            "-" if s["anchor"] else f"#{s['prune_rank']}",
                            status,
                        ),
                    )
            self.root.after(0, _populate)
        self._run_bg(task)

    def on_carve(self):
        def task():
            drop_ratio = self.layer_drop_var.get() / 100.0
            mlp_ratio = self.mlp_drop_var.get() / 100.0
            summary = self.engine.carve_model(drop_layer_ratio=drop_ratio, prune_mlp_ratio=mlp_ratio)
            with self.state_lock:
                self.carve_summary = summary
        self._run_bg(task)

    def on_save(self):
        self.persist_settings(silent=True)
        work_drv = self.work_drive_var.get()
        dirs = self.engine.configure_work_drive(work_drv)
        out_dir = filedialog.askdirectory(
            title="Select Output Folder for Carved Coding Model",
            initialdir=dirs["exports"],
        )
        if not out_dir:
            return
        target = os.path.join(out_dir, "carved-coding-model")
        with self.state_lock:
            summary = dict(self.carve_summary)
        self._run_bg(lambda: self.engine.save_carved_model(target, summary))


if __name__ == "__main__":
    root = tk.Tk()
    app = CodingCarverGUI(root)
    root.mainloop()