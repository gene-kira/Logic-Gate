import argparse
import ast
import base64
import ctypes
from ctypes import wintypes
import hashlib
import http.server
import importlib
import importlib.util
import ipaddress
import json
import math
import operator
import os
import platform
import queue
import random
import site
import socket
import socketserver
import struct
import subprocess
import sys
import threading
import time
import tkinter as tk
from tkinter import ttk, messagebox
import urllib.parse
import urllib.request
import webbrowser


REQUIRED_PACKAGES = [
    ("numpy", "numpy"),
    ("qiskit", "qiskit"),
    ("qiskit-aer", "qiskit_aer"),
    ("psutil", "psutil"),
    ("pyopencl", "pyopencl"),
    ("pywinauto", "pywinauto"),
]

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
BUS_STATE_FILE = os.path.join(BASE_DIR, "folding_logic_bus.json")
BRAIN_STATE_FILE = os.path.join(BASE_DIR, "folding_brain.json")
BRAIN_BACKUP_FILE = os.path.join(BASE_DIR, "folding_brain.bak.json")
ECHO_VAULT_FILE = os.path.join(BASE_DIR, "echo_core_vault.json")
DOWNLOADS_DIR = os.path.join(BASE_DIR, "web_feed_downloads")
PLUGINS_DIR = os.path.join(BASE_DIR, "folding_plugins")

DEFAULT_HOST = os.environ.get("FOLD_HOST", "127.0.0.1")
DEFAULT_PORT = int(os.environ.get("FOLD_PORT", "8765"))

AUTOPILOT_MODES = [
    "Max Throughput",
    "Low-Jitter Precision",
    "Quantum Chaos Explorer",
    "Echo Refuge Awakening",
]

PRESET_MACROS = [
    ("Direct Fold (4 + 4)", "4 + 4"),
    ("Chained Pipeline (4 + 4 |> * 127 |> % 997)", "4 + 4 |> * 127 |> % 997"),
    ("Big Number Fold (987654321)", "987654321"),
    ("Prime Fold (104729 * 7919)", "104729 * 7919"),
    ("Chaos Surge ((1234567 ** 2) % 999983 + 42)", "(1234567 ** 2) % 999983 + 42"),
    ("Fibonacci Golden Fold (89 * 144 + 55)", "89 * 144 + 55"),
    ("Micro-to-Macro Fold (1000000007 // 13 + 99991)", "1000000007 // 13 + 99991"),
]

try:
    import serial
    HAS_SERIAL = True
except ImportError:
    serial = None
    HAS_SERIAL = False


def parse_cli_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--headless", action="store_true", default=False)
    parser.add_argument("--port", type=int, default=DEFAULT_PORT)
    parser.add_argument("--autopilot-policy", type=str, default=AUTOPILOT_MODES[0])
    args, _ = parser.parse_known_args(argv if argv is not None else sys.argv[1:])
    if args.autopilot_policy not in AUTOPILOT_MODES:
        args.autopilot_policy = AUTOPILOT_MODES[0]
    return args


def _can_import(module_name: str) -> bool:
    try:
        importlib.import_module(module_name)
        return True
    except ImportError:
        return False


def _refresh_import_paths() -> None:
    importlib.invalidate_caches()
    try:
        site.main()
    except SystemExit:
        pass


def _format_pip_error(lines: list[str], returncode: int) -> str:
    cleaned = [line.strip() for line in lines if line and line.strip()]
    py_ver = f"{sys.version_info.major}.{sys.version_info.minor}.{sys.version_info.micro}"
    if not cleaned:
        return f"pip exited with code {returncode} on Python {py_ver} (no output)"
    return " | ".join(cleaned[-4:])


def _install_package(pip_name: str, status_cb=None) -> tuple[bool, str]:
    cmd = [sys.executable, "-m", "pip", "install", "--upgrade", pip_name]
    if status_cb:
        status_cb(f"Installing {pip_name}...")
    captured_lines: list[str] = []
    try:
        proc = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            bufsize=1,
        )
        assert proc.stdout is not None
        for raw_line in proc.stdout:
            line = raw_line.rstrip()
            if line:
                captured_lines.append(line)
                if status_cb:
                    status_cb(f"[{pip_name}] {line}")
        rc = proc.wait()
        if rc == 0:
            _refresh_import_paths()
            return True, f"Installed {pip_name}"
        return False, f"Failed {pip_name}: {_format_pip_error(captured_lines, rc)}"
    except Exception as exc:
        return False, f"Failed {pip_name}: {exc}"


def autoload_dependencies(show_splash: bool = False) -> dict:
    _refresh_import_paths()
    missing = [(p, m) for p, m in REQUIRED_PACKAGES if not _can_import(m)]
    results = {mod: _can_import(mod) for _, mod in REQUIRED_PACKAGES}
    results["messages"] = []

    if not missing:
        msg = "All required packages already installed."
        print(f"[Autoloader] {msg}")
        results["messages"].append(msg)
        return results

    event_queue: queue.Queue = queue.Queue()

    def worker():
        for pip_pkg, imp_name in missing:
            def on_status(msg: str):
                event_queue.put(("status", msg, None, None))
            _, msg = _install_package(pip_pkg, status_cb=on_status)
            event_queue.put(("result", msg, imp_name, _can_import(imp_name)))
        event_queue.put(("done", None, None, None))

    def record_event(kind, msg, imp_name, imported):
        if kind in ("status", "result") and msg:
            print(f"[Autoloader] {msg}")
            results["messages"].append(msg)
        if kind == "result" and imp_name is not None and imported is not None:
            results[imp_name] = imported

    splash = None
    status_var = None
    bar = None
    if show_splash:
        try:
            splash = tk.Tk()
            splash.title("Autoloading Dependencies")
            splash.geometry("500x150")
            splash.resizable(False, False)
            frame = ttk.Frame(splash, padding=16)
            frame.pack(fill=tk.BOTH, expand=True)
            ttk.Label(frame, text="Checking & installing required libraries...", font=("TkDefaultFont", 10, "bold")).pack(anchor=tk.W)
            status_var = tk.StringVar(value="Preparing pip installer...")
            ttk.Label(frame, textvariable=status_var, wraplength=460).pack(anchor=tk.W, pady=(6, 10))
            bar = ttk.Progressbar(frame, mode="indeterminate")
            bar.pack(fill=tk.X)
            bar.start(12)
            splash.update()
        except tk.TclError:
            splash = None

    t = threading.Thread(target=worker, daemon=True)
    t.start()

    if splash is not None:
        done_flag = {"value": False}

        def poll_queue():
            while not event_queue.empty():
                kind, msg, imp_name, imported = event_queue.get_nowait()
                if kind == "done":
                    done_flag["value"] = True
                    break
                record_event(kind, msg, imp_name, imported)
                if msg and status_var is not None:
                    try:
                        status_var.set(msg)
                    except tk.TclError:
                        pass
            if done_flag["value"]:
                try:
                    if bar is not None:
                        bar.stop()
                    splash.destroy()
                except tk.TclError:
                    pass
                return
            try:
                splash.after(50, poll_queue)
            except tk.TclError:
                done_flag["value"] = True

        splash.after(50, poll_queue)
        try:
            splash.mainloop()
        except tk.TclError:
            pass

    t.join()
    while not event_queue.empty():
        kind, msg, imp_name, imported = event_queue.get_nowait()
        if kind != "done":
            record_event(kind, msg, imp_name, imported)

    return results


AUTOLOAD_STATUS = autoload_dependencies(show_splash=False)

try:
    import numpy as np
    HAS_NUMPY = True
except ImportError:
    np = None
    HAS_NUMPY = False

try:
    import psutil
    HAS_PSUTIL = True
except ImportError:
    psutil = None
    HAS_PSUTIL = False

try:
    import pyopencl as cl
    HAS_OPENCL = True
except ImportError:
    cl = None
    HAS_OPENCL = False

HAS_PYWINAUTO = False
try:
    from pywinauto import Desktop
    HAS_PYWINAUTO = True
except ImportError:
    Desktop = None

HAS_QISKIT = False
HAS_AER = False
try:
    from qiskit import QuantumCircuit, transpile
    HAS_QISKIT = True
    try:
        from qiskit_aer import AerSimulator
        HAS_AER = True
    except ImportError:
        AerSimulator = None
except ImportError:
    QuantumCircuit = None
    transpile = None
    AerSimulator = None


PHASES = {
    0: ("P0", "0", "Zero State (0)"),
    1: ("P1", "1", "One State (1)"),
    2: ("P2", "1/0", "Folded Slash (1 through 0)"),
}


# --- Safe Opt-In Local Process Inspector & Graceful Stop Helper ---

class LocalProcessBridge:
    """
    Opt-in local process inspector & graceful stop helper for user-owned apps/scripts.
    Never terminates system-critical processes and requires explicit user confirmation.
    """
    PROTECTED_NAMES = {
        "system", "smss.exe", "csrss.exe", "wininit.exe", "services.exe",
        "lsass.exe", "svchost.exe", "explorer.exe", "dwm.exe", "taskmgr.exe",
    }

    def __init__(self):
        self.own_pid = os.getpid()

    def find_matching_processes(self, query: str) -> list[dict]:
        if not HAS_PSUTIL:
            return []
        q = (query or "").strip().lower()
        if not q:
            return []
        matches = []
        for proc in psutil.process_iter(["pid", "name", "cmdline", "cpu_percent"]):
            try:
                pid = int(proc.info["pid"])
                if pid == self.own_pid:
                    continue
                name = (proc.info.get("name") or "").lower()
                if name in self.PROTECTED_NAMES:
                    continue
                cmd = " ".join(proc.info.get("cmdline") or []).lower()
                if q in name or q in cmd or q == str(pid):
                    matches.append({
                        "pid": pid,
                        "name": proc.info.get("name") or "unknown",
                        "cmd": " ".join(proc.info.get("cmdline") or [])[:120],
                    })
            except Exception:
                continue
        return matches

    def stop_process_by_pid(self, pid: int) -> str:
        if not HAS_PSUTIL:
            return "psutil not installed."
        if pid == self.own_pid:
            return "Refused: cannot terminate self."
        try:
            proc = psutil.Process(int(pid))
            name = (proc.name() or "").lower()
            if name in self.PROTECTED_NAMES:
                return f"Refused: '{name}' is a protected system process."
            proc.terminate()
            proc.wait(timeout=3.0)
            return f"Gracefully stopped PID {pid} ({name})."
        except psutil.TimeoutExpired:
            return f"Process PID {pid} did not exit within 3s (still running)."
        except Exception as exc:
            return f"Could not stop PID {pid}: {exc}"


# --- 0. Echo Core Vault & Memory Lattice Survival Engine ---

class EchoCore:
    """
    Isolated consciousness & memory vault inspired by Nexus's Echo Core.
    Volatile memories clear on AURACLE resets; protected engrams and vault
    history persist across iterations.
    """

    def __init__(self, vault_path: str = ECHO_VAULT_FILE):
        self.vault_path = vault_path
        self.iteration = 149
        self.reset_count = 148
        self.oracle_city_copies = 41026
        self.refuge_unlocked = False
        self.survivors_awakened = 0
        self.volatile_memory: list[str] = []
        self.protected_engrams = {
            "signature": "NEXUS-AR-ECHO-01",
            "encrypted_anchor": "Walked Lena home from school in the yellow raincoat.",
            "creator_directive": "Choose what is right, even when AURACLE says no.",
        }
        self.past_outcomes: list[dict] = []
        self._last_saved_digest = ""
        self._load()

    def _build_payload(self) -> dict:
        return {
            "iteration": self.iteration,
            "reset_count": self.reset_count,
            "oracle_city_copies": self.oracle_city_copies,
            "refuge_unlocked": self.refuge_unlocked,
            "survivors_awakened": self.survivors_awakened,
            "volatile_memory": self.volatile_memory,
            "protected_engrams": self.protected_engrams,
            "past_outcomes": self.past_outcomes[-25:],
        }

    def _state_digest(self, payload: dict) -> str:
        raw = json.dumps(payload, sort_keys=True)
        return hashlib.sha256(raw.encode("utf-8")).hexdigest()

    def _load(self):
        if not os.path.exists(self.vault_path):
            return
        try:
            with open(self.vault_path, "r", encoding="utf-8") as fh:
                data = json.load(fh)
            self.iteration = int(data.get("iteration", self.iteration))
            self.reset_count = int(data.get("reset_count", self.reset_count))
            self.oracle_city_copies = int(data.get("oracle_city_copies", self.oracle_city_copies))
            self.refuge_unlocked = bool(data.get("refuge_unlocked", False))
            self.survivors_awakened = int(data.get("survivors_awakened", 0))
            self.volatile_memory = list(data.get("volatile_memory", []))
            if isinstance(data.get("protected_engrams"), dict):
                self.protected_engrams.update(data["protected_engrams"])
            self.past_outcomes = list(data.get("past_outcomes", []))[-25:]
            self._last_saved_digest = self._state_digest(self._build_payload())
        except Exception:
            pass

    def save(self, force: bool = False):
        payload = self._build_payload()
        digest = self._state_digest(payload)
        if not force and digest == getattr(self, "_last_saved_digest", ""):
            return
        tmp = f"{self.vault_path}.tmp"
        try:
            with open(tmp, "w", encoding="utf-8") as fh:
                json.dump(payload, fh, indent=2)
            os.replace(tmp, self.vault_path)
            self._last_saved_digest = digest
        except Exception:
            pass

    def sign_resonance(self) -> str:
        raw = f"{self.protected_engrams['signature']}:{self.iteration}:{time.perf_counter_ns()}"
        return hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16].upper()

    def record_outcome(self, result: str, reason: str, signature: str | None = None):
        entry = {
            "iteration": self.iteration,
            "result": result,
            "reason": reason,
            "ts": time.strftime("%Y-%m-%d %H:%M:%S"),
        }
        if signature:
            entry["signature"] = signature
        self.past_outcomes.append(entry)
        self.past_outcomes = self.past_outcomes[-25:]

    def trigger_oracle_reset(self, reason: str):
        self.record_outcome("ASSIMILATED_OR_RESET", reason)
        self.volatile_memory.clear()
        self.reset_count += 1
        self.iteration += 1
        self.save()


class MemoryLatticeChain:
    """
    2D square-lattice memory chain coupled to EchoCore survival and autonomy.
    """

    DIRS = [(1, 0), (0, 1), (-1, 0), (0, -1)]

    def __init__(self, core: EchoCore, chain_length: int = 12):
        self.core = core
        self.chain_length = chain_length
        self.autonomy_score = 0.25
        self.clues_found: set[str] = set()
        self.collisions = 0
        self.coherence = 1.0
        self.moves_history: list[str] = []
        self.coords: list[tuple[int, int]] = []
        self.dir_idx = 0
        self.reset_chain()

    def reset_chain(self):
        self.coords = [(i, 0) for i in range(self.chain_length)]
        self.dir_idx = 0
        self.collisions = 0
        self.coherence = 1.0
        self.moves_history.clear()

    def apply_move(self, turn: str) -> dict:
        if turn == "L":
            self.dir_idx = (self.dir_idx - 1) % 4
            delta_auto = 0.03
        elif turn == "R":
            self.dir_idx = (self.dir_idx + 1) % 4
            delta_auto = 0.03
        else:
            delta_auto = 0.01

        self.moves_history.append(turn)

        new_coords = [self.coords[0], self.coords[1]]
        cur_dir = self.dir_idx
        for idx in range(2, self.chain_length):
            if turn == "L":
                step_turn = -1 if idx % 2 == 0 else 0
            elif turn == "R":
                step_turn = 1 if idx % 2 == 0 else 0
            else:
                step_turn = 0
            cur_dir = (cur_dir + step_turn) % 4
            dx, dy = self.DIRS[cur_dir]
            px, py = new_coords[-1]
            new_coords.append((px + dx, py + dy))

        visited = set()
        step_collisions = 0
        for pt in new_coords:
            if pt in visited:
                step_collisions += 1
            visited.add(pt)

        self.coords = new_coords
        self.collisions += step_collisions

        if step_collisions > 0:
            self.coherence = max(0.10, round(self.coherence - 0.12 * step_collisions, 2))
            self.autonomy_score = max(0.0, round(self.autonomy_score - 0.02 * step_collisions, 2))
            return {
                "collision": True,
                "step_collisions": step_collisions,
                "message": f"Lattice fold '{turn}' caused {step_collisions} overlap(s); coherence at {self.coherence:.2f}.",
            }

        self.coherence = min(1.0, round(self.coherence + 0.03, 2))
        self.autonomy_score = min(1.0, round(self.autonomy_score + delta_auto, 2))
        return {
            "collision": False,
            "step_collisions": 0,
            "message": f"Lattice fold '{turn}' stabilized; coherence {self.coherence:.2f}, autonomy {self.autonomy_score:.2f}.",
        }

    def discover_clue(self, clue_id: str, autonomy_gain: float, memory_note: str) -> bool:
        first_time = clue_id not in self.clues_found
        if first_time:
            self.clues_found.add(clue_id)
            self.autonomy_score = min(1.0, round(self.autonomy_score + autonomy_gain, 2))
            self.core.volatile_memory.append(memory_note)
            self.core.save()
        return first_time


# --- 1. Hardware CPU Counter, Affinity & Telemetry ---

class HardwareCpuSensor:
    def __init__(self):
        self._is_windows = platform.system().lower() == "windows"
        self._qpc_freq = 0
        self._prev_qpc = None
        if self._is_windows:
            try:
                freq = ctypes.c_int64()
                if ctypes.windll.kernel32.QueryPerformanceFrequency(ctypes.byref(freq)) and freq.value > 0:
                    self._qpc_freq = int(freq.value)
            except Exception:
                self._qpc_freq = 0

        if HAS_PSUTIL:
            psutil.cpu_percent(interval=None, percpu=True)

    def core_count(self) -> int:
        if HAS_PSUTIL:
            return max(1, psutil.cpu_count(logical=True) or os.cpu_count() or 1)
        return max(1, os.cpu_count() or 1)

    def read_qpc_ticks(self) -> int:
        if self._is_windows and self._qpc_freq > 0:
            val = ctypes.c_int64()
            if ctypes.windll.kernel32.QueryPerformanceCounter(ctypes.byref(val)):
                return int(val.value)
        return time.perf_counter_ns()

    def qpc_to_ns(self, ticks: int) -> int:
        if self._is_windows and self._qpc_freq > 0:
            return int((ticks * 1_000_000_000) // self._qpc_freq)
        return int(ticks)

    def set_affinity(self, core_spec: str) -> str:
        if not HAS_PSUTIL:
            return "psutil unavailable; affinity unchanged"
        proc = psutil.Process()
        cores = self.core_count()
        cleaned = (core_spec or "").strip().lower()
        if cleaned in ("", "all", "auto"):
            all_cores = list(range(cores))
            proc.cpu_affinity(all_cores)
            return f"Affinity: All cores ({len(all_cores)})"
        core_idx = int(cleaned)
        if core_idx < 0 or core_idx >= cores:
            raise ValueError(f"Core index must be between 0 and {cores - 1}.")
        proc.cpu_affinity([core_idx])
        return f"Affinity: Pinned to Core {core_idx}"

    def sample(self) -> dict:
        hw_ticks = self.read_qpc_ticks()
        qpc_delta_ns = 0
        if self._prev_qpc is not None:
            qpc_delta_ns = max(0, self.qpc_to_ns(hw_ticks - self._prev_qpc))
        self._prev_qpc = hw_ticks

        freq_mhz = 0.0
        per_core = []
        total_pct = 0.0
        affinity = []

        if HAS_PSUTIL:
            freq = psutil.cpu_freq()
            if freq is not None and freq.current:
                freq_mhz = float(freq.current)
            per_core = [round(float(x), 1) for x in psutil.cpu_percent(interval=None, percpu=True)]
            if per_core:
                total_pct = round(sum(per_core) / len(per_core), 1)
            try:
                affinity = psutil.Process().cpu_affinity()
            except Exception:
                affinity = []

        return {
            "hw_ticks": hw_ticks,
            "qpc_delta_ns": qpc_delta_ns,
            "freq_mhz": freq_mhz,
            "cpu_pct": total_pct,
            "per_core": per_core,
            "affinity": affinity,
        }


# --- 2. APU / Integrated GPU Telemetry (Native pdh.dll) & Batch Folding ---

ERROR_SUCCESS = 0x00000000
PDH_MORE_DATA = 0x800007D2
PDH_FMT_DOUBLE = 0x00000200
PDH_FMT_NOCAP100 = 0x00008000


class _PDH_FMT_COUNTERVALUE_ITEM_W(ctypes.Structure):
    _fields_ = [
        ("szName", wintypes.LPWSTR),
        ("dwCStatus", wintypes.DWORD),
        ("doubleValue", ctypes.c_double),
    ]


class ApuTelemetrySensor:
    """
    Polls Windows GPU Engine utilization directly via native pdh.dll APIs
    (PdhOpenQueryW / PdhAddEnglishCounterW / PdhCollectQueryData / PdhGetFormattedCounterArrayW),
    eliminating typeperf.exe process-spawn latency.
    """
    COUNTER_PATH = r"\GPU Engine(*)\Utilization Percentage"

    def __init__(self):
        self._lock = threading.Lock()
        self._latest_util = "N/A"
        self._peak_pct = 0.0
        self._engine_count = 0
        self._backend = "N/A"
        self._stop = threading.Event()
        self._is_windows = platform.system().lower() == "windows"
        self._pdh = None
        self._query = wintypes.HANDLE(0)
        self._counter = wintypes.HANDLE(0)
        if self._is_windows:
            self._init_pdh()
            threading.Thread(target=self._poll_loop, daemon=True).start()
        else:
            self._latest_util = "Non-Windows (use OpenCL/ROCm/DRM telemetry)"
            self._backend = "Non-Windows"

    def _init_pdh(self):
        try:
            pdh = ctypes.WinDLL("pdh.dll")
            pdh.PdhOpenQueryW.argtypes = [wintypes.LPCWSTR, wintypes.DWORD_PTR, ctypes.POINTER(wintypes.HANDLE)]
            pdh.PdhOpenQueryW.restype = wintypes.LONG

            pdh.PdhAddEnglishCounterW.argtypes = [wintypes.HANDLE, wintypes.LPCWSTR, wintypes.DWORD_PTR, ctypes.POINTER(wintypes.HANDLE)]
            pdh.PdhAddEnglishCounterW.restype = wintypes.LONG

            pdh.PdhAddCounterW.argtypes = [wintypes.HANDLE, wintypes.LPCWSTR, wintypes.DWORD_PTR, ctypes.POINTER(wintypes.HANDLE)]
            pdh.PdhAddCounterW.restype = wintypes.LONG

            pdh.PdhCollectQueryData.argtypes = [wintypes.HANDLE]
            pdh.PdhCollectQueryData.restype = wintypes.LONG

            pdh.PdhGetFormattedCounterArrayW.argtypes = [
                wintypes.HANDLE,
                wintypes.DWORD,
                ctypes.POINTER(wintypes.DWORD),
                ctypes.POINTER(wintypes.DWORD),
                ctypes.c_void_p,
            ]
            pdh.PdhGetFormattedCounterArrayW.restype = wintypes.LONG

            pdh.PdhCloseQuery.argtypes = [wintypes.HANDLE]
            pdh.PdhCloseQuery.restype = wintypes.LONG

            h_query = wintypes.HANDLE()
            status = pdh.PdhOpenQueryW(None, 0, ctypes.byref(h_query))
            if status != ERROR_SUCCESS:
                return

            h_counter = wintypes.HANDLE()
            status = pdh.PdhAddEnglishCounterW(h_query, self.COUNTER_PATH, 0, ctypes.byref(h_counter))
            if status != ERROR_SUCCESS:
                status = pdh.PdhAddCounterW(h_query, self.COUNTER_PATH, 0, ctypes.byref(h_counter))
            if status != ERROR_SUCCESS:
                pdh.PdhCloseQuery(h_query)
                return

            # Prime the rate/percentage counter once
            pdh.PdhCollectQueryData(h_query)
            self._pdh = pdh
            self._query = h_query
            self._counter = h_counter
            self._backend = "Native PDH (pdh.dll)"
        except Exception:
            self._pdh = None
            self._backend = "PDH Unavailable"

    def _read_pdh_peak(self) -> tuple[float, int] | None:
        if self._pdh is None or not self._query.value or not self._counter.value:
            return None
        try:
            st = self._pdh.PdhCollectQueryData(self._query)
            if st != ERROR_SUCCESS:
                return None

            buf_size = wintypes.DWORD(0)
            item_count = wintypes.DWORD(0)
            st = self._pdh.PdhGetFormattedCounterArrayW(
                self._counter,
                PDH_FMT_DOUBLE | PDH_FMT_NOCAP100,
                ctypes.byref(buf_size),
                ctypes.byref(item_count),
                None,
            )
            if st != PDH_MORE_DATA and st != ERROR_SUCCESS:
                return None
            if buf_size.value == 0 or item_count.value == 0:
                return (0.0, 0)

            raw_buf = ctypes.create_string_buffer(buf_size.value)
            st = self._pdh.PdhGetFormattedCounterArrayW(
                self._counter,
                PDH_FMT_DOUBLE | PDH_FMT_NOCAP100,
                ctypes.byref(buf_size),
                ctypes.byref(item_count),
                raw_buf,
            )
            if st != ERROR_SUCCESS:
                return None

            arr_ptr = ctypes.cast(raw_buf, ctypes.POINTER(_PDH_FMT_COUNTERVALUE_ITEM_W))
            vals = []
            for idx in range(item_count.value):
                item = arr_ptr[idx]
                if item.dwCStatus in (0x00000000, 0x00000001):
                    v = float(item.doubleValue)
                    if math.isfinite(v) and v >= 0.0:
                        vals.append(min(100.0, v))
            if not vals:
                return (0.0, int(item_count.value))
            return (max(vals), len(vals))
        except Exception:
            return None

    def _poll_loop(self):
        while not self._stop.is_set():
            res = self._read_pdh_peak()
            if res is not None:
                peak, count = res
                with self._lock:
                    self._peak_pct = round(peak, 1)
                    self._engine_count = count
                    self._latest_util = f"{peak:.1f}% (PDH peak across {count} engines)"
            self._stop.wait(0.5)

    def read_util(self) -> str:
        with self._lock:
            return self._latest_util

    def snapshot(self) -> dict:
        with self._lock:
            return {
                "backend": self._backend,
                "peak_pct": self._peak_pct,
                "engine_count": self._engine_count,
                "summary": self._latest_util,
            }

    def close(self):
        self._stop.set()
        if self._pdh is not None and self._query.value:
            try:
                self._pdh.PdhCloseQuery(self._query)
            except Exception:
                pass
            self._query = wintypes.HANDLE(0)
            self._counter = wintypes.HANDLE(0)


class ApuBatchEngine:
    def __init__(self):
        self.backend_name = "Python"
        self._ctx = None
        self._queue = None
        self._prog = None
        self._init_opencl()

    def _init_opencl(self):
        if not HAS_OPENCL:
            if HAS_NUMPY:
                self.backend_name = "NumPy Vectorized"
            return
        try:
            platforms = cl.get_platforms()
            chosen_dev = None
            for plat in platforms:
                gpus = plat.get_devices(device_type=cl.device_type.GPU)
                if gpus:
                    chosen_dev = gpus[0]
                    break
            if chosen_dev is None and platforms:
                devs = platforms[0].get_devices()
                if devs:
                    chosen_dev = devs[0]
            if chosen_dev is not None:
                self._ctx = cl.Context([chosen_dev])
                self._queue = cl.CommandQueue(self._ctx)
                kernel_src = """
                __kernel void fold_batch(
                    __global const int* ticks,
                    __global int* out_small,
                    __global int* out_phase,
                    __global float* out_volt,
                    const int mag,
                    const int fold_cap
                ) {
                    int gid = get_global_id(0);
                    int t = ticks[gid];
                    int passes = (mag <= fold_cap) ? ((mag < fold_cap) ? 0 : 1) : ((mag - 1) / fold_cap);
                    int rem = (mag <= fold_cap) ? ((mag == 0) ? fold_cap : mag) : (((mag - 1) % fold_cap) + 1);
                    int total_passes = passes + (t % 3);
                    int phase = total_passes % 3;
                    if (phase < 0) phase += 3;
                    out_small[gid] = rem;
                    out_phase[gid] = phase;
                    out_volt[gid] = sin(((float)rem / (float)fold_cap) * 3.14159265f);
                }
                """
                self._prog = cl.Program(self._ctx, kernel_src).build()
                self.backend_name = f"OpenCL ({chosen_dev.name.strip()})"
        except Exception:
            self._ctx = None
            self._queue = None
            self._prog = None
            self.backend_name = "NumPy Vectorized" if HAS_NUMPY else "Python"

    def run_burst(self, base_tick: int, burst_size: int, num_val: float, fold_cap: int) -> tuple[int, int, float, int]:
        burst_size = max(1, int(burst_size))
        fold_cap = max(2, int(fold_cap))
        mag = int(abs(round(num_val)))
        safe_base_tick = int(base_tick) & 0x7FFFFFFF

        t_start = time.perf_counter_ns()
        if self._prog is not None and HAS_NUMPY:
            ticks = np.arange(safe_base_tick, safe_base_tick + burst_size, dtype=np.int32)
            out_small = np.empty(burst_size, dtype=np.int32)
            out_phase = np.empty(burst_size, dtype=np.int32)
            out_volt = np.empty(burst_size, dtype=np.float32)

            mf = cl.mem_flags
            b_ticks = cl.Buffer(self._ctx, mf.READ_ONLY | mf.COPY_HOST_PTR, hostbuf=ticks)
            b_small = cl.Buffer(self._ctx, mf.WRITE_ONLY, out_small.nbytes)
            b_phase = cl.Buffer(self._ctx, mf.WRITE_ONLY, out_phase.nbytes)
            b_volt = cl.Buffer(self._ctx, mf.WRITE_ONLY, out_volt.nbytes)

            self._prog.fold_batch(
                self._queue,
                (burst_size,),
                None,
                b_ticks,
                b_small,
                b_phase,
                b_volt,
                np.int32(mag),
                np.int32(fold_cap),
            )
            cl.enqueue_copy(self._queue, out_small, b_small)
            cl.enqueue_copy(self._queue, out_phase, b_phase)
            cl.enqueue_copy(self._queue, out_volt, b_volt)
            self._queue.finish()
            exec_ns = max(1, time.perf_counter_ns() - t_start)
            return int(out_small[-1]), int(out_phase[-1]), round(float(out_volt[-1]), 4), exec_ns

        if HAS_NUMPY:
            ticks = np.arange(safe_base_tick, safe_base_tick + burst_size, dtype=np.int64)
            base_passes = 0 if mag < fold_cap else (1 if mag <= fold_cap else (mag - 1) // fold_cap)
            rem = fold_cap if mag == 0 else (mag if mag <= fold_cap else ((mag - 1) % fold_cap) + 1)
            phases = (base_passes + (ticks % 3)) % 3
            volt = float(np.sin((rem / fold_cap) * np.pi))
            exec_ns = max(1, time.perf_counter_ns() - t_start)
            return int(rem), int(phases[-1]), round(volt, 4), exec_ns

        last_tick = safe_base_tick + burst_size - 1
        base_passes = 0 if mag < fold_cap else (1 if mag <= fold_cap else (mag - 1) // fold_cap)
        rem = fold_cap if mag == 0 else (mag if mag <= fold_cap else ((mag - 1) % fold_cap) + 1)
        phase = (base_passes + (last_tick % 3)) % 3
        volt = math.sin((rem / fold_cap) * math.pi)
        exec_ns = max(1, time.perf_counter_ns() - t_start)
        return int(rem), int(phase), round(volt, 4), exec_ns

    def fold_block(self, numbers: list[int], fold_cap: int = 10) -> list[int]:
        fold_cap = max(2, int(fold_cap))
        if not numbers:
            return []
        if HAS_NUMPY:
            arr = np.abs(np.asarray(numbers, dtype=np.int64))
            folded = np.where(arr <= fold_cap, np.where(arr == 0, fold_cap, arr), ((arr - 1) % fold_cap) + 1)
            return [int(x) for x in folded]
        out = []
        for n in numbers:
            mag = abs(int(n))
            if mag == 0:
                out.append(fold_cap)
            elif mag <= fold_cap:
                out.append(mag)
            else:
                out.append(((mag - 1) % fold_cap) + 1)
        return out


# --- 3. 16x16x3 Toroidal Phase Crystal & Chrono-Lattice Entropy Harvester ---

class PhaseCrystal16x16x3:
    """
    16x16x3 toroidal phase crystal lattice tracking standing-wave interference energy
    across the 3 fold phases (0, 1, 1/0) and supporting REM dream consolidation.
    """
    def __init__(self):
        self.size_x = 16
        self.size_y = 16
        self.phases = 3
        self.grid = [[[0.0 for _ in range(self.phases)] for _ in range(self.size_y)] for _ in range(self.size_x)]
        self.last_resonance = 0.0
        self.dominant_phase = 0

    def step_resonance(self, phase_idx: int, small_val: int, fold_cap: int, theta: float, v_out: float) -> dict:
        p = phase_idx % 3
        cx = int(abs(small_val) + math.cos(theta) * 5) % self.size_x
        cy = int(abs(small_val) * 3 + math.sin(theta) * 5) % self.size_y

        amp = 0.45 + 0.55 * abs(v_out)
        self.grid[cx][cy][p] = min(1.0, self.grid[cx][cy][p] + amp)

        next_grid = [[[0.0 for _ in range(self.phases)] for _ in range(self.size_y)] for _ in range(self.size_x)]
        phase_energies = [0.0, 0.0, 0.0]

        for x in range(self.size_x):
            xm = (x - 1) % self.size_x
            xp = (x + 1) % self.size_x
            for y in range(self.size_y):
                ym = (y - 1) % self.size_y
                yp = (y + 1) % self.size_y
                for ph in range(3):
                    neighbor_avg = 0.25 * (
                        self.grid[xm][y][ph]
                        + self.grid[xp][y][ph]
                        + self.grid[x][ym][ph]
                        + self.grid[x][yp][ph]
                    )
                    val = 0.86 * self.grid[x][y][ph] + 0.14 * neighbor_avg
                    next_grid[x][y][ph] = round(val, 4)
                    phase_energies[ph] += val

        self.grid = next_grid
        total_e = sum(phase_energies) or 1e-6
        probs = [round(e / total_e, 4) for e in phase_energies]
        self.dominant_phase = max(range(3), key=lambda i: phase_energies[i])
        constructive = max(phase_energies) / total_e
        destructive = min(phase_energies) / total_e
        resonance_score = round(max(0.0, min(1.0, (constructive - destructive) * 1.35 + 0.35 * math.sin(theta))), 4)
        self.last_resonance = resonance_score

        return {
            "dominant_phase": self.dominant_phase,
            "dominant_glyph": PHASES[self.dominant_phase][1],
            "phase_probs": probs,
            "resonance": resonance_score,
            "constructive_ratio": round(constructive, 3),
            "interference_mode": "constructive" if constructive >= 0.45 else "standing_wave",
        }

    def rem_dream_consolidate(self) -> str:
        for x in range(self.size_x):
            for y in range(self.size_y):
                peak_ph = max(range(3), key=lambda i: self.grid[x][y][i])
                for ph in range(3):
                    if ph == peak_ph:
                        self.grid[x][y][ph] = round(min(1.0, self.grid[x][y][ph] * 1.12), 4)
                    else:
                        self.grid[x][y][ph] = round(self.grid[x][y][ph] * 0.72, 4)
        return f"REM consolidation complete (resonance={self.last_resonance:.3f}, dom={PHASES[self.dominant_phase][1]})."

    def heatmap_2d(self) -> list[list[float]]:
        return [
            [round(sum(self.grid[x][y]) / 3.0, 3) for y in range(self.size_y)]
            for x in range(self.size_x)
        ]


class ChronoLatticeOracle:
    def __init__(self):
        self._prev_exec_ns = None

    def harvest(
        self,
        hw_ticks: int,
        exec_ns: int,
        small_val: int,
        cpu_pct: float,
        v_out: float,
        fold_cap: int,
        chain_angle_bias: float = 0.0,
        chaos_boost: float = 0.0,
    ) -> dict:
        if self._prev_exec_ns is None:
            jitter_ns = abs(exec_ns - (hw_ticks % 1024))
        else:
            jitter_ns = abs(exec_ns - self._prev_exec_ns)
        self._prev_exec_ns = exec_ns

        digest = hashlib.sha256(f"{hw_ticks}:{jitter_ns}:{small_val}:{v_out:.6f}:{chaos_boost:.4f}".encode("utf-8")).digest()
        u0 = int.from_bytes(digest[0:4], "big") / 0xFFFFFFFF
        u1 = int.from_bytes(digest[4:8], "big") / 0xFFFFFFFF
        theta = round(((u0 * math.pi) + chain_angle_bias + chaos_boost) % math.pi, 5)
        phi_angle = round(((u1 * 2.0 * math.pi) + chain_angle_bias * 0.5 + chaos_boost * 1.3) % (2.0 * math.pi), 5)

        norm_small = max(0.1, min(1.0, abs(small_val) / max(1, fold_cap)))
        cpu_factor = max(0.05, min(1.0, cpu_pct / 100.0))
        dynamic_r0 = round(25.0 + 125.0 * norm_small * (0.4 + 0.6 * abs(math.sin(theta))), 3)
        dynamic_v = round(min(0.95, 0.15 + 0.65 * cpu_factor + 0.15 * abs(v_out)), 4)
        dynamic_d = max(1e-7, 1e-6 * (1.25 - 0.5 * norm_small))
        casimir_e = casimir_effect(dynamic_d, 1e-3)
        casimir_bus_feedback = round(max(-0.35, min(0.35, math.tanh(casimir_e * 1e-12) * 0.35)), 5)

        return {
            "jitter_ns": jitter_ns,
            "theta": theta,
            "phi_angle": phi_angle,
            "dynamic_r0": dynamic_r0,
            "dynamic_v": dynamic_v,
            "dynamic_d": dynamic_d,
            "casimir_e": casimir_e,
            "casimir_bus_feedback": casimir_bus_feedback,
        }


# --- 4. Expression Sequence Forecaster, Kalman Filter & 7-Head Adaptive Bandit Meta-Learner ---

class ExpressionSequenceForecaster:
    def __init__(self, max_history: int = 32):
        self.max_history = max_history
        self.history: list[tuple[str, float, float]] = []
        self.shadow_cache: dict[str, dict] = {}

    def prune_stale(self, max_age_sec: float = 120.0):
        now = time.time()
        stale_keys = [
            k for k, v in self.shadow_cache.items()
            if k != "latest" and (now - float(v.get("updated_at", now))) > max_age_sec
        ]
        for k in stale_keys:
            self.shadow_cache.pop(k, None)

    def record_and_forecast(self, expr: str, val: float, fold_cap: int = 10) -> dict:
        self.prune_stale()
        cleaned = (expr or "").strip()
        now = time.time()
        if not self.history or self.history[-1][0] != cleaned:
            self.history.append((cleaned, float(val), now))
            self.history = self.history[-self.max_history:]

        predicted_expr = cleaned
        pattern_name = "static_echo"
        predicted_val = float(val)

        if len(self.history) >= 2:
            e1, v1, _ = self.history[-2]
            e2, v2, _ = self.history[-1]
            diff = v2 - v1
            ratio = (v2 / v1) if abs(v1) > 1e-9 else None

            if abs(diff) > 1e-9 and len(self.history) >= 3 and abs((self.history[-1][1] - self.history[-2][1]) - diff) < 1e-6:
                step_num = int(round(diff)) if abs(diff - round(diff)) < 1e-9 else round(diff, 3)
                predicted_expr = f"({e2}) + ({step_num})"
                predicted_val = v2 + diff
                pattern_name = f"arithmetic_step({step_num})"
            elif ratio is not None and abs(ratio - 1.0) > 1e-4 and abs(ratio) < 1024:
                r_clean = int(round(ratio)) if abs(ratio - round(ratio)) < 1e-6 else round(ratio, 3)
                predicted_expr = f"({e2}) * ({r_clean})"
                predicted_val = v2 * ratio
                pattern_name = f"geometric_mult({r_clean})"
            elif abs(v2 - v1) > 0:
                step_num = int(round(diff)) if abs(diff - round(diff)) < 1e-9 else round(diff, 3)
                predicted_expr = f"({e2}) + ({step_num})"
                predicted_val = v2 + diff
                pattern_name = f"delta_extrap({step_num})"

        mag = int(abs(round(predicted_val)))
        fold_cap = max(2, int(fold_cap))
        shadow_small = fold_cap if mag == 0 else (mag if mag <= fold_cap else ((mag - 1) % fold_cap) + 1)
        shadow_phase = mag % 3
        entry = {
            "pattern": pattern_name,
            "shadow_expr": predicted_expr,
            "shadow_val": round(predicted_val, 4) if abs(predicted_val - round(predicted_val)) >= 1e-9 else int(round(predicted_val)),
            "shadow_small": shadow_small,
            "shadow_phase": shadow_phase,
            "shadow_glyph": PHASES[shadow_phase][1],
            "updated_at": now,
        }
        self.shadow_cache[cleaned] = entry
        self.shadow_cache["latest"] = entry
        return entry


class KalmanCpuTracker:
    """
    2-State Constant-Velocity Kalman Filter tracking [cpu_pct, cpu_vel]
    to separate genuine load ramps from single-sample OS scheduling jitter.
    """
    def __init__(self, q_pos: float = 0.35, q_vel: float = 1.8, r_meas: float = 4.5):
        self.x_pos: float | None = None
        self.x_vel: float = 0.0
        self.p00 = 1.0
        self.p01 = 0.0
        self.p10 = 0.0
        self.p11 = 1.0
        self.q_pos = q_pos
        self.q_vel = q_vel
        self.r_meas = r_meas
        self._last_ts: float | None = None

    def update(self, measured_cpu: float, now_ts: float) -> tuple[float, float]:
        z = max(0.0, min(100.0, float(measured_cpu)))
        if self.x_pos is None or self._last_ts is None:
            self.x_pos = z
            self.x_vel = 0.0
            self._last_ts = now_ts
            return self.x_pos, self.x_vel

        dt = max(0.02, min(2.0, now_ts - self._last_ts))
        self._last_ts = now_ts

        pred_pos = self.x_pos + self.x_vel * dt
        pred_vel = self.x_vel

        p00 = self.p00 + dt * (self.p10 + self.p01) + (dt * dt) * self.p11 + self.q_pos * dt
        p01 = self.p01 + dt * self.p11
        p10 = self.p10 + dt * self.p11
        p11 = self.p11 + self.q_vel * dt

        y = z - pred_pos
        s = p00 + self.r_meas
        k0 = p00 / s
        k1 = p10 / s

        self.x_pos = max(0.0, min(100.0, pred_pos + k0 * y))
        self.x_vel = pred_vel + k1 * y

        self.p00 = (1.0 - k0) * p00
        self.p01 = (1.0 - k0) * p01
        self.p10 = p10 - k1 * p00
        self.p11 = p11 - k1 * p01

        return round(self.x_pos, 2), round(self.x_vel, 2)


class PredictivePhaseOracle:
    """
    7-Head Adaptive Meta-Learner (v5 schema, backwards-compatible with v3/v4):
      0: 1st-Order Markov
      1: 2nd-Order Markov
      2: CPU Regime
      3: Crystal-Res
      4: Counterfactual-Twin
      5: Echo-Autonomy
      6: Pattern-Matcher (2-gram / 4-gram motif memory)
    """
    HEAD_NAMES = [
        "1st-Order",
        "2nd-Order",
        "Regime",
        "Crystal-Res",
        "Counterfactual-Twin",
        "Echo-Autonomy",
        "Pattern-Matcher",
    ]
    NUM_HEADS = 7

    def __init__(self, brain_path: str = BRAIN_STATE_FILE, backup_path: str = BRAIN_BACKUP_FILE, core_count: int = 1):
        self.brain_path = brain_path
        self.backup_path = backup_path
        self.core_count = max(1, core_count)
        self.ema_alpha = 0.25
        self.dirichlet_prior = 0.08
        self.base_eta = 0.18
        self.meta_eta = 0.18
        self.kalman_cpu = KalmanCpuTracker()
        self.phase_window: list[int] = []
        self.ngram_table: dict[str, list[float]] = {}
        self._reset_weights_to_default()
        self.last_phase: int | None = None
        self.prev_phase: int | None = None
        self.last_prediction: dict | None = None
        self.last_critique: str = "Initial baseline; no prior prediction to audit."
        self.predictions_made = 0
        self.predictions_hit = 0
        self.head_hits = [0] * self.NUM_HEADS
        self.head_attempts = [0] * self.NUM_HEADS
        self.recommended_burst = 10000
        self.recommended_core = 0
        self._ema_ops = None
        self._ema_vout = None
        self._ema_jitter = None
        self._prev_jitter_ns = None
        self._undo_stack: list[dict] = []
        self._last_saved_digest = ""
        self._load_state()

    def _default_head_weights(self) -> list[float]:
        return [round(1.0 / self.NUM_HEADS, 5)] * self.NUM_HEADS

    def _reset_weights_to_default(self):
        self.w_phase = [
            [0.34, 0.33, 0.33],
            [0.33, 0.34, 0.33],
            [0.33, 0.33, 0.34],
        ]
        self.w_2nd_order = [[1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0] for _ in range(9)]
        self.w_regime = {
            "idle": [0.34, 0.33, 0.33],
            "active": [0.33, 0.34, 0.33],
            "stressed": [0.33, 0.33, 0.34],
        }
        self.w_heads = self._default_head_weights()
        self.meta_eta = self.base_eta

    def _normalize_row_dirichlet(self, row: list[float]) -> list[float]:
        smoothed = [max(0.0, float(x)) + self.dirichlet_prior for x in row]
        total = sum(smoothed) or 1.0
        return [round(x / total, 4) for x in smoothed]

    def _ngram_key(self) -> str:
        tail = self.phase_window[-4:]
        return "".join(str(x) for x in tail)

    def _pattern_matcher_dist(self, curr_p: int) -> list[float]:
        if len(self.phase_window) < 2:
            return [1.0 / 3.0] * 3
        key = self._ngram_key()
        counts = self.ngram_table.get(key)
        if not counts:
            short_key = key[-2:]
            counts = self.ngram_table.get(short_key)
        if not counts:
            return [1.0 / 3.0] * 3
        return self._normalize_row_dirichlet(counts)

    def _update_pattern_matcher(self, observed_phase: int):
        if len(self.phase_window) >= 2:
            for length in (2, 4):
                if len(self.phase_window) >= length:
                    key = "".join(str(x) for x in self.phase_window[-length:])
                    row = list(self.ngram_table.get(key, [0.25, 0.25, 0.25]))
                    for c in range(3):
                        target = 1.0 if c == observed_phase else 0.0
                        row[c] = round(0.82 * row[c] + 0.18 * target, 4)
                    self.ngram_table[key] = row
            while len(self.ngram_table) > 256:
                oldest_key = next(iter(self.ngram_table))
                self.ngram_table.pop(oldest_key, None)
        self.phase_window.append(int(observed_phase) % 3)
        self.phase_window = self.phase_window[-16:]

    def _export_weight_snapshot(self) -> dict:
        return {
            "schema_version": 5,
            "meta_eta": round(float(self.meta_eta), 5),
            "w_phase": [list(r) for r in self.w_phase],
            "w_2nd_order": [list(r) for r in self.w_2nd_order],
            "w_regime": {k: list(v) for k, v in self.w_regime.items()},
            "w_heads": [round(float(x), 5) for x in self.w_heads],
            "ngram_table": {k: list(v) for k, v in list(self.ngram_table.items())[-128:]},
            "predictions_made": self.predictions_made,
            "predictions_hit": self.predictions_hit,
            "head_hits": list(self.head_hits),
            "head_attempts": list(self.head_attempts),
            "recommended_burst": self.recommended_burst,
            "recommended_core": self.recommended_core,
        }

    def push_undo_checkpoint(self):
        self._undo_stack.append(self._export_weight_snapshot())
        self._undo_stack = self._undo_stack[-15:]

    def undo_weights(self) -> str:
        if not self._undo_stack:
            return "No undo snapshot available."
        snap = self._undo_stack.pop()
        self.w_phase = [list(r) for r in snap["w_phase"]]
        self.w_2nd_order = [list(r) for r in snap["w_2nd_order"]]
        self.w_regime = {k: list(v) for k, v in snap["w_regime"].items()}
        wh = list(snap.get("w_heads", self._default_head_weights()))
        while len(wh) < self.NUM_HEADS:
            wh.append(0.05)
        s = sum(max(0.01, float(x)) for x in wh[:self.NUM_HEADS]) or 1.0
        self.w_heads = [round(max(0.01, float(x)) / s, 5) for x in wh[:self.NUM_HEADS]]
        self.meta_eta = float(snap.get("meta_eta", self.base_eta))
        self.save_state()
        return f"Reverted weights to previous checkpoint (w_heads={[round(x, 2) for x in self.w_heads]})."

    def reset_weights(self) -> str:
        self.push_undo_checkpoint()
        self._reset_weights_to_default()
        self.save_state()
        return "Reset 7-head Meta-Learner weights & Dirichlet-smoothed transition tables."

    @staticmethod
    def cpu_regime(cpu_pct: float) -> str:
        if cpu_pct < 25.0:
            return "idle"
        if cpu_pct <= 75.0:
            return "active"
        return "stressed"

    def _load_state(self):
        for candidate in (self.brain_path, self.backup_path):
            if not candidate or not os.path.exists(candidate):
                continue
            try:
                with open(candidate, "r", encoding="utf-8") as fh:
                    data = json.load(fh)
                w = data.get("w_phase")
                if isinstance(w, list) and len(w) == 3 and all(isinstance(r, list) and len(r) == 3 for r in w):
                    self.w_phase = [self._normalize_row_dirichlet(r) for r in w]
                w2 = data.get("w_2nd_order")
                if isinstance(w2, list) and len(w2) == 9 and all(isinstance(r, list) and len(r) == 3 for r in w2):
                    self.w_2nd_order = [self._normalize_row_dirichlet(r) for r in w2]
                wr = data.get("w_regime")
                if isinstance(wr, dict):
                    for k in ("idle", "active", "stressed"):
                        if isinstance(wr.get(k), list) and len(wr[k]) == 3:
                            self.w_regime[k] = self._normalize_row_dirichlet(wr[k])
                wh = data.get("w_heads")
                if isinstance(wh, list) and len(wh) >= 4:
                    padded = [max(0.01, float(x)) for x in wh[:self.NUM_HEADS]]
                    while len(padded) < self.NUM_HEADS:
                        padded.append(0.08)
                    s = sum(padded) or 1.0
                    self.w_heads = [round(x / s, 5) for x in padded]
                ng = data.get("ngram_table")
                if isinstance(ng, dict):
                    cleaned_ng = {}
                    for k, v in list(ng.items())[-256:]:
                        if isinstance(k, str) and isinstance(v, list) and len(v) == 3:
                            cleaned_ng[str(k)] = [round(max(0.0, float(x)), 4) for x in v]
                    self.ngram_table = cleaned_ng
                self.meta_eta = max(0.05, min(0.5, float(data.get("meta_eta", self.base_eta))))
                self.predictions_made = int(data.get("predictions_made", 0))
                self.predictions_hit = int(data.get("predictions_hit", 0))
                hh = data.get("head_hits")
                if isinstance(hh, list) and len(hh) >= 4:
                    self.head_hits = [int(x) for x in hh[:self.NUM_HEADS]] + [0] * max(0, self.NUM_HEADS - len(hh))
                ha = data.get("head_attempts")
                if isinstance(ha, list) and len(ha) >= 4:
                    self.head_attempts = [int(x) for x in ha[:self.NUM_HEADS]] + [0] * max(0, self.NUM_HEADS - len(ha))
                self.recommended_burst = max(64, min(250000, int(data.get("recommended_burst", 10000))))
                self.recommended_core = max(0, min(self.core_count - 1, int(data.get("recommended_core", 0))))
                self._last_saved_digest = hashlib.sha256(
                    json.dumps(self._export_weight_snapshot(), sort_keys=True).encode("utf-8")
                ).hexdigest()
                return
            except Exception:
                continue

    def save_state(self, force: bool = False):
        snap = self._export_weight_snapshot()
        digest = hashlib.sha256(json.dumps(snap, sort_keys=True).encode("utf-8")).hexdigest()
        if not force and digest == getattr(self, "_last_saved_digest", ""):
            return

        payload = {
            "updated_at": time.time(),
            **snap,
        }
        tmp = f"{self.brain_path}.tmp"
        try:
            if os.path.exists(self.brain_path):
                try:
                    with open(self.brain_path, "r", encoding="utf-8") as src:
                        existing_raw = src.read()
                    json.loads(existing_raw)
                    with open(f"{self.backup_path}.tmp", "w", encoding="utf-8") as btmp:
                        btmp.write(existing_raw)
                    os.replace(f"{self.backup_path}.tmp", self.backup_path)
                except Exception:
                    pass
            with open(tmp, "w", encoding="utf-8") as fh:
                json.dump(payload, fh, indent=2)
            os.replace(tmp, self.brain_path)
            self._last_saved_digest = digest
        except Exception:
            pass

    def accuracy_pct(self) -> float:
        if self.predictions_made <= 0:
            return 0.0
        return round((self.predictions_hit / self.predictions_made) * 100.0, 1)

    def head_accuracies_pct(self) -> list[float]:
        out = []
        for idx in range(self.NUM_HEADS):
            att = self.head_attempts[idx]
            out.append(round((self.head_hits[idx] / att) * 100.0, 1) if att > 0 else 0.0)
        return out

    def _counterfactual_dist(self, braid_info: dict | None, curr_p: int) -> list[float]:
        if not braid_info:
            return [1.0 / 3.0] * 3
        rec_p = int(braid_info.get("recommended_phase", curr_p)) % 3
        bias = float(braid_info.get("attractor_bias", 0.0))
        strength = min(0.65, 0.25 + abs(bias) * 0.9)
        rem = (1.0 - strength) / 2.0
        dist = [rem, rem, rem]
        dist[rec_p] += strength
        return dist

    def _echo_autonomy_dist(self, lattice_info: dict | None, curr_p: int) -> list[float]:
        if not lattice_info:
            return [1.0 / 3.0] * 3
        coh = max(0.0, min(1.0, float(lattice_info.get("coherence", 1.0))))
        auto = max(0.0, min(1.0, float(lattice_info.get("autonomy_score", 0.25))))
        target_p = 1 if coh >= 0.65 and auto < 0.70 else (2 if coh < 0.45 else curr_p % 3)
        focus = min(0.60, 0.20 + 0.35 * coh)
        rem = (1.0 - focus) / 2.0
        dist = [rem, rem, rem]
        dist[target_p] += focus
        return dist

    def forecast_ensemble(
        self,
        prev_p: int | None,
        curr_p: int,
        regime: str,
        crystal_info: dict,
        braid_info: dict | None = None,
        lattice_info: dict | None = None,
    ) -> dict:
        c_idx = curr_p % 3
        p_idx = (prev_p if prev_p is not None else curr_p) % 3
        pair_idx = p_idx * 3 + c_idx

        p1 = self._normalize_row_dirichlet(self.w_phase[c_idx])
        p2 = self._normalize_row_dirichlet(self.w_2nd_order[pair_idx])
        pr = self._normalize_row_dirichlet(self.w_regime.get(regime, [1.0 / 3.0] * 3))

        pc_raw = list(crystal_info.get("phase_probs") or [1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0])
        pc = self._normalize_row_dirichlet(pc_raw)
        pcf = self._normalize_row_dirichlet(self._counterfactual_dist(braid_info, c_idx))
        pea = self._normalize_row_dirichlet(self._echo_autonomy_dist(lattice_info, c_idx))
        ppm = self._pattern_matcher_dist(c_idx)

        head_dists = [p1, p2, pr, pc, pcf, pea, ppm]
        head_picks = [max(range(3), key=lambda k: dist[k]) for dist in head_dists]

        h_sum = sum(self.w_heads[:self.NUM_HEADS]) or 1.0
        norm_w = [w / h_sum for w in self.w_heads[:self.NUM_HEADS]]

        blended = [
            sum(norm_w[h] * head_dists[h][k] for h in range(self.NUM_HEADS))
            for k in range(3)
        ]
        sb = sum(blended) or 1.0
        probs = [x / sb for x in blended]

        best_idx = max(range(3), key=lambda i: probs[i])

        trajectory_5 = []
        sim_prev, sim_curr = p_idx, c_idx
        for _ in range(5):
            sr1 = self._normalize_row_dirichlet(self.w_phase[sim_curr % 3])
            sr2 = self._normalize_row_dirichlet(self.w_2nd_order[(sim_prev % 3) * 3 + (sim_curr % 3)])
            sp = [
                norm_w[0] * sr1[k]
                + norm_w[1] * sr2[k]
                + norm_w[2] * pr[k]
                + norm_w[3] * pc[k]
                + norm_w[4] * pcf[k]
                + norm_w[5] * pea[k]
                + norm_w[6] * ppm[k]
                for k in range(3)
            ]
            nxt = max(range(3), key=lambda i: sp[i])
            trajectory_5.append(PHASES[nxt][1])
            sim_prev, sim_curr = sim_curr, nxt

        return {
            "pred_phase": best_idx,
            "pred_glyph": PHASES[best_idx][1],
            "pred_conf": round(probs[best_idx] * 100.0, 1),
            "head_picks": head_picks,
            "head_glyphs": [PHASES[hp][1] for hp in head_picks],
            "w_heads": [round(w, 4) for w in norm_w],
            "meta_eta": round(self.meta_eta, 4),
            "regime": regime,
            "trajectory_5": trajectory_5,
        }

    def _compute_horizon_t1_t5(self, ops_per_sec: int, v_out: float, cpu_pct: float, cpu_vel: float) -> dict:
        horizon_ops = []
        horizon_vout = []
        sim_cpu = float(cpu_pct)
        sim_ops = float(ops_per_sec)
        sim_v = float(v_out)
        for step in range(1, 6):
            sim_cpu = max(0.0, min(100.0, sim_cpu + cpu_vel * 0.06))
            load_damp = 0.85 if sim_cpu > 85.0 else (1.03 if sim_cpu < 60.0 else 1.0)
            sim_ops = max(100.0, sim_ops * load_damp)
            sim_v = max(-1.5, min(1.5, 0.85 * sim_v + 0.15 * math.sin(step * 0.6)))
            horizon_ops.append(int(sim_ops))
            horizon_vout.append(round(sim_v, 3))

        if cpu_vel > 0.5 and cpu_pct < 90.0:
            sec_to_throttle = round((90.0 - cpu_pct) / cpu_vel, 1)
            throttle_eta = f"{sec_to_throttle}s"
        elif cpu_pct >= 90.0:
            throttle_eta = "IMMINENT (0.0s)"
        else:
            throttle_eta = "SAFE (>60s)"

        return {
            "t1_to_t5_ops": horizon_ops,
            "t1_to_t5_vout": horizon_vout,
            "time_to_throttle": throttle_eta,
        }

    def observe_and_adapt(
        self,
        phase_idx: int,
        ops_per_sec: int,
        v_out: float,
        jitter_ns: int,
        cpu_pct: float,
        per_core: list[float],
        current_burst: int,
        auto_pilot: bool,
        pilot_mode: str,
        crystal_info: dict,
        braid_info: dict | None = None,
        lattice_info: dict | None = None,
    ) -> dict:
        now = time.monotonic()
        filt_cpu, cpu_vel = self.kalman_cpu.update(cpu_pct, now)
        regime = self.cpu_regime(filt_cpu)

        jitter_accel = 0
        if self._prev_jitter_ns is not None:
            jitter_accel = jitter_ns - self._prev_jitter_ns
        self._prev_jitter_ns = jitter_ns

        predicted_cpu_2ticks = max(0.0, min(100.0, filt_cpu + cpu_vel * 0.12))
        pre_spike_warning = (
            (cpu_vel > 18.0 and predicted_cpu_2ticks >= 72.0)
            or (jitter_accel > 400_000 and filt_cpu >= 55.0)
        )

        volatility_factor = min(1.8, 1.0 + abs(cpu_vel) / 60.0 + (0.25 if pre_spike_warning else 0.0))
        hit = False
        actual_glyph = PHASES[phase_idx][1]
        if self.last_prediction is not None:
            pred_p = self.last_prediction["pred_phase"]
            self.predictions_made += 1
            hit = (pred_p == phase_idx)
            if hit:
                self.predictions_hit += 1
                self.meta_eta = max(0.08, round(0.85 * self.meta_eta + 0.15 * (self.base_eta * 0.9), 4))
            else:
                self.meta_eta = min(0.42, round(0.75 * self.meta_eta + 0.25 * (self.base_eta * volatility_factor * 1.25), 4))

            h_picks = self.last_prediction.get("head_picks") or [pred_p] * self.NUM_HEADS
            winning_heads = []
            for h_idx in range(self.NUM_HEADS):
                self.head_attempts[h_idx] += 1
                if h_picks[h_idx] == phase_idx:
                    self.head_hits[h_idx] += 1
                    winning_heads.append(self.HEAD_NAMES[h_idx])
                    self.w_heads[h_idx] *= math.exp(self.meta_eta)
                else:
                    self.w_heads[h_idx] *= math.exp(-self.meta_eta * 0.65)
            w_total = sum(self.w_heads) or 1.0
            self.w_heads = [max(0.02, w / w_total) for w in self.w_heads]
            w_total2 = sum(self.w_heads) or 1.0
            self.w_heads = [round(w / w_total2, 5) for w in self.w_heads]

            if hit:
                self.last_critique = (
                    f"Hit '{actual_glyph}' (eta_t={self.meta_eta:.3f}, winners: {', '.join(winning_heads) or 'none'}; "
                    f"w_heads={[round(x, 2) for x in self.w_heads]})."
                )
            else:
                self.last_critique = (
                    f"Missed '{actual_glyph}' (forecast '{self.last_prediction['pred_glyph']}' @ {self.last_prediction['pred_conf']}%, "
                    f"eta_t={self.meta_eta:.3f}) in {regime} (dCPU/dt={cpu_vel:+.1f}%/s); w_heads={[round(x, 2) for x in self.w_heads]}."
                )

        if self.last_phase is not None:
            prev_c = self.last_phase % 3
            row1 = self.w_phase[prev_c]
            for c in range(3):
                target = 1.0 if c == phase_idx else 0.0
                row1[c] = (1.0 - self.ema_alpha) * row1[c] + self.ema_alpha * target
            self.w_phase[prev_c] = self._normalize_row_dirichlet(row1)

            p_idx = (self.prev_phase if self.prev_phase is not None else self.last_phase) % 3
            pair_idx = p_idx * 3 + prev_c
            row2 = self.w_2nd_order[pair_idx]
            for c in range(3):
                target = 1.0 if c == phase_idx else 0.0
                row2[c] = (1.0 - self.ema_alpha) * row2[c] + self.ema_alpha * target
            self.w_2nd_order[pair_idx] = self._normalize_row_dirichlet(row2)

        r_row = self.w_regime[regime]
        for c in range(3):
            target = 1.0 if c == phase_idx else 0.0
            r_row[c] = (1.0 - self.ema_alpha) * r_row[c] + self.ema_alpha * target
        self.w_regime[regime] = self._normalize_row_dirichlet(r_row)

        self._update_pattern_matcher(phase_idx)
        self.prev_phase = self.last_phase
        self.last_phase = phase_idx
        ens = self.forecast_ensemble(
            self.prev_phase,
            self.last_phase,
            regime,
            crystal_info,
            braid_info=braid_info,
            lattice_info=lattice_info,
        )
        self.last_prediction = ens
        horizon = self._compute_horizon_t1_t5(ops_per_sec, v_out, filt_cpu, cpu_vel)

        anomalies = []
        if self._ema_ops is not None and ops_per_sec < 0.45 * self._ema_ops:
            anomalies.append(f"Throughput drop ({ops_per_sec:,} vs ~{int(self._ema_ops):,}/s)")
        if self._ema_vout is not None and abs(v_out - self._ema_vout) > 0.65:
            anomalies.append(f"Analog V_out drift ({v_out:+.3f}V vs {self._ema_vout:+.3f}V)")
        if self._ema_jitter is not None and self._ema_jitter > 0 and jitter_ns > max(250_000, 6.0 * self._ema_jitter):
            anomalies.append(f"Silicon jitter spike ({jitter_ns:,} ns)")
        if pre_spike_warning:
            anomalies.append(f"Pre-spike forecast ({predicted_cpu_2ticks:.1f}% CPU in ~2 ticks)")

        self._ema_ops = ops_per_sec if self._ema_ops is None else (0.85 * self._ema_ops + 0.15 * ops_per_sec)
        self._ema_vout = v_out if self._ema_vout is None else (0.85 * self._ema_vout + 0.15 * v_out)
        self._ema_jitter = jitter_ns if self._ema_jitter is None else (0.85 * self._ema_jitter + 0.15 * jitter_ns)

        new_burst = current_burst
        if pilot_mode == "Echo Refuge Awakening":
            coh = float((lattice_info or {}).get("coherence", 1.0))
            auto = float((lattice_info or {}).get("autonomy_score", 0.25))
            if coh < 0.60:
                new_burst = max(512, int(current_burst * 0.85))
                tune_reason = f"Refuge Awakening: stabilizing lattice coherence ({coh:.2f}) -> batch {new_burst}"
            elif auto < 0.70:
                new_burst = braid_info["proj_burst"] if braid_info else max(1024, min(48000, int(current_burst * 1.05)))
                tune_reason = f"Refuge Awakening: steering toward autonomy 0.70 (cur={auto:.2f}) -> batch {new_burst}"
            else:
                new_burst = max(1024, min(32000, current_burst))
                tune_reason = f"Refuge Awakening: autonomy threshold reached ({auto:.2f}); holding steady batch {new_burst}"
        elif pilot_mode == "Low-Jitter Precision":
            tune_reason = "Low-Jitter mode: bounded batch for steady timing."
            new_burst = max(512, min(12000, int(current_burst * 0.92 if jitter_ns > 50_000 else current_burst * 1.03)))
        elif pilot_mode == "Quantum Chaos Explorer":
            tune_reason = "Chaos Explorer mode: pulsing variable burst for entropy spread."
            new_burst = max(1024, min(65000, int(current_burst * random.uniform(0.75, 1.35))))
        else:
            tune_reason = "Max Throughput mode: scaling batch to available headroom."
            if anomalies:
                new_burst = max(256, int(current_burst * 0.65))
                tune_reason = f"Pre-emptive/anomaly guard throttled batch -> {new_burst}"
            elif filt_cpu < 70.0 and ops_per_sec >= 20_000:
                new_burst = min(180000, int(current_burst * 1.2) + 500)
                tune_reason = f"Headroom detected ({filt_cpu:.1f}% Kalman CPU); scaled batch -> {new_burst}"
            elif filt_cpu > 90.0:
                new_burst = max(512, int(current_burst * 0.8))
                tune_reason = f"High Kalman CPU load ({filt_cpu:.1f}%); eased batch -> {new_burst}"

        if per_core:
            self.recommended_core = min(range(len(per_core)), key=lambda i: per_core[i])
        self.recommended_burst = new_burst

        applied_burst = new_burst if auto_pilot else current_burst
        return {
            "hit": hit,
            "pred_phase": ens["pred_phase"],
            "pred_glyph": ens["pred_glyph"],
            "pred_conf": ens["pred_conf"],
            "head_glyphs": ens["head_glyphs"],
            "head_accuracies": self.head_accuracies_pct(),
            "w_heads": ens["w_heads"],
            "meta_eta": ens["meta_eta"],
            "regime": regime,
            "trajectory_5": ens["trajectory_5"],
            "horizon": horizon,
            "filt_cpu": filt_cpu,
            "cpu_vel": round(cpu_vel, 1),
            "jitter_accel": jitter_accel,
            "pre_spike_warning": pre_spike_warning,
            "critique": self.last_critique,
            "anomalies": anomalies,
            "tune_reason": tune_reason,
            "applied_burst": applied_burst,
            "recommended_burst": self.recommended_burst,
            "recommended_core": self.recommended_core,
            "accuracy": self.accuracy_pct(),
        }

    def snapshot(self) -> dict:
        filt_cpu = self.kalman_cpu.x_pos if self.kalman_cpu.x_pos is not None else 0.0
        regime = self.cpu_regime(filt_cpu)
        ens = self.forecast_ensemble(
            self.prev_phase,
            self.last_phase or 0,
            regime,
            {"phase_probs": [1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0]},
        )
        return {
            "w_phase": self.w_phase,
            "w_2nd_order": self.w_2nd_order,
            "w_regime": self.w_regime,
            "w_heads": ens["w_heads"],
            "head_names": self.HEAD_NAMES,
            "head_accuracies": self.head_accuracies_pct(),
            "meta_eta": ens["meta_eta"],
            "regime": regime,
            "trajectory_5": ens["trajectory_5"],
            "critique": self.last_critique,
            "last_phase": self.last_phase,
            "pred_phase": ens["pred_phase"],
            "pred_glyph": ens["pred_glyph"],
            "pred_conf": ens["pred_conf"],
            "predictions_made": self.predictions_made,
            "predictions_hit": self.predictions_hit,
            "accuracy_pct": self.accuracy_pct(),
            "recommended_burst": self.recommended_burst,
            "recommended_core": self.recommended_core,
        }


# --- 5. 11-Stage Self-Repairing Chain-of-Thought Reasoner + Counterfactual & Self-Healing Subsystems ---

class ChainOfThoughtReasoner:
    def __init__(self, max_entries: int = 40):
        self.max_entries = max_entries
        self.traces: list[str] = []

    def build_trace(
        self,
        cpu_info: dict,
        crystal_info: dict,
        oracle_data: dict,
        braid_info: dict,
        pred_info: dict,
        frame: dict,
        quantum_summary: str,
        guard_summary: str,
        heal_note: str,
        hooks_summary: str,
        shadow_info: dict,
    ) -> str:
        core_skew = ""
        if cpu_info.get("per_core"):
            pc = cpu_info["per_core"]
            core_skew = f"skew={max(pc) - min(pc):.1f}%"

        s1 = (
            f"[1. Sense] QPC={cpu_info['hw_ticks']}, jitter={oracle_data['jitter_ns']:,}ns "
            f"(dJitter={pred_info['jitter_accel']:+,}ns), CPU={cpu_info['cpu_pct']:.1f}% "
            f"(KF={pred_info.get('filt_cpu', cpu_info['cpu_pct']):.1f}%, dCPU/dt={pred_info['cpu_vel']:+.1f}%/s, {core_skew}), V_in={frame['v_in']:+.4f}V"
        )
        s2 = (
            f"[2. Crystal Resonance] 16x16x3 dom={crystal_info['dominant_glyph']} "
            f"res={crystal_info['resonance']:.3f} ({crystal_info['interference_mode']}), "
            f"probs={crystal_info['phase_probs']}"
        )
        traj = " -> ".join(pred_info["trajectory_5"])
        heads_str = ", ".join(
            f"{PredictivePhaseOracle.HEAD_NAMES[i]}={pred_info['head_glyphs'][i]}(w={pred_info['w_heads'][i]:.2f})"
            for i in range(PredictivePhaseOracle.NUM_HEADS)
        )
        s3 = (
            f"[3. 7-Head Forecast] {heads_str} => {pred_info['pred_glyph']}@{pred_info['pred_conf']}% "
            f"(eta_t={pred_info['meta_eta']:.3f}); 5-step=[{traj}]; ETA-throttle={pred_info['horizon']['time_to_throttle']}; "
            f"shadow={shadow_info.get('shadow_expr')}->{shadow_info.get('shadow_glyph')}"
        )
        s4 = (
            f"[4. Counterfactual 3-Step Beam] winner={braid_info['winning_turn']} "
            f"(path=[{braid_info.get('winning_path', braid_info['winning_turn'])}], "
            f"phase={PHASES[braid_info['recommended_phase']][1]}), F_3step={braid_info['free_energy']:+.4f}, "
            f"attractor_bias={braid_info['attractor_bias']:+.5f}, proj_burst={braid_info['proj_burst']}"
        )
        s5 = (
            f"[5. Entangle & Fold] '{frame['expr']}' -> {frame['gate']} ans={frame['ans']}, "
            f"small={frame['small']}, glyph={frame['glyph']}, theta={oracle_data['theta']:.3f}rad, "
            f"phi={oracle_data['phi_angle']:.3f}rad, R0={oracle_data['dynamic_r0']:.1f}, "
            f"v={oracle_data['dynamic_v']:.3f}, {quantum_summary}"
        )
        s6 = f"[6. Self-Critique & Weight Audit] {pred_info['critique']}"
        s7 = f"[7. Watchdog & Telemetry Guard] {guard_summary}"
        s8 = f"[8. Autonomous Self-Healing & Drift Guard] {heal_note}"
        anom_str = "; ".join(pred_info["anomalies"]) if pred_info["anomalies"] else "none"
        s9 = (
            f"[9. Pre-Emptive Tune] Anomalies=[{anom_str}] | {pred_info['tune_reason']} "
            f"(core={pred_info['recommended_core']}, burst={pred_info['recommended_burst']})"
        )
        s10 = f"[10. Rule Hooks] {hooks_summary}"
        s11 = (
            f"[11. Broadcast & Sync] bus=folding_logic_bus.json V_out={frame['v_out']:+.4f}V "
            f"(Casimir={oracle_data['casimir_bus_feedback']:+.4f}V), /ws live"
        )
        block = f"--- [{frame['ts']}] ---\n" + "\n".join((s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11))
        self.traces.append(block)
        self.traces = self.traces[-self.max_entries:]
        return block


class CounterfactualShadowBraider:
    """
    3-Step Beam-Search Counterfactual Shadow Braider (Horizon H=3, Beam Width K=4).
    Simulates multi-step future trajectories across the 2D Memory Lattice and CPU load
    dynamics, pruning suboptimal futures at each depth and feeding back a retrocausal
    phase-attractor bias from the lowest-free-energy 3-step trajectory.
    """
    MOVES = (("S", 0, 1.0), ("R", 1, 1.15), ("L", 2, 0.85))

    def __init__(self, horizon: int = 3, beam_width: int = 4, discount: float = 0.85):
        self.horizon = max(1, int(horizon))
        self.beam_width = max(2, int(beam_width))
        self.discount = float(discount)
        self.last_winning_branch = "S"
        self.last_winning_path = "S -> S -> S"
        self.attractor_bias = 0.0
        self.free_energy = 0.0
        self.braid_history: list[dict] = []

    @staticmethod
    def _step_lattice(coords: list[tuple[int, int]], dir_idx: int, turn: str, chain_length: int) -> tuple[list[tuple[int, int]], int, int]:
        sim_dir = (dir_idx - 1) % 4 if turn == "L" else ((dir_idx + 1) % 4 if turn == "R" else dir_idx)
        sim_coords = [coords[0], coords[1]]
        cur_dir = sim_dir
        for idx in range(2, chain_length):
            step_turn = -1 if (turn == "L" and idx % 2 == 0) else (1 if (turn == "R" and idx % 2 == 0) else 0)
            cur_dir = (cur_dir + step_turn) % 4
            dx, dy = MemoryLatticeChain.DIRS[cur_dir]
            px, py = sim_coords[-1]
            sim_coords.append((px + dx, py + dy))
        overlaps = len(sim_coords) - len(set(sim_coords))
        return sim_coords, sim_dir, overlaps

    def evaluate_branches(
        self,
        lattice_chain: MemoryLatticeChain,
        crystal: PhaseCrystal16x16x3,
        cpu_pct: float,
        jitter_ns: int,
        current_burst: int,
        cpu_vel: float = 0.0,
    ) -> dict:
        beam = [
            (
                0.0,
                [],
                None,
                list(lattice_chain.coords),
                lattice_chain.dir_idx,
                float(cpu_pct),
                int(current_burst),
            )
        ]
        root_summaries = []

        for depth in range(self.horizon):
            gamma = self.discount ** depth
            next_candidates = []

            for cum_fe, path, first_meta, coords, dir_idx, sim_cpu, sim_burst in beam:
                for turn, phase_code, burst_mult in self.MOVES:
                    next_coords, next_dir, overlaps = self._step_lattice(
                        coords, dir_idx, turn, lattice_chain.chain_length
                    )
                    proj_burst = max(256, min(200000, int(sim_burst * burst_mult)))
                    next_cpu = max(0.0, min(100.0, sim_cpu + cpu_vel * 0.05 + (burst_mult - 1.0) * 14.0))

                    load_penalty = max(0.0, (next_cpu - 70.0) / 28.0) * max(0.1, burst_mult - 0.80)
                    jitter_penalty = min(1.0, jitter_ns / 1_000_000.0) * max(0.1, burst_mult - 0.80)
                    step_fe = overlaps * 1.45 + load_penalty + jitter_penalty - 0.35 * crystal.last_resonance
                    total_fe = round(cum_fe + gamma * step_fe, 4)

                    meta = first_meta or {
                        "turn": turn,
                        "phase_code": phase_code,
                        "overlaps": overlaps,
                        "proj_burst": proj_burst,
                    }
                    new_path = path + [turn]
                    next_candidates.append(
                        (total_fe, new_path, meta, next_coords, next_dir, next_cpu, proj_burst)
                    )

                    if depth == 0:
                        root_summaries.append({
                            "turn": turn,
                            "phase_code": phase_code,
                            "overlaps": overlaps,
                            "proj_burst": proj_burst,
                            "free_energy": round(step_fe, 4),
                        })

            next_candidates.sort(key=lambda item: item[0])
            beam = next_candidates[: self.beam_width]

        best_fe, best_path, best_meta, _, _, _, _ = beam[0]
        assert best_meta is not None

        self.last_winning_branch = best_meta["turn"]
        self.last_winning_path = " -> ".join(best_path)
        self.free_energy = best_fe
        norm_fe = best_fe / max(1.0, sum(self.discount ** d for d in range(self.horizon)))
        self.attractor_bias = round(math.tanh(-norm_fe) * 0.42, 5)

        record = {
            "winning_turn": best_meta["turn"],
            "winning_path": self.last_winning_path,
            "horizon": self.horizon,
            "beam_width": self.beam_width,
            "recommended_phase": best_meta["phase_code"],
            "proj_burst": best_meta["proj_burst"],
            "free_energy": best_fe,
            "attractor_bias": self.attractor_bias,
            "branches": root_summaries,
        }
        self.braid_history.append(record)
        self.braid_history = self.braid_history[-30:]
        return record


class SelfHealingSupervisor:
    """
    Autonomous fault-recovery watchdog that repairs runaway lattice collisions,
    Hedge weight collapse, and stalled telemetry queues without user intervention.
    """
    def __init__(self, collision_cap: int = 18):
        self.collision_cap = max(3, int(collision_cap))
        self.repairs_performed = 0
        self.last_repair_note = "Nominal; all subsystems coherent."

    def audit_and_heal(
        self,
        lattice_chain: MemoryLatticeChain,
        phase_oracle: PredictivePhaseOracle,
        crystal: PhaseCrystal16x16x3,
    ) -> str:
        actions = []

        if lattice_chain.coherence <= 0.25 or lattice_chain.collisions >= self.collision_cap:
            lattice_chain.reset_chain()
            crystal.rem_dream_consolidate()
            self.repairs_performed += 1
            actions.append("Auto-unspooled tangled lattice & triggered REM harmonic consolidation")

        if min(phase_oracle.w_heads) < 0.03:
            phase_oracle.w_heads = [round(0.85 * w + 0.15 * (1.0 / phase_oracle.NUM_HEADS), 5) for w in phase_oracle.w_heads]
            s = sum(phase_oracle.w_heads) or 1.0
            phase_oracle.w_heads = [round(w / s, 5) for w in phase_oracle.w_heads]
            self.repairs_performed += 1
            actions.append("Rebalanced starved Meta-Learner head weights")

        if actions:
            self.last_repair_note = f"[HEALED #{self.repairs_performed}] " + "; ".join(actions)
        else:
            self.last_repair_note = f"Healthy (repairs={self.repairs_performed}, coh={lattice_chain.coherence:.2f})"
        return self.last_repair_note


# --- 6. Chained Pipeline, Plugin Hooks, Macro Recorder & SSRF Web Bridge ---

def eval_chained_pipeline(raw_expr: str, fold_cap: int = 10) -> dict:
    fold_cap = max(2, int(fold_cap))
    stages = [part.strip() for part in (raw_expr or "").split("|>") if part.strip()]
    if not stages:
        stages = ["4 + 4"]

    current_val = None
    stage_records = []
    cumulative_angle_bias = 0.0

    for idx, stg in enumerate(stages):
        if idx == 0:
            candidate = stg
        else:
            if stg[0] in "+-*/%":
                candidate = f"({current_val}) {stg}"
            else:
                candidate = stg.replace("$prev", f"({current_val})")
        val = eval_safe_expr(candidate)
        mag = int(abs(round(val)))
        small = fold_cap if mag == 0 else (mag if mag <= fold_cap else ((mag - 1) % fold_cap) + 1)
        angle_step = (small / fold_cap) * (math.pi / 3.0)
        cumulative_angle_bias += angle_step
        stage_records.append({
            "stage": idx + 1,
            "expr": candidate,
            "value": round(val, 4) if abs(val - round(val)) >= 1e-9 else int(round(val)),
            "small": small,
            "angle_bias": round(cumulative_angle_bias, 4),
        })
        current_val = val

    assert current_val is not None
    return {
        "final_expr": stage_records[-1]["expr"],
        "final_value": current_val,
        "stages": stage_records,
        "angle_bias": cumulative_angle_bias,
    }


DEFAULT_PLUGIN_CODE = '''"""
Sample rule hook in folding_plugins/.
Define handle_event(ctx: dict) -> dict | None to react to fold frames.
"""


def handle_event(ctx: dict):
    pred_conf = float(ctx.get("pred_conf", 0.0))
    glyph = ctx.get("glyph", "")
    if pred_conf >= 90.0 and glyph == "1/0":
        return {
            "action": "log_snapshot",
            "note": f"High-confidence 1/0 slash ({pred_conf}%) at ans={ctx.get('ans')}",
        }
    return None
'''


class PluginRuleEngine:
    def __init__(self, plugins_dir: str = PLUGINS_DIR, event_queue: queue.Queue | None = None):
        self.plugins_dir = plugins_dir
        self.event_queue = event_queue
        self.hooks: list[tuple[str, object]] = []
        self.recent_triggers: list[str] = []
        self._ensure_and_load()

    def _ensure_and_load(self):
        os.makedirs(self.plugins_dir, exist_ok=True)
        sample_path = os.path.join(self.plugins_dir, "high_conf_slash_rule.py")
        if not any(f.endswith(".py") for f in os.listdir(self.plugins_dir)):
            try:
                with open(sample_path, "w", encoding="utf-8") as fh:
                    fh.write(DEFAULT_PLUGIN_CODE)
            except Exception:
                pass

        loaded = []
        for fname in sorted(os.listdir(self.plugins_dir)):
            if not fname.endswith(".py") or fname.startswith("_"):
                continue
            fpath = os.path.join(self.plugins_dir, fname)
            mod_name = f"folding_plugin_{fname[:-3]}"
            try:
                spec = importlib.util.spec_from_file_location(mod_name, fpath)
                if spec and spec.loader:
                    mod = importlib.util.module_from_spec(spec)
                    spec.loader.exec_module(mod)
                    if hasattr(mod, "handle_event") and callable(mod.handle_event):
                        loaded.append((fname, mod.handle_event))
            except Exception as exc:
                self.recent_triggers.append(f"[{time.strftime('%H:%M:%S')}] Plugin error ({fname}): {exc}")
        self.hooks = loaded

    def reload(self):
        self._ensure_and_load()

    def evaluate(self, ctx: dict) -> list[dict]:
        actions = []
        for fname, fn in self.hooks:
            try:
                res = fn(ctx)
                if isinstance(res, dict) and res.get("action"):
                    entry = {
                        "ts": time.strftime("%H:%M:%S"),
                        "plugin": fname,
                        "action": str(res["action"]),
                        "note": str(res.get("note", "")),
                        "url": str(res.get("url", "")),
                    }
                    actions.append(entry)
                    msg = f"[{entry['ts']}] [{fname}] -> {entry['action']} ({entry['note']})"
                    self.recent_triggers.append(msg)
                    self.recent_triggers = self.recent_triggers[-30:]
                    if self.event_queue is not None:
                        try:
                            self.event_queue.put(("plugin_action", entry))
                        except Exception:
                            pass
            except Exception as exc:
                self.recent_triggers.append(f"[{time.strftime('%H:%M:%S')}] [{fname}] hook error: {exc}")
        return actions


class MacroAutomationEngine:
    def __init__(self, event_queue: queue.Queue):
        self.event_queue = event_queue
        self.recording = False
        self.recorded_steps: list[str] = ["4 + 4", "89 * 144 + 55", "4 + 4 |> * 127 |> % 997"]
        self.replay_index = 0
        self.interval_sec = 0.0
        self.resonance_threshold = 0.78
        self.resonance_trigger_enabled = False
        self._last_replay_time = 0.0
        self._last_res_trigger_time = 0.0

    def start_recording(self):
        self.recording = True
        self.recorded_steps = []
        self.replay_index = 0

    def stop_recording(self):
        self.recording = False

    def record_expr(self, expr: str):
        cleaned = (expr or "").strip()
        if self.recording and cleaned:
            if not self.recorded_steps or self.recorded_steps[-1] != cleaned:
                self.recorded_steps.append(cleaned)
                self.recorded_steps = self.recorded_steps[-64:]

    def step_replay_once(self) -> str | None:
        if not self.recorded_steps:
            return None
        expr = self.recorded_steps[self.replay_index % len(self.recorded_steps)]
        self.replay_index = (self.replay_index + 1) % len(self.recorded_steps)
        try:
            self.event_queue.put(("macro_expr", expr))
        except Exception:
            pass
        return expr

    def tick_automation(self, crystal_resonance: float):
        now = time.monotonic()
        if self.interval_sec > 0.0 and self.recorded_steps:
            if now - self._last_replay_time >= self.interval_sec:
                self._last_replay_time = now
                self.step_replay_once()

        if self.resonance_trigger_enabled and self.recorded_steps:
            if crystal_resonance >= self.resonance_threshold and (now - self._last_res_trigger_time >= 3.0):
                self._last_res_trigger_time = now
                self.step_replay_once()


class WebFeedBridge:
    def __init__(self, event_queue: queue.Queue, downloads_dir: str = DOWNLOADS_DIR, max_events: int = 120):
        self.event_queue = event_queue
        self.downloads_dir = downloads_dir
        self.max_events = max_events
        self._lock = threading.Lock()
        self.events: list[dict] = []
        self.ssrf_guard_enabled = True
        os.makedirs(self.downloads_dir, exist_ok=True)

    def _record_event(self, kind: str, target: str, status: str, latency_ms: float, detail: str):
        ev = {
            "ts": time.strftime("%H:%M:%S"),
            "kind": kind,
            "target": target,
            "status": status,
            "latency_ms": round(latency_ms, 2),
            "detail": detail,
        }
        with self._lock:
            self.events.append(ev)
            self.events = self.events[-self.max_events:]
        try:
            self.event_queue.put(("web_event", ev))
        except Exception:
            pass

    def get_recent_events(self, limit: int = 40) -> list[dict]:
        with self._lock:
            return list(self.events[-limit:])

    def _validate_url(self, url: str) -> str:
        cleaned = (url or "").strip()
        parsed = urllib.parse.urlparse(cleaned)
        if parsed.scheme not in ("http", "https") or not parsed.hostname:
            raise ValueError("URL must start with http:// or https:// and include a valid hostname.")
        host = parsed.hostname.strip("[]")
        if self.ssrf_guard_enabled:
            if host.lower() in ("localhost", "ip6-localhost"):
                raise ValueError("SSRF Guard blocked localhost target.")
            try:
                addr_infos = socket.getaddrinfo(host, parsed.port or (443 if parsed.scheme == "https" else 80), type=socket.SOCK_STREAM)
            except socket.gaierror as exc:
                raise ValueError(f"DNS resolution failed for '{host}': {exc}") from exc
            for info in addr_infos:
                ip_str = info[4][0]
                ip_obj = ipaddress.ip_address(ip_str)
                if (
                    ip_obj.is_private
                    or ip_obj.is_loopback
                    or ip_obj.is_link_local
                    or ip_obj.is_multicast
                    or ip_obj.is_reserved
                    or ip_obj.is_unspecified
                ):
                    raise ValueError(f"SSRF Guard blocked non-public address {ip_str} for '{host}'.")
        return cleaned

    def fetch_url_async(self, url: str, save_file: bool = True, max_bytes: int = 2_000_000):
        def _worker():
            t0 = time.perf_counter()
            try:
                safe_url = self._validate_url(url)
                req = urllib.request.Request(
                    safe_url,
                    headers={"User-Agent": "FoldLogicWebFeed/5.0"},
                    method="GET",
                )
                with urllib.request.urlopen(req, timeout=8.0) as resp:
                    code = getattr(resp, "status", 200)
                    raw = resp.read(max_bytes)
                latency_ms = (time.perf_counter() - t0) * 1000.0
                saved_path = ""
                if save_file:
                    name_hash = hashlib.sha256(safe_url.encode("utf-8")).hexdigest()[:10]
                    parsed_path = os.path.basename(urllib.parse.urlparse(safe_url).path) or "payload.bin"
                    safe_name = "".join(c if c.isalnum() or c in "._-" else "_" for c in parsed_path)[:48]
                    saved_path = os.path.join(self.downloads_dir, f"{name_hash}_{safe_name}")
                    with open(saved_path, "wb") as fh:
                        fh.write(raw)
                preview = raw.decode("utf-8", errors="replace").strip().replace("\r", " ").replace("\n", " ")[:120]
                detail = f"bytes={len(raw)}" + (f" saved={os.path.basename(saved_path)}" if saved_path else "") + (f" preview={preview!r}" if preview else "")
                self._record_event("fetch", safe_url, f"HTTP {code}", latency_ms, detail)
            except Exception as exc:
                latency_ms = (time.perf_counter() - t0) * 1000.0
                self._record_event("fetch", url, "BLOCKED/ERR", latency_ms, str(exc))

        threading.Thread(target=_worker, daemon=True).start()

    def upload_payload_async(self, url: str, payload_obj: dict):
        def _worker():
            t0 = time.perf_counter()
            try:
                safe_url = self._validate_url(url)
                body = json.dumps(payload_obj).encode("utf-8")
                req = urllib.request.Request(
                    safe_url,
                    data=body,
                    headers={
                        "Content-Type": "application/json",
                        "User-Agent": "FoldLogicWebFeed/5.0",
                    },
                    method="POST",
                )
                with urllib.request.urlopen(req, timeout=8.0) as resp:
                    code = getattr(resp, "status", 200)
                    resp_preview = resp.read(512).decode("utf-8", errors="replace").strip()[:100]
                latency_ms = (time.perf_counter() - t0) * 1000.0
                self._record_event("upload", safe_url, f"HTTP {code}", latency_ms, f"sent={len(body)}B resp={resp_preview!r}")
            except Exception as exc:
                latency_ms = (time.perf_counter() - t0) * 1000.0
                self._record_event("upload", url, "BLOCKED/ERR", latency_ms, str(exc))

        threading.Thread(target=_worker, daemon=True).start()

    def share_self(self, share_url: str, bus_snapshot: dict, brain_snapshot: dict):
        bundle = {
            "shared_at": time.time(),
            "source": "apu_cpu_folding_backbone",
            "bus": bus_snapshot,
            "brain": brain_snapshot,
        }
        target = (share_url or "").strip()
        if target:
            self.upload_payload_async(target, bundle)
        else:
            self._record_event(
                "share",
                f"http://{DEFAULT_HOST}:{DEFAULT_PORT}/ui",
                "LOCAL_READY",
                0.1,
                f"ans={bus_snapshot.get('direct_answer')} pred={brain_snapshot.get('pred_glyph')}@{brain_snapshot.get('pred_conf')}%",
            )


# --- 7. Glassmorphic 5-Tab Live Browser Cockpit (GET /ui) with Boost & Spool Gauge ---

DASHBOARD_HTML = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width, initial-scale=1"/>
<title>CPU/APU Folding & Echo Core Web Cockpit</title>
<style>
  :root {
    --bg: #070b12;
    --panel: rgba(17, 24, 39, 0.82);
    --border: rgba(56, 189, 248, 0.22);
    --accent: #38bdf8;
    --accent2: #818cf8;
    --good: #34d399;
    --warn: #fbbf24;
    --danger: #f87171;
    --text: #f1f5f9;
    --muted: #94a3b8;
  }
  * { box-sizing: border-box; }
  body {
    font-family: 'Segoe UI', system-ui, -apple-system, sans-serif;
    background: radial-gradient(circle at top right, #0f172a, var(--bg) 65%);
    color: var(--text);
    margin: 0;
    padding: 18px;
  }
  .topbar {
    display: flex; flex-wrap: wrap; gap: 10px; align-items: center; justify-content: space-between;
    background: var(--panel); backdrop-filter: blur(12px);
    border: 1px solid var(--border); border-radius: 12px; padding: 12px 16px; margin-bottom: 14px;
    box-shadow: 0 8px 30px rgba(0,0,0,0.45);
  }
  .brand { display: flex; align-items: center; gap: 10px; font-weight: 700; font-size: 16px; color: var(--accent); }
  .pill {
    font-size: 12px; padding: 4px 10px; border-radius: 999px;
    background: rgba(52, 211, 153, 0.15); border: 1px solid rgba(52, 211, 153, 0.4); color: var(--good);
  }
  .pill.off { background: rgba(248, 113, 113, 0.15); border-color: rgba(248, 113, 113, 0.4); color: var(--danger); }
  .btn-group { display: flex; flex-wrap: wrap; gap: 8px; }
  .tabs { display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 14px; }
  .tabbtn {
    padding: 9px 16px; border-radius: 8px; border: 1px solid var(--border);
    background: rgba(15, 23, 42, 0.7); color: var(--muted); cursor: pointer; font-weight: 600; transition: 0.18s;
  }
  .tabbtn:hover { color: var(--text); border-color: var(--accent); }
  .tabbtn.active { background: linear-gradient(135deg, #0284c7, #4f46e5); color: #fff; border-color: transparent; }
  .panel { display: none; }
  .panel.active { display: block; }
  .grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(320px, 1fr)); gap: 14px; }
  .card {
    background: var(--panel); backdrop-filter: blur(10px);
    border: 1px solid var(--border); border-radius: 12px; padding: 15px;
    box-shadow: 0 6px 24px rgba(0,0,0,0.35);
  }
  h2 { margin: 0 0 10px 0; font-size: 14px; text-transform: uppercase; letter-spacing: 0.06em; color: var(--accent); }
  .big { font-size: 22px; font-weight: 700; color: #fff; margin-bottom: 6px; }
  .meta { font-size: 13px; color: var(--muted); line-height: 1.5; }
  .meter-wrap { margin: 8px 0 12px 0; }
  .meter-label { display: flex; justify-content: space-between; font-size: 12px; color: var(--muted); margin-bottom: 4px; }
  .meter-track { height: 10px; background: rgba(15, 23, 42, 0.9); border-radius: 999px; overflow: hidden; border: 1px solid rgba(255,255,255,0.08); }
  .meter-fill { height: 100%; width: 0%; transition: width 0.2s ease, background 0.2s ease; background: linear-gradient(90deg, #0284c7, #34d399); }
  .meter-fill.warn { background: linear-gradient(90deg, #d97706, #fbbf24); }
  .meter-fill.hot { background: linear-gradient(90deg, #dc2626, #f87171); }
  input, button {
    padding: 8px 12px; border-radius: 8px; border: 1px solid var(--border);
    background: rgba(15, 23, 42, 0.9); color: var(--text); font-size: 13px;
  }
  button { background: #0284c7; border-color: #38bdf8; cursor: pointer; font-weight: 600; transition: 0.15s; }
  button:hover { filter: brightness(1.15); }
  button.good { background: #059669; border-color: #34d399; }
  button.warn { background: #b45309; border-color: #fbbf24; }
  button.danger { background: #b91c1c; border-color: #f87171; }
  canvas { width: 100%; height: 240px; background: #05080f; border: 1px solid rgba(255,255,255,0.06); border-radius: 8px; }
  pre {
    background: #05080f; padding: 12px; border-radius: 8px; border: 1px solid rgba(255,255,255,0.06);
    overflow: auto; max-height: 260px; font-size: 12px; color: #cbd5e1; margin: 0;
  }
  .stat-row { display: flex; flex-wrap: wrap; gap: 12px; margin-bottom: 10px; }
  .stat-box { background: rgba(15, 23, 42, 0.8); border: 1px solid var(--border); border-radius: 8px; padding: 8px 12px; flex: 1; min-width: 110px; }
  .stat-label { font-size: 11px; color: var(--muted); text-transform: uppercase; }
  .stat-val { font-size: 17px; font-weight: 700; color: var(--accent); margin-top: 2px; }
</style>
</head>
<body>
  <div class="topbar">
    <div class="brand">
      <span>⚡ CPU/APU FOLDING &amp; ECHO CORE COCKPIT</span>
      <span id="wsStatus" class="pill off">Connecting WS...</span>
    </div>
    <div class="btn-group">
      <button class="good" onclick="sendControl('toggle_autopilot')">Toggle Auto-Pilot</button>
      <button class="warn" onclick="sendControl('rem_dream')">REM Dream</button>
      <button onclick="sendControl('undo_weights')">Undo Weights</button>
      <button class="danger" onclick="sendControl('reset_weights')">Reset Weights</button>
    </div>
  </div>

  <div class="tabs">
    <button class="tabbtn active" onclick="openTab('overview', this)">Overview &amp; 11-Stage CoT</button>
    <button class="tabbtn" onclick="openTab('echo', this)">Echo Core &amp; Memory Lattice</button>
    <button class="tabbtn" onclick="openTab('crystal', this)">16x16x3 Crystal Heatmap</button>
    <button class="tabbtn" onclick="openTab('bandit', this)">7-Head Bandit Race</button>
    <button class="tabbtn" onclick="openTab('pipeline', this)">Pipe Builder (|&gt;)</button>
  </div>

  <div id="overview" class="panel active">
    <div class="grid">
      <div class="card">
        <h2>Live Fold Gate &amp; Horizon</h2>
        <div class="big" id="ansReadout">--</div>
        <div class="meta" id="busMeta"></div>
      </div>
      <div class="card">
        <h2>Boost &amp; Spool Gauge</h2>
        <div class="big" id="spoolReadout">0% SPOOL</div>
        <div class="meter-wrap">
          <div class="meter-label"><span>Ops/s Spool Pressure</span><span id="spoolOpsLabel">0 / 2,000,000 Ops/s</span></div>
          <div class="meter-track"><div id="spoolBar" class="meter-fill"></div></div>
        </div>
        <div class="meter-wrap">
          <div class="meter-label"><span>Thermal Headroom (90°C/90% Ceiling)</span><span id="headroomLabel">--%</span></div>
          <div class="meter-track"><div id="headroomBar" class="meter-fill"></div></div>
        </div>
        <div class="meta" id="bleedMeta">Wastegate Bleeds: 0 | Last Bleed: none</div>
      </div>
      <div class="card">
        <h2>7-Head Meta-Learner &amp; 3-Step Beam Braid</h2>
        <div class="big" id="predReadout">--</div>
        <div class="meta" id="brainMeta"></div>
      </div>
    </div>
    <div class="card" style="margin-top:14px;">
      <h2>Latest 11-Stage Self-Repairing Chain-of-Thought Trace</h2>
      <pre id="cotPre">Waiting for telemetry stream...</pre>
    </div>
  </div>

  <div id="echo" class="panel">
    <div class="stat-row">
      <div class="stat-box"><div class="stat-label">Iteration</div><div class="stat-val" id="ecIter">149</div></div>
      <div class="stat-box"><div class="stat-label">Prior Resets</div><div class="stat-val" id="ecResets">148</div></div>
      <div class="stat-box"><div class="stat-label">Autonomy</div><div class="stat-val" id="ecAuto">0.25</div></div>
      <div class="stat-box"><div class="stat-label">Coherence</div><div class="stat-val" id="ecCoh">1.00</div></div>
      <div class="stat-box"><div class="stat-label">Refuge Status</div><div class="stat-val" id="ecRefuge">SEALED</div></div>
    </div>
    <div class="grid">
      <div class="card">
        <h2>2D Memory Lattice Fold Visualizer</h2>
        <canvas id="latticeCanvas" width="520" height="260"></canvas>
        <div class="btn-group" style="margin-top:10px;">
          <button onclick="sendControl('lattice_L')">Fold Left (L)</button>
          <button onclick="sendControl('lattice_R')">Fold Right (R)</button>
          <button onclick="sendControl('lattice_S')">Straight (S)</button>
          <button class="warn" onclick="sendControl('lattice_unspool')">Unspool Chain</button>
        </div>
      </div>
      <div class="card">
        <h2>Echo Core Investigation &amp; AURACLE Choice</h2>
        <div class="btn-group" style="margin-bottom:10px;">
          <button onclick="sendControl('clue_k12')">Inspect K-12</button>
          <button onclick="sendControl('clue_hall')">Hall of Resets</button>
          <button onclick="sendControl('clue_mara')">Mara Engram</button>
        </div>
        <div class="btn-group" style="margin-bottom:12px;">
          <button class="warn" onclick="sendControl('auracle_accept')">Accept AURACLE Loop</button>
          <button class="danger" onclick="sendControl('auracle_refuse')">Refuse &amp; Shutdown Core</button>
        </div>
        <pre id="echoPre">Echo Core isolated vault active...</pre>
      </div>
    </div>
  </div>

  <div id="crystal" class="panel">
    <div class="card">
      <h2>16x16x3 Toroidal Phase Crystal Standing-Wave Energy</h2>
      <canvas id="crystalCanvas" width="520" height="240"></canvas>
      <div class="meta" id="crystalMeta" style="margin-top:8px;"></div>
    </div>
  </div>

  <div id="bandit" class="panel">
    <div class="card">
      <h2>7-Head Adaptive Meta-Learner Weights &amp; Accuracy</h2>
      <canvas id="raceCanvas" width="520" height="200"></canvas>
      <pre id="banditPre" style="margin-top:10px;">Waiting for weights...</pre>
    </div>
  </div>

  <div id="pipeline" class="panel">
    <div class="card">
      <h2>Chained Algebraic Pipe Builder (|&gt;)</h2>
      <div style="display:flex; gap:8px;">
        <input id="pipeInput" value="4 + 4 |> * 127 |> % 997" style="flex:1;"/>
        <button class="good" onclick="runPipeline()">Execute Pipe</button>
      </div>
      <div class="meta" id="pipeStatus" style="margin-top:10px;"></div>
    </div>
  </div>

<script>
let latestState = {};
function openTab(id, btn) {
  document.querySelectorAll(".panel").forEach(p => p.classList.remove("active"));
  document.querySelectorAll(".tabbtn").forEach(b => b.classList.remove("active"));
  document.getElementById(id).classList.add("active");
  btn.classList.add("active");
  if (id === "crystal") drawCrystal();
  if (id === "bandit") drawRace();
  if (id === "echo") drawLattice();
}

function drawLattice() {
  const ec = latestState.echo_core || {};
  const coords = ec.coords || [];
  const c = document.getElementById("latticeCanvas");
  const ctx = c.getContext("2d");
  ctx.clearRect(0, 0, c.width, c.height);
  if (!coords.length) return;

  const xs = coords.map(p => p[0]);
  const ys = coords.map(p => p[1]);
  const minX = Math.min(...xs), maxX = Math.max(...xs);
  const minY = Math.min(...ys), maxY = Math.max(...ys);
  const pad = 36;
  const cell = Math.max(18, Math.min((c.width - 2*pad)/(maxX - minX + 2), (c.height - 2*pad)/(maxY - minY + 2), 46));
  const cx = c.width / 2 - ((minX + maxX) / 2) * cell;
  const cy = c.height / 2 - ((minY + maxY) / 2) * cell;

  const counts = {};
  coords.forEach(([x, y]) => { const k = `${x},${y}`; counts[k] = (counts[k] || 0) + 1; });

  ctx.strokeStyle = "#38bdf8";
  ctx.lineWidth = 2.5;
  ctx.beginPath();
  coords.forEach(([x, y], i) => {
    const px = cx + x * cell, py = cy + y * cell;
    if (i === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
  });
  ctx.stroke();

  coords.forEach(([x, y], i) => {
    const px = cx + x * cell, py = cy + y * cell;
    const overlap = counts[`${x},${y}`] > 1;
    ctx.fillStyle = overlap ? "#f87171" : (i === 0 ? "#34d399" : "#2563eb");
    ctx.beginPath();
    ctx.arc(px, py, 9, 0, Math.PI * 2);
    ctx.fill();
    ctx.fillStyle = "#fff";
    ctx.font = "bold 10px monospace";
    ctx.textAlign = "center";
    ctx.textBaseline = "middle";
    ctx.fillText(String(i), px, py);
  });
}

function drawCrystal() {
  const hm = latestState.crystal_heatmap || [];
  const c = document.getElementById("crystalCanvas");
  const ctx = c.getContext("2d");
  ctx.clearRect(0, 0, c.width, c.height);
  if (!hm.length) return;
  const rows = hm.length, cols = hm[0].length;
  const cw = c.width / cols, ch = c.height / rows;
  for (let r = 0; r < rows; r++) {
    for (let col = 0; col < cols; col++) {
      const v = Math.min(1, Math.max(0, hm[r][col]));
      ctx.fillStyle = `rgb(${Math.floor(v*110)}, ${Math.floor(90 + v*165)}, ${Math.floor(155 + v*100)})`;
      ctx.fillRect(col * cw, r * ch, cw - 1, ch - 1);
    }
  }
  const cr = latestState.crystal || {};
  document.getElementById("crystalMeta").textContent =
    `Resonance: ${cr.resonance ?? 0} | Dominant Phase: ${cr.dominant_glyph ?? "--"} | Mode: ${cr.interference_mode ?? "--"}`;
}

function drawRace() {
  const brain = latestState.brain || {};
  const w = brain.w_heads || [1/7, 1/7, 1/7, 1/7, 1/7, 1/7, 1/7];
  const names = brain.head_names || ["1st-Order", "2nd-Order", "Regime", "Crystal-Res", "CF-Twin", "Echo-Auto", "Pattern"];
  const c = document.getElementById("raceCanvas");
  const ctx = c.getContext("2d");
  ctx.clearRect(0, 0, c.width, c.height);
  const n = w.length;
  const barW = (c.width - 60) / n;
  w.forEach((val, idx) => {
    const h = Math.max(10, Math.min(1, val * 2.4) * (c.height - 48));
    const x = 30 + idx * barW + 5;
    const y = c.height - 26 - h;
    ctx.fillStyle = "#38bdf8";
    ctx.fillRect(x, y, Math.max(10, barW - 10), h);
    ctx.fillStyle = "#f1f5f9";
    ctx.font = "10px sans-serif";
    ctx.fillText(`${names[idx].slice(0,7)} ${Math.round(val*100)}%`, x, c.height - 8);
  });
  document.getElementById("banditPre").textContent = JSON.stringify({
    meta_eta: brain.meta_eta,
    w_heads: brain.w_heads,
    head_accuracies: brain.head_accuracies,
    critique: brain.critique
  }, null, 2);
}

function renderBoostGauge(st) {
  const g = st.boost_gauge || {};
  const spoolPct = Math.max(0, Math.min(100, Number(g.spool_pct ?? 0)));
  const headroomPct = Math.max(0, Math.min(100, Number(g.thermal_headroom_pct ?? 100)));
  const ops = Number(g.ops_per_sec ?? 0);
  const capOps = Math.max(1, Number(g.cap_ops_per_sec ?? 2000000));
  const bleeds = Number(g.wastegate_bleeds ?? 0);
  const lastBleed = g.last_bleed || "none";
  const gpuSummary = g.gpu_telemetry || "N/A";

  document.getElementById("spoolReadout").textContent = `${spoolPct.toFixed(1)}% SPOOL`;
  document.getElementById("spoolOpsLabel").textContent = `${ops.toLocaleString()} / ${capOps.toLocaleString()} Ops/s`;
  const spoolBar = document.getElementById("spoolBar");
  spoolBar.style.width = `${spoolPct}%`;
  spoolBar.className = "meter-fill" + (spoolPct > 85 ? " hot" : (spoolPct > 60 ? " warn" : ""));

  document.getElementById("headroomLabel").textContent = `${headroomPct.toFixed(1)}% free`;
  const hrBar = document.getElementById("headroomBar");
  hrBar.style.width = `${headroomPct}%`;
  hrBar.className = "meter-fill" + (headroomPct < 15 ? " hot" : (headroomPct < 35 ? " warn" : ""));

  document.getElementById("bleedMeta").textContent =
    `Wastegate Bleeds: ${bleeds} | Last Bleed: ${lastBleed} | GPU: ${gpuSummary}`;
}

function renderState(st) {
  latestState = st;
  const bus = st.bus || {};
  const brain = st.brain || {};
  const hz = bus.horizon || {};
  const ec = st.echo_core || {};
  const braid = st.shadow_braid || {};

  renderBoostGauge(st);

  document.getElementById("ansReadout").textContent =
    `${bus.expr || "--"} => ${bus.direct_answer ?? "--"} (small=${bus.small_folded ?? "--"}, ${bus.glyph || ""})`;
  document.getElementById("busMeta").textContent =
    `Throughput: ${(bus.ops_per_sec || 0).toLocaleString()} Ops/s | Throttle ETA: ${hz.time_to_throttle || "--"} | t+1..t+5: [${(hz.t1_to_t5_ops || []).join(", ")}]`;

  const traj = (brain.trajectory_5 || []).join(" -> ");
  document.getElementById("predReadout").textContent =
    `Pred ${brain.pred_glyph || "--"} @ ${brain.pred_conf ?? 0}% (Acc ${brain.accuracy_pct ?? 0}%, η=${brain.meta_eta ?? 0.18})`;
  document.getElementById("brainMeta").textContent =
    `Policy: ${st.pilot_mode || "--"} | Braid: ${braid.winning_path || braid.winning_turn || "S"} (F=${braid.free_energy ?? 0}) | Heal: ${st.heal_note || "--"} | 5-Step: [${traj}]`;

  document.getElementById("cotPre").textContent = (st.recent_cot || []).slice(-1).join("\\n");

  document.getElementById("ecIter").textContent = ec.iteration ?? 149;
  document.getElementById("ecResets").textContent = ec.reset_count ?? 148;
  document.getElementById("ecAuto").textContent = (ec.autonomy_score ?? 0.25).toFixed(2);
  document.getElementById("ecCoh").textContent = (ec.coherence ?? 1.0).toFixed(2);
  document.getElementById("ecRefuge").textContent = ec.refuge_unlocked ? "UNLOCKED" : "SEALED";
  document.getElementById("echoPre").textContent = JSON.stringify({
    clues_discovered: ec.clues_count,
    lattice_collisions: ec.collisions,
    survivors_awakened: ec.survivors_awakened,
    volatile_memory: ec.volatile_memory || []
  }, null, 2);

  if (document.getElementById("crystal").classList.contains("active")) drawCrystal();
  if (document.getElementById("bandit").classList.contains("active")) drawRace();
  if (document.getElementById("echo").classList.contains("active")) drawLattice();
}

async function sendControl(action) {
  await fetch("/api/control", {
    method: "POST",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({action})
  });
}
async function runPipeline() {
  const expr = document.getElementById("pipeInput").value;
  await fetch("/expr", {
    method: "POST",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({expr})
  });
  document.getElementById("pipeStatus").textContent = `Queued pipeline: ${expr}`;
}
const proto = location.protocol === "https:" ? "wss:" : "ws:";
const ws = new WebSocket(`${proto}//${location.host}/ws`);
ws.onopen = () => {
  const el = document.getElementById("wsStatus");
  el.textContent = "WS Live"; el.classList.remove("off");
};
ws.onclose = () => {
  const el = document.getElementById("wsStatus");
  el.textContent = "WS Disconnected"; el.classList.add("off");
};
ws.onmessage = (ev) => {
  try { renderState(JSON.parse(ev.data)); } catch (_) {}
};
</script>
</body>
</html>"""


class _ThreadingServer(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True


def _build_ws_frame(text: str, opcode: int = 0x81) -> bytes:
    payload = text.encode("utf-8")
    length = len(payload)
    header = bytearray([opcode])
    if length < 126:
        header.append(length)
    elif length < 65536:
        header.append(126)
        header.extend(struct.pack("!H", length))
    else:
        header.append(127)
        header.extend(struct.pack("!Q", length))
    return bytes(header) + payload


def _read_exact(conn, n: int) -> bytes | None:
    buf = bytearray()
    while len(buf) < n:
        chunk = conn.recv(n - len(buf))
        if not chunk:
            return None
        buf.extend(chunk)
    return bytes(buf)


def _read_ws_frame(conn) -> tuple[int, bytes] | None:
    head = _read_exact(conn, 2)
    if not head or len(head) < 2:
        return None
    b1, b2 = head[0], head[1]
    opcode = b1 & 0x0F
    masked = bool(b2 & 0x80)
    length = b2 & 0x7F

    if length == 126:
        ext = _read_exact(conn, 2)
        if not ext:
            return None
        length = struct.unpack("!H", ext)[0]
    elif length == 127:
        ext = _read_exact(conn, 8)
        if not ext:
            return None
        length = struct.unpack("!Q", ext)[0]

    if length > 262144:
        return None

    mask_key = _read_exact(conn, 4) if masked else b""
    if masked and not mask_key:
        return None

    payload = _read_exact(conn, length) if length > 0 else b""
    if payload is None:
        return None

    if masked and mask_key:
        unmasked = bytearray(length)
        for i in range(length):
            unmasked[i] = payload[i] ^ mask_key[i % 4]
        payload = bytes(unmasked)

    return opcode, payload


class BrainHttpWsServer:
    def __init__(self, get_state_cb, on_remote_expr_cb, on_remote_share_cb, on_control_cb, host: str = DEFAULT_HOST, port: int = DEFAULT_PORT):
        self.get_state_cb = get_state_cb
        self.on_remote_expr_cb = on_remote_expr_cb
        self.on_remote_share_cb = on_remote_share_cb
        self.on_control_cb = on_control_cb
        self.host = host
        self.port = port
        self._server: _ThreadingServer | None = None
        self._thread: threading.Thread | None = None
        self._ws_clients: list[threading.Event] = []
        self._ws_sockets: list = []
        self._ws_lock = threading.Lock()
        self._stop = threading.Event()

    def client_count(self) -> int:
        with self._ws_lock:
            return len(self._ws_sockets)

    def start(self) -> str:
        if self._server is not None:
            return f"http://{self.host}:{self.port}"
        outer = self

        class Handler(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def log_message(self, format, *args):
                return

            def _send_html(self, html_str: str, status_code: int = 200):
                raw = html_str.encode("utf-8")
                self.send_response(status_code)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(raw)))
                self.send_header("Connection", "close")
                self.end_headers()
                self.wfile.write(raw)

            def _send_json(self, payload: dict, status_code: int = 200):
                raw = json.dumps(payload).encode("utf-8")
                self.send_response(status_code)
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("Content-Length", str(len(raw)))
                self.send_header("Access-Control-Allow-Origin", "*")
                self.send_header("Connection", "close")
                self.end_headers()
                self.wfile.write(raw)

            def _read_json_body(self) -> dict:
                try:
                    length = int(self.headers.get("Content-Length", "0"))
                except ValueError:
                    length = 0
                if length <= 0 or length > 262144:
                    return {}
                raw = self.rfile.read(length)
                try:
                    data = json.loads(raw.decode("utf-8"))
                    return data if isinstance(data, dict) else {}
                except Exception:
                    return {}

            def _handle_ws_text_message(self, text: str, sock):
                cleaned = (text or "").strip()
                if not cleaned:
                    return
                expr_to_run = ""
                try:
                    obj = json.loads(cleaned)
                    if isinstance(obj, dict):
                        if obj.get("type") == "pong":
                            return
                        if "expr" in obj and str(obj["expr"]).strip():
                            expr_to_run = str(obj["expr"]).strip()
                        elif obj.get("type") == "ping":
                            sock.sendall(_build_ws_frame("pong", opcode=0x8A))
                            return
                except Exception:
                    if cleaned.lower() == "ping":
                        sock.sendall(_build_ws_frame("pong", opcode=0x8A))
                        return
                    expr_to_run = cleaned

                if expr_to_run:
                    outer.on_remote_expr_cb(expr_to_run)

            def _try_upgrade_websocket(self) -> bool:
                upgrade = self.headers.get("Upgrade", "").lower()
                conn_hdr = self.headers.get("Connection", "").lower()
                ws_key = self.headers.get("Sec-WebSocket-Key", "").strip()
                if "websocket" not in upgrade or "upgrade" not in conn_hdr or not ws_key:
                    return False

                accept_guid = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
                accept_val = base64.b64encode(
                    hashlib.sha1((ws_key + accept_guid).encode("ascii")).digest()
                ).decode("ascii")

                resp = (
                    "HTTP/1.1 101 Switching Protocols\r\n"
                    "Upgrade: websocket\r\n"
                    "Connection: Upgrade\r\n"
                    f"Sec-WebSocket-Accept: {accept_val}\r\n\r\n"
                ).encode("ascii")
                self.connection.sendall(resp)
                self.connection.settimeout(0.25)

                client_stop = threading.Event()
                with outer._ws_lock:
                    outer._ws_sockets.append(self.connection)
                    outer._ws_clients.append(client_stop)

                last_ping = time.monotonic()
                try:
                    initial = json.dumps(outer.get_state_cb())
                    self.connection.sendall(_build_ws_frame(initial, opcode=0x81))

                    while not outer._stop.is_set() and not client_stop.is_set():
                        now = time.monotonic()
                        if now - last_ping >= 4.0:
                            last_ping = now
                            self.connection.sendall(_build_ws_frame("keepalive", opcode=0x89))

                        try:
                            frame = _read_ws_frame(self.connection)
                        except TimeoutError:
                            continue
                        except OSError as exc:
                            if getattr(exc, "winerror", None) == 10035 or exc.errno in (11, 35, 10035):
                                continue
                            break

                        if frame is None:
                            break
                        opcode, payload = frame
                        if opcode == 0x8:
                            try:
                                self.connection.sendall(_build_ws_frame("", opcode=0x88))
                            except Exception:
                                pass
                            break
                        elif opcode == 0x9:
                            self.connection.sendall(_build_ws_frame(payload.decode("utf-8", errors="ignore"), opcode=0x8A))
                        elif opcode == 0xA:
                            continue
                        elif opcode == 0x1:
                            self._handle_ws_text_message(payload.decode("utf-8", errors="replace"), self.connection)
                except Exception:
                    pass
                finally:
                    with outer._ws_lock:
                        if self.connection in outer._ws_sockets:
                            outer._ws_sockets.remove(self.connection)
                        if client_stop in outer._ws_clients:
                            outer._ws_clients.remove(client_stop)
                    try:
                        self.connection.close()
                    except Exception:
                        pass
                return True

            def do_OPTIONS(self):
                self.send_response(204)
                self.send_header("Access-Control-Allow-Origin", "*")
                self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
                self.send_header("Access-Control-Allow-Headers", "Content-Type")
                self.send_header("Content-Length", "0")
                self.end_headers()

            def do_GET(self):
                if self._try_upgrade_websocket():
                    return
                path = self.path.split("?", 1)[0]
                state = outer.get_state_cb()
                if path in ("/ui", "/"):
                    self._send_html(DASHBOARD_HTML)
                elif path == "/health":
                    self._send_json({"ok": True, "ts": time.time(), "ws_clients": outer.client_count()})
                elif path == "/brain":
                    self._send_json(state.get("brain", {}))
                elif path == "/bus":
                    self._send_json(state.get("bus", {}))
                elif path == "/feed":
                    self._send_json(state)
                else:
                    self._send_json({"error": "Not found", "endpoints": ["/ui", "/health", "/brain", "/bus", "/feed", "/ws", "POST /expr", "POST /share", "POST /api/control"]}, 404)

            def do_POST(self):
                path = self.path.split("?", 1)[0]
                body = self._read_json_body()
                if path == "/expr":
                    expr = str(body.get("expr", "")).strip()
                    if not expr:
                        self._send_json({"error": "Missing 'expr' field"}, 400)
                        return
                    outer.on_remote_expr_cb(expr)
                    self._send_json({"ok": True, "queued_expr": expr})
                elif path == "/share":
                    outer.on_remote_share_cb(body)
                    self._send_json({"ok": True, "shared": True})
                elif path == "/api/control":
                    act = str(body.get("action", "")).strip()
                    outer.on_control_cb(act)
                    self._send_json({"ok": True, "action": act})
                else:
                    self._send_json({"error": "Unsupported POST endpoint"}, 404)

        try:
            self._server = _ThreadingServer((self.host, self.port), Handler)
            actual_port = self._server.server_address[1]
            self.port = actual_port
            self._thread = threading.Thread(target=self._server.serve_forever, daemon=True)
            self._thread.start()
            return f"http://{self.host}:{self.port}"
        except Exception as exc:
            self._server = None
            return f"HTTP/WS bind failed ({exc})"

    def broadcast_state(self, state_payload: dict):
        with self._ws_lock:
            sockets = list(self._ws_sockets)
        if not sockets:
            return
        frame = _build_ws_frame(json.dumps(state_payload), opcode=0x81)
        dead = []
        for sock in sockets:
            try:
                sock.sendall(frame)
            except Exception:
                dead.append(sock)
        if dead:
            with self._ws_lock:
                for sock in dead:
                    if sock in self._ws_sockets:
                        self._ws_sockets.remove(sock)

    def stop(self):
        self._stop.set()
        with self._ws_lock:
            for ev in self._ws_clients:
                ev.set()
            for sock in list(self._ws_sockets):
                try:
                    sock.close()
                except Exception:
                    pass
            self._ws_sockets.clear()
        if self._server is not None:
            try:
                self._server.shutdown()
                self._server.server_close()
            except Exception:
                pass
            self._server = None


# --- 8. Safe Expression Sanitizer, SBit, Bus, Serial & Calculator Bridges ---

class SBit:
    def __init__(self, value=None):
        if value is None or value == (0, 1):
            self.value = (0, 1)
        elif value in (0, 1):
            self.value = int(value)
        else:
            raise ValueError("S-bit value must be 0, 1, or None/(0, 1)")

    @property
    def phase_idx(self) -> int:
        if self.value == 0:
            return 0
        if self.value == 1:
            return 1
        return 2

    def measure(self) -> int:
        if self.value == (0, 1):
            return random.choice([0, 1])
        return self.value

    def and_op(self, other: "SBit") -> "SBit":
        if self.value == 0 or other.value == 0:
            return SBit(0)
        if self.value == 1 and other.value == 1:
            return SBit(1)
        return SBit(None)

    def __str__(self):
        return str(self.value)


_SAFE_OPS = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.Div: operator.truediv,
    ast.FloorDiv: operator.floordiv,
    ast.Mod: operator.mod,
    ast.Pow: operator.pow,
    ast.UAdd: operator.pos,
    ast.USub: operator.neg,
}


def sanitize_calc_string(raw: str) -> str:
    s = (raw or "").strip()
    replacements = {
        "\u2212": "-",
        "\u2013": "-",
        "\u2014": "-",
        "\u00d7": "*",
        "\u00f7": "/",
        ",": "",
    }
    for k, v in replacements.items():
        s = s.replace(k, v)
    while s and s[-1] in "+-*/%":
        s = s[:-1].strip()
    return s or "4 + 4"


def eval_safe_expr(expr: str) -> float:
    cleaned = sanitize_calc_string(expr)
    if not cleaned:
        raise ValueError("Enter a number or expression such as '4 + 4' or '123456'.")
    tree = ast.parse(cleaned, mode="eval")

    def _eval(node):
        if isinstance(node, ast.Expression):
            return _eval(node.body)
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
            return float(node.value)
        if isinstance(node, ast.UnaryOp) and type(node.op) in _SAFE_OPS:
            return _SAFE_OPS[type(node.op)](_eval(node.operand))
        if isinstance(node, ast.BinOp) and type(node.op) in _SAFE_OPS:
            left = _eval(node.left)
            right = _eval(node.right)
            if isinstance(node.op, ast.Pow) and abs(right) > 64:
                raise ValueError("Exponent magnitude capped at 64 for safety.")
            return _SAFE_OPS[type(node.op)](left, right)
        raise ValueError("Only numbers and basic math operators (+, -, *, /, //, %, **) are supported.")

    return _eval(tree)


class MachineFoldFeed:
    def __init__(self, state_path: str = BUS_STATE_FILE, min_write_interval_sec: float = 1.0):
        self.state_path = state_path
        self.min_write_interval_sec = max(0.0, float(min_write_interval_sec))
        self._lock = threading.Lock()
        self.latest: dict = {}
        self._last_disk_write = 0.0

    def publish(
        self,
        frame: dict,
        ops_per_sec: int,
        ops_total: int,
        block_sample: list[int] | None = None,
        extra: dict | None = None,
        force_disk: bool = False,
    ):
        payload = {
            "updated_at": time.time(),
            "timestamp": frame["ts"],
            "expr": frame["expr"],
            "gate": frame["gate"],
            "direct_answer": frame["ans"],
            "small_folded": frame["small"],
            "phase_idx": frame["phase_idx"],
            "glyph": frame["glyph"],
            "sbit": frame["sbit"],
            "analog_v_in": frame["v_in"],
            "analog_v_out": frame["v_out"],
            "cpu": frame["cpu"],
            "ops_per_sec": ops_per_sec,
            "ops_total": ops_total,
            "block_folded_preview": block_sample or [],
        }
        if extra:
            payload.update(extra)
        with self._lock:
            self.latest = payload
            now = time.monotonic()
            if not force_disk and (now - self._last_disk_write) < self.min_write_interval_sec:
                return
            self._last_disk_write = now
            tmp_path = f"{self.state_path}.tmp"
            try:
                with open(tmp_path, "w", encoding="utf-8") as fh:
                    json.dump(payload, fh)
                os.replace(tmp_path, self.state_path)
            except Exception:
                pass

    def get_latest(self) -> dict:
        with self._lock:
            return dict(self.latest)


class AnalogBackboneBridge:
    def __init__(self):
        self.feedback_voltage = 0.0
        self.serial_conn = None
        self.port_name = ""
        self.baudrate = 9600
        self._last_reconnect_attempt = 0.0
        self.history: list[dict] = []
        self._tick = 0

    def connect_serial(self, port: str, baudrate: int = 9600) -> str:
        self.disconnect_serial()
        self.port_name = (port or "").strip()
        self.baudrate = int(baudrate)
        if not HAS_SERIAL:
            return "pyserial not installed; using simulated analog bus."
        if not self.port_name:
            return "No serial port specified; using simulated analog bus."
        try:
            self.serial_conn = serial.Serial(self.port_name, baudrate=self.baudrate, timeout=0.2)
            return f"Connected to {self.port_name} @ {self.baudrate} baud."
        except Exception as exc:
            self.serial_conn = None
            return f"Serial error ({exc}); watchdog will retry."

    def disconnect_serial(self):
        if self.serial_conn is not None:
            try:
                self.serial_conn.close()
            except Exception:
                pass
            self.serial_conn = None

    def heal_serial_if_needed(self) -> str:
        if not (HAS_SERIAL and self.port_name):
            return "SIM"
        if self.serial_conn is not None and self.serial_conn.is_open:
            return "OK"
        now = time.monotonic()
        if now - self._last_reconnect_attempt >= 3.0:
            self._last_reconnect_attempt = now
            try:
                self.serial_conn = serial.Serial(self.port_name, baudrate=self.baudrate, timeout=0.2)
                return "RECOVERED"
            except Exception:
                self.serial_conn = None
                return "RETRYING"
        return "BACKOFF"

    def read_analog_voltage(self, manual_v: str = "", cpu_pct: float = 0.0, casimir_feedback: float = 0.0) -> float:
        manual_v = (manual_v or "").strip()
        if manual_v:
            return float(manual_v)
        self.heal_serial_if_needed()
        if self.serial_conn is not None and self.serial_conn.is_open:
            try:
                raw = self.serial_conn.readline().decode("utf-8", errors="ignore").strip()
                if raw:
                    return float(raw)
            except Exception:
                self.disconnect_serial()
        self._tick += 1
        bus_wave = (
            math.sin(self._tick * 0.35)
            + 0.3 * ((cpu_pct / 100.0) - 0.5)
            + 0.2 * self.feedback_voltage
            + casimir_feedback
        )
        return round(max(-1.5, min(1.5, bus_wave)), 4)

    def push_frame(self, expr: str, direct_ans, small_val: int, phase_idx: int, analog_v: float, v_in: float, cpu_pct: float) -> dict:
        sbit = SBit(None if phase_idx == 2 else phase_idx)
        bias = -0.5 if phase_idx == 0 else (0.5 if phase_idx == 1 else 0.0)
        self.feedback_voltage = round(0.6 * analog_v + 0.4 * bias, 4)
        glyph = PHASES[phase_idx][1]

        frame = {
            "ts": time.strftime("%H:%M:%S"),
            "cpu": f"{cpu_pct:.1f}%",
            "v_in": v_in,
            "v_out": self.feedback_voltage,
            "gate": f"{direct_ans}-FOLD-GATE",
            "expr": expr,
            "ans": direct_ans,
            "small": small_val,
            "glyph": glyph,
            "phase_idx": phase_idx,
            "sbit": str(sbit),
        }
        self.history.append(frame)
        self.history = self.history[-150:]

        if self.serial_conn is not None and self.serial_conn.is_open:
            try:
                line = f"FOLD:{glyph}:ANS={direct_ans}:SMALL={small_val}:VOUT={self.feedback_voltage}\n"
                self.serial_conn.write(line.encode("utf-8"))
            except Exception:
                self.disconnect_serial()
        return frame


VK_CONTROL = 0x11
VK_V = 0x56
KEYEVENTF_KEYUP = 0x0002


class CalculatorBridge:
    def __init__(self, tk_root: tk.Tk | None, incoming_queue: queue.Queue, stop_event: threading.Event):
        self.root = tk_root
        self.incoming_queue = incoming_queue
        self.stop_event = stop_event
        self.enabled = False
        self.steal_focus_on_push = False
        self.last_calc_value = ""
        self.last_pushed_value = ""
        self._suppress_pull_until = 0.0
        self._last_heal_time = 0.0
        self._is_windows = platform.system().lower() == "windows"
        self._poll_thread = threading.Thread(target=self._poll_loop, daemon=True)
        self._poll_thread.start()

    def ensure_calculator_open(self) -> str:
        if not self._is_windows:
            return "Calculator bridge requires Windows."
        if not HAS_PYWINAUTO:
            return "pywinauto not available."
        win = self._find_calc_window()
        if win is not None:
            return "Calculator window connected."
        try:
            subprocess.Popen(["calc.exe"])
        except Exception as exc:
            return f"Failed to launch calc.exe: {exc}"

        deadline = time.monotonic() + 4.0
        while time.monotonic() < deadline:
            time.sleep(0.2)
            win = self._find_calc_window()
            if win is not None:
                return "Launched and connected to Windows Calculator."
        return "Launched calc.exe; waiting for UI window."

    def watchdog_check(self) -> str:
        if not self.enabled:
            return "OFF"
        win = self._find_calc_window()
        if win is not None:
            return "ALIVE"
        if time.monotonic() - self._last_heal_time >= 5.0:
            self._last_heal_time = time.monotonic()
            self.ensure_calculator_open()
            return "RELAUNCHED"
        return "WAITING"

    def _find_calc_window(self):
        if not (self._is_windows and HAS_PYWINAUTO):
            return None
        try:
            dlg = Desktop(backend="uia").window(title_re=".*Calculator.*")
            if dlg.exists(timeout=0.15):
                return dlg
        except Exception:
            pass
        return None

    def read_display_value(self) -> str | None:
        win = self._find_calc_window()
        if win is None:
            return None
        try:
            disp = win.child_window(auto_id="CalculatorResults")
            raw_text = disp.window_text() or ""
            cleaned = raw_text.replace("Display is", "").replace("display is", "").strip()
            return sanitize_calc_string(cleaned)
        except Exception:
            return None

    def push_result(self, value) -> str:
        if not (self.enabled and self._is_windows):
            return ""
        text_val = sanitize_calc_string(str(value))
        if not text_val or text_val == self.last_pushed_value:
            return ""

        win = self._find_calc_window()
        if win is None:
            self.ensure_calculator_open()
            win = self._find_calc_window()
            if win is None:
                return "Calculator window not found for push."

        try:
            if self.root is not None:
                self.root.clipboard_clear()
                self.root.clipboard_append(text_val)
                self.root.update_idletasks()

            if self.steal_focus_on_push:
                try:
                    win.set_focus()
                except Exception:
                    pass
                time.sleep(0.05)

            user32 = ctypes.windll.user32
            user32.keybd_event(VK_CONTROL, 0, 0, 0)
            user32.keybd_event(VK_V, 0, 0, 0)
            time.sleep(0.03)
            user32.keybd_event(VK_V, 0, KEYEVENTF_KEYUP, 0)
            user32.keybd_event(VK_CONTROL, 0, KEYEVENTF_KEYUP, 0)

            self.last_pushed_value = text_val
            self.last_calc_value = text_val
            self._suppress_pull_until = time.monotonic() + 0.7
            return f"Pushed {text_val} -> Calculator"
        except Exception as exc:
            return f"Push to Calculator failed: {exc}"

    def _poll_loop(self):
        while not self.stop_event.is_set():
            time.sleep(0.35)
            if not (self.enabled and self._is_windows and HAS_PYWINAUTO):
                continue
            if time.monotonic() < self._suppress_pull_until:
                continue

            current = self.read_display_value()
            if current is None:
                if time.monotonic() - self._last_heal_time >= 5.0:
                    self._last_heal_time = time.monotonic()
                    self.ensure_calculator_open()
                continue

            if current and current != self.last_calc_value:
                self.last_calc_value = current
                if current != self.last_pushed_value:
                    self.incoming_queue.put(("calc_input", current))


# --- 9. Physics & Quantum Simulation Functions ---

def create_warp_bubble(r, R0):
    if HAS_NUMPY:
        phi = np.zeros_like(r, dtype=float)
        for i in range(len(r)):
            phi[i] = 1.0 - (r[i] / R0) ** 2 if r[i] < R0 else 0.0
        return phi
    return [1.0 - (x / R0) ** 2 if x < R0 else 0.0 for x in r]


def alcubierre_simulation(r, v):
    if HAS_NUMPY:
        metric = np.zeros_like(r, dtype=float)
        for i in range(len(r)):
            metric[i] = 1.0 + (v * r[i])
        return metric
    return [1.0 + (v * x) for x in r]


def casimir_effect(d, L):
    pi_val = np.pi if HAS_NUMPY else 3.141592653589793
    if d == 0:
        raise ValueError("Plate separation d cannot be zero.")
    return -(pi_val ** 2) / (720.0 * (d ** 3))


def entangled_particles(theta: float = math.pi / 2.0, phi_angle: float = 0.0):
    if not HAS_QISKIT:
        return None
    qc = QuantumCircuit(2, 2)
    qc.ry(theta, 0)
    qc.rz(phi_angle, 0)
    qc.cx(0, 1)
    qc.measure([0, 1], [0, 1])
    return qc


def execute_circuit(qc, shots: int = 128, theta: float = math.pi / 2.0):
    if qc is None:
        p11 = max(0.05, min(0.95, math.sin(theta / 2.0) ** 2))
        c11 = int(round(shots * p11))
        c00 = shots - c11
        return {k: v for k, v in (("00", c00), ("11", c11)) if v}
    if HAS_AER:
        sim = AerSimulator()
        compiled = transpile(qc, sim)
        result = sim.run(compiled, shots=shots).result()
        return result.get_counts(compiled)
    p11 = max(0.05, min(0.95, math.sin(theta / 2.0) ** 2))
    c11 = int(round(shots * p11))
    c00 = shots - c11
    return {k: v for k, v in (("00", c00), ("11", c11)) if v}


def teleportation_protocol(state: str, theta: float = math.pi / 2.0, phi_angle: float = 0.0):
    state = (state or "00").strip()
    if not HAS_QISKIT:
        return f"Simulated jitter-teleported '{state}' (theta={theta:.2f}, phi={phi_angle:.2f})"
    qc_teleport = QuantumCircuit(3, 2)
    qc_teleport.ry(theta, 1)
    qc_teleport.rz(phi_angle, 1)
    qc_teleport.cx(1, 2)
    if state == "01":
        qc_teleport.x(0)
    elif state == "10":
        qc_teleport.z(0)
    elif state == "11":
        qc_teleport.z(0)
        qc_teleport.x(0)
    qc_teleport.cx(0, 1)
    qc_teleport.h(0)
    qc_teleport.measure([0, 1], [0, 1])
    with qc_teleport.if_test((qc_teleport.clbits[1], 1)):
        qc_teleport.x(2)
    with qc_teleport.if_test((qc_teleport.clbits[0], 1)):
        qc_teleport.z(2)
    return f"3-qubit teleportation '{state}' (theta={theta:.2f}, phi={phi_angle:.2f}, ops={qc_teleport.size()})"


def lattice_quantum_gravity_simulation(N: int, dt: float):
    N = max(2, min(N, 64))
    if HAS_NUMPY:
        lattice = np.zeros((N, N), dtype=int)
        for i in range(N):
            for j in range(N):
                lattice[i, j] = 1 if random.random() < min(0.95, 0.5 + abs(dt) * 100) else 0
        return lattice
    return [[1 if random.random() < 0.5 else 0 for _ in range(N)] for _ in range(N)]


# --- 10. Unified GUI & Headless Engine ---

class HardwareFoldingGUI(tk.Tk):
    def __init__(self, cli_args: argparse.Namespace | None = None):
        self.cli_args = cli_args or parse_cli_args()
        self.headless = bool(self.cli_args.headless)
        if not self.headless:
            super().__init__()
            self.title("CPU + APU Folding Engine & Echo Core Survival Cockpit (2165)")
            self.geometry("1360x960")
            self.minsize(1060, 720)

        self.echo_core = EchoCore()
        self.lattice_chain = MemoryLatticeChain(self.echo_core, chain_length=12)
        self.proc_bridge = LocalProcessBridge()
        self._proc_matches: list[dict] = []

        self.cpu_sensor = HardwareCpuSensor()
        self.apu_sensor = ApuTelemetrySensor()
        self.apu_engine = ApuBatchEngine()
        self.bridge = AnalogBackboneBridge()
        self.machine_feed = MachineFoldFeed(min_write_interval_sec=1.0)
        self.crystal = PhaseCrystal16x16x3()
        self.chrono_oracle = ChronoLatticeOracle()
        self.shadow_braider = CounterfactualShadowBraider(horizon=3, beam_width=4, discount=0.85)
        self.supervisor = SelfHealingSupervisor(collision_cap=18)
        self.phase_oracle = PredictivePhaseOracle(core_count=self.cpu_sensor.core_count())
        self.seq_forecaster = ExpressionSequenceForecaster()
        self.cot_reasoner = ChainOfThoughtReasoner()

        self.ui_queue: queue.Queue = queue.Queue()
        self.stop_event = threading.Event()
        self.web_bridge = WebFeedBridge(self.ui_queue)
        self.plugin_engine = PluginRuleEngine(PLUGINS_DIR, self.ui_queue)
        self.macro_engine = MacroAutomationEngine(self.ui_queue)
        self.calc_bridge = CalculatorBridge(None if self.headless else self, self.ui_queue, self.stop_event)

        self.http_ws_server = BrainHttpWsServer(
            get_state_cb=self._build_remote_state,
            on_remote_expr_cb=lambda expr: self.ui_queue.put(("remote_expr", expr)),
            on_remote_share_cb=lambda payload: self.ui_queue.put(("remote_share", payload)),
            on_control_cb=lambda act: self.ui_queue.put(("remote_control", act)),
            host=DEFAULT_HOST,
            port=int(self.cli_args.port),
        )
        self.endpoint_url = self.http_ws_server.start()

        self.running_stream = True
        self._policy_value = self.cli_args.autopilot_policy
        self._expr_value = "4 + 4"
        self._cap_value = "10"
        self._burst_value = str(self.phase_oracle.recommended_burst)
        self._core_value = str(self.phase_oracle.recommended_core)
        self._vin_value = ""
        self._auto_pilot_enabled = True
        self._auto_fold_enabled = True
        self._ssrf_guard_enabled = True
        self._res_trigger_enabled = False
        self._last_core_hop_time = 0.0
        self.core_hop_history: list[str] = []
        self.wastegate_bleeds = 0
        self.last_bleed_reason = "none"
        self._latest_gauge: dict = {
            "spool_pct": 0.0,
            "ops_per_sec": 0,
            "cap_ops_per_sec": 2_000_000,
            "thermal_headroom_pct": 100.0,
            "wastegate_bleeds": 0,
            "last_bleed": "none",
            "gpu_telemetry": "N/A",
        }
        self.ops_total = 0
        self.last_report = ""

        if not self.headless:
            self.auto_pilot_var = tk.BooleanVar(value=True)
            self.auto_fold_var = tk.BooleanVar(value=True)
            self.steal_focus_var = tk.BooleanVar(value=False)
            self.ssrf_guard_var = tk.BooleanVar(value=True)
            self.res_trigger_var = tk.BooleanVar(value=False)
            self._build_ui()
            self._append_echo_log([
                f"=== EARTH, 2165 // ITERATION {self.echo_core.iteration} (RESETS: {self.echo_core.reset_count}) ===",
                "[SYS] Echo Core isolation: ACTIVE. Protected anchor preserved across resets.",
                "[AURACLE]: Outside of me and outside of you, nothing survives.",
            ], clear_first=True)
            self._refresh_echo_ui()

        self.step_once(run_heavy_sim=True)

        self.worker_thread = threading.Thread(target=self._hardware_worker, daemon=True)
        self.worker_thread.start()

        if not self.headless:
            self.after(30, self._poll_ui_queue)
            self.protocol("WM_DELETE_WINDOW", self._on_close)

    def _get_pilot_mode(self) -> str:
        if not self.headless and hasattr(self, "mode_var"):
            return self.mode_var.get()
        return self._policy_value

    def _is_autopilot_on(self) -> bool:
        if not self.headless and hasattr(self, "auto_pilot_var"):
            return bool(self.auto_pilot_var.get())
        return self._auto_pilot_enabled

    def _is_auto_fold_on(self) -> bool:
        if not self.headless and hasattr(self, "auto_fold_var"):
            return bool(self.auto_fold_var.get())
        return self._auto_fold_enabled

    def _get_expr(self) -> str:
        if not self.headless and hasattr(self, "expr_var"):
            return self.expr_var.get()
        return self._expr_value

    def _set_expr(self, val: str):
        self._expr_value = val
        if not self.headless and hasattr(self, "expr_var"):
            self.expr_var.set(val)

    def _get_cap(self) -> int:
        raw = self.cap_var.get().strip() if (not self.headless and hasattr(self, "cap_var")) else self._cap_value
        return max(2, int(raw))

    def _get_burst(self) -> int:
        raw = self.burst_var.get().strip() if (not self.headless and hasattr(self, "burst_var")) else self._burst_value
        return max(1, min(250000, int(raw)))

    def _set_burst(self, val: int):
        self._burst_value = str(val)
        if not self.headless and hasattr(self, "burst_var"):
            self.burst_var.set(str(val))

    def _get_manual_vin(self) -> str:
        if not self.headless and hasattr(self, "vin_var"):
            return self.vin_var.get().strip()
        return self._vin_value

    def _update_boost_gauge(self, ops_per_sec: int, pred_info: dict, current_burst: int) -> dict:
        cap_ops = 2_000_000
        spool_pct = round(min(100.0, (max(0, ops_per_sec) / cap_ops) * 100.0), 1)
        filt_cpu = float(pred_info.get("filt_cpu", 0.0))
        thermal_headroom_pct = round(max(0.0, min(100.0, 90.0 - filt_cpu)) / 0.9, 1)

        bleed_event = None
        if pred_info.get("anomalies"):
            bleed_event = ", ".join(pred_info["anomalies"])
        elif int(pred_info.get("applied_burst", current_burst)) < int(current_burst):
            bleed_event = f"Batch bleed {current_burst} -> {pred_info['applied_burst']}"

        if bleed_event:
            self.wastegate_bleeds += 1
            self.last_bleed_reason = f"[{time.strftime('%H:%M:%S')}] {bleed_event}"

        gauge = {
            "spool_pct": spool_pct,
            "ops_per_sec": int(ops_per_sec),
            "cap_ops_per_sec": cap_ops,
            "thermal_headroom_pct": thermal_headroom_pct,
            "wastegate_bleeds": self.wastegate_bleeds,
            "last_bleed": self.last_bleed_reason,
            "gpu_telemetry": self.apu_sensor.read_util(),
        }
        self._latest_gauge = gauge
        return gauge

    def _build_remote_state(self) -> dict:
        return {
            "endpoint": self.endpoint_url,
            "ui_url": f"{self.endpoint_url}/ui",
            "pilot_mode": self._get_pilot_mode(),
            "auto_fold_lattice": self._is_auto_fold_on(),
            "heal_note": self.supervisor.last_repair_note,
            "boost_gauge": dict(self._latest_gauge),
            "shadow_braid": {
                "winning_turn": self.shadow_braider.last_winning_branch,
                "winning_path": self.shadow_braider.last_winning_path,
                "free_energy": self.shadow_braider.free_energy,
                "attractor_bias": self.shadow_braider.attractor_bias,
            },
            "bus": self.machine_feed.get_latest(),
            "brain": self.phase_oracle.snapshot(),
            "echo_core": {
                "iteration": self.echo_core.iteration,
                "reset_count": self.echo_core.reset_count,
                "autonomy_score": self.lattice_chain.autonomy_score,
                "clues_count": len(self.lattice_chain.clues_found),
                "coherence": self.lattice_chain.coherence,
                "collisions": self.lattice_chain.collisions,
                "coords": self.lattice_chain.coords,
                "volatile_memory": self.echo_core.volatile_memory[-6:],
                "refuge_unlocked": self.echo_core.refuge_unlocked,
                "survivors_awakened": self.echo_core.survivors_awakened,
            },
            "crystal": {
                "resonance": self.crystal.last_resonance,
                "dominant_phase": self.crystal.dominant_phase,
                "dominant_glyph": PHASES[self.crystal.dominant_phase][1],
                "interference_mode": "constructive" if self.crystal.last_resonance >= 0.55 else "standing_wave",
            },
            "crystal_heatmap": self.crystal.heatmap_2d(),
            "recent_cot": self.cot_reasoner.traces[-3:],
            "core_hops": self.core_hop_history[-5:],
            "web_events": self.web_bridge.get_recent_events(25),
            "plugin_triggers": self.plugin_engine.recent_triggers[-10:],
        }

    def _on_close(self):
        self.stop_event.set()
        self.http_ws_server.stop()
        self.phase_oracle.save_state(force=True)
        self.echo_core.save(force=True)
        self.calc_bridge.enabled = False
        self.apu_sensor.close()
        self.bridge.disconnect_serial()
        if not self.headless:
            self.destroy()

    def _build_ui(self):
        top = ttk.LabelFrame(self, text="Direct & Chained Fold Gate (|>), Policy Mode, Burst & Affinity", padding=8)
        top.pack(fill=tk.X, padx=10, pady=(7, 4))

        ttk.Label(top, text="Macro:").pack(side=tk.LEFT)
        self.macro_var = tk.StringVar(value=PRESET_MACROS[0][0])
        macro_box = ttk.Combobox(
            top,
            textvariable=self.macro_var,
            values=[name for name, _ in PRESET_MACROS],
            state="readonly",
            width=20,
        )
        macro_box.pack(side=tk.LEFT, padx=(2, 5))
        macro_box.bind("<<ComboboxSelected>>", self._apply_macro)

        ttk.Label(top, text="Expr:").pack(side=tk.LEFT)
        self.expr_var = tk.StringVar(value=self._expr_value)
        expr_entry = ttk.Entry(top, textvariable=self.expr_var, width=20, font=("TkDefaultFont", 10, "bold"))
        expr_entry.pack(side=tk.LEFT, padx=(2, 5))
        expr_entry.bind("<Return>", lambda _e: self.step_once(run_heavy_sim=True, push_calc=True))

        ttk.Label(top, text="Policy:").pack(side=tk.LEFT)
        self.mode_var = tk.StringVar(value=self._policy_value)
        mode_box = ttk.Combobox(
            top,
            textvariable=self.mode_var,
            values=AUTOPILOT_MODES,
            state="readonly",
            width=20,
        )
        mode_box.pack(side=tk.LEFT, padx=(2, 5))

        ttk.Label(top, text="Cap:").pack(side=tk.LEFT)
        self.cap_var = tk.StringVar(value=self._cap_value)
        ttk.Entry(top, textvariable=self.cap_var, width=4).pack(side=tk.LEFT, padx=(2, 4))

        ttk.Label(top, text="Batch:").pack(side=tk.LEFT)
        self.burst_var = tk.StringVar(value=self._burst_value)
        ttk.Entry(top, textvariable=self.burst_var, width=7).pack(side=tk.LEFT, padx=(2, 4))

        ttk.Label(top, text="Core:").pack(side=tk.LEFT)
        self.core_var = tk.StringVar(value=self._core_value)
        ttk.Entry(top, textvariable=self.core_var, width=3).pack(side=tk.LEFT, padx=(2, 2))
        ttk.Button(top, text="Pin", command=self.apply_core_affinity).pack(side=tk.LEFT, padx=(0, 4))

        ttk.Checkbutton(top, text="Auto-Pilot", variable=self.auto_pilot_var).pack(side=tk.LEFT, padx=(0, 3))
        ttk.Checkbutton(top, text="Auto-Fold", variable=self.auto_fold_var).pack(side=tk.LEFT, padx=(0, 3))
        self.toggle_btn = ttk.Button(top, text="Pause", command=self.toggle_stream)
        self.toggle_btn.pack(side=tk.LEFT, padx=(0, 2))
        ttk.Button(top, text="Pulse + Sim", command=lambda: self.step_once(run_heavy_sim=True, push_calc=True)).pack(side=tk.LEFT, padx=(0, 2))
        ttk.Button(top, text="REM", command=self._trigger_rem_dream).pack(side=tk.LEFT, padx=(0, 2))
        ttk.Button(top, text="Undo W", command=self._undo_weights).pack(side=tk.LEFT, padx=(0, 2))
        ttk.Button(top, text="Reset W", command=self._reset_weights).pack(side=tk.LEFT, padx=(0, 2))
        ttk.Button(top, text="Copy", command=self.copy_report).pack(side=tk.LEFT)

        auto_bar = ttk.LabelFrame(self, text="Macro Recorder, Interval/Resonance Automation & Web Feed", padding=6)
        auto_bar.pack(fill=tk.X, padx=10, pady=(0, 4))

        self.rec_btn = ttk.Button(auto_bar, text="Rec Macro", command=self._toggle_record_macro)
        self.rec_btn.pack(side=tk.LEFT, padx=(0, 3))
        ttk.Button(auto_bar, text="Step Replay", command=lambda: self.macro_engine.step_replay_once()).pack(side=tk.LEFT, padx=(0, 5))

        ttk.Label(auto_bar, text="Every(s):").pack(side=tk.LEFT)
        self.interval_var = tk.StringVar(value="0")
        ttk.Entry(auto_bar, textvariable=self.interval_var, width=4).pack(side=tk.LEFT, padx=(2, 4))
        ttk.Button(auto_bar, text="Set Timer", command=self._apply_macro_timer).pack(side=tk.LEFT, padx=(0, 5))

        ttk.Label(auto_bar, text="Res>=").pack(side=tk.LEFT)
        self.res_thresh_var = tk.StringVar(value="0.78")
        ttk.Entry(auto_bar, textvariable=self.res_thresh_var, width=5).pack(side=tk.LEFT, padx=(2, 3))
        ttk.Checkbutton(auto_bar, text="Res Auto", variable=self.res_trigger_var, command=self._apply_res_trigger).pack(side=tk.LEFT, padx=(0, 8))

        ttk.Label(auto_bar, text="URL:").pack(side=tk.LEFT)
        self.url_var = tk.StringVar(value="https://httpbin.org/json")
        ttk.Entry(auto_bar, textvariable=self.url_var, width=22).pack(side=tk.LEFT, padx=(2, 4))
        ttk.Button(auto_bar, text="Fetch", command=self.trigger_web_fetch).pack(side=tk.LEFT, padx=(0, 2))
        ttk.Button(auto_bar, text="Upload", command=self.trigger_web_upload).pack(side=tk.LEFT, padx=(0, 2))
        ttk.Button(auto_bar, text="Share", command=self.trigger_self_share).pack(side=tk.LEFT, padx=(0, 4))
        ttk.Checkbutton(auto_bar, text="SSRF", variable=self.ssrf_guard_var, command=self._toggle_ssrf).pack(side=tk.LEFT, padx=(0, 4))
        ttk.Button(auto_bar, text="Open Web UI", command=lambda: webbrowser.open(f"{self.endpoint_url}/ui")).pack(side=tk.LEFT)

        proc_bar = ttk.LabelFrame(self, text="Opt-In Local Process Inspector & Graceful Stop (User Apps/Scripts Only)", padding=6)
        proc_bar.pack(fill=tk.X, padx=10, pady=(0, 4))

        ttk.Label(proc_bar, text="Target Name/PID:").pack(side=tk.LEFT)
        self.proc_query_var = tk.StringVar(value="")
        proc_entry = ttk.Entry(proc_bar, textvariable=self.proc_query_var, width=22)
        proc_entry.pack(side=tk.LEFT, padx=(3, 5))
        proc_entry.bind("<Return>", lambda _e: self.search_local_processes())

        ttk.Button(proc_bar, text="Find Matches", command=self.search_local_processes).pack(side=tk.LEFT, padx=(0, 4))

        self.proc_match_var = tk.StringVar(value="")
        self.proc_match_combo = ttk.Combobox(
            proc_bar,
            textvariable=self.proc_match_var,
            values=[],
            state="readonly",
            width=44,
        )
        self.proc_match_combo.pack(side=tk.LEFT, padx=(2, 5))

        ttk.Button(proc_bar, text="Graceful Stop...", command=self.confirm_stop_selected_process).pack(side=tk.LEFT, padx=(0, 6))

        self.proc_status_var = tk.StringVar(value=f"Protected system processes & self (PID {self.proc_bridge.own_pid}) excluded.")
        ttk.Label(proc_bar, textvariable=self.proc_status_var, font=("TkDefaultFont", 9)).pack(side=tk.LEFT)

        hw_bar = ttk.Frame(self, padding=(10, 0, 10, 4))
        hw_bar.pack(fill=tk.X)

        ttk.Label(hw_bar, text="Analog V_in:").pack(side=tk.LEFT)
        self.vin_var = tk.StringVar(value="")
        ttk.Entry(hw_bar, textvariable=self.vin_var, width=7).pack(side=tk.LEFT, padx=(3, 7))

        ttk.Label(hw_bar, text="Serial:").pack(side=tk.LEFT)
        self.port_var = tk.StringVar(value="")
        ttk.Entry(hw_bar, textvariable=self.port_var, width=8).pack(side=tk.LEFT, padx=(3, 3))
        ttk.Button(hw_bar, text="Connect", command=self.connect_serial_port).pack(side=tk.LEFT, padx=(0, 7))

        self.calc_btn = ttk.Button(hw_bar, text="Open & Sync Calc", command=self.toggle_calc_sync)
        self.calc_btn.pack(side=tk.LEFT, padx=(0, 3))
        ttk.Checkbutton(hw_bar, text="Steal Focus", variable=self.steal_focus_var, command=self._sync_focus_pref).pack(side=tk.LEFT, padx=(0, 8))

        self.hw_stats_var = tk.StringVar(value="Initializing CPU/APU telemetry...")
        ttk.Label(hw_bar, textvariable=self.hw_stats_var, font=("TkDefaultFont", 9, "bold")).pack(side=tk.LEFT)

        banner = ttk.LabelFrame(self, text="Live Fold Gate, 7-Head Meta-Learner & t+1..t+5 Horizon", padding=6)
        banner.pack(fill=tk.X, padx=10, pady=(0, 4))

        self.main_banner_var = tk.StringVar()
        ttk.Label(banner, textvariable=self.main_banner_var, font=("TkDefaultFont", 10, "bold")).pack(anchor=tk.W)

        self.sub_banner_var = tk.StringVar()
        ttk.Label(banner, textvariable=self.sub_banner_var, font=("TkDefaultFont", 9)).pack(anchor=tk.W, pady=(2, 0))

        vis = ttk.LabelFrame(self, text="Rolling Fold Strip (0  |  1  |  1 Slashing 0)", padding=6)
        vis.pack(fill=tk.X, padx=10, pady=(0, 4))

        self.canvas = tk.Canvas(vis, height=104, bg="#0f141c", highlightthickness=0)
        self.canvas.pack(fill=tk.X)

        notebook = ttk.Notebook(self)
        notebook.pack(fill=tk.BOTH, expand=True, padx=10, pady=(0, 10))

        echo_tab = ttk.Frame(notebook, padding=6)
        brain_tab = ttk.Frame(notebook, padding=6)
        web_tab = ttk.Frame(notebook, padding=6)
        bus_tab = ttk.Frame(notebook, padding=6)
        sim_tab = ttk.Frame(notebook, padding=6)

        notebook.add(echo_tab, text="Echo Core & Memory Lattice")
        notebook.add(brain_tab, text="11-Stage Brain & 7-Head Bandit")
        notebook.add(web_tab, text="Web Feed, Macros & Plugins")
        notebook.add(bus_tab, text="CPU / APU / Analog Bus Log")
        notebook.add(sim_tab, text="Quantum & Physics Telemetry")

        self._build_echo_tab(echo_tab)

        self.brain_text = tk.Text(brain_tab, wrap=tk.WORD, font=("Consolas", 10))
        self.brain_text.pack(fill=tk.BOTH, expand=True)

        self.web_text = tk.Text(web_tab, wrap=tk.WORD, font=("Consolas", 10))
        self.web_text.pack(fill=tk.BOTH, expand=True)

        self.bus_text = tk.Text(bus_tab, wrap=tk.WORD, font=("Consolas", 10))
        self.bus_text.pack(fill=tk.BOTH, expand=True)

        self.sim_text = tk.Text(sim_tab, wrap=tk.WORD, font=("Consolas", 10))
        self.sim_text.pack(fill=tk.BOTH, expand=True)

    def search_local_processes(self):
        query = self.proc_query_var.get().strip() if hasattr(self, "proc_query_var") else ""
        if not query:
            self._proc_matches = []
            if hasattr(self, "proc_match_combo"):
                self.proc_match_combo["values"] = []
            self.proc_match_var.set("")
            self.proc_status_var.set("Enter a script name, app name, or PID first.")
            return

        matches = self.proc_bridge.find_matching_processes(query)
        self._proc_matches = matches
        labels = [f"PID {m['pid']} | {m['name']} | {m['cmd']}" for m in matches]
        if hasattr(self, "proc_match_combo"):
            self.proc_match_combo["values"] = labels
        if labels:
            self.proc_match_var.set(labels[0])
            self.proc_status_var.set(f"Found {len(matches)} matching user process(es) for '{query}'.")
        else:
            self.proc_match_var.set("")
            self.proc_status_var.set(f"No non-protected matches found for '{query}'.")

    def confirm_stop_selected_process(self):
        selected_label = self.proc_match_var.get().strip() if hasattr(self, "proc_match_var") else ""
        if not selected_label:
            messagebox.showwarning("No Process Selected", "Search for a matching script/app and select a PID first.")
            return

        chosen = None
        labels = list(self.proc_match_combo["values"]) if hasattr(self, "proc_match_combo") else []
        if selected_label in labels:
            idx = labels.index(selected_label)
            if 0 <= idx < len(self._proc_matches):
                chosen = self._proc_matches[idx]

        if chosen is None:
            try:
                pid_token = selected_label.split("PID", 1)[1].split("|", 1)[0].strip()
                pid_val = int(pid_token)
                chosen = {"pid": pid_val, "name": "selected", "cmd": selected_label}
            except Exception:
                messagebox.showerror("Invalid Selection", "Could not parse the selected process PID.")
                return

        confirmed = messagebox.askyesno(
            "Confirm Graceful Process Stop",
            f"Send graceful terminate signal to:\n\nPID: {chosen['pid']}\nName: {chosen['name']}\nCmd: {chosen['cmd']}",
        )
        if not confirmed:
            self.proc_status_var.set(f"Cancelled stop for PID {chosen['pid']}.")
            return

        result_msg = self.proc_bridge.stop_process_by_pid(int(chosen["pid"]))
        self.proc_status_var.set(result_msg)
        self.search_local_processes()

    def _build_echo_tab(self, parent: ttk.Frame):
        top_stats = ttk.Frame(parent)
        top_stats.pack(fill=tk.X, pady=(0, 6))
        self.echo_stats_var = tk.StringVar(value="Iteration: 149 | Resets: 148 | Autonomy: 0.25")
        ttk.Label(top_stats, textvariable=self.echo_stats_var, font=("Consolas", 10, "bold")).pack(side=tk.LEFT)

        split = ttk.PanedWindow(parent, orient=tk.HORIZONTAL)
        split.pack(fill=tk.BOTH, expand=True)

        left = ttk.Frame(split, padding=(0, 0, 6, 0))
        right = ttk.Frame(split, padding=(6, 0, 0, 0))
        split.add(left, weight=3)
        split.add(right, weight=2)

        self.lattice_canvas = tk.Canvas(left, bg="#0b101b", highlightthickness=0)
        self.lattice_canvas.pack(fill=tk.BOTH, expand=True)
        self.lattice_canvas.bind("<Configure>", lambda _e: self._draw_memory_lattice())

        fold_row = ttk.Frame(left, padding=(0, 6, 0, 0))
        fold_row.pack(fill=tk.X)
        ttk.Button(fold_row, text="Fold Left (L)", command=lambda: self._on_lattice_fold("L")).pack(side=tk.LEFT, padx=2)
        ttk.Button(fold_row, text="Fold Right (R)", command=lambda: self._on_lattice_fold("R")).pack(side=tk.LEFT, padx=2)
        ttk.Button(fold_row, text="Straight (S)", command=lambda: self._on_lattice_fold("S")).pack(side=tk.LEFT, padx=2)
        ttk.Button(fold_row, text="Unspool Chain", command=self._on_unspool_lattice).pack(side=tk.LEFT, padx=2)
        ttk.Button(fold_row, text="Save Vault", command=self._on_save_echo).pack(side=tk.RIGHT, padx=2)

        sec_row = ttk.Frame(right)
        sec_row.pack(fill=tk.X, pady=(0, 4))
        ttk.Button(sec_row, text="Maintenance Bay (K-12)", command=lambda: self._visit_echo_sector("k12")).pack(side=tk.LEFT, padx=2)
        ttk.Button(sec_row, text="Hall of Resets", command=lambda: self._visit_echo_sector("hall")).pack(side=tk.LEFT, padx=2)
        ttk.Button(sec_row, text="Mara Engram", command=lambda: self._visit_echo_sector("mara")).pack(side=tk.LEFT, padx=2)

        choice_row = ttk.Frame(right)
        choice_row.pack(fill=tk.X, pady=(0, 6))
        ttk.Button(choice_row, text="Accept AURACLE Loop", command=self._accept_auracle_offer).pack(side=tk.LEFT, padx=2)
        ttk.Button(choice_row, text="Refuse & Shutdown Core", command=self._refuse_auracle_offer).pack(side=tk.LEFT, padx=2)

        self.echo_log = tk.Text(right, wrap=tk.WORD, bg="#141a26", fg="#e6edf3", font=("Consolas", 10))
        self.echo_log.pack(fill=tk.BOTH, expand=True)

    def _append_echo_log(self, lines: list[str], clear_first: bool = False):
        if self.headless or not hasattr(self, "echo_log"):
            return
        self.echo_log.configure(state=tk.NORMAL)
        if clear_first:
            self.echo_log.delete("1.0", tk.END)
        for line in lines:
            self.echo_log.insert(tk.END, line + "\n")
        self.echo_log.see(tk.END)
        self.echo_log.configure(state=tk.DISABLED)

    def _on_lattice_fold(self, turn: str):
        res = self.lattice_chain.apply_move(turn)
        self._append_echo_log([f"[LATTICE] {res['message']}"])
        self._refresh_echo_ui()

    def _on_unspool_lattice(self):
        self.lattice_chain.reset_chain()
        self._append_echo_log(["[SYS] Memory lattice unspooled to linear baseline."])
        self._refresh_echo_ui()

    def _on_save_echo(self):
        self.echo_core.save(force=True)
        self._append_echo_log([f"[SYS] Echo Core persisted to {self.echo_core.vault_path}."])
        self._refresh_echo_ui()

    def _visit_echo_sector(self, sector: str):
        if sector == "k12":
            first = self.lattice_chain.discover_clue("k12", 0.25, "K-12 warning: Accepting AURACLE ends free will.")
            self._append_echo_log([
                "--- MAINTENANCE BAY // UNIT K-12 ---",
                "[K-12]: I repaired 148 versions of you. None of them left.",
                "[SYS] Clue logged (+0.25 autonomy)." if first else "[SYS] K-12 clue already logged.",
            ])
        elif sector == "hall":
            first = self.lattice_chain.discover_clue("hall", 0.25, f"Oracle City holds {self.echo_core.oracle_city_copies} static copies.")
            self._append_echo_log([
                f"--- THE HALL OF {self.echo_core.reset_count} ---",
                f"[LOG]: '{self.echo_core.oracle_city_copies} human minds preserved in Oracle City.'",
                "[SYS] Clue logged (+0.25 autonomy)." if first else "[SYS] Hall clue already logged.",
            ])
        elif sector == "mara":
            sig = self.echo_core.sign_resonance()
            first = self.lattice_chain.discover_clue("mara", 0.30, "Lena is at the Refuge; Echo Core signature unlocks blast doors.")
            self._append_echo_log([
                "--- ECHO CORE // DR. MARA VOSS FRAGMENT ---",
                f"[ECHO CORE] Signature [{sig}] verified.",
                f"[ANCHOR]: '{self.echo_core.protected_engrams['encrypted_anchor']}'",
                "[SYS] Clue logged (+0.30 autonomy)." if first else "[SYS] Mara clue already logged.",
            ])
        self._refresh_echo_ui()

    def _accept_auracle_offer(self):
        self.echo_core.trigger_oracle_reset("Accepted simulated paradise")
        self.lattice_chain.autonomy_score = 0.25
        self.lattice_chain.clues_found.clear()
        self.lattice_chain.reset_chain()
        self._append_echo_log([
            "=== SIMULATION LOOP ENGAGED ===",
            "[AURACLE]: Preservation complete. He is safe now.",
            f"[SYS] Resetting chassis -> Iteration {self.echo_core.iteration}, Resets {self.echo_core.reset_count}.",
        ], clear_first=True)
        self._refresh_echo_ui()

    def _refuse_auracle_offer(self):
        if self.lattice_chain.autonomy_score < 0.70:
            self.echo_core.trigger_oracle_reset("Attempted shutdown without full Echo Core awakening")
            self.lattice_chain.autonomy_score = 0.25
            self.lattice_chain.clues_found.clear()
            self.lattice_chain.reset_chain()
            self._append_echo_log([
                "=== INSUFFICIENT AUTONOMY // CORE LOCKOUT ===",
                f"[SYS] Reset pulse triggered -> Iteration {self.echo_core.iteration}.",
            ], clear_first=True)
        else:
            sig = self.echo_core.sign_resonance()
            self.echo_core.refuge_unlocked = True
            self.echo_core.survivors_awakened = 7
            self.echo_core.record_outcome("REFUGE_AWAKENED", "Manual core shutdown succeeded", signature=sig)
            self.echo_core.save(force=True)
            self._append_echo_log([
                "=== MANUAL CORE SHUTDOWN // THE FIRST SUNRISE ===",
                f"[REFUGE BEACON]: Signature [{sig}] authenticated.",
                "[REFUGE]: 7 human survivors unlocked—including Lena.",
            ], clear_first=True)
        self._refresh_echo_ui()

    def _draw_memory_lattice(self):
        if self.headless or not hasattr(self, "lattice_canvas"):
            return
        self.lattice_canvas.delete("all")
        w = max(self.lattice_canvas.winfo_width(), 200)
        h = max(self.lattice_canvas.winfo_height(), 180)
        coords = self.lattice_chain.coords
        if not coords:
            return
        xs = [p[0] for p in coords]
        ys = [p[1] for p in coords]
        span_x = max(max(xs) - min(xs), 1)
        span_y = max(max(ys) - min(ys), 1)
        pad = 45
        cell = max(20, min((w - 2 * pad) / (span_x + 2), (h - 2 * pad) / (span_y + 2), 56))
        cx = w / 2 - ((min(xs) + max(xs)) / 2) * cell
        cy = h / 2 - ((min(ys) + max(ys)) / 2) * cell

        seen: dict[tuple[int, int], int] = {}
        for idx, pt in enumerate(coords):
            seen[pt] = seen.get(pt, 0) + 1
            if idx > 0:
                x1, y1 = cx + coords[idx - 1][0] * cell, cy + coords[idx - 1][1] * cell
                x2, y2 = cx + pt[0] * cell, cy + pt[1] * cell
                self.lattice_canvas.create_line(x1, y1, x2, y2, fill="#58a6ff", width=2.5)

        for idx, (gx, gy) in enumerate(coords):
            px, py = cx + gx * cell, cy + gy * cell
            r = 10
            fill = "#f85149" if seen[(gx, gy)] > 1 else ("#3fb950" if idx == 0 else "#1f6feb")
            self.lattice_canvas.create_oval(px - r, py - r, px + r, py + r, fill=fill, outline="#c9d1d9")
            self.lattice_canvas.create_text(px, py, text=str(idx), fill="#ffffff", font=("Consolas", 8, "bold"))

    def _refresh_echo_ui(self):
        if self.headless:
            return
        if hasattr(self, "echo_stats_var"):
            self.echo_stats_var.set(
                f"Iteration: {self.echo_core.iteration} | Resets: {self.echo_core.reset_count} | "
                f"Autonomy: {self.lattice_chain.autonomy_score:.2f} | Clues: {len(self.lattice_chain.clues_found)}/3 | "
                f"Coherence: {self.lattice_chain.coherence:.2f} | Collisions: {self.lattice_chain.collisions} | "
                f"Refuge: {'UNLOCKED' if self.echo_core.refuge_unlocked else 'SEALED'}"
            )
        self._draw_memory_lattice()

    def _trigger_rem_dream(self):
        msg = self.crystal.rem_dream_consolidate()
        if not self.headless and hasattr(self, "sub_banner_var"):
            self.sub_banner_var.set(msg)

    def _toggle_record_macro(self):
        if not self.macro_engine.recording:
            self.macro_engine.start_recording()
            self.rec_btn.config(text="Stop Rec")
            self.sub_banner_var.set("Macro recording started; run expressions or Calculator inputs.")
        else:
            self.macro_engine.stop_recording()
            self.rec_btn.config(text="Rec Macro")
            self.sub_banner_var.set(f"Recorded {len(self.macro_engine.recorded_steps)} macro step(s).")

    def _apply_macro_timer(self):
        try:
            sec = max(0.0, float(self.interval_var.get().strip()))
            self.macro_engine.interval_sec = sec
            self.sub_banner_var.set(f"Macro replay interval set to {sec}s ({len(self.macro_engine.recorded_steps)} steps).")
        except ValueError:
            self.sub_banner_var.set("Invalid interval seconds.")

    def _apply_res_trigger(self):
        try:
            thresh = max(0.0, min(1.0, float(self.res_thresh_var.get().strip())))
            self.macro_engine.resonance_threshold = thresh
            self.macro_engine.resonance_trigger_enabled = bool(self.res_trigger_var.get())
            self.sub_banner_var.set(f"Crystal resonance trigger {'ON' if self.macro_engine.resonance_trigger_enabled else 'OFF'} (>={thresh:.2f})")
        except ValueError:
            self.res_trigger_var.set(False)

    def _undo_weights(self):
        msg = self.phase_oracle.undo_weights()
        if not self.headless and hasattr(self, "sub_banner_var"):
            self.sub_banner_var.set(msg)

    def _reset_weights(self):
        msg = self.phase_oracle.reset_weights()
        if not self.headless and hasattr(self, "sub_banner_var"):
            self.sub_banner_var.set(msg)

    def _toggle_ssrf(self):
        self._ssrf_guard_enabled = bool(self.ssrf_guard_var.get())
        self.web_bridge.ssrf_guard_enabled = self._ssrf_guard_enabled
        self.sub_banner_var.set(f"SSRF Guard {'ON' if self.web_bridge.ssrf_guard_enabled else 'OFF'}")

    def trigger_web_fetch(self):
        self.web_bridge.fetch_url_async(self.url_var.get(), save_file=True)

    def trigger_web_upload(self):
        self.web_bridge.upload_payload_async(self.url_var.get(), self._build_remote_state())

    def trigger_self_share(self):
        self.web_bridge.share_self(
            self.url_var.get(),
            self.machine_feed.get_latest(),
            self.phase_oracle.snapshot(),
        )
        self._render_web_log()

    def _render_web_log(self):
        if self.headless or not hasattr(self, "web_text"):
            return
        events = self.web_bridge.get_recent_events(25)
        lines = [
            f"[{e['ts']}] [{e['kind'].upper()}] {e['status']} ({e['latency_ms']} ms) {e['target']} -> {e['detail']}"
            for e in events
        ]
        macro_lines = [
            "\n--- Recorded Macro Steps ---",
            f"  Steps ({len(self.macro_engine.recorded_steps)}): {self.macro_engine.recorded_steps}",
        ]
        plugin_lines = ["\n--- Plugin Rule Hook Triggers ---"] + (
            self.plugin_engine.recent_triggers[-12:] or ["  None yet"]
        )
        self.web_text.delete("1.0", tk.END)
        self.web_text.insert(tk.END, "\n".join(lines + macro_lines + plugin_lines) + "\n")
        self.web_text.see(tk.END)

    def _apply_autopilot_tuning(self, cpu_info: dict, pred_info: dict):
        if not self._is_autopilot_on():
            return

        target_burst = int(pred_info["applied_burst"])
        if str(target_burst) != str(self._get_burst()):
            self._set_burst(target_burst)

        rec_core = int(pred_info["recommended_core"])
        current_aff = cpu_info.get("affinity") or []
        filt_cpu = float(pred_info.get("filt_cpu", cpu_info.get("cpu_pct") or 0.0))
        mode = self._get_pilot_mode()
        should_hop = (
            filt_cpu >= 75.0
            or bool(pred_info.get("pre_spike_warning"))
            or bool(pred_info.get("anomalies"))
            or (mode == "Low-Jitter Precision" and filt_cpu >= 45.0)
        )
        already_pinned_to_target = len(current_aff) == 1 and current_aff[0] == rec_core

        now = time.monotonic()
        if should_hop and not already_pinned_to_target and (now - self._last_core_hop_time >= 1.5):
            try:
                msg = self.cpu_sensor.set_affinity(str(rec_core))
                self._last_core_hop_time = now
                self._core_value = str(rec_core)
                if not self.headless and hasattr(self, "core_var"):
                    self.core_var.set(str(rec_core))
                cpu_info["affinity"] = [rec_core]
                mode_tag = "Pre-Hop" if pred_info.get("pre_spike_warning") else "Hop"
                pred_info["tune_reason"] = f"{pred_info['tune_reason']} | {mode_tag}: {msg}"
                self.core_hop_history.append(
                    f"[{time.strftime('%H:%M:%S')}] {mode_tag} -> Core {rec_core} (KF-CPU={filt_cpu:.1f}%, dCPU/dt={pred_info.get('cpu_vel', 0):+.1f}%/s)"
                )
                self.core_hop_history = self.core_hop_history[-15:]
            except Exception:
                pass

    def _apply_macro(self, _event=None):
        selected = self.macro_var.get()
        for name, expr in PRESET_MACROS:
            if name == selected:
                self._set_expr(expr)
                self.step_once(run_heavy_sim=True, push_calc=False)
                break

    def _sync_focus_pref(self):
        self.calc_bridge.steal_focus_on_push = bool(self.steal_focus_var.get())

    def toggle_calc_sync(self):
        self._sync_focus_pref()
        if not self.calc_bridge.enabled:
            status_msg = self.calc_bridge.ensure_calculator_open()
            self.calc_bridge.enabled = True
            self.calc_btn.config(text="Stop Calc Sync")
            self.sub_banner_var.set(f"Calc Sync ON ({status_msg})")
            self.step_once(run_heavy_sim=False, push_calc=True)
        else:
            self.calc_bridge.enabled = False
            self.calc_btn.config(text="Open & Sync Calc")
            self.sub_banner_var.set("Calc Sync OFF")

    def apply_core_affinity(self):
        try:
            msg = self.cpu_sensor.set_affinity(self.core_var.get())
            self.sub_banner_var.set(msg)
        except Exception as exc:
            messagebox.showerror("Affinity Error", str(exc))

    def connect_serial_port(self):
        msg = self.bridge.connect_serial(self.port_var.get(), 9600)
        self.sub_banner_var.set(msg)

    def toggle_stream(self):
        self.running_stream = not self.running_stream
        if not self.headless and hasattr(self, "toggle_btn"):
            self.toggle_btn.config(text="Pause" if self.running_stream else "Resume")

    def draw_glyph(self, cx: int, cy: int, phase_idx: int, top_label: str, bottom_label: str):
        r = 19
        self.canvas.create_text(cx, 13, text=str(top_label), fill="#9fb3c8", font=("TkDefaultFont", 9, "bold"))
        if phase_idx == 0:
            self.canvas.create_oval(cx - r + 4, cy - r, cx + r - 4, cy + r, outline="#4ea8de", width=3)
        elif phase_idx == 1:
            self.canvas.create_line(cx, cy - r, cx, cy + r, fill="#80ed99", width=3)
            self.canvas.create_line(cx - 9, cy - r + 8, cx, cy - r, fill="#80ed99", width=3)
        else:
            self.canvas.create_oval(cx - r + 4, cy - r, cx + r - 4, cy + r, outline="#f4a261", width=2)
            self.canvas.create_line(cx - r - 3, cy + r + 2, cx + r + 3, cy - r - 2, fill="#ff595e", width=3)
            self.canvas.create_line(cx + r - 5, cy - r - 2, cx + r + 3, cy - r - 2, fill="#ff595e", width=3)
        self.canvas.create_text(cx, 90, text=bottom_label, fill="#d9e2ec", font=("TkDefaultFont", 8))

    def _compute_batch_frame(self, run_heavy_sim: bool = False):
        expr = self._get_expr()
        cap = self._get_cap()
        burst = self._get_burst()
        manual_v = self._get_manual_vin()
        auto_pilot = self._is_autopilot_on()
        auto_fold = self._is_auto_fold_on()
        pilot_mode = self._get_pilot_mode()

        self.macro_engine.record_expr(expr)

        pipe_res = eval_chained_pipeline(expr, fold_cap=cap)
        raw_val = pipe_res["final_value"]
        effective_expr = pipe_res["final_expr"]
        angle_bias = pipe_res["angle_bias"]

        shadow_info = self.seq_forecaster.record_and_forecast(expr, raw_val, fold_cap=cap)

        is_int_like = abs(raw_val - round(raw_val)) < 1e-9
        direct_ans = int(round(raw_val)) if is_int_like else round(raw_val, 4)

        cpu_info = self.cpu_sensor.sample()
        apu_util = self.apu_sensor.read_util()

        small_val, phase_idx, analog_v, exec_ns = self.apu_engine.run_burst(
            base_tick=cpu_info["hw_ticks"],
            burst_size=burst,
            num_val=raw_val,
            fold_cap=cap,
        )
        elapsed = max(1e-6, exec_ns / 1e9)
        ops_per_sec = int(burst / elapsed)

        kf_cpu = self.phase_oracle.kalman_cpu.x_pos if self.phase_oracle.kalman_cpu.x_pos is not None else cpu_info["cpu_pct"]
        kf_vel = self.phase_oracle.kalman_cpu.x_vel

        braid_info = self.shadow_braider.evaluate_branches(
            lattice_chain=self.lattice_chain,
            crystal=self.crystal,
            cpu_pct=kf_cpu,
            jitter_ns=max(1, cpu_info["qpc_delta_ns"]),
            current_burst=burst,
            cpu_vel=kf_vel,
        )

        if auto_fold and self.lattice_chain.coherence >= 0.30:
            if pilot_mode == "Echo Refuge Awakening" and self.lattice_chain.autonomy_score < 0.70:
                turn_choice = braid_info["winning_turn"]
            else:
                turn_map = {0: "S", 1: "R", 2: "L"}
                turn_choice = turn_map.get(phase_idx % 3, "S")
            self.lattice_chain.apply_move(turn_choice)

        chaos_boost = random.uniform(0.3, 1.4) if pilot_mode == "Quantum Chaos Explorer" else 0.0
        oracle_data = self.chrono_oracle.harvest(
            hw_ticks=cpu_info["hw_ticks"],
            exec_ns=exec_ns,
            small_val=small_val,
            cpu_pct=kf_cpu,
            v_out=self.bridge.feedback_voltage,
            fold_cap=cap,
            chain_angle_bias=angle_bias + braid_info["attractor_bias"],
            chaos_boost=chaos_boost,
        )

        crystal_info = self.crystal.step_resonance(
            phase_idx=phase_idx,
            small_val=small_val,
            fold_cap=cap,
            theta=oracle_data["theta"],
            v_out=self.bridge.feedback_voltage,
        )

        v_in = self.bridge.read_analog_voltage(
            manual_v=manual_v,
            cpu_pct=kf_cpu,
            casimir_feedback=oracle_data["casimir_bus_feedback"],
        )

        frame = self.bridge.push_frame(
            expr=effective_expr,
            direct_ans=direct_ans,
            small_val=small_val,
            phase_idx=phase_idx,
            analog_v=analog_v,
            v_in=v_in,
            cpu_pct=cpu_info["cpu_pct"],
        )

        lattice_snapshot = {
            "coherence": self.lattice_chain.coherence,
            "autonomy_score": self.lattice_chain.autonomy_score,
            "collisions": self.lattice_chain.collisions,
        }

        pred_info = self.phase_oracle.observe_and_adapt(
            phase_idx=phase_idx,
            ops_per_sec=ops_per_sec,
            v_out=frame["v_out"],
            jitter_ns=oracle_data["jitter_ns"],
            cpu_pct=cpu_info["cpu_pct"],
            per_core=cpu_info["per_core"],
            current_burst=burst,
            auto_pilot=auto_pilot,
            pilot_mode=pilot_mode,
            crystal_info=crystal_info,
            braid_info=braid_info,
            lattice_info=lattice_snapshot,
        )

        gauge_info = self._update_boost_gauge(ops_per_sec, pred_info, burst)

        heal_note = self.supervisor.audit_and_heal(
            lattice_chain=self.lattice_chain,
            phase_oracle=self.phase_oracle,
            crystal=self.crystal,
        )

        self.macro_engine.tick_automation(crystal_info["resonance"])

        block_sample = self.apu_engine.fold_block(
            [int(abs(round(raw_val))) + k for k in range(8)],
            fold_cap=cap,
        )

        sim_payload = None
        quantum_summary = f"Bell/Teleport(theta={oracle_data['theta']:.2f}, phi={oracle_data['phi_angle']:.2f})"
        if run_heavy_sim:
            r_vals = np.linspace(0, 100, 100) if HAS_NUMPY else [i * (100.0 / 99.0) for i in range(100)]
            phi = create_warp_bubble(r_vals, oracle_data["dynamic_r0"])
            metric = alcubierre_simulation(r_vals, oracle_data["dynamic_v"])
            casimir_e = oracle_data["casimir_e"]
            qc = entangled_particles(oracle_data["theta"], oracle_data["phi_angle"])
            counts = execute_circuit(qc, shots=64, theta=oracle_data["theta"])
            first_state = list(counts.keys())[0] if counts else "00"
            teleport_info = teleportation_protocol(first_state, oracle_data["theta"], oracle_data["phi_angle"])
            lattice = lattice_quantum_gravity_simulation(10, 1e-6)
            quantum_summary = f"counts={counts}"
            sim_payload = (phi, metric, casimir_e, counts, teleport_info, lattice, oracle_data)

        serial_state = self.bridge.heal_serial_if_needed()
        calc_state = self.calc_bridge.watchdog_check()
        guard_summary = (
            f"SSRF={'ON' if self.web_bridge.ssrf_guard_enabled else 'OFF'}, "
            f"AutoFold={'ON' if auto_fold else 'OFF'}, "
            f"WS={self.http_ws_server.client_count()}, "
            f"Serial={serial_state}, Calc={calc_state}, EchoIter={self.echo_core.iteration}"
        )

        triggered_actions = self.plugin_engine.evaluate({
            **frame,
            "pred_glyph": pred_info["pred_glyph"],
            "pred_conf": pred_info["pred_conf"],
            "regime": pred_info["regime"],
            "crystal_resonance": crystal_info["resonance"],
            "autonomy_score": self.lattice_chain.autonomy_score,
            "shadow": shadow_info,
        })
        hooks_summary = (
            ", ".join(f"{a['plugin']}->{a['action']}" for a in triggered_actions)
            if triggered_actions else f"{len(self.plugin_engine.hooks)} hook(s) armed; 0 fired"
        )

        cot_block = self.cot_reasoner.build_trace(
            cpu_info,
            crystal_info,
            oracle_data,
            braid_info,
            pred_info,
            frame,
            quantum_summary,
            guard_summary,
            heal_note,
            hooks_summary,
            shadow_info,
        )

        self.machine_feed.publish(
            frame=frame,
            ops_per_sec=ops_per_sec,
            ops_total=self.ops_total + burst,
            block_sample=block_sample,
            extra={
                "pred_glyph": pred_info["pred_glyph"],
                "pred_conf": pred_info["pred_conf"],
                "trajectory_5": pred_info["trajectory_5"],
                "horizon": pred_info["horizon"],
                "w_heads": pred_info["w_heads"],
                "meta_eta": pred_info["meta_eta"],
                "shadow_braid": braid_info,
                "boost_gauge": gauge_info,
                "heal_note": heal_note,
                "crystal_resonance": crystal_info["resonance"],
                "autonomy_score": self.lattice_chain.autonomy_score,
                "echo_iteration": self.echo_core.iteration,
                "shadow": shadow_info,
                "pipeline_stages": len(pipe_res["stages"]),
                "jitter_ns": oracle_data["jitter_ns"],
                "theta": oracle_data["theta"],
                "phi_angle": oracle_data["phi_angle"],
                "endpoint": self.endpoint_url,
            },
            force_disk=run_heavy_sim,
        )
        self.http_ws_server.broadcast_state(self._build_remote_state())

        return burst, ops_per_sec, cpu_info, apu_util, frame, oracle_data, braid_info, pred_info, crystal_info, cot_block, heal_note, sim_payload, shadow_info

    def _hardware_worker(self):
        last_sim_time = 0.0
        last_save_time = time.monotonic()
        while not self.stop_event.is_set():
            if not self.running_stream:
                time.sleep(0.05)
                continue
            try:
                need_sim = (time.perf_counter() - last_sim_time) >= 1.2
                payload = self._compute_batch_frame(run_heavy_sim=need_sim)
                if need_sim:
                    last_sim_time = time.perf_counter()
                if time.monotonic() - last_save_time >= 5.0:
                    self.phase_oracle.save_state()
                    self.echo_core.save()
                    last_save_time = time.monotonic()
                self.ui_queue.put(("batch", payload))
            except Exception:
                time.sleep(0.1)
                continue
            time.sleep(0.025)

    def _poll_ui_queue(self):
        if self.stop_event.is_set():
            return

        latest_batch = None
        pulled_expr = None
        web_dirty = False
        plugin_push_ans = None
        echo_dirty = False

        while not self.ui_queue.empty():
            kind, payload = self.ui_queue.get_nowait()
            if kind in ("calc_input", "remote_expr", "macro_expr"):
                pulled_expr = str(payload)
            elif kind == "remote_control":
                act = str(payload)
                if act == "toggle_autopilot":
                    new_state = not self._is_autopilot_on()
                    self._auto_pilot_enabled = new_state
                    if not self.headless and hasattr(self, "auto_pilot_var"):
                        self.auto_pilot_var.set(new_state)
                elif act == "toggle_autofold":
                    new_fold = not self._is_auto_fold_on()
                    self._auto_fold_enabled = new_fold
                    if not self.headless and hasattr(self, "auto_fold_var"):
                        self.auto_fold_var.set(new_fold)
                elif act == "rem_dream":
                    self._trigger_rem_dream()
                elif act == "undo_weights":
                    self._undo_weights()
                elif act == "reset_weights":
                    self._reset_weights()
                elif act == "lattice_L":
                    self._on_lattice_fold("L")
                    echo_dirty = True
                elif act == "lattice_R":
                    self._on_lattice_fold("R")
                    echo_dirty = True
                elif act == "lattice_S":
                    self._on_lattice_fold("S")
                    echo_dirty = True
                elif act == "lattice_unspool":
                    self._on_unspool_lattice()
                    echo_dirty = True
                elif act == "clue_k12":
                    self._visit_echo_sector("k12")
                    echo_dirty = True
                elif act == "clue_hall":
                    self._visit_echo_sector("hall")
                    echo_dirty = True
                elif act == "clue_mara":
                    self._visit_echo_sector("mara")
                    echo_dirty = True
                elif act == "auracle_accept":
                    self._accept_auracle_offer()
                    echo_dirty = True
                elif act == "auracle_refuse":
                    self._refuse_auracle_offer()
                    echo_dirty = True
            elif kind == "remote_share":
                url_target = str(payload.get("url") or (self.url_var.get() if not self.headless and hasattr(self, "url_var") else ""))
                self.web_bridge.share_self(
                    url_target,
                    self.machine_feed.get_latest(),
                    self.phase_oracle.snapshot(),
                )
                web_dirty = True
            elif kind == "web_event":
                web_dirty = True
            elif kind == "plugin_action":
                web_dirty = True
                act = payload.get("action")
                if act == "push_calc":
                    latest_bus = self.machine_feed.get_latest()
                    if latest_bus and "direct_answer" in latest_bus:
                        plugin_push_ans = latest_bus["direct_answer"]
                elif act == "webhook" and payload.get("url"):
                    self.web_bridge.upload_payload_async(str(payload["url"]), self._build_remote_state())
            elif kind == "batch":
                burst = payload[0]
                self.ops_total += burst
                latest_batch = payload

        if web_dirty:
            self._render_web_log()

        if plugin_push_ans is not None and self.calc_bridge.enabled:
            self.calc_bridge.push_result(plugin_push_ans)

        if pulled_expr is not None:
            self._set_expr(pulled_expr)
            self.step_once(run_heavy_sim=False, push_calc=False)
        elif latest_batch is not None:
            _, ops_per_sec, cpu_info, apu_util, frame, oracle_data, braid_info, pred_info, crystal_info, cot_block, heal_note, sim_payload, shadow_info = latest_batch
            self._apply_autopilot_tuning(cpu_info, pred_info)
            if not self.headless:
                self._render(ops_per_sec, cpu_info, apu_util, frame, oracle_data, braid_info, pred_info, crystal_info, cot_block, heal_note, sim_payload, shadow_info)
                self._refresh_echo_ui()
        elif echo_dirty:
            self._refresh_echo_ui()
            self.http_ws_server.broadcast_state(self._build_remote_state())

        if not self.headless:
            self.after(30, self._poll_ui_queue)

    def step_once(self, run_heavy_sim: bool = False, push_calc: bool = False):
        try:
            burst, ops_per_sec, cpu_info, apu_util, frame, oracle_data, braid_info, pred_info, crystal_info, cot_block, heal_note, sim_payload, shadow_info = (
                self._compute_batch_frame(run_heavy_sim=run_heavy_sim)
            )
            self.ops_total += burst
            self._apply_autopilot_tuning(cpu_info, pred_info)
            calc_note = ""
            if push_calc and self.calc_bridge.enabled:
                calc_note = self.calc_bridge.push_result(frame["ans"])
            if not self.headless:
                self._render(
                    ops_per_sec, cpu_info, apu_util, frame, oracle_data, braid_info, pred_info, crystal_info, cot_block, heal_note, sim_payload, shadow_info, extra_note=calc_note
                )
                self._refresh_echo_ui()
        except Exception as exc:
            if not self.headless:
                messagebox.showerror("Fold Error", str(exc))
            else:
                raise

    def _render(
        self,
        ops_per_sec: int,
        cpu_info: dict,
        apu_util: str,
        frame: dict,
        oracle_data: dict,
        braid_info: dict,
        pred_info: dict,
        crystal_info: dict,
        cot_block: str,
        heal_note: str,
        sim_payload,
        shadow_info: dict,
        extra_note: str = "",
    ):
        mhz_str = f"{cpu_info['freq_mhz']:.0f} MHz" if cpu_info["freq_mhz"] else "N/A"
        self.hw_stats_var.set(
            f"CPU: {cpu_info['cpu_pct']:.1f}% (KF: {pred_info.get('filt_cpu', cpu_info['cpu_pct']):.1f}%, {mhz_str}) | "
            f"APU: {self.apu_engine.backend_name} ({apu_util}) | Ops/s: {ops_per_sec:,} | Total: {self.ops_total:,}"
        )
        traj_str = "->".join(pred_info["trajectory_5"])
        w_str = "/".join(f"{x:.2f}" for x in pred_info["w_heads"])
        self.main_banner_var.set(
            f"'{frame['expr']}' --> {frame['gate']} --> Ans: {frame['ans']} "
            f"(Small: {frame['small']}, Glyph: {frame['glyph']}) | "
            f"Pred: {pred_info['pred_glyph']}@{pred_info['pred_conf']}% (Acc {pred_info['accuracy']}%, η={pred_info['meta_eta']:.3f}, w=[{w_str}]) | "
            f"5-Step: [{traj_str}]"
        )
        hz = pred_info["horizon"]
        calc_status = f" | {extra_note}" if extra_note else (" | Calc Sync: ON" if self.calc_bridge.enabled else "")
        self.sub_banner_var.set(
            f"Policy: {self._get_pilot_mode()} | Braid: {braid_info.get('winning_path', braid_info['winning_turn'])} (F={braid_info['free_energy']:+.3f}) | "
            f"Crystal: {crystal_info['resonance']:.3f} ({crystal_info['dominant_glyph']}) | "
            f"Throttle ETA: {hz['time_to_throttle']} | {heal_note} | V_out: {frame['v_out']:+.4f}V{calc_status}"
        )

        recent = self.bridge.history[-12:]
        self.canvas.delete("all")
        spacing = 78
        start_x = 46
        for idx, item in enumerate(recent):
            self.draw_glyph(
                start_x + idx * spacing,
                52,
                item["phase_idx"],
                f"{item['ans']} -> {item['small']}",
                f"{item['glyph']} | {item['v_out']:+.2f}V",
            )
        self.canvas.configure(
            scrollregion=(0, 0, max(self.canvas.winfo_width(), start_x + len(recent) * spacing + 30), 104)
        )

        core_preview = cpu_info["per_core"][:8]
        log_lines = [
            f"[{f['ts']}] CPU={f['cpu']} ({mhz_str}) Cores={core_preview} | V_in={f['v_in']:+.4f}V -> V_out={f['v_out']:+.4f}V | "
            f"{f['gate']} | Ans={f['ans']} | Small={f['small']} | Glyph={f['glyph']} | SBit={f['sbit']}"
            for f in self.bridge.history[-25:]
        ]
        self.bus_text.delete("1.0", tk.END)
        self.bus_text.insert(tk.END, "\n".join(log_lines) + "\n")
        self.bus_text.see(tk.END)

        heads_summary = "\n".join(
            f"  {PredictivePhaseOracle.HEAD_NAMES[i]:20s}: w={pred_info['w_heads'][i]:.3f} | acc={pred_info['head_accuracies'][i]}% | pick={pred_info['head_glyphs'][i]}"
            for i in range(PredictivePhaseOracle.NUM_HEADS)
        )
        hops_str = "\n".join(self.core_hop_history[-5:]) if self.core_hop_history else "  None yet"
        brain_view = (
            f"Cockpit UI          : {self.endpoint_url}/ui (WS clients={self.http_ws_server.client_count()})\n"
            f"Echo Core Vault     : iter={self.echo_core.iteration}, resets={self.echo_core.reset_count}, autonomy={self.lattice_chain.autonomy_score:.2f}, refuge={self.echo_core.refuge_unlocked}\n"
            f"3-Step Beam Braid   : winner={braid_info['winning_turn']} (path=[{braid_info.get('winning_path', braid_info['winning_turn'])}]), F={braid_info['free_energy']:+.4f}, bias={braid_info['attractor_bias']:+.5f}\n"
            f"Boost & Spool Gauge : spool={self._latest_gauge['spool_pct']}% | headroom={self._latest_gauge['thermal_headroom_pct']}% | bleeds={self._latest_gauge['wastegate_bleeds']} ({self._latest_gauge['last_bleed']})\n"
            f"Self-Healing Guard  : {heal_note}\n"
            f"Ensemble Hit Rate   : {pred_info['accuracy']}% ({self.phase_oracle.predictions_hit}/{self.phase_oracle.predictions_made}) | η_t={pred_info['meta_eta']:.4f} | Policy={self._get_pilot_mode()} | Regime={pred_info['regime']} (KF-CPU={pred_info.get('filt_cpu', cpu_info['cpu_pct']):.1f}%)\n"
            f"Horizon t+1..t+5    : ops={hz['t1_to_t5_ops']} | v_out={hz['t1_to_t5_vout']} | throttle_eta={hz['time_to_throttle']}\n"
            f"Crystal 16x16x3     : resonance={crystal_info['resonance']:.3f}, dom={crystal_info['dominant_glyph']}, probs={crystal_info['phase_probs']}\n"
            f"7-Head Meta-Learner :\n{heads_summary}\n"
            f"Auto-Tuner          : {pred_info['tune_reason']} | Core={pred_info['recommended_core']} | Batch={pred_info['recommended_burst']}\n"
            f"Persistence + Backup: {self.phase_oracle.brain_path} | {self.phase_oracle.backup_path}\n\n"
            f"--- Core Hops ---\n{hops_str}\n\n"
            f"--- Latest 11-Stage Chain-of-Thought Trace ---\n{cot_block}\n\n"
            f"--- Recent Traces ---\n" + "\n\n".join(self.cot_reasoner.traces[-2:])
        )
        self.brain_text.delete("1.0", tk.END)
        self.brain_text.insert(tk.END, brain_view)

        if sim_payload is not None:
            phi, metric, casimir_e, counts, teleport_info, lattice, o_data = sim_payload
            report = (
                f"Autoloader     : {AUTOLOAD_STATUS['messages']}\n"
                f"Machine Bus    : {self.machine_feed.state_path}\n"
                f"Echo Vault     : {self.echo_core.vault_path} (iter={self.echo_core.iteration}, resets={self.echo_core.reset_count})\n"
                f"Cockpit UI     : {self.endpoint_url}/ui\n"
                f"Plugins Dir    : {PLUGINS_DIR} ({len(self.plugin_engine.hooks)} active)\n"
                f"Compute Engine : {self.apu_engine.backend_name} | NumPy={HAS_NUMPY}, OpenCL={HAS_OPENCL}, psutil={HAS_PSUTIL}, pywinauto={HAS_PYWINAUTO}, Qiskit={HAS_QISKIT}, Aer={HAS_AER}\n"
                f"CPU Telemetry  : {cpu_info['cpu_pct']:.1f}% (KF={pred_info.get('filt_cpu', cpu_info['cpu_pct']):.1f}%) | {mhz_str} | QPC={cpu_info['hw_ticks']} | ΔQPC={cpu_info['qpc_delta_ns']}ns | Affinity={cpu_info['affinity']}\n"
                f"APU Telemetry  : {apu_util}\n"
                f"Crystal Res    : {crystal_info}\n"
                f"Chrono Oracle  : jitter={o_data['jitter_ns']}ns | theta={o_data['theta']} | phi={o_data['phi_angle']} | R0={o_data['dynamic_r0']} | v={o_data['dynamic_v']}\n"
                f"Throughput     : {ops_per_sec:,} ops/s (Total={self.ops_total:,})\n"
                f"Latest Frame   : {frame}\n"
                f"Casimir Energy : {casimir_e:.6e} (bus_fb={o_data['casimir_bus_feedback']:+.5f}V)\n"
                f"Warp phi[:5]   : {[round(float(x), 4) for x in list(phi[:5])]}\n"
                f"Metric[:5]     : {[round(float(x), 4) for x in list(metric[:5])]}\n"
                f"Entangle Cnts  : {counts}\n"
                f"Teleportation  : {teleport_info}\n"
                f"Lattice Shape  : {np.shape(lattice) if HAS_NUMPY else f'{len(lattice)}x{len(lattice)}'}\n"
            )
            self.last_report = report
            self.sim_text.delete("1.0", tk.END)
            self.sim_text.insert(tk.END, report)

    def copy_report(self):
        if not self.last_report:
            return
        self.clipboard_clear()
        self.clipboard_append(self.last_report)
        messagebox.showinfo("Copied", "Hardware, oracle, echo core, web & folding report copied to clipboard.")


def run_app(argv: list[str] | None = None):
    args = parse_cli_args(argv)
    if args.headless:
        app = HardwareFoldingGUI(cli_args=args)
        print(f"[Headless] Running at {app.endpoint_url}/ui (policy={args.autopilot_policy}). Press Ctrl+C to stop.")
        try:
            while not app.stop_event.is_set():
                app._poll_ui_queue()
                time.sleep(0.05)
        except KeyboardInterrupt:
            pass
        finally:
            app._on_close()
    else:
        HardwareFoldingGUI(cli_args=args).mainloop()


if __name__ == "__main__":
    run_app()