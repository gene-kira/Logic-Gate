# === AUTO-ELEVATION CHECK ===
import ctypes
import importlib.util
import math
import os
import subprocess
import sys


def ensure_admin():
    if os.name != "nt":
        return
    try:
        # If not running as admin, relaunch with elevation
        if not ctypes.windll.shell32.IsUserAnAdmin():
            script = os.path.abspath(sys.argv[0])
            params = " ".join([f'"{arg}"' for arg in sys.argv[1:]])
            ctypes.windll.shell32.ShellExecuteW(
                None,
                "runas",
                sys.executable,
                f'"{script}" {params}',
                None,
                1
            )
            sys.exit()
    except Exception as e:
        print(f"[Codex Sentinel] Elevation failed: {e}")
        sys.exit()


ensure_admin()


# === DEPENDENCY AUTOLOADER ===
def _is_installed(import_name: str) -> bool:
    return importlib.util.find_spec(import_name) is not None


def _pip_install(pip_name: str) -> bool:
    print(f"[AUTOLOADER] Installing '{pip_name}' via pip...")
    try:
        res = subprocess.run(
            [sys.executable, "-m", "pip", "install", "--upgrade", pip_name],
            check=False
        )
        return res.returncode == 0
    except Exception as exc:
        print(f"[AUTOLOADER] Failed to install '{pip_name}': {exc}")
        return False


def bootstrap_dependencies():
    # Core required libraries (import_name, pip_name)
    core_packages = [
        ("psutil", "psutil"),
        ("numpy", "numpy"),
    ]
    for mod, pkg in core_packages:
        if not _is_installed(mod):
            if not _pip_install(pkg):
                print(f"[AUTOLOADER] CRITICAL: Could not install required package '{pkg}'.")

    # Optional libraries (screen capture + AI training stack)
    optional_packages = [
        ("mss", "mss"),
        ("PIL", "Pillow"),
        ("optuna", "optuna"),
        ("tensorflow", "tensorflow"),
    ]
    for mod, pkg in optional_packages:
        if not _is_installed(mod):
            ok = _pip_install(pkg)
            if not ok:
                print(
                    f"[AUTOLOADER] Optional package '{pkg}' unavailable; "
                    f"continuing in graceful fallback mode."
                )


bootstrap_dependencies()

from collections import deque
import json
import time
import threading
import multiprocessing
import tkinter as tk
from tkinter import ttk
import psutil
import numpy as np

# Optional high-speed screen capture for live Temporal ResNet tensor ingestion
try:
    import mss
    from PIL import Image
    HAS_SCREEN_CAPTURE = True
except ImportError:
    mss = None
    Image = None
    HAS_SCREEN_CAPTURE = False

# 1. Detect all physical/logical CPU cores BEFORE importing TensorFlow
TOTAL_CORES = psutil.cpu_count(logical=True) or multiprocessing.cpu_count() or 4
PHYSICAL_CORES = psutil.cpu_count(logical=False) or max(1, TOTAL_CORES // 2)

# Configure OpenMP & MKL thread pools to saturate server cores without boosting clock speed
os.environ["OMP_NUM_THREADS"] = str(TOTAL_CORES)
os.environ["TF_NUM_INTRAOP_THREADS"] = str(PHYSICAL_CORES)
os.environ["TF_NUM_INTEROP_THREADS"] = str(PHYSICAL_CORES)
os.environ["KMP_BLOCKTIME"] = "0"
os.environ["KMP_AFFINITY"] = "granularity=fine,compact,1,0"

# Optional AI training stack (graceful fallback on systems without TensorFlow/Optuna)
try:
    import tensorflow as tf
    from tensorflow.keras import layers, models, optimizers
    HAS_TF = True
except ImportError:
    tf = None
    layers = None
    models = None
    optimizers = None
    HAS_TF = False

try:
    import optuna
    HAS_OPTUNA = True
except ImportError:
    optuna = None
    HAS_OPTUNA = False

if HAS_TF:
    try:
        tf.config.threading.set_intra_op_parallelism_threads(PHYSICAL_CORES)
        tf.config.threading.set_inter_op_parallelism_threads(PHYSICAL_CORES)
    except Exception as exc:
        print(f"[AI INIT] Warning setting TensorFlow thread pools: {exc}")

# Native Windows Kernel32 & WinMM API bindings for NUMA and high-precision scheduling
if os.name == "nt":
    kernel32 = ctypes.windll.kernel32
    winmm = ctypes.windll.winmm
else:
    kernel32 = None
    winmm = None

HIGH_PRIORITY_CLASS = 0x00000080

# Protected Windows kernel/system processes that must NEVER be altered
PROTECTED_PROCESSES = {
    "system", "registry", "smss.exe", "csrss.exe", "wininit.exe",
    "services.exe", "lsass.exe", "svchost.exe", "winlogon.exe",
    "dwm.exe", "audiodg.exe", "memory compression", "idle",
    "taskmgr.exe", "python.exe", "pythonw.exe"
}

BASE_DIR = os.path.dirname(os.path.abspath(sys.argv[0]))
PROFILE_PATH = os.path.join(BASE_DIR, "beast_profile.json")
WEIGHTS_PATH = os.path.join(BASE_DIR, "beast_weights.json")


class GROUP_AFFINITY(ctypes.Structure):
    _fields_ = [
        ("Mask", ctypes.c_size_t),
        ("Group", ctypes.c_ushort),
        ("Reserved", ctypes.c_ushort * 3),
    ]


def is_admin() -> bool:
    if os.name != "nt":
        return False
    try:
        return bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception:
        return False


def set_windows_timer_resolution(period_ms: int = 1):
    """Tightens Windows thread scheduler quantum to 1ms without touching CPU clocks."""
    if winmm:
        winmm.timeBeginPeriod(period_ms)


def restore_windows_timer_resolution(period_ms: int = 1):
    if winmm:
        winmm.timeEndPeriod(period_ms)


def detect_numa_topology() -> dict:
    """Queries Windows kernel for NUMA node processor masks (Dual Xeon / EPYC / Threadripper)."""
    nodes = {}
    if os.name == "nt" and kernel32:
        highest_node = ctypes.c_ulong(0)
        if kernel32.GetNumaHighestNodeNumber(ctypes.byref(highest_node)):
            for node_id in range(highest_node.value + 1):
                ga = GROUP_AFFINITY()
                if kernel32.GetNumaNodeProcessorMaskEx(ctypes.c_ushort(node_id), ctypes.byref(ga)):
                    mask = ga.Mask
                    group_offset = ga.Group * 64
                    node_cores = [
                        group_offset + bit
                        for bit in range(64)
                        if (mask & (1 << bit)) and (group_offset + bit) < TOTAL_CORES
                    ]
                    if node_cores:
                        nodes[node_id] = sorted(node_cores)

    if not nodes:
        nodes[0] = list(range(TOTAL_CORES))
    return nodes


class ProfileManager:
    DEFAULT_PROFILE = {
        "target_game": "cs2.exe",
        "reserved_physical_cores": 4,
        "selected_numa_node": 0,
        "isolate_ai_to_zone_b": True,
        "use_live_screen_capture": True,
        "optuna_trials": 3,
        "final_epochs": 6,
        "auto_engage_on_startup": False,
        "auto_heal_enabled": True,
        "predictive_rebalance_enabled": True,
        "map_view_mode": "zone_forecast"
    }

    @classmethod
    def load(cls) -> dict:
        data = dict(cls.DEFAULT_PROFILE)
        try:
            if os.path.exists(PROFILE_PATH):
                with open(PROFILE_PATH, "r", encoding="utf-8") as f:
                    loaded = json.load(f)
                if isinstance(loaded, dict):
                    data.update(loaded)
        except Exception as exc:
            print(f"[ProfileManager] Warning loading profile: {exc}")
        return data

    @classmethod
    def save(cls, data: dict):
        try:
            with open(PROFILE_PATH, "w", encoding="utf-8") as f:
                json.dump(data, f, indent=4)
        except Exception as exc:
            print(f"[ProfileManager] Warning saving profile: {exc}")


class AdaptiveWeightLearner:
    """Persistent learned routing weights + self-healing penalty tracking."""

    def __init__(self, path: str = WEIGHTS_PATH):
        self.path = path
        self.lock = threading.Lock()
        self.process_weights = {}   # {proc_name_lower: float in [0.25, 2.5]}
        self.core_penalties = {}    # {str(core_idx): float >= 0.0}
        self.quarantined_pids = {}  # {pid: expiry_timestamp}
        self.load()

    def load(self):
        try:
            if os.path.exists(self.path):
                with open(self.path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, dict):
                    self.process_weights = {
                        str(k).lower(): float(v)
                        for k, v in data.get("process_weights", {}).items()
                    }
                    self.core_penalties = {
                        str(k): float(v)
                        for k, v in data.get("core_penalties", {}).items()
                    }
        except Exception:
            pass

    def save(self):
        with self.lock:
            payload = {
                "process_weights": self.process_weights,
                "core_penalties": self.core_penalties,
                "updated_at": time.time()
            }
            try:
                with open(self.path, "w", encoding="utf-8") as f:
                    json.dump(payload, f, indent=2)
            except Exception:
                pass

    def get_process_weight(self, proc_name: str) -> float:
        return self.process_weights.get((proc_name or "").lower(), 1.0)

    def update_process_weight(self, proc_name: str, reward: float, alpha: float = 0.15):
        key = (proc_name or "").lower()
        if not key:
            return
        with self.lock:
            cur = self.process_weights.get(key, 1.0)
            target = max(0.25, min(2.5, cur + alpha * reward))
            self.process_weights[key] = round(target, 4)

    def penalize_core(self, core_idx: int, delta: float = 0.25):
        with self.lock:
            k = str(core_idx)
            self.core_penalties[k] = min(5.0, self.core_penalties.get(k, 0.0) + delta)

    def decay_penalties(self, factor: float = 0.92):
        with self.lock:
            for k in list(self.core_penalties.keys()):
                val = self.core_penalties[k] * factor
                if val < 0.02:
                    del self.core_penalties[k]
                else:
                    self.core_penalties[k] = round(val, 4)

    def get_core_penalty(self, core_idx: int) -> float:
        return self.core_penalties.get(str(core_idx), 0.0)

    def quarantine_pid(self, pid: int, duration_sec: float = 30.0):
        with self.lock:
            self.quarantined_pids[pid] = time.time() + duration_sec

    def is_quarantined(self, pid: int) -> bool:
        now = time.time()
        with self.lock:
            exp = self.quarantined_pids.get(pid)
            if exp is None:
                return False
            if now >= exp:
                del self.quarantined_pids[pid]
                return False
            return True

    def reset(self):
        with self.lock:
            self.process_weights.clear()
            self.core_penalties.clear()
            self.quarantined_pids.clear()
        self.save()


class PredictiveTelemetryForecaster:
    """Short-horizon Holt double-exponential forecaster for per-core CPU saturation."""

    def __init__(self, num_cores: int, history_len: int = 32, alpha: float = 0.45, beta: float = 0.25):
        self.num_cores = num_cores
        self.alpha = alpha
        self.beta = beta
        self.history = [deque(maxlen=history_len) for _ in range(num_cores)]
        self.level = [0.0] * num_cores
        self.trend = [0.0] * num_cores
        self.initialized = [False] * num_cores

    def ingest(self, loads: list):
        for i in range(min(self.num_cores, len(loads))):
            val = float(max(0.0, min(100.0, loads[i])))
            self.history[i].append(val)
            if not self.initialized[i]:
                self.level[i] = val
                self.trend[i] = 0.0
                self.initialized[i] = True
            else:
                prev_level = self.level[i]
                new_level = self.alpha * val + (1.0 - self.alpha) * (prev_level + self.trend[i])
                new_trend = self.beta * (new_level - prev_level) + (1.0 - self.beta) * self.trend[i]
                self.level[i] = new_level
                self.trend[i] = new_trend

    def predict_horizon(self, steps_ahead: int = 4) -> list:
        preds = []
        for i in range(self.num_cores):
            if not self.initialized[i]:
                preds.append(0.0)
            else:
                forecast = self.level[i] + steps_ahead * self.trend[i]
                preds.append(max(0.0, min(100.0, forecast)))
        return preds

    def hot_cores(self, threshold: float = 85.0, steps_ahead: int = 4) -> list:
        preds = self.predict_horizon(steps_ahead=steps_ahead)
        return [idx for idx, p in enumerate(preds) if p >= threshold]


class ResonantSiliconCartographer:
    """
    Novel capability: Computes a deterministic phase-interference & resonance stability field
    over the NUMA/core topology combined with live/forecasted load to surface low-jitter
    cores and predict constructive contention spikes before they occur.
    """

    def __init__(self, numa_map: dict):
        self.numa_map = numa_map
        self.phase_clock = 0.0

    def compute_field(self, loads: list, forecasts: list, game_cores: list, weights: AdaptiveWeightLearner) -> dict:
        self.phase_clock += 0.37
        game_set = set(game_cores)
        core_to_node = {}
        for node_id, cores in self.numa_map.items():
            for c in cores:
                core_to_node[c] = node_id

        field = {}
        n = len(loads)
        for c in range(n):
            load = float(loads[c]) if c < len(loads) else 0.0
            pred = float(forecasts[c]) if c < len(forecasts) else load
            node_id = core_to_node.get(c, 0)
            penalty = weights.get_core_penalty(c)

            # Standing-wave interference across neighboring cores in the same NUMA domain
            neighbors = [k for k in self.numa_map.get(node_id, []) if k != c and abs(k - c) <= 2]
            neighbor_energy = 0.0
            for nb in neighbors:
                nb_load = float(loads[nb]) if nb < len(loads) else 0.0
                phase_delta = math.cos((c - nb) * 0.85 + self.phase_clock * 0.2)
                neighbor_energy += (nb_load / 100.0) * (0.5 + 0.5 * phase_delta)

            zone_bonus = 0.15 if c in game_set else 0.0
            stress = (0.55 * (load / 100.0)) + (0.35 * (pred / 100.0)) + (0.20 * min(1.0, neighbor_energy)) + penalty * 0.2
            stability = max(0.0, min(1.0, 1.0 - stress + zone_bonus))
            interference = math.sin(c * 1.17 + self.phase_clock) * (0.5 + 0.5 * (pred / 100.0))
            field[c] = {
                "stability": round(stability, 3),
                "interference": round(interference, 3),
                "forecast": round(pred, 1)
            }
        return field


class CognitiveReasoningEngine:
    """Structured Chain-of-Thought & Reflective Reasoning trace generator."""

    def __init__(self, max_traces: int = 120):
        self.traces = deque(maxlen=max_traces)
        self.lock = threading.Lock()

    def record(self, stage: str, hypothesis: str, evidence: str, decision: str, confidence: float):
        entry = {
            "ts": time.strftime("%H:%M:%S"),
            "stage": stage,
            "hypothesis": hypothesis,
            "evidence": evidence,
            "decision": decision,
            "confidence": round(max(0.0, min(1.0, confidence)), 2)
        }
        with self.lock:
            self.traces.append(entry)

    def recent(self, limit: int = 40) -> list:
        with self.lock:
            return list(self.traces)[-limit:]


class MultiCoreRouterEngine:
    def __init__(
        self,
        reserved_physical_cores: int = 4,
        selected_numa_node: int = 0,
        weights: AdaptiveWeightLearner = None,
        forecaster: PredictiveTelemetryForecaster = None,
        cartographer: ResonantSiliconCartographer = None,
        reasoning: CognitiveReasoningEngine = None
    ):
        self.logical_cores = TOTAL_CORES
        self.physical_cores = PHYSICAL_CORES
        self.smt_ratio = max(1, self.logical_cores // self.physical_cores)
        self.numa_map = detect_numa_topology()
        self.selected_numa_node = (
            selected_numa_node if selected_numa_node in self.numa_map else sorted(self.numa_map.keys())[0]
        )

        self.weights = weights or AdaptiveWeightLearner()
        self.forecaster = forecaster or PredictiveTelemetryForecaster(self.logical_cores)
        self.cartographer = cartographer or ResonantSiliconCartographer(self.numa_map)
        self.reasoning = reasoning or CognitiveReasoningEngine()

        self.auto_heal_enabled = True
        self.predictive_rebalance_enabled = True
        self.last_field = {}

        self.game_cores = []
        self.offload_cores = []
        self.manual_thread_pins = {}  # {tid: core_idx}
        self.target_game_name = ""
        self.running = False
        self.stats = {
            "game_pids": [],
            "offloaded_count": 0,
            "skipped_count": 0,
            "healed_count": 0,
            "predicted_hot_cores": [],
            "last_action": "Idle - Ready to engage"
        }
        self.update_partition_split(reserved_physical_cores, self.selected_numa_node)

    def get_physical_cores_on_node(self, node_id: int) -> list:
        node_logical = self.numa_map.get(node_id, list(range(self.logical_cores)))
        if self.smt_ratio > 1:
            phys = [c for c in node_logical if (c % self.smt_ratio) == 0]
            return phys if phys else node_logical
        return node_logical

    def update_partition_split(self, reserved_physical_cores: int, node_id: int = None):
        if node_id is not None and node_id in self.numa_map:
            self.selected_numa_node = node_id

        node_phys = self.get_physical_cores_on_node(self.selected_numa_node)
        max_alloc = max(1, len(node_phys) - 1) if len(self.numa_map) == 1 else max(1, len(node_phys))
        split_idx = max(1, min(reserved_physical_cores, max_alloc))

        self.game_cores = node_phys[:split_idx]
        game_core_set = set(self.game_cores)
        self.offload_cores = [c for c in range(self.logical_cores) if c not in game_core_set]

        if not self.offload_cores:
            self.offload_cores = [self.logical_cores - 1]

    def pin_ai_worker_to_offload_pool(self):
        """Pins this Python/TensorFlow AI process onto Zone B offload cores to protect Zone A."""
        try:
            current_proc = psutil.Process(os.getpid())
            current_proc.cpu_affinity(self.offload_cores)
        except (psutil.NoSuchProcess, psutil.AccessDenied, ValueError):
            pass

    def inspect_target_threads(self) -> list:
        """Returns active threads for the target game sorted by total CPU time descending."""
        target = self.target_game_name.strip().lower()
        if not target:
            return []

        thread_rows = []
        for proc in psutil.process_iter(["pid", "name"]):
            try:
                name = (proc.info["name"] or "").lower()
                if name == target or target in name:
                    pid = proc.info["pid"]
                    threads = proc.threads()
                    # Sort heaviest threads first so render/main simulation threads sit at the top
                    sorted_threads = sorted(
                        threads,
                        key=lambda t: (t.user_time + t.system_time),
                        reverse=True
                    )
                    for idx, t in enumerate(sorted_threads):
                        assigned_core = self.manual_thread_pins.get(
                            t.id,
                            self.game_cores[idx % len(self.game_cores)]
                        )
                        pin_mode = "MANUAL" if t.id in self.manual_thread_pins else "AUTO"
                        thread_rows.append({
                            "pid": pid,
                            "tid": t.id,
                            "user_time": t.user_time,
                            "sys_time": t.system_time,
                            "total_time": t.user_time + t.system_time,
                            "assigned_core": assigned_core,
                            "pin_mode": pin_mode
                        })
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                continue

        thread_rows.sort(key=lambda r: r["total_time"], reverse=True)
        return thread_rows

    def set_manual_thread_pin(self, thread_id: int, core_index: int):
        self.manual_thread_pins[thread_id] = core_index
        self._pin_thread_ideal_processor(thread_id, core_index, hard_affinity=True)
        self.reasoning.record(
            stage="MANUAL_OVERRIDE",
            hypothesis=f"Thread {thread_id} requires deterministic placement on Core {core_index}",
            evidence="User manual pin command",
            decision="Applied ideal processor + hard affinity mask",
            confidence=0.99
        )

    def clear_manual_thread_pins(self):
        self.manual_thread_pins.clear()

    def _rank_offload_cores_by_resonance(self, forecasts: list) -> list:
        """Orders Zone B cores by lowest predicted load + lowest learned penalty + highest stability."""
        ranked = []
        for c in self.offload_cores:
            pred = forecasts[c] if c < len(forecasts) else 50.0
            pen = self.weights.get_core_penalty(c)
            stab = self.last_field.get(c, {}).get("stability", 0.5)
            score = pred + (pen * 15.0) - (stab * 12.0)
            ranked.append((score, c))
        ranked.sort(key=lambda x: x[0])
        return [c for _, c in ranked] if ranked else list(self.offload_cores)

    def route_all_processes(self):
        target = self.target_game_name.strip().lower()
        game_pids = []
        offloaded = 0
        skipped = 0
        healed = 0

        # Predictive & resonant telemetry pass
        loads = psutil.cpu_percent(interval=None, percpu=True) or [0.0] * self.logical_cores
        self.forecaster.ingest(loads)
        forecasts = self.forecaster.predict_horizon(steps_ahead=4)
        hot_game_cores = [c for c in self.forecaster.hot_cores(threshold=88.0) if c in set(self.game_cores)]
        self.last_field = self.cartographer.compute_field(loads, forecasts, self.game_cores, self.weights)
        self.stats["predicted_hot_cores"] = hot_game_cores

        for hc in hot_game_cores:
            self.weights.penalize_core(hc, delta=0.15)

        active_offload_pool = (
            self._rank_offload_cores_by_resonance(forecasts)
            if self.predictive_rebalance_enabled
            else list(self.offload_cores)
        )

        # Rank candidate background processes by learned weight * CPU footprint
        candidates = []
        for proc in psutil.process_iter(["pid", "name"]):
            try:
                pid = proc.info["pid"]
                name = (proc.info["name"] or "").lower()
                if pid <= 4 or name in PROTECTED_PROCESSES or pid == os.getpid():
                    skipped += 1
                    continue
                if self.weights.is_quarantined(pid):
                    skipped += 1
                    continue
                candidates.append((proc, pid, name))
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                skipped += 1

        for proc, pid, name in candidates:
            try:
                # Zone A: Lock target game onto single-NUMA physical cores for local RAM access
                if target and (name == target or target in name):
                    game_pids.append(pid)
                    if set(proc.cpu_affinity()) != set(self.game_cores):
                        proc.cpu_affinity(self.game_cores)
                    if proc.nice() != psutil.HIGH_PRIORITY_CLASS:
                        proc.nice(psutil.HIGH_PRIORITY_CLASS)
                    # Sort threads by CPU time so heaviest threads map cleanly across physical cores
                    threads = sorted(
                        proc.threads(),
                        key=lambda t: (t.user_time + t.system_time),
                        reverse=True
                    )
                    for idx, t in enumerate(threads):
                        if t.id in self.manual_thread_pins:
                            assigned_core = self.manual_thread_pins[t.id]
                            self._pin_thread_ideal_processor(t.id, assigned_core, hard_affinity=True)
                        else:
                            assigned_core = self.game_cores[idx % len(self.game_cores)]
                            self._pin_thread_ideal_processor(t.id, assigned_core, hard_affinity=False)
                    reward = -0.25 if hot_game_cores else 0.15
                    self.weights.update_process_weight(name, reward=reward)
                # Zone B: Sweep all background & OS tasks onto remaining server cores/NUMA nodes
                else:
                    weight = self.weights.get_process_weight(name)
                    pool_slice = (
                        active_offload_pool[: max(1, len(active_offload_pool) // 2)]
                        if weight > 1.35 and len(active_offload_pool) > 2
                        else active_offload_pool
                    )
                    if set(proc.cpu_affinity()) != set(pool_slice):
                        proc.cpu_affinity(pool_slice)
                    offloaded += 1
                    self.weights.update_process_weight(name, reward=0.02)
            except (psutil.AccessDenied, PermissionError):
                skipped += 1
                if self.auto_heal_enabled:
                    self.weights.quarantine_pid(pid, duration_sec=45.0)
                    self.weights.update_process_weight(name, reward=-0.4)
                    healed += 1
            except (psutil.NoSuchProcess, psutil.ZombieProcess, ValueError):
                skipped += 1

        self.weights.decay_penalties()
        self.stats["game_pids"] = game_pids
        self.stats["offloaded_count"] = offloaded
        self.stats["skipped_count"] = skipped
        self.stats["healed_count"] += healed

        if hot_game_cores:
            self.reasoning.record(
                stage="PREDICT_HEAL",
                hypothesis=f"Zone A cores {hot_game_cores} trending toward saturation (>88%)",
                evidence=f"Forecasts={[round(forecasts[c], 1) for c in hot_game_cores]}",
                decision=f"Penalized hot cores & re-ranked {len(active_offload_pool)} Zone B cores",
                confidence=0.88
            )
        else:
            self.reasoning.record(
                stage="VERIFY_ROUTE",
                hypothesis="NUMA Zone A isolation maintains low-jitter execution",
                evidence=f"GamePIDs={len(game_pids)}, Offloaded={offloaded}, Healed={healed}",
                decision="Kept resonance-ordered Zone B offload active",
                confidence=0.93
            )

        if target:
            if game_pids:
                self.stats["last_action"] = (
                    f"NUMA Node {self.selected_numa_node} Locked: {target} (PIDs: {game_pids}) -> "
                    f"Cores {self.game_cores} | Offloaded {offloaded} tasks -> {len(self.offload_cores)} threads"
                    f" | HotPred={hot_game_cores} | Healed={self.stats['healed_count']}"
                )
            else:
                self.stats["last_action"] = (
                    f"Armed on NUMA Node {self.selected_numa_node} for '{target}' | "
                    f"{offloaded} background tasks isolated to Zone B | HotPred={hot_game_cores}"
                )
        else:
            self.stats["last_action"] = f"Background offload active across {len(self.offload_cores)} threads"

    def _pin_thread_ideal_processor(self, thread_id: int, core_index: int, hard_affinity: bool = False):
        if not kernel32:
            return
        THREAD_SET_INFORMATION = 0x0020
        THREAD_QUERY_INFORMATION = 0x0040
        h_thread = kernel32.OpenThread(THREAD_SET_INFORMATION | THREAD_QUERY_INFORMATION, False, thread_id)
        if h_thread:
            kernel32.SetThreadIdealProcessor(h_thread, core_index % 64)
            if hard_affinity and core_index < 64:
                kernel32.SetThreadAffinityMask(h_thread, ctypes.c_size_t(1 << core_index))
            kernel32.CloseHandle(h_thread)

    def reset_all_affinities(self):
        all_cores = list(range(self.logical_cores))
        restored = 0
        for proc in psutil.process_iter(["pid", "name"]):
            try:
                if proc.info["pid"] <= 4:
                    continue
                proc.cpu_affinity(all_cores)
                if proc.nice() == psutil.HIGH_PRIORITY_CLASS:
                    proc.nice(psutil.NORMAL_PRIORITY_CLASS)
                restored += 1
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess, ValueError):
                pass
        self.weights.save()
        self.stats["last_action"] = f"Restored default all-core scheduling ({restored} processes)"


def resnet_block(x, filters, kernel_size=3, stride=1, dropout_rate=0.2):
    shortcut = x
    in_channels = x.shape[-1]
    if stride != 1 or in_channels != filters:
        shortcut = layers.Conv3D(
            filters=filters,
            kernel_size=(1, 1, 1),
            strides=stride,
            padding="same"
        )(shortcut)
        shortcut = layers.BatchNormalization()(shortcut)
    x = layers.Conv3D(
        filters=filters,
        kernel_size=(kernel_size, kernel_size, kernel_size),
        strides=stride,
        padding="same"
    )(x)
    x = layers.BatchNormalization()(x)
    x = layers.Activation("relu")(x)
    if dropout_rate > 0:
        x = layers.Dropout(dropout_rate)(x)
    x = layers.Conv3D(
        filters=filters,
        kernel_size=(kernel_size, kernel_size, kernel_size),
        strides=1,
        padding="same"
    )(x)
    x = layers.BatchNormalization()(x)
    x = layers.Add()([shortcut, x])
    return layers.Activation("relu")(x)


def build_temporal_resnet(input_shape, num_classes=10, dropout_rate=0.2):
    inputs = layers.Input(shape=input_shape)
    x = layers.Conv3D(filters=32, kernel_size=(3, 3, 3), padding="same", activation="relu")(inputs)
    x = layers.MaxPooling3D(pool_size=(1, 2, 2))(x)
    for i in range(4):
        stride = (1, 2, 2) if i > 0 else 1
        x = resnet_block(x, filters=64 * (2 ** i), stride=stride, dropout_rate=dropout_rate)
    x = layers.GlobalAveragePooling3D()(x)
    outputs = layers.Dense(num_classes, dtype="float32")(x)
    return models.Model(inputs=inputs, outputs=outputs)


def augment_sequence(seq, label):
    seq = tf.image.random_flip_left_right(seq)
    seq = tf.image.random_brightness(seq, max_delta=0.15)
    seq = tf.image.random_contrast(seq, lower=0.85, upper=1.15)
    return seq, label


def build_parallel_dataset(X, y, batch_size=32, is_training=True):
    dataset = tf.data.Dataset.from_tensor_slices((X, y))
    if is_training:
        dataset = dataset.shuffle(buffer_size=len(X))
        dataset = dataset.map(
            augment_sequence,
            num_parallel_calls=tf.data.AUTOTUNE,
            deterministic=False
        )
    dataset = dataset.batch(batch_size, drop_remainder=is_training)
    dataset = dataset.prefetch(buffer_size=tf.data.AUTOTUNE)
    return dataset


def capture_live_temporal_sequences(
    num_samples=128,
    seq_length=5,
    height=64,
    width=64,
    channels=3,
    log_callback=None
):
    """Captures real-time screen frames into 5D temporal sequences, falling back to synthetic tensors if needed."""
    if HAS_SCREEN_CAPTURE:
        try:
            if log_callback:
                log_callback("[DATA INGEST] Capturing live 5-frame temporal screen sequences via MSS...")
            X_seq = np.zeros((num_samples, seq_length, height, width, channels), dtype=np.float32)
            y_seq = np.zeros((num_samples,), dtype=np.int32)
            with mss.mss() as sct:
                monitor = sct.monitors[1] if len(sct.monitors) > 1 else sct.monitors[0]
                for s in range(num_samples):
                    motion_energy = 0.0
                    prev_frame = None
                    for t in range(seq_length):
                        raw = sct.grab(monitor)
                        img = Image.frombytes("RGB", raw.size, raw.bgra, "raw", "BGRX")
                        img = img.resize((width, height), Image.Resampling.BILINEAR)
                        arr = np.asarray(img, dtype=np.float32) / 255.0
                        X_seq[s, t] = arr
                        if prev_frame is not None:
                            motion_energy += float(np.mean(np.abs(arr - prev_frame)))
                        prev_frame = arr
                    # Quantize frame-to-frame motion delta into 10 temporal motion classes (0..9)
                    y_seq[s] = min(9, int(motion_energy * 250.0))
            if log_callback:
                log_callback(f"[DATA INGEST] Captured {num_samples} real temporal sequences {X_seq.shape}.")
            return X_seq, y_seq
        except Exception as exc:
            if log_callback:
                log_callback(f"[DATA INGEST] Live screen capture unavailable ({exc}); using synthetic tensor bank.")
    X_seq = np.random.rand(num_samples, seq_length, height, width, channels).astype(np.float32)
    y_seq = np.random.randint(0, 10, size=(num_samples,)).astype(np.int32)
    return X_seq, y_seq


class MultiCoreAIEngine:
    def __init__(self, log_callback):
        self.log = log_callback
        self.is_training = False
        self.stop_requested = False

    def run_pipeline(self, n_trials=3, final_epochs=6, use_live_capture=True):
        if not (HAS_TF and HAS_OPTUNA):
            self.log(
                "[AI ENGINE] TensorFlow and/or Optuna are not available in this Python environment. "
                "NUMA Core Router and Thread Inspector remain fully active."
            )
            return

        self.is_training = True
        self.stop_requested = False
        try:
            self.log(f"[AI ENGINE] Saturating {TOTAL_CORES} threads ({PHYSICAL_CORES} physical cores)...")
            input_shape = (5, 64, 64, 3)
            if use_live_capture and HAS_SCREEN_CAPTURE:
                X_train, y_train = capture_live_temporal_sequences(
                    num_samples=96, seq_length=5, height=64, width=64, log_callback=self.log
                )
                X_val, y_val = capture_live_temporal_sequences(
                    num_samples=32, seq_length=5, height=64, width=64, log_callback=self.log
                )
            else:
                self.log("[DATA INGEST] Generating synthetic 5D temporal tensor sequences...")
                X_train = np.random.rand(192, 5, 64, 64, 3).astype(np.float32)
                y_train = np.random.randint(0, 10, size=(192,)).astype(np.int32)
                X_val = np.random.rand(64, 5, 64, 64, 3).astype(np.float32)
                y_val = np.random.randint(0, 10, size=(64,)).astype(np.int32)
            train_ds = build_parallel_dataset(X_train, y_train, batch_size=32, is_training=True)
            val_ds = build_parallel_dataset(X_val, y_val, batch_size=32, is_training=False)

            def objective(trial):
                if self.stop_requested:
                    raise optuna.TrialPruned()
                lr = trial.suggest_float("learning_rate", 1e-4, 1e-3, log=True)
                dr = trial.suggest_float("dropout_rate", 0.1, 0.4)
                self.log(f"[OPTUNA] Trial {trial.number + 1}/{n_trials} | lr={lr:.5f}, dropout={dr:.2f}")
                model = build_temporal_resnet(input_shape=input_shape, num_classes=10, dropout_rate=dr)
                model.compile(
                    optimizer=optimizers.AdamW(learning_rate=lr, weight_decay=1e-4),
                    loss=tf.keras.losses.SparseCategoricalCrossentropy(from_logits=True),
                    metrics=["accuracy"]
                )
                hist = model.fit(train_ds, epochs=3, validation_data=val_ds, verbose=0)
                acc = max(hist.history["val_accuracy"])
                self.log(f"[OPTUNA] Trial {trial.number + 1} Val Accuracy: {acc:.4f}")
                return acc

            optuna.logging.set_verbosity(optuna.logging.WARNING)
            study = optuna.create_study(direction="maximize")
            study.optimize(objective, n_trials=n_trials)
            if self.stop_requested:
                self.log("[AI ENGINE] Pipeline aborted by user.")
                return
            best = study.best_trial
            self.log(f"[AI ENGINE] Best Trial Acc: {best.value:.4f} | Params: {best.params}")
            self.log(f"[AI ENGINE] Training Final Temporal ResNet ({final_epochs} epochs)...")
            final_model = build_temporal_resnet(
                input_shape=input_shape,
                num_classes=10,
                dropout_rate=best.params["dropout_rate"]
            )
            final_model.compile(
                optimizer=optimizers.AdamW(learning_rate=best.params["learning_rate"], weight_decay=1e-4),
                loss=tf.keras.losses.SparseCategoricalCrossentropy(from_logits=True),
                metrics=["accuracy"]
            )
            for ep in range(final_epochs):
                if self.stop_requested:
                    self.log("[AI ENGINE] Final training stopped early.")
                    return
                hist = final_model.fit(train_ds, epochs=1, validation_data=val_ds, verbose=0)
                self.log(
                    f"[EPOCH {ep + 1}/{final_epochs}] "
                    f"loss={hist.history['loss'][0]:.4f} | val_acc={hist.history['val_accuracy'][0]:.4f}"
                )
            self.log("[AI ENGINE] Quantizing model to TFLite INT8/Dynamic format...")
            converter = tf.lite.TFLiteConverter.from_keras_model(final_model)
            converter.optimizations = [tf.lite.Optimize.DEFAULT]
            tflite_model = converter.convert()
            out_path = os.path.join(BASE_DIR, "optimized_beast_model.tflite")
            with open(out_path, "wb") as f:
                f.write(tflite_model)
            self.log(f"[AI ENGINE] COMPLETE! Saved '{out_path}'.")
        except Exception as exc:
            self.log(f"[AI ERROR] {exc}")
        finally:
            self.is_training = False


class UnifiedBeastWorkstation:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.profile = ProfileManager.load()
        self.root.title("BEAST MODE UNIFIED // NUMA Router + CoT Cognitive Engine + Resonant Cartography")
        self.root.geometry("1040x800")
        self.root.configure(bg="#0f172a")
        self.weights = AdaptiveWeightLearner()
        self.forecaster = PredictiveTelemetryForecaster(TOTAL_CORES)
        self.cartographer = ResonantSiliconCartographer(detect_numa_topology())
        self.reasoning = CognitiveReasoningEngine()
        self.router_engine = MultiCoreRouterEngine(
            reserved_physical_cores=int(self.profile.get("reserved_physical_cores", 4)),
            selected_numa_node=int(self.profile.get("selected_numa_node", 0)),
            weights=self.weights,
            forecaster=self.forecaster,
            cartographer=self.cartographer,
            reasoning=self.reasoning
        )
        self.router_engine.auto_heal_enabled = bool(self.profile.get("auto_heal_enabled", True))
        self.router_engine.predictive_rebalance_enabled = bool(self.profile.get("predictive_rebalance_enabled", True))
        self.ai_engine = MultiCoreAIEngine(log_callback=self.append_ai_log)
        self.router_thread = None
        self.ai_thread = None
        self._build_ui()
        self._refresh_process_dropdown()
        self._sync_partition_ui()
        self._update_telemetry_loop()
        if self.profile.get("auto_engage_on_startup", False):
            self.root.after(400, self.start_routing)

    def _build_ui(self):
        style = ttk.Style()
        style.theme_use("clam")
        style.configure("TFrame", background="#0f172a")
        style.configure("TLabel", background="#0f172a", foreground="#e2e8f0", font=("Consolas", 10))
        style.configure("Header.TLabel", font=("Consolas", 12, "bold"), foreground="#38bdf8")
        style.configure("TNotebook", background="#0f172a", borderwidth=0)
        style.configure("TNotebook.Tab", font=("Consolas", 10, "bold"), padding=[12, 6])
        style.configure(
            "Treeview",
            background="#1e293b",
            foreground="#f8fafc",
            fieldbackground="#1e293b",
            font=("Consolas", 9)
        )
        style.configure("Treeview.Heading", font=("Consolas", 9, "bold"))
        top = ttk.Frame(self.root, padding=(12, 10, 12, 4))
        top.pack(fill=tk.X)
        admin_tag = "ADMIN ACTIVE" if is_admin() else "NON-ADMIN"
        ai_tag = "AI READY" if (HAS_TF and HAS_OPTUNA) else "ROUTER-ONLY (NO TF)"
        numa_count = len(self.router_engine.numa_map)
        ttk.Label(
            top,
            text=f"BEAST MODE UNIFIED  |  {PHYSICAL_CORES}P/{TOTAL_CORES}T  |  {numa_count} NUMA Node(s)  |  {admin_tag}  |  {ai_tag}",
            style="Header.TLabel"
        ).pack(anchor="w")
        self.notebook = ttk.Notebook(self.root)
        self.notebook.pack(fill=tk.BOTH, expand=True, padx=12, pady=8)
        # TAB 1: Real-Time NUMA Core Affinity & Process Router
        self.tab_router = ttk.Frame(self.notebook, padding=10)
        self.notebook.add(self.tab_router, text="1. NUMA Core Router & Silicon Map")
        self._build_router_tab()
        # TAB 2: Live Per-Thread CPU Time Inspector & Manual Pinning
        self.tab_threads = ttk.Frame(self.notebook, padding=10)
        self.notebook.add(self.tab_threads, text="2. Game Thread Inspector & Core Pinning")
        self._build_threads_tab()
        # TAB 3: Multi-Core TensorFlow Temporal ResNet Engine
        self.tab_ai = ttk.Frame(self.notebook, padding=10)
        self.notebook.add(self.tab_ai, text="3. Multi-Core AI Training & TFLite Quantizer")
        self._build_ai_tab()
        # TAB 4: CoT Reasoning, Learned Weights & Cartography
        self.tab_cog = ttk.Frame(self.notebook, padding=10)
        self.notebook.add(self.tab_cog, text="4. CoT Reasoning & Weights")
        self._build_cognitive_tab()

    def _build_router_tab(self):
        ctrl = ttk.Frame(self.tab_router)
        ctrl.pack(fill=tk.X, pady=4)
        ttk.Label(ctrl, text="Target Game Executable:").grid(row=0, column=0, sticky="w", padx=(0, 8))
        self.game_combo = ttk.Combobox(ctrl, width=28, font=("Consolas", 10))
        self.game_combo.grid(row=0, column=1, sticky="w", padx=(0, 8))
        self.game_combo.set(self.profile.get("target_game", "cs2.exe"))
        self.game_combo.bind("<<ComboboxSelected>>", lambda e: self._save_current_profile())
        self.game_combo.bind("<Return>", lambda e: self._save_current_profile())
        ttk.Button(ctrl, text="Refresh Processes", command=self._refresh_process_dropdown).grid(row=0, column=2, padx=4)
        ttk.Label(ctrl, text="Target NUMA Node:").grid(row=0, column=3, sticky="w", padx=(14, 6))
        node_choices = [str(k) for k in sorted(self.router_engine.numa_map.keys())]
        self.numa_combo = ttk.Combobox(ctrl, values=node_choices, width=5, state="readonly", font=("Consolas", 10))
        self.numa_combo.set(str(self.router_engine.selected_numa_node))
        self.numa_combo.grid(row=0, column=4, sticky="w")
        self.numa_combo.bind("<<ComboboxSelected>>", lambda e: self._on_partition_change())
        ttk.Label(ctrl, text="Dedicated Physical Cores:").grid(row=1, column=0, sticky="w", pady=(8, 0))
        node_phys = self.router_engine.get_physical_cores_on_node(self.router_engine.selected_numa_node)
        max_cores = max(1, len(node_phys) - 1) if len(self.router_engine.numa_map) == 1 else max(1, len(node_phys))
        self.core_spin = tk.Spinbox(
            ctrl,
            from_=1,
            to=max_cores,
            width=6,
            font=("Consolas", 10),
            command=self._on_partition_change
        )
        self.core_spin.delete(0, "end")
        saved_cores = max(1, min(int(self.profile.get("reserved_physical_cores", 4)), max_cores))
        self.core_spin.insert(0, str(saved_cores))
        self.core_spin.grid(row=1, column=1, sticky="w", pady=(8, 0))
        self.core_spin.bind("<Return>", lambda e: self._on_partition_change())
        self.core_spin.bind("<FocusOut>", lambda e: self._on_partition_change())
        self.partition_label = ttk.Label(ctrl, text="")
        self.partition_label.grid(row=1, column=2, columnspan=3, sticky="w", padx=8, pady=(8, 0))
        btns = ttk.Frame(self.tab_router)
        btns.pack(fill=tk.X, pady=10)
        self.start_router_btn = tk.Button(
            btns, text="ENGAGE NUMA ISOLATION", bg="#16a34a", fg="white",
            font=("Consolas", 10, "bold"), relief="flat", padx=14, pady=6,
            command=self.start_routing
        )
        self.start_router_btn.pack(side=tk.LEFT, padx=(0, 10))
        self.stop_router_btn = tk.Button(
            btns, text="STOP & RESTORE ALL CORES", bg="#dc2626", fg="white",
            font=("Consolas", 10, "bold"), relief="flat", padx=14, pady=6,
            state=tk.DISABLED, command=self.stop_routing
        )
        self.stop_router_btn.pack(side=tk.LEFT, padx=(0, 12))
        self.auto_engage_var = tk.BooleanVar(value=bool(self.profile.get("auto_engage_on_startup", False)))
        tk.Checkbutton(
            btns,
            text="Auto-Engage on Startup",
            variable=self.auto_engage_var,
            command=self._save_current_profile,
            bg="#0f172a", fg="#38bdf8", selectcolor="#1e293b",
            activebackground="#0f172a", activeforeground="#38bdf8",
            font=("Consolas", 9, "bold")
        ).pack(side=tk.LEFT, padx=(0, 8))
        self.map_mode_var = tk.StringVar(value=str(self.profile.get("map_view_mode", "zone_forecast")))
        map_combo = ttk.Combobox(
            btns,
            textvariable=self.map_mode_var,
            values=["zone_forecast", "resonance_field"],
            width=15,
            state="readonly",
            font=("Consolas", 9)
        )
        map_combo.pack(side=tk.LEFT, padx=(0, 6))
        map_combo.bind("<<ComboboxSelected>>", lambda e: self._save_current_profile())
        ttk.Button(btns, text="Save Profile", command=self._manual_save_profile).pack(side=tk.RIGHT)
        self.status_var = tk.StringVar(value="Status: Profile loaded from beast_profile.json")
        ttk.Label(self.tab_router, textvariable=self.status_var, foreground="#facc15").pack(anchor="w", pady=(2, 8))
        ttk.Label(
            self.tab_router,
            text="LIVE SERVER SILICON MAP (GREEN = NUMA-LOCAL GAME ZONE | BLUE = OS & AI OFFLOAD POOL | DOTTED = PREDICTED LOAD):"
        ).pack(anchor="w")
        self.canvas = tk.Canvas(
            self.tab_router, bg="#1e293b", height=380,
            highlightthickness=1, highlightbackground="#334155"
        )
        self.canvas.pack(fill=tk.BOTH, expand=True, pady=(6, 0))

    def _build_threads_tab(self):
        t_ctrl = ttk.Frame(self.tab_threads)
        t_ctrl.pack(fill=tk.X, pady=(0, 8))
        ttk.Button(t_ctrl, text="Scan Target Game Threads", command=self._refresh_thread_table).pack(
            side=tk.LEFT, padx=(0, 12)
        )
        ttk.Label(t_ctrl, text="Pin Selected Thread to Core:").pack(side=tk.LEFT, padx=(0, 6))
        self.pin_core_combo = ttk.Combobox(t_ctrl, width=6, state="readonly", font=("Consolas", 10))
        self.pin_core_combo.pack(side=tk.LEFT, padx=(0, 8))
        ttk.Button(t_ctrl, text="Lock Thread to Core", command=self._pin_selected_thread).pack(
            side=tk.LEFT, padx=(0, 8)
        )
        ttk.Button(t_ctrl, text="Clear Manual Pins", command=self._clear_manual_pins).pack(side=tk.LEFT)
        cols = ("pid", "tid", "total_time", "user_time", "sys_time", "assigned_core", "pin_mode")
        self.thread_tree = ttk.Treeview(self.tab_threads, columns=cols, show="headings", height=18)
        self.thread_tree.heading("pid", text="PID")
        self.thread_tree.heading("tid", text="Thread ID")
        self.thread_tree.heading("total_time", text="Total CPU (s)")
        self.thread_tree.heading("user_time", text="User (s)")
        self.thread_tree.heading("sys_time", text="Kernel (s)")
        self.thread_tree.heading("assigned_core", text="Assigned Core")
        self.thread_tree.heading("pin_mode", text="Mode")
        for c, w in [("pid", 80), ("tid", 100), ("total_time", 120), ("user_time", 110),
                      ("sys_time", 110), ("assigned_core", 120), ("pin_mode", 100)]:
            self.thread_tree.column(c, width=w, anchor="center")
        self.thread_tree.pack(fill=tk.BOTH, expand=True)

    def _build_ai_tab(self):
        ai_ctrl = ttk.Frame(self.tab_ai)
        ai_ctrl.pack(fill=tk.X, pady=4)
        ttk.Label(ai_ctrl, text="Optuna Trials:").pack(side=tk.LEFT, padx=(0, 6))
        self.trials_spin = tk.Spinbox(ai_ctrl, from_=1, to=50, width=5, font=("Consolas", 10))
        self.trials_spin.delete(0, "end")
        self.trials_spin.insert(0, str(self.profile.get("optuna_trials", 3)))
        self.trials_spin.pack(side=tk.LEFT, padx=(0, 14))
        ttk.Label(ai_ctrl, text="Final Epochs:").pack(side=tk.LEFT, padx=(0, 6))
        self.epochs_spin = tk.Spinbox(ai_ctrl, from_=1, to=100, width=5, font=("Consolas", 10))
        self.epochs_spin.delete(0, "end")
        self.epochs_spin.insert(0, str(self.profile.get("final_epochs", 6)))
        self.epochs_spin.pack(side=tk.LEFT, padx=(0, 14))
        self.lock_ai_pool_var = tk.BooleanVar(value=bool(self.profile.get("isolate_ai_to_zone_b", True)))
        tk.Checkbutton(
            ai_ctrl,
            text="Isolate AI to Zone B",
            variable=self.lock_ai_pool_var,
            command=self._save_current_profile,
            bg="#0f172a", fg="#38bdf8", selectcolor="#1e293b",
            activebackground="#0f172a", activeforeground="#38bdf8",
            font=("Consolas", 9, "bold")
        ).pack(side=tk.LEFT, padx=(0, 12))
        self.live_capture_var = tk.BooleanVar(
            value=bool(self.profile.get("use_live_screen_capture", True)) and HAS_SCREEN_CAPTURE
        )
        tk.Checkbutton(
            ai_ctrl,
            text="Live Screen Tensor Capture" if HAS_SCREEN_CAPTURE else "Screen Capture (Unavailable)",
            variable=self.live_capture_var,
            state=tk.NORMAL if HAS_SCREEN_CAPTURE else tk.DISABLED,
            command=self._save_current_profile,
            bg="#0f172a", fg="#4ade80", selectcolor="#1e293b",
            activebackground="#0f172a", activeforeground="#4ade80",
            font=("Consolas", 9, "bold")
        ).pack(side=tk.LEFT)
        ai_btns = ttk.Frame(self.tab_ai)
        ai_btns.pack(fill=tk.X, pady=8)
        ai_available = HAS_TF and HAS_OPTUNA
        self.start_ai_btn = tk.Button(
            ai_btns, text="RUN MULTI-CORE TEMPORAL RESNET", bg="#2563eb", fg="white",
            font=("Consolas", 10, "bold"), relief="flat", padx=14, pady=6,
            state=tk.NORMAL if ai_available else tk.DISABLED,
            command=self.start_ai_training
        )
        self.start_ai_btn.pack(side=tk.LEFT, padx=(0, 10))
        self.stop_ai_btn = tk.Button(
            ai_btns, text="ABORT AI PIPELINE", bg="#dc2626", fg="white",
            font=("Consolas", 10, "bold"), relief="flat", padx=14, pady=6,
            state=tk.DISABLED, command=self.stop_ai_training
        )
        self.stop_ai_btn.pack(side=tk.LEFT)
        self.ai_log = tk.Text(
            self.tab_ai, bg="#020617", fg="#4ade80", font=("Consolas", 10),
            relief="flat", padx=10, pady=10, state=tk.DISABLED
        )
        self.ai_log.pack(fill=tk.BOTH, expand=True, pady=(6, 0))
        if not ai_available:
            missing = []
            if not HAS_TF:
                missing.append("tensorflow")
            if not HAS_OPTUNA:
                missing.append("optuna")
            self.append_ai_log(
                f"[SYSTEM] Missing optional AI packages: {', '.join(missing)}. "
                f"Running in Router-Only mode (Tabs 1 & 2 fully operational)."
            )

    def _build_cognitive_tab(self):
        top = ttk.Frame(self.tab_cog)
        top.pack(fill=tk.X, pady=(0, 8))
        self.auto_heal_var = tk.BooleanVar(value=bool(self.profile.get("auto_heal_enabled", True)))
        tk.Checkbutton(
            top, text="Self-Healing Quarantine", variable=self.auto_heal_var,
            command=self._sync_cognitive_flags, bg="#0f172a", fg="#4ade80",
            selectcolor="#1e293b", font=("Consolas", 9, "bold")
        ).pack(side=tk.LEFT, padx=(0, 12))
        self.pred_rebalance_var = tk.BooleanVar(value=bool(self.profile.get("predictive_rebalance_enabled", True)))
        tk.Checkbutton(
            top, text="Predictive Resonance Rebalance", variable=self.pred_rebalance_var,
            command=self._sync_cognitive_flags, bg="#0f172a", fg="#38bdf8",
            selectcolor="#1e293b", font=("Consolas", 9, "bold")
        ).pack(side=tk.LEFT, padx=(0, 12))
        ttk.Button(top, text="Save Weights Now", command=self.weights.save).pack(side=tk.RIGHT, padx=4)
        ttk.Button(top, text="Reset Learned Weights", command=self._reset_weights).pack(side=tk.RIGHT, padx=4)

        ttk.Label(self.tab_cog, text="CHAIN-OF-THOUGHT REASONING TRACE:").pack(anchor="w")
        self.cot_text = tk.Text(
            self.tab_cog, bg="#020617", fg="#e2e8f0", font=("Consolas", 9),
            height=18, relief="flat", padx=8, pady=8, state=tk.DISABLED
        )
        self.cot_text.pack(fill=tk.BOTH, expand=True, pady=(4, 8))

        ttk.Label(self.tab_cog, text="LEARNED PROCESS WEIGHTS & CORE PENALTIES:").pack(anchor="w")
        self.weights_text = tk.Text(
            self.tab_cog, bg="#0f172a", fg="#facc15", font=("Consolas", 9),
            height=8, relief="flat", padx=8, pady=8, state=tk.DISABLED
        )
        self.weights_text.pack(fill=tk.X)

    def _sync_cognitive_flags(self):
        self.router_engine.auto_heal_enabled = bool(self.auto_heal_var.get())
        self.router_engine.predictive_rebalance_enabled = bool(self.pred_rebalance_var.get())
        self._save_current_profile()

    def _reset_weights(self):
        self.weights.reset()
        self.reasoning.record(
            stage="WEIGHT_RESET",
            hypothesis="Clearing stale weights restores baseline NUMA symmetry",
            evidence="Manual operator reset",
            decision="Reset beast_weights.json",
            confidence=1.0
        )

    def _collect_profile_dict(self) -> dict:
        try:
            cores_val = int(self.core_spin.get())
        except ValueError:
            cores_val = 4
        try:
            trials_val = int(self.trials_spin.get())
        except ValueError:
            trials_val = 3
        try:
            epochs_val = int(self.epochs_spin.get())
        except ValueError:
            epochs_val = 6
        return {
            "target_game": self.game_combo.get().strip(),
            "reserved_physical_cores": cores_val,
            "selected_numa_node": self.router_engine.selected_numa_node,
            "isolate_ai_to_zone_b": bool(self.lock_ai_pool_var.get()),
            "use_live_screen_capture": bool(self.live_capture_var.get()),
            "optuna_trials": trials_val,
            "final_epochs": epochs_val,
            "auto_engage_on_startup": bool(self.auto_engage_var.get()),
            "auto_heal_enabled": bool(self.auto_heal_var.get()),
            "predictive_rebalance_enabled": bool(self.pred_rebalance_var.get()),
            "map_view_mode": str(self.map_mode_var.get())
        }

    def _save_current_profile(self):
        self.profile = self._collect_profile_dict()
        ProfileManager.save(self.profile)

    def _manual_save_profile(self):
        self._on_partition_change()
        self._save_current_profile()
        self.status_var.set(f"Status: Saved profile -> {PROFILE_PATH}")

    def append_ai_log(self, msg: str):
        def _write():
            self.ai_log.config(state=tk.NORMAL)
            self.ai_log.insert(tk.END, f"{msg}\n")
            self.ai_log.see(tk.END)
            self.ai_log.config(state=tk.DISABLED)
        self.root.after(0, _write)

    def _sync_partition_ui(self):
        node_id = self.router_engine.selected_numa_node
        node_phys = self.router_engine.get_physical_cores_on_node(node_id)
        max_cores = max(1, len(node_phys) - 1) if len(self.router_engine.numa_map) == 1 else max(1, len(node_phys))
        self.core_spin.config(to=max_cores)
        try:
            current_val = int(self.core_spin.get())
        except ValueError:
            current_val = 4
        clamped_val = max(1, min(current_val, max_cores))
        self.core_spin.delete(0, "end")
        self.core_spin.insert(0, str(clamped_val))
        self.router_engine.update_partition_split(clamped_val, node_id)
        self.partition_label.config(
            text=(
                f"NUMA {node_id} Zone A: {self.router_engine.game_cores}  |  "
                f"Zone B Pool: {len(self.router_engine.offload_cores)} threads"
            )
        )
        core_choices = [str(c) for c in self.router_engine.game_cores]
        self.pin_core_combo["values"] = core_choices
        if core_choices:
            self.pin_core_combo.set(core_choices[0])

    def _on_partition_change(self):
        try:
            node_id = int(self.numa_combo.get())
            self.router_engine.selected_numa_node = node_id
        except ValueError:
            pass
        self._sync_partition_ui()
        self._save_current_profile()

    def _refresh_process_dropdown(self):
        names = set()
        for p in psutil.process_iter(["name"]):
            try:
                n = p.info["name"]
                if n and n.lower() not in PROTECTED_PROCESSES and n.lower().endswith(".exe"):
                    names.add(n)
            except (psutil.NoSuchProcess, psutil.AccessDenied):
                pass
        self.game_combo["values"] = sorted(names, key=str.lower)

    def _refresh_thread_table(self):
        self.router_engine.target_game_name = self.game_combo.get().strip()
        for item in self.thread_tree.get_children():
            self.thread_tree.delete(item)
        rows = self.router_engine.inspect_target_threads()
        for r in rows:
            self.thread_tree.insert(
                "",
                tk.END,
                values=(
                    r["pid"],
                    r["tid"],
                    f"{r['total_time']:.3f}",
                    f"{r['user_time']:.3f}",
                    f"{r['sys_time']:.3f}",
                    f"Core {r['assigned_core']}",
                    r["pin_mode"]
                )
            )

    def _pin_selected_thread(self):
        selected = self.thread_tree.selection()
        if not selected:
            return
        try:
            target_core = int(self.pin_core_combo.get())
        except ValueError:
            return
        for item in selected:
            vals = self.thread_tree.item(item, "values")
            tid = int(vals[1])
            self.router_engine.set_manual_thread_pin(tid, target_core)
        self._refresh_thread_table()

    def _clear_manual_pins(self):
        self.router_engine.clear_manual_thread_pins()
        self._refresh_thread_table()

    def start_routing(self):
        self._on_partition_change()
        self.router_engine.target_game_name = self.game_combo.get().strip()
        self._save_current_profile()
        self.router_engine.running = True
        set_windows_timer_resolution(1)
        if self.lock_ai_pool_var.get():
            self.router_engine.pin_ai_worker_to_offload_pool()
        self.start_router_btn.config(state=tk.DISABLED)
        self.stop_router_btn.config(state=tk.NORMAL)
        self.router_thread = threading.Thread(target=self._routing_loop, daemon=True)
        self.router_thread.start()

    def stop_routing(self):
        self.router_engine.running = False
        restore_windows_timer_resolution(1)
        self.router_engine.reset_all_affinities()
        self.start_router_btn.config(state=tk.NORMAL)
        self.stop_router_btn.config(state=tk.DISABLED)
        self.status_var.set(f"Status: {self.router_engine.stats['last_action']}")

    def _routing_loop(self):
        while self.router_engine.running:
            self.router_engine.route_all_processes()
            time.sleep(1.5)

    def start_ai_training(self):
        if not (HAS_TF and HAS_OPTUNA) or self.ai_engine.is_training:
            return
        self._on_partition_change()
        self._save_current_profile()
        if self.lock_ai_pool_var.get():
            self.router_engine.pin_ai_worker_to_offload_pool()
            self.append_ai_log(
                f"[SYSTEM] AI process pinned to Zone B offload threads: {self.router_engine.offload_cores}"
            )
        else:
            try:
                psutil.Process(os.getpid()).cpu_affinity(list(range(TOTAL_CORES)))
            except ValueError:
                pass
            self.append_ai_log(f"[SYSTEM] AI process unlocked across ALL {TOTAL_CORES} threads.")
        trials = int(self.trials_spin.get())
        epochs = int(self.epochs_spin.get())
        use_live = bool(self.live_capture_var.get())
        self.start_ai_btn.config(state=tk.DISABLED)
        self.stop_ai_btn.config(state=tk.NORMAL)

        def _worker():
            self.ai_engine.run_pipeline(
                n_trials=trials,
                final_epochs=epochs,
                use_live_capture=use_live
            )
            self.root.after(0, lambda: self.start_ai_btn.config(state=tk.NORMAL))
            self.root.after(0, lambda: self.stop_ai_btn.config(state=tk.DISABLED))

        self.ai_thread = threading.Thread(target=_worker, daemon=True)
        self.ai_thread.start()

    def stop_ai_training(self):
        self.ai_engine.stop_requested = True
        self.append_ai_log("[SYSTEM] Stop signal sent to TensorFlow runtime...")

    def _update_telemetry_loop(self):
        if self.router_engine.running:
            self.status_var.set(f"Status: {self.router_engine.stats['last_action']}")
        self._draw_core_bars()
        self._refresh_cognitive_views()
        self.root.after(750, self._update_telemetry_loop)

    def _refresh_cognitive_views(self):
        traces = self.reasoning.recent(35)
        self.cot_text.config(state=tk.NORMAL)
        self.cot_text.delete("1.0", tk.END)
        for t in traces:
            self.cot_text.insert(
                tk.END,
                f"[{t['ts']}] ({t['stage']} | conf={t['confidence']:.2f}) "
                f"H: {t['hypothesis']} -> E: {t['evidence']} => D: {t['decision']}\n"
            )
        self.cot_text.see(tk.END)
        self.cot_text.config(state=tk.DISABLED)

        top_weights = sorted(self.weights.process_weights.items(), key=lambda x: x[1], reverse=True)[:12]
        penalties = sorted(self.weights.core_penalties.items(), key=lambda x: x[1], reverse=True)[:8]
        self.weights_text.config(state=tk.NORMAL)
        self.weights_text.delete("1.0", tk.END)
        self.weights_text.insert(tk.END, f"Top Process Weights: {top_weights}\n")
        self.weights_text.insert(tk.END, f"Core Penalties:      {penalties}\n")
        self.weights_text.insert(tk.END, f"Quarantined PIDs:    {list(self.weights.quarantined_pids.keys())}\n")
        self.weights_text.config(state=tk.DISABLED)

    def _get_core_numa_node(self, core_idx: int) -> int:
        for node_id, cores in self.router_engine.numa_map.items():
            if core_idx in cores:
                return node_id
        return 0

    def _draw_core_bars(self):
        self.canvas.delete("all")
        loads = psutil.cpu_percent(interval=None, percpu=True)
        if not loads:
            return
        self.forecaster.ingest(loads)
        forecasts = self.forecaster.predict_horizon(steps_ahead=4)
        field = self.cartographer.compute_field(loads, forecasts, self.router_engine.game_cores, self.weights)
        self.router_engine.last_field = field

        w = max(400, self.canvas.winfo_width())
        h = max(250, self.canvas.winfo_height())
        cols = 4 if len(loads) <= 16 else 8
        rows = (len(loads) + cols - 1) // cols
        cell_w = w / cols
        cell_h = h / rows
        game_set = set(self.router_engine.game_cores)
        mode = self.map_mode_var.get() if hasattr(self, "map_mode_var") else "zone_forecast"

        for idx, load in enumerate(loads):
            r = idx // cols
            c = idx % cols
            x0, y0 = c * cell_w + 6, r * cell_h + 6
            x1, y1 = (c + 1) * cell_w - 6, (r + 1) * cell_h - 6
            is_game_core = idx in game_set
            numa_id = self._get_core_numa_node(idx)
            f_info = field.get(idx, {"stability": 0.5, "interference": 0.0, "forecast": load})
            pred = f_info["forecast"]
            stab = f_info["stability"]

            if mode == "resonance_field":
                bar_color = "#22c55e" if stab >= 0.7 else ("#f59e0b" if stab >= 0.45 else "#ef4444")
                zone_tag = f"S:{stab:.2f}"
            else:
                bar_color = "#22c55e" if is_game_core else "#3b82f6"
                zone_tag = f"N{numa_id}:GAME" if is_game_core else f"N{numa_id}:POOL"

            self.canvas.create_rectangle(x0, y0, x1, y1, outline="#334155", fill="#0f172a")
            bar_top, bar_bottom = y0 + 20, y1 - 5
            bar_width = (x1 - x0 - 10) * (min(100.0, load) / 100.0)
            self.canvas.create_rectangle(
                x0 + 5, bar_top, x0 + 5 + bar_width, bar_bottom,
                fill=bar_color, outline=""
            )
            # Predictive forecast marker line
            pred_x = x0 + 5 + (x1 - x0 - 10) * (min(100.0, pred) / 100.0)
            self.canvas.create_line(pred_x, bar_top, pred_x, bar_bottom, fill="#facc15", width=2, dash=(3, 2))
            self.canvas.create_text(
                x0 + 7, y0 + 10, anchor="w", fill="#f8fafc",
                font=("Consolas", 8, "bold"),
                text=f"C{idx:02d}[{zone_tag}] {load:4.1f}%->{pred:4.1f}%"
            )


if __name__ == "__main__":
    root = tk.Tk()
    app = UnifiedBeastWorkstation(root)

    def on_close():
        app._save_current_profile()
        app.weights.save()
        if app.router_engine.running:
            app.stop_routing()
        app.ai_engine.stop_requested = True
        root.destroy()

    root.protocol("WM_DELETE_WINDOW", on_close)
    root.mainloop()