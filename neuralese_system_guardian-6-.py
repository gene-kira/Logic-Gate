import argparse
import hashlib
import ipaddress
import json
import math
import os
import re
import socket
import subprocess
import sys
import tempfile
import threading
import time
from collections import defaultdict, deque
from dataclasses import asdict, dataclass, field
from typing import Any, Deque, Dict, List, Optional, Set, Tuple

try:
    import psutil
    HAS_PSUTIL = True
except ImportError:
    HAS_PSUTIL = False

try:
    from pynput import keyboard as pynput_keyboard
    from pynput import mouse as pynput_mouse
    HAS_PYNPUT = True
except ImportError:
    HAS_PYNPUT = False

try:
    import tkinter as tk
    from tkinter import filedialog, messagebox, ttk
    HAS_TK = True
except ImportError:
    HAS_TK = False


# ==============================================================================
# CONFIGURATION & PORTABLE DEFAULT DIRECTORY RESOLVER
# ==============================================================================

DEFAULT_UDP_HOST = "127.0.0.1"
DEFAULT_UDP_PORT = 9944
DEFAULT_TCP_HOST = "127.0.0.1"
DEFAULT_TCP_PORT = 9945

GUARDIAN_ID = "SYS-GUARDIAN"
GUARDIAN_ROLE = "Host Security & Resource Sentinel"
GUARDIAN_COLOR = "#f43f5e"


def get_program_dir() -> str:
    """Returns the folder where this script (or frozen executable) resides."""
    if getattr(sys, "frozen", False):
        return os.path.dirname(os.path.abspath(sys.executable))
    return os.path.dirname(os.path.abspath(__file__))


def is_dir_writable(path: str) -> bool:
    try:
        os.makedirs(path, exist_ok=True)
        probe = os.path.join(path, f".write_probe_{os.getpid()}.tmp")
        with open(probe, "w", encoding="utf-8") as f:
            f.write("ok")
        os.remove(probe)
        return True
    except OSError:
        return False


def resolve_bus_dir(requested_dir: Optional[str]) -> str:
    """
    Defaults to the folder where the program is running.
    If the user manually specified a folder, uses that; if a folder isn't writable,
    falls back cleanly to ~/NeuraleseData so SQLite and settings never fail.
    """
    candidate = os.path.abspath(requested_dir) if requested_dir else get_program_dir()
    if is_dir_writable(candidate):
        return candidate
    fallback = os.path.join(os.path.expanduser("~"), "NeuraleseData")
    if is_dir_writable(fallback):
        print(f"[{GUARDIAN_ID}] Directory '{candidate}' is not writable; using fallback: {fallback}")
        return fallback
    return tempfile.gettempdir()


SUSPICIOUS_CMD_PATTERNS = [
    re.compile(r"powershell.*-enc", re.IGNORECASE),
    re.compile(r"cmd\.exe\s*/c\s*(certutil|bitsadmin|curl|wget)", re.IGNORECASE),
    re.compile(r"nc(\.exe)?\s+-e", re.IGNORECASE),
    re.compile(r"xmrig|stratum\+tcp", re.IGNORECASE),
    re.compile(r"\bnmap(\.exe)?\b.*(-sS|-sV|-sC|-O|-A|--script)", re.IGNORECASE),
    re.compile(r"\bsqlmap(\.py)?\b.*(-u\b|--dbs|--tables|--dump|--os-shell)", re.IGNORECASE),
    re.compile(r"\b(msfconsole|msfvenom)\b", re.IGNORECASE),
    re.compile(r"\bnikto(\.pl)?\b.*(-h\b|-host\b)", re.IGNORECASE),
    re.compile(r"\b(gobuster|ffuf|feroxbuster|dirb)\b", re.IGNORECASE),
    re.compile(r"\bhydra(\.exe)?\b.*(-l\b|-L\b|-p\b|-P\b)", re.IGNORECASE),
    re.compile(r"\b(responder(\.py)?|impacket-|netexec|crackmapexec)\b", re.IGNORECASE),
    re.compile(r"\b(hashcat(\.exe)?|john)\b.*(-m\b|--wordlist|--rules)", re.IGNORECASE),
]

REMOTE_CONTROL_PORTS = {
    22: "SSH",
    23: "Telnet",
    3389: "RDP",
    5900: "VNC",
    5985: "WinRM-HTTP",
    5986: "WinRM-HTTPS",
}

DEFAULT_PROTECTED_PORTS: Set[int] = {
    22,
    80,
    443,
    3389,
    DEFAULT_UDP_PORT,
    DEFAULT_TCP_PORT,
}

DEFAULT_TRUSTED_UPDATE_PATHS: List[str] = [
    r"C:\Windows\SoftwareDistribution",
    r"C:\Windows\WinSxS",
    r"C:\Windows\System32\catroot2",
    r"C:\Program Files",
    r"C:\Program Files (x86)",
    "/var/cache/apt",
    "/var/lib/dpkg",
    "/var/cache/dnf",
    "/usr/lib",
]


# ==============================================================================
# PREDICTIVE FORECASTING, CHAIN-OF-THOUGHT & LEARNING WEIGHT ENGINE
# ==============================================================================

@dataclass
class ReasoningStep:
    stage: str
    detail: str
    score: float = 0.5


@dataclass
class ReasoningTrace:
    timestamp: float
    tick: int
    verdict: str
    confidence: float
    resonance_score: float
    steps: List[ReasoningStep] = field(default_factory=list)
    recommended_cmd: Optional[str] = None
    counterfactual_note: str = ""

    def to_dict(self) -> dict:
        return {
            "timestamp": self.timestamp,
            "tick": self.tick,
            "verdict": self.verdict,
            "confidence": round(self.confidence, 4),
            "resonance_score": round(self.resonance_score, 4),
            "recommended_cmd": self.recommended_cmd,
            "counterfactual_note": self.counterfactual_note,
            "steps": [asdict(s) for s in self.steps],
        }


class MetricForecaster:
    """Computes rolling trend slopes and projected values over a lookahead horizon."""

    def __init__(self, window_size: int = 30):
        self.samples: Deque[Tuple[float, float]] = deque(maxlen=window_size)

    def add(self, ts: float, value: float):
        self.samples.append((ts, float(value)))

    def slope_per_sec(self) -> float:
        n = len(self.samples)
        if n < 2:
            return 0.0
        t0 = self.samples[0][0]
        xs = [t - t0 for t, _ in self.samples]
        ys = [v for _, v in self.samples]
        mean_x = sum(xs) / n
        mean_y = sum(ys) / n
        denom = sum((x - mean_x) ** 2 for x in xs)
        if denom <= 1e-9:
            return 0.0
        numer = sum((x - mean_x) * (y - mean_y) for x, y in zip(xs, ys))
        return numer / denom

    def project(self, horizon_sec: float) -> Tuple[float, float]:
        """Returns (projected_value, slope_per_sec)."""
        if not self.samples:
            return 0.0, 0.0
        latest = self.samples[-1][1]
        slope = self.slope_per_sec()
        return latest + slope * max(0.0, horizon_sec), slope

    def seconds_to_threshold(self, threshold: float) -> Optional[float]:
        if not self.samples or threshold <= 0:
            return None
        latest = self.samples[-1][1]
        if latest >= threshold:
            return 0.0
        slope = self.slope_per_sec()
        if slope <= 1e-6:
            return None
        eta = (threshold - latest) / slope
        return eta if eta >= 0 else None


class HomeostaticReasoner:
    """
    Maintains adaptive learning weights for signal channels and mitigation actions,
    tracks counterfactual post-mitigation outcomes, and builds structured CoT traces.
    """

    def __init__(self, state_path: Optional[str] = None, persist: bool = True, learning_rate: float = 0.18):
        self.state_path = state_path
        self.persist = persist
        self.lr = learning_rate

        self.signal_weights: Dict[str, float] = {
            "process_anomaly": 1.35,
            "crash_growth": 1.30,
            "db_bloat": 1.15,
            "brain_integrity": 1.40,
            "resource_spike": 1.10,
            "predictive_drift": 0.95,
            "port_scan": 1.45,
            "remote_control": 1.50,
            "unused_port": 1.10,
            "unauthorized_file": 1.45,
        }
        self.action_weights: Dict[str, float] = {
            "@CMD:PRUNE_NOW": 1.0,
            "@CMD:DREAM_NOW": 1.0,
            "@CMD:SNAPSHOT_BRAIN": 1.0,
            "FIREWALL_BLOCK_IP": 1.25,
            "FIREWALL_BLOCK_PORT": 1.10,
            "QUARANTINE_FILE": 1.20,
        }
        self.pending_evaluations: List[dict] = []
        self.total_updates: int = 0
        self.cumulative_regret: float = 0.0

        if self.persist and self.state_path:
            self.load()

    def load(self):
        if not self.state_path or not os.path.exists(self.state_path):
            return
        try:
            with open(self.state_path, "r", encoding="utf-8") as f:
                data = json.load(f)
            for k, v in data.get("signal_weights", {}).items():
                if isinstance(v, (int, float)):
                    self.signal_weights[k] = max(0.25, min(3.0, float(v)))
            for k, v in data.get("action_weights", {}).items():
                if isinstance(v, (int, float)):
                    self.action_weights[k] = max(0.25, min(3.0, float(v)))
            self.total_updates = int(data.get("total_updates", 0))
            self.cumulative_regret = float(data.get("cumulative_regret", 0.0))
        except Exception:
            pass

    def save(self):
        if not self.persist or not self.state_path:
            return
        try:
            parent = os.path.dirname(os.path.abspath(self.state_path))
            if parent:
                os.makedirs(parent, exist_ok=True)
            tmp_path = f"{self.state_path}.tmp"
            payload = {
                "signal_weights": self.signal_weights,
                "action_weights": self.action_weights,
                "total_updates": self.total_updates,
                "cumulative_regret": round(self.cumulative_regret, 4),
            }
            with open(tmp_path, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
            os.replace(tmp_path, self.state_path)
        except OSError:
            pass

    def register_mitigation(self, action_cmd: str, signal_key: str, cpu: float, ram: float, db_mb: float, slope_cpu: float):
        self.pending_evaluations.append({
            "action": action_cmd,
            "signal": signal_key,
            "ts": time.time(),
            "cpu_0": cpu,
            "ram_0": ram,
            "db_0": db_mb,
            "slope_cpu_0": slope_cpu,
        })

    def evaluate_pending(self, cpu: float, ram: float, db_mb: float) -> Optional[str]:
        now = time.time()
        remaining = []
        notes: List[str] = []

        for item in self.pending_evaluations:
            elapsed = now - item["ts"]
            if elapsed < 9.0:
                remaining.append(item)
                continue

            counterfactual_cpu = min(100.0, item["cpu_0"] + item["slope_cpu_0"] * elapsed)
            actual_delta_cpu = cpu - item["cpu_0"]
            avoided_spike = max(0.0, counterfactual_cpu - cpu)

            db_improved = db_mb <= item["db_0"] + 0.05
            ram_improved = ram <= item["ram_0"] + 1.0
            cpu_improved = actual_delta_cpu <= 0.5 or avoided_spike >= 2.0

            action = item["action"]
            signal = item["signal"]

            if action == "@CMD:PRUNE_NOW":
                reward = 1.0 if (db_improved or cpu_improved) else -0.4
            elif action == "@CMD:DREAM_NOW":
                reward = 1.0 if (cpu_improved or ram_improved) else -0.3
            elif action in ("FIREWALL_BLOCK_IP", "FIREWALL_BLOCK_PORT", "QUARANTINE_FILE"):
                reward = 1.0 if cpu_improved else 0.5
            else:
                reward = 0.8 if ram_improved else -0.2

            factor = math.exp(self.lr * reward)
            cur_act_w = self.action_weights.get(action, 1.0)
            self.action_weights[action] = max(0.25, min(3.0, round(cur_act_w * factor, 4)))

            cur_sig_w = self.signal_weights.get(signal, 1.0)
            sig_factor = math.exp(self.lr * 0.5 * reward)
            self.signal_weights[signal] = max(0.25, min(3.0, round(cur_sig_w * sig_factor, 4)))

            regret = max(0.0, 1.0 - reward)
            self.cumulative_regret += regret
            self.total_updates += 1

            notes.append(
                f"{action} after {elapsed:.1f}s: cf_cpu={counterfactual_cpu:.1f}% vs actual_cpu={cpu:.1f}% "
                f"(reward={reward:+.2f}, w_act={self.action_weights[action]:.2f})"
            )

        self.pending_evaluations = remaining
        if notes:
            self.save()
            return " | ".join(notes)
        return None

    def select_best_action(self, candidates: List[str]) -> str:
        if not candidates:
            return "@CMD:PRUNE_NOW"
        return max(candidates, key=lambda cmd: self.action_weights.get(cmd, 1.0))

    def build_trace(
        self,
        tick: int,
        verdict: str,
        steps: List[ReasoningStep],
        signal_key: str = "resource_spike",
        recommended_cmd: Optional[str] = None,
        counterfactual_note: str = "",
    ) -> ReasoningTrace:
        sig_w = self.signal_weights.get(signal_key, 1.0)
        avg_step = sum(max(0.0, min(1.0, s.score)) for s in steps) / max(1, len(steps))
        confidence = max(0.05, min(0.99, avg_step * min(1.35, max(0.65, sig_w))))
        resonance = max(
            0.0,
            min(1.0, 0.6 * confidence + 0.4 * min(1.0, self.action_weights.get(recommended_cmd or "", 1.0) / 1.5)),
        )
        return ReasoningTrace(
            timestamp=time.time(),
            tick=tick,
            verdict=verdict,
            confidence=confidence,
            resonance_score=resonance,
            steps=steps,
            recommended_cmd=recommended_cmd,
            counterfactual_note=counterfactual_note,
        )


# ==============================================================================
# USER INPUT / PRESENCE & UNAUTHORIZED FILE ADDITION GUARD
# ==============================================================================

class LocalPresenceTracker:
    """Tracks recent keyboard/mouse input when pynput is installed."""

    def __init__(self, idle_window_sec: float = 25.0):
        self.idle_window_sec = max(1.0, idle_window_sec)
        self.last_input_ts: float = time.time()
        self._kb_listener = None
        self._mouse_listener = None

        if HAS_PYNPUT:
            try:
                self._kb_listener = pynput_keyboard.Listener(on_press=self._on_any_input)
                self._mouse_listener = pynput_mouse.Listener(
                    on_move=self._on_any_input,
                    on_click=self._on_any_input,
                    on_scroll=self._on_any_input,
                )
                self._kb_listener.start()
                self._mouse_listener.start()
            except Exception:
                self._kb_listener = None
                self._mouse_listener = None

    def _on_any_input(self, *args, **kwargs):
        self.last_input_ts = time.time()

    def stop(self):
        for listener in (self._kb_listener, self._mouse_listener):
            if listener is not None:
                try:
                    listener.stop()
                except Exception:
                    pass

    def has_recent_user_activity(self) -> Tuple[bool, str]:
        elapsed = time.time() - self.last_input_ts
        if self._kb_listener is not None or self._mouse_listener is not None:
            if elapsed <= self.idle_window_sec:
                return True, f"Keyboard/mouse input {elapsed:.1f}s ago"
            return False, f"No keyboard/mouse input for {elapsed:.1f}s (window {self.idle_window_sec:.0f}s)"
        return True, "Input listener unavailable (pynput not installed); assuming local session"


class FileIntegrityGuard:
    """Watches specified directories for new or modified files outside trusted update paths."""

    def __init__(
        self,
        watch_dirs: List[str],
        trusted_update_paths: Optional[List[str]] = None,
        presence: Optional[LocalPresenceTracker] = None,
        quarantine_dir: Optional[str] = None,
        hold_file_alerts: bool = False,
        interactive_prompt: bool = True,
        hold_queue_path: Optional[str] = None,
        allowlist_path: Optional[str] = None,
        dry_run: bool = False,
    ):
        self.watch_dirs = [os.path.abspath(d) for d in watch_dirs if d]
        self.trusted_paths = [
            os.path.normcase(os.path.abspath(p))
            for p in (trusted_update_paths or DEFAULT_TRUSTED_UPDATE_PATHS)
        ]
        self.presence = presence or LocalPresenceTracker()
        self.quarantine_dir = os.path.abspath(quarantine_dir) if quarantine_dir else None
        self.hold_file_alerts = hold_file_alerts
        self.interactive_prompt = interactive_prompt
        self.hold_queue_path = hold_queue_path
        self.allowlist_path = allowlist_path
        self.dry_run = dry_run

        self.allowed_file_prefixes: Set[str] = set()
        self.hold_queue: List[dict] = []
        self._load_state()

        self.known_files: Dict[str, Tuple[float, int]] = {}
        self._scan_snapshot(initial=True)

    def _load_state(self):
        if self.allowlist_path and os.path.exists(self.allowlist_path):
            try:
                with open(self.allowlist_path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                for p in data.get("allow_file_paths", []):
                    if isinstance(p, str) and p.strip():
                        self.allowed_file_prefixes.add(os.path.normcase(os.path.abspath(p.strip())))
            except Exception:
                pass

        if self.hold_queue_path and os.path.exists(self.hold_queue_path):
            try:
                with open(self.hold_queue_path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, list):
                    self.hold_queue = data
            except Exception:
                pass

    def _save_state(self):
        if self.allowlist_path:
            try:
                parent = os.path.dirname(os.path.abspath(self.allowlist_path))
                if parent:
                    os.makedirs(parent, exist_ok=True)
                existing = {}
                if os.path.exists(self.allowlist_path):
                    with open(self.allowlist_path, "r", encoding="utf-8") as f:
                        existing = json.load(f)
                existing["allow_file_paths"] = sorted(self.allowed_file_prefixes)
                tmp_path = f"{self.allowlist_path}.tmp"
                with open(tmp_path, "w", encoding="utf-8") as f:
                    json.dump(existing, f, indent=2)
                os.replace(tmp_path, self.allowlist_path)
            except OSError:
                pass

        if self.hold_queue_path:
            try:
                parent = os.path.dirname(os.path.abspath(self.hold_queue_path))
                if parent:
                    os.makedirs(parent, exist_ok=True)
                tmp_path = f"{self.hold_queue_path}.tmp"
                with open(tmp_path, "w", encoding="utf-8") as f:
                    json.dump(self.hold_queue, f, indent=2)
                os.replace(tmp_path, self.hold_queue_path)
            except OSError:
                pass

    def _is_trusted_update_or_allowed(self, file_path: str) -> bool:
        norm = os.path.normcase(os.path.abspath(file_path))
        for prefix in self.trusted_paths:
            try:
                if os.path.commonpath([norm, prefix]) == prefix:
                    return True
            except ValueError:
                continue
        for allowed in self.allowed_file_prefixes:
            if norm == allowed:
                return True
        return False

    def _quarantine_file(self, file_path: str) -> str:
        if self.dry_run:
            return f"DRY_RUN: would quarantine {file_path}"
        if not self.quarantine_dir:
            return "NO_QUARANTINE_DIR_CONFIGURED"
        try:
            os.makedirs(self.quarantine_dir, exist_ok=True)
            base = os.path.basename(file_path)
            dest = os.path.join(self.quarantine_dir, f"{int(time.time())}_{base}")
            os.replace(file_path, dest)
            return f"QUARANTINED_TO ({dest})"
        except Exception as exc:
            return f"QUARANTINE_ERROR: {exc}"

    def _scan_snapshot(self, initial: bool = False) -> List[dict]:
        events: List[dict] = []
        seen_now: Set[str] = set()

        for root_dir in self.watch_dirs:
            if not os.path.exists(root_dir):
                continue
            for dirpath, dirnames, filenames in os.walk(root_dir):
                dirnames[:] = [
                    d for d in dirnames
                    if os.path.normcase(os.path.join(dirpath, d)) != os.path.normcase(self.quarantine_dir or "")
                ]
                for fname in filenames:
                    if (
                        fname.startswith("neuralese_guardian_")
                        or fname.startswith("neuralese_hold_")
                        or fname.startswith("neuralese_allowlist")
                        or fname.startswith(".write_probe_")
                    ):
                        continue
                    fpath = os.path.join(dirpath, fname)
                    seen_now.add(fpath)
                    try:
                        st = os.stat(fpath)
                    except OSError:
                        continue
                    sig = (st.st_mtime, st.st_size)
                    prev = self.known_files.get(fpath)
                    self.known_files[fpath] = sig

                    if initial:
                        continue

                    if prev is None:
                        events.append({"kind": "created", "path": fpath, "size": st.st_size})
                    elif sig != prev:
                        events.append({"kind": "modified", "path": fpath, "size": st.st_size})

        for old_path in list(self.known_files.keys()):
            if old_path not in seen_now:
                del self.known_files[old_path]

        return events

    def inspect_changes(self) -> List[dict]:
        raw_events = self._scan_snapshot(initial=False)
        if not raw_events:
            return []

        has_input, input_note = self.presence.has_recent_user_activity()
        alerts: List[dict] = []

        for ev in raw_events:
            fpath = ev["path"]
            if self._is_trusted_update_or_allowed(fpath):
                continue

            if has_input and not self.hold_file_alerts:
                continue

            status = "ALERT_ONLY"
            if self.hold_file_alerts:
                hold_entry = {
                    "id": f"file-{int(time.time()*1000)}-{len(self.hold_queue)}",
                    "timestamp": time.time(),
                    "target_type": "file",
                    "target": fpath,
                    "path": fpath,
                    "event": ev["kind"],
                    "input_note": input_note,
                    "status": "HOLD",
                }
                self.hold_queue.append(hold_entry)
                self._save_state()

                if self.interactive_prompt and sys.stdin and sys.stdin.isatty():
                    print(f"\n[HOLD LIST] File {ev['kind']} without recent local input: {fpath}")
                    print(f"  Presence : {input_note}")
                    while True:
                        try:
                            ans = input("  Quarantine this file? (y/yes to quarantine, n/no to allow & remember): ").strip().lower()
                        except EOFError:
                            status = "HELD_FOR_REVIEW"
                            break
                        if ans in ("y", "yes"):
                            hold_entry["status"] = "QUARANTINED"
                            self._save_state()
                            status = self._quarantine_file(fpath)
                            break
                        if ans in ("n", "no"):
                            hold_entry["status"] = "ALLOWED"
                            self.allowed_file_prefixes.add(os.path.normcase(os.path.abspath(fpath)))
                            self._save_state()
                            status = "FILE_ALLOWED_AND_SAVED"
                            break
                        print("  Please answer 'y'/'yes' or 'n'/'no'.")
                else:
                    status = "HELD_FOR_REVIEW"

            alerts.append({
                "kind": "unauthorized_file",
                "path": fpath,
                "event": ev["kind"],
                "input_note": input_note,
                "action_status": status,
                "summary": f"File {ev['kind']} at {fpath} ({input_note}) -> {status}",
            })

        return alerts


# ==============================================================================
# NETWORK SCAN & REMOTE ACCESS DETECTOR + HOLD QUEUE + PORT/IP ENFORCER
# ==============================================================================

class NetworkDefenseEngine:
    """
    Detects multi-port scan sweeps, repeated bursts from opaque/anonymized sources,
    inbound remote-control sessions, and idle/unused listening ports, with a hold/approval
    queue, explicit allow/disallow lists, gaming/dynamic-port tolerance, and optional OS firewall blocking.
    """

    def __init__(
        self,
        scan_port_threshold: int = 6,
        scan_window_sec: float = 20.0,
        enable_firewall_block: bool = False,
        dry_run: bool = False,
        allow_ips: Optional[Set[str]] = None,
        disallow_ips: Optional[Set[str]] = None,
        block_cooldown_sec: float = 300.0,
        gaming_mode: bool = False,
        interactive_prompt: bool = True,
        hold_queue_path: Optional[str] = None,
        allowlist_path: Optional[str] = None,
        settings_path: Optional[str] = None,
        close_unused_ports: bool = False,
        port_idle_sec: float = 120.0,
        protected_ports: Optional[Set[int]] = None,
    ):
        self.gaming_mode = gaming_mode
        self._base_scan_threshold = scan_port_threshold
        self.scan_port_threshold = max(2, max(scan_port_threshold, 16) if gaming_mode else scan_port_threshold)
        self.scan_window_sec = max(2.0, scan_window_sec)
        self.enable_firewall_block = enable_firewall_block
        self.dry_run = dry_run
        self.allow_ips: Set[str] = set(allow_ips or {"127.0.0.1", "::1"})
        self.disallow_ips: Set[str] = set(disallow_ips or set())
        self.block_cooldown_sec = max(10.0, block_cooldown_sec)
        self.interactive_prompt = interactive_prompt
        self.hold_queue_path = hold_queue_path
        self.allowlist_path = allowlist_path
        self.settings_path = settings_path
        self.close_unused_ports = close_unused_ports
        self.port_idle_sec = max(15.0, port_idle_sec)
        self.protected_ports: Set[int] = set(protected_ports or DEFAULT_PROTECTED_PORTS)
        self.allowed_ports: Set[int] = set()
        self.disallowed_ports: Set[int] = set()

        self.ip_events: Dict[str, Deque[Tuple[float, int, str]]] = defaultdict(lambda: deque(maxlen=250))
        self.blocked_ips: Dict[str, float] = {}
        self.blocked_ports: Dict[int, float] = {}
        self.seen_remote_sessions: Set[Tuple[str, int]] = set()
        self.port_last_active: Dict[int, float] = {}
        self.active_peers_snapshot: List[dict] = []
        self.hold_queue: List[dict] = []

        self._load_allowlist()
        self.load_settings()
        self._load_hold_queue()

    def set_storage_dir(self, base_dir: str):
        """Updates storage file paths when switching data directory at runtime."""
        abs_dir = os.path.abspath(base_dir)
        self.hold_queue_path = os.path.join(abs_dir, "neuralese_hold_queue.json")
        self.allowlist_path = os.path.join(abs_dir, "neuralese_allowlist.json")
        self.settings_path = os.path.join(abs_dir, "neuralese_guardian_settings.json")
        self.save_settings()

    def _load_allowlist(self):
        if not self.allowlist_path or not os.path.exists(self.allowlist_path):
            return
        try:
            with open(self.allowlist_path, "r", encoding="utf-8") as f:
                data = json.load(f)
            for ip_str in data.get("allow_ips", []):
                if isinstance(ip_str, str) and ip_str.strip():
                    self.allow_ips.add(ip_str.strip())
            for p in data.get("allow_ports", []):
                if isinstance(p, int) and 1 <= p <= 65535:
                    self.allowed_ports.add(p)
        except Exception:
            pass

    def _save_allowlist(self):
        if not self.allowlist_path:
            return
        try:
            parent = os.path.dirname(os.path.abspath(self.allowlist_path))
            if parent:
                os.makedirs(parent, exist_ok=True)
            existing = {}
            if os.path.exists(self.allowlist_path):
                try:
                    with open(self.allowlist_path, "r", encoding="utf-8") as f:
                        existing = json.load(f)
                except Exception:
                    existing = {}
            existing["allow_ips"] = sorted(self.allow_ips)
            existing["disallow_ips"] = sorted(self.disallow_ips)
            existing["allow_ports"] = sorted(self.allowed_ports)
            existing["disallow_ports"] = sorted(self.disallowed_ports)
            tmp_path = f"{self.allowlist_path}.tmp"
            with open(tmp_path, "w", encoding="utf-8") as f:
                json.dump(existing, f, indent=2)
            os.replace(tmp_path, self.allowlist_path)
        except OSError:
            pass

    def save_settings(self, extra_config: Optional[Dict[str, Any]] = None) -> str:
        """Persists allow/disallow lists and active defense settings to disk."""
        self._save_allowlist()
        self._save_hold_queue()
        if not self.settings_path:
            return "SAVED_IN_MEMORY"
        try:
            parent = os.path.dirname(os.path.abspath(self.settings_path))
            if parent:
                os.makedirs(parent, exist_ok=True)
            payload = {
                "allow_ips": sorted(self.allow_ips),
                "disallow_ips": sorted(self.disallow_ips),
                "allow_ports": sorted(self.allowed_ports),
                "disallow_ports": sorted(self.disallowed_ports),
                "protected_ports": sorted(self.protected_ports),
                "gaming_mode": self.gaming_mode,
                "enable_firewall_block": self.enable_firewall_block,
                "close_unused_ports": self.close_unused_ports,
                "scan_port_threshold": self._base_scan_threshold,
                "scan_window_sec": self.scan_window_sec,
                "port_idle_sec": self.port_idle_sec,
            }
            if extra_config:
                payload.update(extra_config)
            tmp_path = f"{self.settings_path}.tmp"
            with open(tmp_path, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
            os.replace(tmp_path, self.settings_path)
            return f"SAVED ({self.settings_path})"
        except OSError as exc:
            return f"SAVE_ERROR ({exc})"

    def load_settings(self):
        if not self.settings_path or not os.path.exists(self.settings_path):
            return
        try:
            with open(self.settings_path, "r", encoding="utf-8") as f:
                data = json.load(f)
            for ip_str in data.get("allow_ips", []):
                if isinstance(ip_str, str) and ip_str.strip():
                    self.allow_ips.add(ip_str.strip())
            for ip_str in data.get("disallow_ips", []):
                if isinstance(ip_str, str) and ip_str.strip():
                    self.disallow_ips.add(ip_str.strip())
            for p in data.get("allow_ports", []):
                if isinstance(p, int) and 1 <= p <= 65535:
                    self.allowed_ports.add(p)
            for p in data.get("disallow_ports", []):
                if isinstance(p, int) and 1 <= p <= 65535:
                    self.disallowed_ports.add(p)
            if "gaming_mode" in data:
                self.gaming_mode = bool(data["gaming_mode"])
                self.scan_port_threshold = max(
                    2, max(self._base_scan_threshold, 16) if self.gaming_mode else self._base_scan_threshold
                )
            if "enable_firewall_block" in data:
                self.enable_firewall_block = bool(data["enable_firewall_block"])
            if "close_unused_ports" in data:
                self.close_unused_ports = bool(data["close_unused_ports"])
        except Exception:
            pass

    def _load_hold_queue(self):
        if not self.hold_queue_path or not os.path.exists(self.hold_queue_path):
            return
        try:
            with open(self.hold_queue_path, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, list):
                self.hold_queue = data
        except Exception:
            pass

    def _save_hold_queue(self):
        if not self.hold_queue_path:
            return
        try:
            parent = os.path.dirname(os.path.abspath(self.hold_queue_path))
            if parent:
                os.makedirs(parent, exist_ok=True)
            tmp_path = f"{self.hold_queue_path}.tmp"
            with open(tmp_path, "w", encoding="utf-8") as f:
                json.dump(self.hold_queue, f, indent=2)
            os.replace(tmp_path, self.hold_queue_path)
        except OSError:
            pass

    @staticmethod
    def _is_safe_ip(ip_str: str) -> bool:
        try:
            addr = ipaddress.ip_address(ip_str)
            return addr.is_loopback or addr.is_unspecified or addr.is_multicast
        except ValueError:
            return True

    def _is_allowlisted(self, ip_str: str) -> bool:
        if ip_str in self.allow_ips:
            return True
        try:
            addr = ipaddress.ip_address(ip_str)
            for entry in self.allow_ips:
                if "/" in entry:
                    try:
                        if addr in ipaddress.ip_network(entry, strict=False):
                            return True
                    except ValueError:
                        continue
        except ValueError:
            pass
        return False

    @staticmethod
    def _origin_obfuscation_note(ip_str: str) -> str:
        try:
            addr = ipaddress.ip_address(ip_str)
            if addr.is_private:
                return "Private/LAN address (direct origin may be masked behind NAT/VPN/proxy)"
            if addr.is_reserved or addr.is_link_local:
                return "Reserved/link-local address (anomalous or spoofed source metadata)"
            return "Public/routable IP (true origin or proxy/Tor/VPN exit may be obscured)"
        except ValueError:
            return "Unparseable source address"

    def _execute_firewall_block(self, ip_str: str, reason: str) -> str:
        if self._is_safe_ip(ip_str) or self._is_allowlisted(ip_str):
            return f"SKIPPED_SAFE_OR_ALLOWED_IP ({ip_str})"

        self.disallow_ips.add(ip_str)
        now = time.time()
        last_blk = self.blocked_ips.get(ip_str, 0.0)
        if now - last_blk < self.block_cooldown_sec:
            self.save_settings()
            return f"DISALLOWED_AND_COOLDOWN ({ip_str})"

        if self.dry_run or not self.enable_firewall_block:
            self.blocked_ips[ip_str] = now
            self.save_settings()
            mode = "DRY_RUN" if self.dry_run else "OBSERVE_ONLY_NO_FIREWALL_FLAG"
            return f"{mode}: disallowed/would block {ip_str} ({reason})"

        try:
            if os.name == "nt":
                rule_name = f"NeuraleseGuardianBlock_{ip_str.replace(':', '_')}"
                cmd = [
                    "netsh", "advfirewall", "firewall", "add", "rule",
                    f"name={rule_name}", "dir=in", "action=block", f"remoteip={ip_str}",
                ]
                subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=5)
            else:
                res = subprocess.run(
                    ["iptables", "-C", "INPUT", "-s", ip_str, "-j", "DROP"],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                    timeout=3,
                )
                if res.returncode != 0:
                    subprocess.run(
                        ["iptables", "-I", "INPUT", "-s", ip_str, "-j", "DROP"],
                        check=True,
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                        timeout=5,
                    )
            self.blocked_ips[ip_str] = now
            self.save_settings()
            return f"FIREWALL_BLOCKED ({ip_str})"
        except Exception as exc:
            self.save_settings()
            return f"FIREWALL_ERROR ({ip_str}): {exc}"

    def _execute_port_block(self, port: int, reason: str) -> str:
        if port in self.protected_ports or port in self.allowed_ports:
            return f"SKIPPED_PROTECTED_OR_ALLOWED_PORT ({port})"

        self.disallowed_ports.add(port)
        now = time.time()
        last_blk = self.blocked_ports.get(port, 0.0)
        if now - last_blk < self.block_cooldown_sec:
            self.save_settings()
            return f"DISALLOWED_AND_COOLDOWN (port {port})"

        if self.dry_run or not self.enable_firewall_block:
            self.blocked_ports[port] = now
            self.save_settings()
            mode = "DRY_RUN" if self.dry_run else "OBSERVE_ONLY_NO_FIREWALL_FLAG"
            return f"{mode}: disallowed/would block port {port} ({reason})"

        try:
            if os.name == "nt":
                rule_name = f"NeuraleseGuardianBlockPort_{port}"
                cmd = [
                    "netsh", "advfirewall", "firewall", "add", "rule",
                    f"name={rule_name}", "dir=in", "action=block", "protocol=TCP", f"localport={port}",
                ]
                subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=5)
            else:
                res = subprocess.run(
                    ["iptables", "-C", "INPUT", "-p", "tcp", "--dport", str(port), "-j", "DROP"],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                    timeout=3,
                )
                if res.returncode != 0:
                    subprocess.run(
                        ["iptables", "-I", "INPUT", "-p", "tcp", "--dport", str(port), "-j", "DROP"],
                        check=True,
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                        timeout=5,
                    )
            self.blocked_ports[port] = now
            self.save_settings()
            return f"FIREWALL_PORT_BLOCKED ({port})"
        except Exception as exc:
            self.save_settings()
            return f"FIREWALL_PORT_ERROR ({port}): {exc}"

    def resolve_hold_item(self, hold_id: str, allow: bool) -> str:
        for item in self.hold_queue:
            if item.get("id") == hold_id:
                ttype = item.get("target_type")
                if allow:
                    item["status"] = "ALLOWED"
                    if ttype == "ip" and item.get("ip"):
                        self.allow_ips.add(item["ip"])
                        self.disallow_ips.discard(item["ip"])
                    elif ttype == "port" and item.get("port"):
                        p = int(item["port"])
                        self.allowed_ports.add(p)
                        self.disallowed_ports.discard(p)
                    self.save_settings()
                    return f"ALLOWED ({item.get('target') or item.get('ip') or item.get('port')})"
                else:
                    item["status"] = "BLOCKED"
                    if ttype == "ip" and item.get("ip"):
                        res = self._execute_firewall_block(item["ip"], item.get("reason", "GUI block"))
                        self._save_hold_queue()
                        return res
                    elif ttype == "port" and item.get("port"):
                        res = self._execute_port_block(int(item["port"]), item.get("reason", "GUI port block"))
                        self._save_hold_queue()
                        return res
                    self.save_settings()
                    return "BLOCKED"
        return "HOLD_ITEM_NOT_FOUND"

    def stage_or_prompt_port_block(self, port: int, proc_name: str, idle_sec: float) -> str:
        if port in self.protected_ports or port in self.allowed_ports:
            return f"ALLOWED_PORT ({port})"
        if port in self.disallowed_ports:
            return self._execute_port_block(port, "Previously disallowed port")

        now = time.time()
        last_blk = self.blocked_ports.get(port, 0.0)
        if now - last_blk < self.block_cooldown_sec:
            return f"ALREADY_BLOCKED_COOLDOWN (port {port})"

        reason = f"Idle open port {port} (process={proc_name or 'unknown'}, idle={idle_sec:.0f}s)"
        hold_entry = {
            "id": f"port-{port}-{int(now*1000)}",
            "timestamp": now,
            "target_type": "port",
            "target": f"TCP/{port}",
            "port": port,
            "process": proc_name,
            "idle_sec": round(idle_sec, 1),
            "reason": reason,
            "status": "HOLD",
        }
        self.hold_queue.append(hold_entry)
        self._save_hold_queue()

        if not self.interactive_prompt or not sys.stdin or not sys.stdin.isatty():
            return f"HELD_FOR_REVIEW (port {port}) — queued in {self.hold_queue_path or 'memory'}"

        print(f"\n[HOLD LIST] Idle open port detected: TCP/{port}")
        print(f"  Process : {proc_name or 'unknown'} (idle for {idle_sec:.0f}s)")
        print(f"  Note    : Blocking may interrupt a service that is simply waiting for connections.")
        while True:
            try:
                ans = input("  Block/close this unused port? (y/yes to block, n/no to keep open & allow): ").strip().lower()
            except EOFError:
                return f"HELD_FOR_REVIEW (port {port})"

            if ans in ("y", "yes"):
                hold_entry["status"] = "BLOCKED"
                self._save_hold_queue()
                return self._execute_port_block(port, reason)
            if ans in ("n", "no"):
                hold_entry["status"] = "ALLOWED"
                self.allowed_ports.add(port)
                self.save_settings()
                return f"PORT_ALLOWED_AND_SAVED ({port})"
            print("  Please answer 'y'/'yes' to block or 'n'/'no' to keep open.")

    def stage_or_prompt_block(self, ip_str: str, reason: str, origin_note: str) -> str:
        if self._is_safe_ip(ip_str) or self._is_allowlisted(ip_str):
            return f"ALLOWED_IP ({ip_str})"
        if ip_str in self.disallow_ips:
            return self._execute_firewall_block(ip_str, "Previously disallowed IP")

        now = time.time()
        last_blk = self.blocked_ips.get(ip_str, 0.0)
        if now - last_blk < self.block_cooldown_sec:
            return f"ALREADY_BLOCKED_COOLDOWN ({ip_str})"

        hold_entry = {
            "id": f"ip-{ip_str}-{int(now*1000)}",
            "timestamp": now,
            "target_type": "ip",
            "target": ip_str,
            "ip": ip_str,
            "reason": reason,
            "origin_note": origin_note,
            "status": "HOLD",
        }
        self.hold_queue.append(hold_entry)
        self._save_hold_queue()

        if not self.interactive_prompt or not sys.stdin or not sys.stdin.isatty():
            return f"HELD_FOR_REVIEW ({ip_str}) — queued in {self.hold_queue_path or 'memory'}"

        print(f"\n[HOLD LIST] Candidate threat from {ip_str}")
        print(f"  Reason : {reason}")
        print(f"  Origin : {origin_note}")
        while True:
            try:
                ans = input("  Block this IP? (y/yes to block, n/no to allow & remember): ").strip().lower()
            except EOFError:
                return f"HELD_FOR_REVIEW ({ip_str})"

            if ans in ("y", "yes"):
                hold_entry["status"] = "BLOCKED"
                self._save_hold_queue()
                return self._execute_firewall_block(ip_str, reason)
            if ans in ("n", "no"):
                hold_entry["status"] = "ALLOWED"
                self.allow_ips.add(ip_str)
                self.save_settings()
                return f"ALLOWED_AND_SAVED ({ip_str})"
            print("  Please answer 'y'/'yes' to block or 'n'/'no' to allow.")

    def block_ip(self, ip_str: str, reason: str, origin_note: str = "") -> str:
        return self.stage_or_prompt_block(
            ip_str=ip_str,
            reason=reason,
            origin_note=origin_note or self._origin_obfuscation_note(ip_str),
        )

    def inspect_connections(self) -> List[dict]:
        alerts: List[dict] = []
        if not HAS_PSUTIL:
            return alerts

        now = time.time()
        try:
            conns = psutil.net_connections(kind="inet")
        except Exception:
            return alerts

        active_ports: Set[int] = set()
        listening_ports: Dict[int, str] = {}
        proc_name_cache: Dict[int, str] = {}
        peer_snapshot: List[dict] = []

        def _get_proc_name(pid: Optional[int]) -> str:
            if not pid:
                return ""
            if pid not in proc_name_cache:
                try:
                    proc_name_cache[pid] = psutil.Process(pid).name()
                except Exception:
                    proc_name_cache[pid] = ""
            return proc_name_cache[pid]

        for c in conns:
            lport = int(c.laddr.port) if c.laddr and c.laddr.port else 0
            status = str(c.status or "")

            if lport > 0:
                if status == "LISTEN":
                    if lport not in listening_ports:
                        listening_ports[lport] = _get_proc_name(c.pid)
                    if lport not in self.port_last_active:
                        self.port_last_active[lport] = now
                elif status in ("ESTABLISHED", "SYN_RECV"):
                    active_ports.add(lport)
                    self.port_last_active[lport] = now

            if not c.raddr or not c.raddr.ip:
                continue
            rip = c.raddr.ip
            if self._is_safe_ip(rip):
                continue

            rport = int(c.raddr.port) if c.raddr.port else 0
            if status == "ESTABLISHED":
                peer_snapshot.append({
                    "ip": rip,
                    "rport": rport,
                    "lport": lport,
                    "process": _get_proc_name(c.pid),
                    "state": "ALLOWED" if self._is_allowlisted(rip) else ("DISALLOWED" if rip in self.disallow_ips else "ACTIVE"),
                })

            if self._is_allowlisted(rip):
                continue

            if self.gaming_mode and lport >= 49152:
                continue

            dq = self.ip_events[rip]
            dq.append((now, lport, status))

            while dq and (now - dq[0][0]) > self.scan_window_sec:
                dq.popleft()

            if status == "ESTABLISHED" and lport in REMOTE_CONTROL_PORTS:
                session_key = (rip, lport)
                if session_key not in self.seen_remote_sessions:
                    self.seen_remote_sessions.add(session_key)
                    svc = REMOTE_CONTROL_PORTS[lport]
                    alerts.append({
                        "kind": "remote_control",
                        "ip": rip,
                        "port": lport,
                        "service": svc,
                        "origin_note": self._origin_obfuscation_note(rip),
                        "summary": f"Inbound {svc} (port {lport}) session established from {rip}",
                    })

        self.active_peers_snapshot = peer_snapshot[:60]

        for rip, dq in list(self.ip_events.items()):
            if self._is_allowlisted(rip):
                dq.clear()
                continue
            distinct_ports = {p for _, p, _ in dq if p > 0}
            hit_count = len(dq)
            burst_limit = self.scan_port_threshold * (3 if self.gaming_mode else 2)
            if len(distinct_ports) >= self.scan_port_threshold or hit_count >= burst_limit:
                alerts.append({
                    "kind": "port_scan",
                    "ip": rip,
                    "distinct_ports": len(distinct_ports),
                    "hits": hit_count,
                    "sample_ports": sorted(distinct_ports)[:10],
                    "origin_note": self._origin_obfuscation_note(rip),
                    "summary": (
                        f"Repeated port/connection scan from {rip}: {len(distinct_ports)} ports "
                        f"({hit_count} hits in {self.scan_window_sec:.0f}s)"
                    ),
                })
                dq.clear()

        if self.close_unused_ports:
            for lport, pname in listening_ports.items():
                if lport in active_ports or lport in self.protected_ports or lport in self.allowed_ports:
                    continue
                if self.gaming_mode and lport >= 49152:
                    continue
                idle_sec = now - self.port_last_active.get(lport, now)
                if idle_sec >= self.port_idle_sec:
                    alerts.append({
                        "kind": "unused_port",
                        "port": lport,
                        "process": pname,
                        "idle_sec": idle_sec,
                        "summary": (
                            f"Idle listening port {lport} ({pname or 'unknown'}) with no active peers "
                            f"for {idle_sec:.0f}s"
                        ),
                    })
                    self.port_last_active[lport] = now

        return alerts


# ==============================================================================
# DESKTOP GUI PANEL (Tkinter Live IPs, Hold Queue, Allow/Disallow, Folder & Save)
# ==============================================================================

class GuardianGuiPanel:
    """Interactive desktop window showing active IPs, hold queue items, folder selector, and saved settings."""

    def __init__(self, protector: "SystemProtector", interval: float = 3.0):
        self.protector = protector
        self.interval = max(0.5, interval)
        self._stop_event = threading.Event()

        self.root = tk.Tk()
        self.root.title(f"{GUARDIAN_ID} — {GUARDIAN_ROLE}")
        self.root.geometry("960x660")
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

        self.var_gaming = tk.BooleanVar(value=self.protector.net_defense.gaming_mode)
        self.var_firewall = tk.BooleanVar(value=self.protector.net_defense.enable_firewall_block)
        self.var_unused_ports = tk.BooleanVar(value=self.protector.net_defense.close_unused_ports)
        self.var_hold_files = tk.BooleanVar(
            value=bool(self.protector.file_guard and self.protector.file_guard.hold_file_alerts)
        )
        self.dir_var = tk.StringVar(value=f"Data Folder: {self.protector.bus_dir}")
        self.status_var = tk.StringVar(value="Starting guardian loop...")

        self._build_ui()
        self._bring_to_front()
        self._worker = threading.Thread(target=self._background_loop, daemon=True)
        self._worker.start()
        self._schedule_refresh()

    def _bring_to_front(self):
        try:
            self.root.deiconify()
            self.root.lift()
            self.root.attributes("-topmost", True)
            self.root.after(400, lambda: self.root.attributes("-topmost", False))
        except Exception:
            pass

    def _on_close(self):
        self._stop_event.set()
        try:
            self.protector.save_all_settings()
        except Exception:
            pass
        self.root.destroy()

    def _build_ui(self):
        top = ttk.Frame(self.root, padding=10)
        top.pack(fill="x")

        ttk.Checkbutton(top, text="Gaming Mode", variable=self.var_gaming, command=self._sync_toggles).pack(side="left", padx=6)
        ttk.Checkbutton(top, text="Firewall Block", variable=self.var_firewall, command=self._sync_toggles).pack(side="left", padx=6)
        ttk.Checkbutton(top, text="Close Unused Ports", variable=self.var_unused_ports, command=self._sync_toggles).pack(side="left", padx=6)
        ttk.Checkbutton(top, text="Hold File Changes", variable=self.var_hold_files, command=self._sync_toggles).pack(side="left", padx=6)
        ttk.Button(top, text="Save Settings", command=self._save_all_settings).pack(side="right", padx=4)
        ttk.Button(top, text="Change Folder...", command=self._choose_directory).pack(side="right", padx=4)

        ttk.Label(self.root, textvariable=self.dir_var, padding=(10, 0)).pack(fill="x")
        ttk.Label(self.root, textvariable=self.status_var, padding=(10, 2)).pack(fill="x")

        hold_frame = ttk.LabelFrame(self.root, text="Hold List (Allow or Block / Disallow)", padding=8)
        hold_frame.pack(fill="both", expand=True, padx=10, pady=6)

        self.hold_tree = ttk.Treeview(
            hold_frame,
            columns=("id", "type", "target", "status", "reason"),
            show="headings",
            height=6,
        )
        for col, w in [("id", 130), ("type", 70), ("target", 170), ("status", 90), ("reason", 450)]:
            self.hold_tree.heading(col, text=col.upper())
            self.hold_tree.column(col, width=w, anchor="w")
        self.hold_tree.pack(fill="both", expand=True)

        btn_row = ttk.Frame(hold_frame, padding=(0, 6, 0, 0))
        btn_row.pack(fill="x")
        ttk.Button(btn_row, text="Allow Selected", command=lambda: self._resolve_selected(True)).pack(side="left", padx=4)
        ttk.Button(btn_row, text="Block / Disallow Selected", command=lambda: self._resolve_selected(False)).pack(side="left", padx=4)

        ip_frame = ttk.LabelFrame(self.root, text="Active Remote IP Connections", padding=8)
        ip_frame.pack(fill="both", expand=True, padx=10, pady=(0, 10))

        self.ip_tree = ttk.Treeview(
            ip_frame,
            columns=("ip", "rport", "lport", "process", "state"),
            show="headings",
            height=7,
        )
        for col, w in [("ip", 180), ("rport", 80), ("lport", 80), ("process", 240), ("state", 140)]:
            self.ip_tree.heading(col, text=col.upper())
            self.ip_tree.column(col, width=w, anchor="w")
        self.ip_tree.pack(fill="both", expand=True)

        ip_btn_row = ttk.Frame(ip_frame, padding=(0, 6, 0, 0))
        ip_btn_row.pack(fill="x")
        ttk.Button(ip_btn_row, text="Allow Selected IP", command=self._allow_selected_ip).pack(side="left", padx=4)
        ttk.Button(ip_btn_row, text="Disallow / Block Selected IP", command=self._disallow_selected_ip).pack(side="left", padx=4)

    def _choose_directory(self):
        chosen = filedialog.askdirectory(
            title="Select Folder for Neuralese Data, Settings & Logs",
            initialdir=self.protector.bus_dir,
        )
        if not chosen:
            return
        resolved = resolve_bus_dir(chosen)
        self.protector.set_bus_dir(resolved)
        self.dir_var.set(f"Data Folder: {resolved}")
        self.status_var.set(f"Switched active data folder to {resolved}")

    def _sync_toggles(self):
        nd = self.protector.net_defense
        nd.gaming_mode = self.var_gaming.get()
        nd.scan_port_threshold = max(
            2, max(nd._base_scan_threshold, 16) if nd.gaming_mode else nd._base_scan_threshold
        )
        nd.enable_firewall_block = self.var_firewall.get()
        nd.close_unused_ports = self.var_unused_ports.get()
        if self.protector.file_guard is not None:
            self.protector.file_guard.hold_file_alerts = self.var_hold_files.get()

    def _save_all_settings(self):
        self._sync_toggles()
        res = self.protector.save_all_settings()
        messagebox.showinfo("Settings Saved", f"Settings state: {res}")

    def _resolve_selected(self, allow: bool):
        sel = self.hold_tree.selection()
        if not sel:
            return
        for row_id in sel:
            vals = self.hold_tree.item(row_id, "values")
            if vals:
                hold_id = str(vals[0])
                msg = self.protector.net_defense.resolve_hold_item(hold_id, allow=allow)
                self.status_var.set(f"Hold action: {msg}")
        self._refresh_tables()

    def _get_selected_ip(self) -> Optional[str]:
        sel = self.ip_tree.selection()
        if not sel:
            return None
        vals = self.ip_tree.item(sel[0], "values")
        return str(vals[0]) if vals else None

    def _allow_selected_ip(self):
        ip_str = self._get_selected_ip()
        if not ip_str:
            return
        nd = self.protector.net_defense
        nd.allow_ips.add(ip_str)
        nd.disallow_ips.discard(ip_str)
        nd.save_settings()
        self.status_var.set(f"Allowed and saved IP {ip_str}")
        self._refresh_tables()

    def _disallow_selected_ip(self):
        ip_str = self._get_selected_ip()
        if not ip_str:
            return
        nd = self.protector.net_defense
        nd.allow_ips.discard(ip_str)
        res = nd._execute_firewall_block(ip_str, "Disallowed via GUI")
        self.status_var.set(f"Disallow/Block {ip_str}: {res}")
        self._refresh_tables()

    def _refresh_tables(self):
        for tree in (self.hold_tree, self.ip_tree):
            for child in tree.get_children():
                tree.delete(child)

        for item in reversed(self.protector.net_defense.hold_queue[-50:]):
            self.hold_tree.insert(
                "",
                "end",
                values=(
                    item.get("id", ""),
                    item.get("target_type", ""),
                    item.get("target", item.get("ip", item.get("port", ""))),
                    item.get("status", "HOLD"),
                    item.get("reason", ""),
                ),
            )

        for peer in self.protector.net_defense.active_peers_snapshot:
            self.ip_tree.insert(
                "",
                "end",
                values=(
                    peer.get("ip", ""),
                    peer.get("rport", ""),
                    peer.get("lport", ""),
                    peer.get("process", ""),
                    peer.get("state", ""),
                ),
            )

    def _background_loop(self):
        tick = 0
        while not self._stop_event.is_set():
            tick += 1
            try:
                self.protector.run_cycle(tick)
                self.status_var.set(
                    f"Tick {tick} | Allowed IPs: {len(self.protector.net_defense.allow_ips)} | "
                    f"Disallowed IPs: {len(self.protector.net_defense.disallow_ips)} | "
                    f"Holds: {len(self.protector.net_defense.hold_queue)}"
                )
            except Exception as exc:
                self.status_var.set(f"Cycle error: {exc}")
            self._stop_event.wait(self.interval)

    def _schedule_refresh(self):
        if not self._stop_event.is_set():
            self._refresh_tables()
            self.root.after(1500, self._schedule_refresh)

    def run(self):
        try:
            self.root.mainloop()
        finally:
            self._stop_event.set()


# ==============================================================================
# NEURALESE WIRE CLIENT (UDP Telemetry + TCP @CMD Control)
# ==============================================================================

class NeuraleseBusClient:
    def __init__(
        self,
        udp_host: str = DEFAULT_UDP_HOST,
        udp_port: int = DEFAULT_UDP_PORT,
        tcp_host: str = DEFAULT_TCP_HOST,
        tcp_port: int = DEFAULT_TCP_PORT,
        dry_run: bool = False,
        cot_log_path: Optional[str] = None,
    ):
        self.udp_addr = (udp_host, udp_port)
        self.tcp_addr = (tcp_host, tcp_port)
        self.udp_sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.dry_run = dry_run
        self.cot_log_path = cot_log_path

    def close(self):
        try:
            self.udp_sock.close()
        except OSError:
            pass

    def check_bus_reachable(self, timeout: float = 1.0) -> bool:
        try:
            with socket.create_connection(self.tcp_addr, timeout=timeout):
                return True
        except OSError:
            return False

    def register(self):
        payload = {
            "action": "REGISTER",
            "id": GUARDIAN_ID,
            "role": GUARDIAN_ROLE,
            "color": GUARDIAN_COLOR,
        }
        self._send_udp(payload)

    def send_frame(
        self,
        receiver: str,
        intent: str,
        thought: str,
        vec: Optional[List[float]] = None,
        metadata: Optional[dict] = None,
        trace: Optional[ReasoningTrace] = None,
    ):
        merged_meta = dict(metadata) if metadata else {}
        if trace is not None:
            merged_meta["reasoning_trace"] = trace.to_dict()
            self._append_cot_log(trace)

        payload = {
            "sender": GUARDIAN_ID,
            "role": GUARDIAN_ROLE,
            "color": GUARDIAN_COLOR,
            "receiver": receiver,
            "intent": intent,
            "thought": thought,
            "vec": vec or [0.12, -0.08, 0.25, 0.05, -0.14, 0.19],
        }
        if merged_meta:
            payload["metadata"] = merged_meta
        self._send_udp(payload)

    def send_command(self, cmd: str, timeout: float = 2.0) -> str:
        """Sends an @CMD directive over TCP proxy and reads the bus response."""
        if not cmd.startswith("@CMD:"):
            cmd = f"@CMD:{cmd}"
        if self.dry_run:
            return f"DRY_RUN_SKIPPED ({cmd.strip()})"
        try:
            with socket.create_connection(self.tcp_addr, timeout=timeout) as s:
                s.sendall((cmd.strip() + "\n").encode("utf-8"))
                resp = s.recv(4096).decode("utf-8", errors="replace").strip()
                return resp or "OK"
        except Exception as exc:
            self._send_udp(cmd.strip())
            return f"UDP_FALLBACK ({exc})"

    def _send_udp(self, data):
        if self.dry_run:
            return
        try:
            raw = data.encode("utf-8") if isinstance(data, str) else json.dumps(data).encode("utf-8")
            self.udp_sock.sendto(raw, self.udp_addr)
        except Exception as exc:
            print(f"[Guardian UDP Error] {exc}")

    def _append_cot_log(self, trace: ReasoningTrace):
        if not self.cot_log_path:
            return
        try:
            parent = os.path.dirname(os.path.abspath(self.cot_log_path))
            if parent:
                os.makedirs(parent, exist_ok=True)
            with open(self.cot_log_path, "a", encoding="utf-8") as f:
                f.write(json.dumps(trace.to_dict()) + "\n")
        except OSError:
            pass


# ==============================================================================
# HOST SYSTEM PROTECTOR & PREDICTIVE ANOMALY DETECTOR
# ==============================================================================

class SystemProtector:
    def __init__(
        self,
        client: NeuraleseBusClient,
        bus_dir: Optional[str] = None,
        cpu_limit: float = 88.0,
        ram_limit: float = 88.0,
        max_db_mb: float = 250.0,
        auto_mitigate: bool = True,
        horizon_sec: float = 15.0,
        min_confidence: float = 0.25,
        reasoner: Optional[HomeostaticReasoner] = None,
        net_defense: Optional[NetworkDefenseEngine] = None,
        file_guard: Optional[FileIntegrityGuard] = None,
    ):
        self.client = client
        self.bus_dir = resolve_bus_dir(bus_dir)
        self.db_path = os.path.join(self.bus_dir, "neuralese_flight_log.db")
        self.brain_path = os.path.join(self.bus_dir, "neuralese_brain_weights.json")
        self.crash_path = os.path.join(self.bus_dir, "neuralese_crash.log")

        self.cpu_limit = cpu_limit
        self.ram_limit = ram_limit
        self.max_db_mb = max_db_mb
        self.auto_mitigate = auto_mitigate
        self.horizon_sec = max(1.0, horizon_sec)
        self.min_confidence = max(0.0, min(1.0, min_confidence))
        self.reasoner = reasoner or HomeostaticReasoner()
        self.net_defense = net_defense or NetworkDefenseEngine()
        self.file_guard = file_guard

        self.last_crash_size = self._file_size(self.crash_path)
        self.last_brain_hash = self._file_hash(self.brain_path)
        self.alerted_pids: set = set()
        self.last_mitigation_ts = 0.0
        self.last_predictive_alert_ts = 0.0

        self.cpu_forecaster = MetricForecaster(window_size=30)
        self.ram_forecaster = MetricForecaster(window_size=30)
        self.db_forecaster = MetricForecaster(window_size=30)

    def set_bus_dir(self, new_dir: str):
        """Updates active data folder and migrates state/settings paths cleanly."""
        self.bus_dir = resolve_bus_dir(new_dir)
        self.db_path = os.path.join(self.bus_dir, "neuralese_flight_log.db")
        self.brain_path = os.path.join(self.bus_dir, "neuralese_brain_weights.json")
        self.crash_path = os.path.join(self.bus_dir, "neuralese_crash.log")
        self.last_crash_size = self._file_size(self.crash_path)
        self.last_brain_hash = self._file_hash(self.brain_path)
        self.reasoner.state_path = os.path.join(self.bus_dir, "neuralese_guardian_weights.json")
        self.net_defense.set_storage_dir(self.bus_dir)
        if self.file_guard is not None:
            self.file_guard.hold_queue_path = os.path.join(self.bus_dir, "neuralese_hold_queue.json")
            self.file_guard.allowlist_path = os.path.join(self.bus_dir, "neuralese_allowlist.json")
            self.file_guard.quarantine_dir = os.path.join(self.bus_dir, "neuralese_quarantine")
        self.save_all_settings()

    def save_all_settings(self) -> str:
        self.reasoner.save()
        if self.file_guard is not None:
            self.file_guard._save_state()
        return self.net_defense.save_settings({
            "bus_dir": self.bus_dir,
            "cpu_limit": self.cpu_limit,
            "ram_limit": self.ram_limit,
            "max_db_mb": self.max_db_mb,
            "horizon_sec": self.horizon_sec,
        })

    @staticmethod
    def _file_size(path: str) -> int:
        try:
            return os.path.getsize(path) if os.path.exists(path) else 0
        except OSError:
            return 0

    @staticmethod
    def _file_hash(path: str) -> str:
        try:
            if not os.path.exists(path):
                return ""
            h = hashlib.sha256()
            with open(path, "rb") as f:
                for chunk in iter(lambda: f.read(65536), b""):
                    h.update(chunk)
            return h.hexdigest()[:16]
        except OSError:
            return ""

    @staticmethod
    def _fallback_ram_percent() -> float:
        try:
            if os.path.exists("/proc/meminfo"):
                mem = {}
                with open("/proc/meminfo", "r", encoding="utf-8") as f:
                    for line in f:
                        parts = line.split(":", 1)
                        if len(parts) == 2:
                            key = parts[0].strip()
                            val = int("".join(ch for ch in parts[1] if ch.isdigit()) or 0)
                            mem[key] = val
                total = mem.get("MemTotal", 0)
                avail = mem.get("MemAvailable", 0)
                if total > 0 and avail >= 0:
                    return round(((total - avail) / total) * 100.0, 1)
        except OSError:
            pass
        return 40.0

    def get_system_metrics(self) -> Tuple[float, float, int]:
        """Returns (cpu_percent, ram_percent, external_tcp_connections)."""
        if HAS_PSUTIL:
            cpu = psutil.cpu_percent(interval=0.2)
            ram = psutil.virtual_memory().percent
            try:
                conns = sum(
                    1
                    for c in psutil.net_connections(kind="inet")
                    if c.status == "ESTABLISHED"
                    and c.raddr
                    and c.raddr.ip not in ("127.0.0.1", "::1")
                )
            except Exception:
                conns = 0
            return round(cpu, 1), round(ram, 1), conns

        ram = self._fallback_ram_percent()
        if os.name == "nt":
            try:
                out = subprocess.check_output(
                    ["wmic", "cpu", "get", "loadpercentage"], text=True, timeout=2
                )
                nums = [int(x) for x in out.split() if x.isdigit()]
                cpu = float(nums[0]) if nums else 15.0
            except Exception:
                cpu = 15.0
            return cpu, ram, 0

        try:
            load1 = os.getloadavg()[0]
            cores = os.cpu_count() or 1
            cpu = min(100.0, round((load1 / cores) * 100.0, 1))
        except Exception:
            cpu = 15.0
        return cpu, ram, 0

    def scan_suspicious_processes(self) -> List[Tuple[int, str, str]]:
        """Checks running processes for suspicious command lines."""
        findings: List[Tuple[int, str, str]] = []
        if not HAS_PSUTIL:
            return findings

        for proc in psutil.process_iter(["pid", "name", "cmdline"]):
            try:
                pid = proc.info["pid"]
                if pid in self.alerted_pids or pid == os.getpid():
                    continue
                name = str(proc.info.get("name") or "")
                cmd = " ".join(proc.info.get("cmdline") or [])
                for pat in SUSPICIOUS_CMD_PATTERNS:
                    if pat.search(cmd):
                        self.alerted_pids.add(pid)
                        findings.append((pid, name, f"Matched signature '{pat.pattern}'"))
                        break
            except (psutil.NoSuchProcess, psutil.AccessDenied):
                continue
        return findings

    def check_neuralese_artifacts(self, tick: int = 0):
        crash_sz = self._file_size(self.crash_path)
        if crash_sz > self.last_crash_size:
            delta = crash_sz - self.last_crash_size
            self.last_crash_size = crash_sz
            cmd = self.reasoner.select_best_action(["@CMD:DREAM_NOW", "@CMD:SNAPSHOT_BRAIN"])
            trace = self.reasoner.build_trace(
                tick=tick,
                verdict="CRASH_LOG_GROWTH",
                signal_key="crash_growth",
                recommended_cmd=cmd if self.auto_mitigate else None,
                steps=[
                    ReasoningStep("observe", f"Crash log expanded by +{delta}B to {crash_sz}B", 0.95),
                    ReasoningStep("hypothesize", "Runtime fault or instability occurred in bus worker", 0.80),
                    ReasoningStep("decide", f"Selected {cmd} with weight {self.reasoner.action_weights.get(cmd, 1.0):.2f}", 0.85),
                ],
            )
            self.client.send_frame(
                receiver="AGENT-SENTINEL",
                intent="THREAT_SIGNAL",
                thought=f"Crash log grew by +{delta}B (total {crash_sz}B); triggering defensive REM consolidation.",
                vec=[0.85, 0.72, -0.65, 0.80, 0.60, -0.75],
                metadata={"domain": "neuralese_crash.log", "severe": True},
                trace=trace,
            )
            if self.auto_mitigate and trace.confidence >= self.min_confidence:
                self.client.send_command(cmd)

        db_bytes = self._file_size(self.db_path)
        db_mb = round(db_bytes / (1024 * 1024), 2)
        if db_mb > self.max_db_mb:
            cmd = "@CMD:PRUNE_NOW"
            trace = self.reasoner.build_trace(
                tick=tick,
                verdict="FLIGHT_DB_BLOAT",
                signal_key="db_bloat",
                recommended_cmd=cmd if self.auto_mitigate else None,
                steps=[
                    ReasoningStep("observe", f"Flight DB at {db_mb}MB exceeds cap {self.max_db_mb}MB", 0.95),
                    ReasoningStep("hypothesize", "Unpruned telemetry chunks risk disk growth and query slowdown", 0.82),
                    ReasoningStep("decide", f"Request {cmd} (action weight={self.reasoner.action_weights.get(cmd, 1.0):.2f})", 0.84),
                ],
            )
            self.client.send_frame(
                receiver="AGENT-ARCHIVIST",
                intent="MEM_PRUNE",
                thought=f"Flight DB reached {db_mb}MB (limit {self.max_db_mb}MB); requesting immediate chunk pruning.",
                vec=[0.45, -0.30, 0.50, -0.20, 0.35, 0.15],
                trace=trace,
            )
            if self.auto_mitigate and trace.confidence >= self.min_confidence:
                self.client.send_command(cmd)

        if os.path.exists(self.brain_path):
            try:
                with open(self.brain_path, "r", encoding="utf-8") as f:
                    json.load(f)
                new_hash = self._file_hash(self.brain_path)
                if self.last_brain_hash and new_hash != self.last_brain_hash:
                    self.last_brain_hash = new_hash
            except Exception as exc:
                cmd = "@CMD:SNAPSHOT_BRAIN"
                trace = self.reasoner.build_trace(
                    tick=tick,
                    verdict="BRAIN_WEIGHTS_CORRUPT",
                    signal_key="brain_integrity",
                    recommended_cmd=cmd if self.auto_mitigate else None,
                    steps=[
                        ReasoningStep("observe", f"JSON parse failure on brain weights: {exc}", 0.98),
                        ReasoningStep("hypothesize", "Partial write or disk corruption damaged model state", 0.88),
                        ReasoningStep("decide", f"Request {cmd} to restore clean state", 0.90),
                    ],
                )
                self.client.send_frame(
                    receiver="AGENT-SENTINEL",
                    intent="THREAT_SIGNAL",
                    thought=f"Corrupted brain weights JSON detected ({exc}); requesting clean snapshot.",
                    vec=[0.90, -0.85, 0.78, 0.82, -0.70, 0.88],
                    metadata={"domain": "brain_weights", "severe": True},
                    trace=trace,
                )
                if self.auto_mitigate and trace.confidence >= self.min_confidence:
                    self.client.send_command(cmd)

    def run_cycle(self, tick: int):
        cpu, ram, ext_conns = self.get_system_metrics()
        db_mb = round(self._file_size(self.db_path) / (1024 * 1024), 2)
        now = time.time()

        self.cpu_forecaster.add(now, cpu)
        self.ram_forecaster.add(now, ram)
        self.db_forecaster.add(now, db_mb)

        proj_cpu, slope_cpu = self.cpu_forecaster.project(self.horizon_sec)
        proj_ram, slope_ram = self.ram_forecaster.project(self.horizon_sec)
        proj_db, slope_db = self.db_forecaster.project(self.horizon_sec)
        eta_cpu = self.cpu_forecaster.seconds_to_threshold(self.cpu_limit)
        eta_ram = self.ram_forecaster.seconds_to_threshold(self.ram_limit)

        eval_note = self.reasoner.evaluate_pending(cpu, ram, db_mb)
        if eval_note:
            print(f"[LEARN] {eval_note}")

        v_cpu = round((cpu / 50.0) - 1.0, 4)
        v_ram = round((ram / 50.0) - 1.0, 4)
        v_net = round(min(1.0, (ext_conns / 25.0) - 1.0), 4)
        vec6 = [v_cpu, v_ram, v_net, round(-v_cpu * 0.5, 4), 0.15, -0.12]

        if self.file_guard is not None:
            for f_alert in self.file_guard.inspect_changes():
                print(f"[FILE-ALERT] {f_alert['summary']}")
                if self.auto_mitigate:
                    self.reasoner.register_mitigation("QUARANTINE_FILE", "unauthorized_file", cpu, ram, db_mb, slope_cpu)
                trace = self.reasoner.build_trace(
                    tick=tick,
                    verdict="UNAUTHORIZED_FILE_ADD",
                    signal_key="unauthorized_file",
                    recommended_cmd="QUARANTINE_FILE",
                    steps=[
                        ReasoningStep("observe", f"File {f_alert['event']}: {f_alert['path']}", 0.92),
                        ReasoningStep("presence_check", f_alert["input_note"], 0.85),
                        ReasoningStep("decide", f"Outcome: {f_alert['action_status']}", 0.86),
                    ],
                    counterfactual_note=eval_note or "",
                )
                self.client.send_frame(
                    receiver="AGENT-SENTINEL",
                    intent="THREAT_SIGNAL",
                    thought=f_alert["summary"],
                    vec=[0.94, 0.78, -0.85, 0.86, 0.74, -0.80],
                    metadata={"domain": "file_integrity", "path": f_alert["path"], "severe": True},
                    trace=trace,
                )

        for net_alert in self.net_defense.inspect_connections():
            kind = net_alert["kind"]
            rip = net_alert.get("ip", "")
            lport = int(net_alert.get("port", 0) or 0)

            if kind == "port_scan":
                signal_key = "port_scan"
                verdict = "PORT_SCAN_DETECTED"
                blk_status = self.net_defense.block_ip(
                    rip, net_alert["summary"], origin_note=net_alert.get("origin_note", "")
                )
                rec_cmd: Optional[str] = "FIREWALL_BLOCK_IP"
                step2 = ReasoningStep("origin_check", net_alert.get("origin_note", ""), 0.85)
                if self.auto_mitigate:
                    self.reasoner.register_mitigation("FIREWALL_BLOCK_IP", signal_key, cpu, ram, db_mb, slope_cpu)
            elif kind == "unused_port":
                signal_key = "unused_port"
                verdict = "UNUSED_OPEN_PORT"
                blk_status = self.net_defense.stage_or_prompt_port_block(
                    port=lport,
                    proc_name=net_alert.get("process", ""),
                    idle_sec=float(net_alert.get("idle_sec", 0.0)),
                )
                rec_cmd = "FIREWALL_BLOCK_PORT"
                step2 = ReasoningStep("service_check", f"Port {lport} has been idle without active peers", 0.80)
                if self.auto_mitigate:
                    self.reasoner.register_mitigation("FIREWALL_BLOCK_PORT", signal_key, cpu, ram, db_mb, slope_cpu)
            else:
                signal_key = "remote_control"
                verdict = "REMOTE_CONTROL_SESSION"
                blk_status = "ALERT_ONLY"
                rec_cmd = None
                step2 = ReasoningStep("origin_check", net_alert.get("origin_note", ""), 0.85)

            msg = f"{net_alert['summary']} | action={blk_status}"
            print(f"[NET-ALERT] {msg}")

            trace = self.reasoner.build_trace(
                tick=tick,
                verdict=verdict,
                signal_key=signal_key,
                recommended_cmd=rec_cmd,
                steps=[
                    ReasoningStep("observe", net_alert["summary"], 0.94),
                    step2,
                    ReasoningStep("decide", f"Hold/firewall outcome: {blk_status}", 0.88),
                ],
                counterfactual_note=eval_note or "",
            )
            self.client.send_frame(
                receiver="AGENT-SENTINEL",
                intent="THREAT_SIGNAL",
                thought=msg,
                vec=[0.96, -0.82, 0.92, 0.88, -0.76, 0.90],
                metadata={
                    "domain": "network_defense",
                    "suspect_ip": rip,
                    "port": lport,
                    "kind": kind,
                    "severe": kind != "unused_port",
                },
                trace=trace,
            )

        for pid, pname, reason in self.scan_suspicious_processes():
            msg = f"Process anomaly PID {pid} ({pname}): {reason}"
            print(f"[ALERT] {msg}")
            trace = self.reasoner.build_trace(
                tick=tick,
                verdict="SUSPICIOUS_PROCESS",
                signal_key="process_anomaly",
                steps=[
                    ReasoningStep("observe", f"PID {pid} ({pname}) matched command pattern", 0.96),
                    ReasoningStep("hypothesize", "Potentially unauthorized shell, transfer, or miner execution", 0.85),
                    ReasoningStep("decide", "Emit high-severity THREAT_SIGNAL to AGENT-SENTINEL", 0.92),
                ],
                counterfactual_note=eval_note or "",
            )
            self.client.send_frame(
                receiver="AGENT-SENTINEL",
                intent="THREAT_SIGNAL",
                thought=msg,
                vec=[0.95, 0.88, -0.91, 0.85, 0.79, -0.84],
                metadata={"domain": pname, "suspect_node": f"PROC-{pid}", "severe": True},
                trace=trace,
            )

        self.check_neuralese_artifacts(tick=tick)

        if cpu >= self.cpu_limit or ram >= self.ram_limit:
            alert_msg = f"HOST RESOURCE SPIKE: CPU={cpu}% RAM={ram}% ExtConns={ext_conns}"
            print(f"[WARN] {alert_msg}")
            cmd = self.reasoner.select_best_action(["@CMD:PRUNE_NOW", "@CMD:DREAM_NOW"])
            trace = self.reasoner.build_trace(
                tick=tick,
                verdict="RESOURCE_SPIKE",
                signal_key="resource_spike",
                recommended_cmd=cmd if self.auto_mitigate else None,
                steps=[
                    ReasoningStep("observe", f"CPU={cpu}% (limit {self.cpu_limit}%), RAM={ram}% (limit {self.ram_limit}%)", 0.95),
                    ReasoningStep("project", f"+{self.horizon_sec:.0f}s forecast CPU={proj_cpu:.1f}%, RAM={proj_ram:.1f}%", 0.82),
                    ReasoningStep("decide", f"Use {cmd} (weight={self.reasoner.action_weights.get(cmd, 1.0):.2f})", 0.86),
                ],
                counterfactual_note=eval_note or "",
            )
            self.client.send_frame(
                receiver="AGENT-SENTINEL",
                intent="THREAT_SIGNAL",
                thought=alert_msg,
                vec=[0.88, 0.84, 0.76, -0.80, 0.72, 0.81],
                metadata={"domain": "host_resources", "severe": cpu >= 95.0},
                trace=trace,
            )
            if self.auto_mitigate and trace.confidence >= self.min_confidence and (now - self.last_mitigation_ts) >= 15.0:
                self.last_mitigation_ts = now
                self.reasoner.register_mitigation(cmd, "resource_spike", cpu, ram, db_mb, slope_cpu)
                resp = self.client.send_command(cmd)
                print(f"[MITIGATE] Sent {cmd} -> {resp}")

        elif (
            (proj_cpu >= self.cpu_limit or proj_ram >= self.ram_limit or proj_db > self.max_db_mb)
            and (now - self.last_predictive_alert_ts) >= 12.0
        ):
            self.last_predictive_alert_ts = now
            eta_str = f"ETA_CPU={eta_cpu:.1f}s" if eta_cpu is not None else "ETA_CPU=N/A"
            eta_r_str = f"ETA_RAM={eta_ram:.1f}s" if eta_ram is not None else "ETA_RAM=N/A"
            pred_msg = (
                f"PREDICTIVE DRIFT: +{self.horizon_sec:.0f}s proj CPU={proj_cpu:.1f}% ({slope_cpu:+.2f}%/s, {eta_str}), "
                f"RAM={proj_ram:.1f}% ({slope_ram:+.2f}%/s, {eta_r_str}), DB={proj_db:.1f}MB ({slope_db:+.3f}MB/s)"
            )
            print(f"[PREDICT] {pred_msg}")
            trace = self.reasoner.build_trace(
                tick=tick,
                verdict="PREDICTIVE_BREACH_RISK",
                signal_key="predictive_drift",
                steps=[
                    ReasoningStep("observe", f"Current CPU={cpu}%, RAM={ram}%, DB={db_mb}MB", 0.80),
                    ReasoningStep("forecast", pred_msg, 0.85),
                    ReasoningStep("decide", "Alert CORE-PLANNER early to throttle non-critical load", 0.78),
                ],
                counterfactual_note=eval_note or "",
            )
            self.client.send_frame(
                receiver="CORE-PLANNER",
                intent="PREDICTIVE_WARNING",
                thought=pred_msg,
                vec=[min(1.0, round(proj_cpu / 100.0, 4)), min(1.0, round(proj_ram / 100.0, 4)), v_net, 0.4, 0.2, -0.2],
                metadata={"domain": "predictive_horizon", "horizon_sec": self.horizon_sec},
                trace=trace,
            )

        elif tick % 3 == 0:
            print(
                f"[OK] Tick {tick} | CPU={cpu}% (proj {proj_cpu:.1f}%) | "
                f"RAM={ram}% (proj {proj_ram:.1f}%) | ExtTCP={ext_conns}"
            )
            trace = self.reasoner.build_trace(
                tick=tick,
                verdict="NOMINAL",
                signal_key="resource_spike",
                steps=[
                    ReasoningStep("observe", f"CPU={cpu}%, RAM={ram}%, ExtTCP={ext_conns}, psutil={HAS_PSUTIL}", 0.90),
                    ReasoningStep("forecast", f"+{self.horizon_sec:.0f}s CPU={proj_cpu:.1f}%, RAM={proj_ram:.1f}%", 0.85),
                    ReasoningStep("decide", "Maintain normal telemetry cadence", 0.90),
                ],
                counterfactual_note=eval_note or "",
            )
            self.client.send_frame(
                receiver="CORE-PLANNER",
                intent="SYN_CTX",
                thought=f"Host nominal: CPU={cpu}% | RAM={ram}% | ExtTCP={ext_conns} | psutil={HAS_PSUTIL}",
                vec=[round(x * 0.35, 4) for x in vec6],
                trace=trace,
            )


# ==============================================================================
# CLI ENTRYPOINT
# ==============================================================================

def main():
    parser = argparse.ArgumentParser(description="Neuralese v6.0 Host System Guardian")
    parser.add_argument(
        "--bus-dir",
        default=None,
        help="Optional directory for Neuralese DB, settings, and log files (defaults to wherever this program is running)",
    )
    parser.add_argument("--udp-host", default=DEFAULT_UDP_HOST, help="UDP host for Neuralese telemetry")
    parser.add_argument("--udp-port", type=int, default=DEFAULT_UDP_PORT, help="UDP port for Neuralese telemetry")
    parser.add_argument("--tcp-host", default=DEFAULT_TCP_HOST, help="TCP host for Neuralese command proxy")
    parser.add_argument("--tcp-port", type=int, default=DEFAULT_TCP_PORT, help="TCP port for Neuralese command proxy")
    parser.add_argument("--interval", type=float, default=3.0, help="Scan interval in seconds")
    parser.add_argument("--cpu-limit", type=float, default=88.0, help="CPU percent threshold for threat signal")
    parser.add_argument("--ram-limit", type=float, default=88.0, help="RAM percent threshold for threat signal")
    parser.add_argument("--max-db-mb", type=float, default=250.0, help="Auto-prune SQLite DB above this MB")
    parser.add_argument("--no-mitigate", action="store_true", help="Observe only; do not send @CMD actions")
    parser.add_argument("--horizon-sec", type=float, default=15.0, help="Lookahead window in seconds for trend forecasting")
    parser.add_argument("--min-confidence", type=float, default=0.25, help="Minimum reasoning confidence (0.0 to 1.0) to execute mitigations")
    parser.add_argument("--weights-file", default=None, help="Path to JSON file for persisting learned weights")
    parser.add_argument("--no-persist-weights", action="store_true", help="Do not save or load learned weights to disk")
    parser.add_argument("--cot-log", default=None, help="Optional JSONL file path to record reasoning traces")
    parser.add_argument("--dry-run", action="store_true", help="Simulate UDP and TCP bus sends without transmitting packets")
    parser.add_argument("--scan-port-threshold", type=int, default=6, help="Distinct ports or bursts per IP within window to flag port scan")
    parser.add_argument("--scan-window-sec", type=float, default=20.0, help="Sliding window in seconds for port scan detection")
    parser.add_argument("--firewall-block", action="store_true", help="Add OS firewall block rules for detected threats (requires privileges)")
    parser.add_argument("--allow-ips", default="", help="Comma-separated IPs or CIDRs to never block (game servers, LAN, admin IPs)")
    parser.add_argument("--disallow-ips", default="", help="Comma-separated IPs to always block or disallow")
    parser.add_argument("--block-cooldown-sec", type=float, default=300.0, help="Minimum seconds before re-blocking the same IP or port")
    parser.add_argument("--gaming-mode", action="store_true", help="Raise port-scan sensitivity threshold and ignore dynamic ephemeral ports (49152 and above)")
    parser.add_argument("--no-prompt", action="store_true", help="Queue candidate blocks on hold list without interactive y/n stdin prompt")
    parser.add_argument("--close-unused-ports", action="store_true", help="Flag idle listening ports with no active connections and stage to block them")
    parser.add_argument("--port-idle-sec", type=float, default=120.0, help="Seconds a listening port must be idle before flagging as unused")
    parser.add_argument("--protected-ports", default="", help="Extra comma-separated local ports to never close or block (for example 8080,27015)")
    parser.add_argument("--watch-dirs", default="", help="Comma-separated folders to watch for unauthorized file additions (defaults to active data folder)")
    parser.add_argument("--trusted-update-paths", default="", help="Extra comma-separated update or app paths allowed to add or modify files")
    parser.add_argument("--input-idle-sec", type=float, default=25.0, help="Seconds since last keyboard or mouse input before treating file changes as non-user")
    parser.add_argument("--hold-file-alerts", action="store_true", help="Put non-user file changes on hold list and optionally quarantine")
    parser.add_argument("--quarantine-dir", default=None, help="Folder to move quarantined files into if approved")
    parser.add_argument("--gui", action="store_true", help="Launch desktop GUI panel (enabled by default when tkinter is available unless --no-gui is set)")
    parser.add_argument("--no-gui", action="store_true", help="Run in terminal CLI mode without opening a GUI window")
    args = parser.parse_args()

    want_gui = (args.gui or HAS_TK) and not args.no_gui
    abs_bus_dir = resolve_bus_dir(args.bus_dir)

    allow_ips = {"127.0.0.1", "::1"}
    if args.allow_ips.strip():
        for raw_ip in args.allow_ips.split(","):
            ip_clean = raw_ip.strip()
            if ip_clean:
                allow_ips.add(ip_clean)

    disallow_ips: Set[str] = set()
    if args.disallow_ips.strip():
        for raw_ip in args.disallow_ips.split(","):
            ip_clean = raw_ip.strip()
            if ip_clean:
                disallow_ips.add(ip_clean)

    protected_ports = set(DEFAULT_PROTECTED_PORTS)
    protected_ports.update({args.udp_port, args.tcp_port})
    if args.protected_ports.strip():
        for raw_p in args.protected_ports.split(","):
            p_clean = raw_p.strip()
            if p_clean.isdigit():
                val = int(p_clean)
                if 1 <= val <= 65535:
                    protected_ports.add(val)

    hold_queue_path = os.path.join(abs_bus_dir, "neuralese_hold_queue.json")
    allowlist_path = os.path.join(abs_bus_dir, "neuralese_allowlist.json")
    settings_path = os.path.join(abs_bus_dir, "neuralese_guardian_settings.json")

    net_defense = NetworkDefenseEngine(
        scan_port_threshold=args.scan_port_threshold,
        scan_window_sec=args.scan_window_sec,
        enable_firewall_block=args.firewall_block,
        dry_run=args.dry_run,
        allow_ips=allow_ips,
        disallow_ips=disallow_ips,
        block_cooldown_sec=args.block_cooldown_sec,
        gaming_mode=args.gaming_mode,
        interactive_prompt=not args.no_prompt and not want_gui,
        hold_queue_path=hold_queue_path,
        allowlist_path=allowlist_path,
        settings_path=settings_path,
        close_unused_ports=args.close_unused_ports,
        port_idle_sec=args.port_idle_sec,
        protected_ports=protected_ports,
    )

    watch_dirs = [abs_bus_dir]
    if args.watch_dirs.strip():
        watch_dirs = [d.strip() for d in args.watch_dirs.split(",") if d.strip()]

    trusted_paths = list(DEFAULT_TRUSTED_UPDATE_PATHS)
    if args.trusted_update_paths.strip():
        trusted_paths.extend([p.strip() for p in args.trusted_update_paths.split(",") if p.strip()])

    presence = LocalPresenceTracker(idle_window_sec=args.input_idle_sec)
    quarantine_dir = args.quarantine_dir or os.path.join(abs_bus_dir, "neuralese_quarantine")
    file_guard = FileIntegrityGuard(
        watch_dirs=watch_dirs,
        trusted_update_paths=trusted_paths,
        presence=presence,
        quarantine_dir=quarantine_dir,
        hold_file_alerts=args.hold_file_alerts,
        interactive_prompt=not args.no_prompt and not want_gui,
        hold_queue_path=hold_queue_path,
        allowlist_path=allowlist_path,
        dry_run=args.dry_run,
    )

    weights_path = args.weights_file or os.path.join(abs_bus_dir, "neuralese_guardian_weights.json")
    reasoner = HomeostaticReasoner(
        state_path=weights_path,
        persist=not args.no_persist_weights,
    )

    client = NeuraleseBusClient(
        args.udp_host,
        args.udp_port,
        args.tcp_host,
        args.tcp_port,
        dry_run=args.dry_run,
        cot_log_path=args.cot_log,
    )
    protector = SystemProtector(
        client,
        bus_dir=abs_bus_dir,
        cpu_limit=args.cpu_limit,
        ram_limit=args.ram_limit,
        max_db_mb=args.max_db_mb,
        auto_mitigate=not args.no_mitigate,
        horizon_sec=args.horizon_sec,
        min_confidence=args.min_confidence,
        reasoner=reasoner,
        net_defense=net_defense,
        file_guard=file_guard,
    )

    # Create initial settings/save files immediately if none exist yet
    protector.save_all_settings()

    print(f"[{GUARDIAN_ID}] Active data folder (auto-detected): {protector.bus_dir}")
    print(
        f"[{GUARDIAN_ID}] psutil={HAS_PSUTIL} | pynput={HAS_PYNPUT} | tk={HAS_TK} | "
        f"want_gui={want_gui} | dry_run={args.dry_run}"
    )
    if client.check_bus_reachable():
        print(f"[{GUARDIAN_ID}] Neuralese TCP proxy reachable at {args.tcp_host}:{args.tcp_port}")
    else:
        print(f"[{GUARDIAN_ID}] WARNING: Neuralese TCP proxy not detected on {args.tcp_host}:{args.tcp_port} yet (will keep trying).")

    client.register()
    time.sleep(0.3)

    policy_doc = (
        f"{GUARDIAN_ID} MONITORS host CPU, RAM, and network sockets. "
        f"{GUARDIAN_ID} EMITS THREAT_SIGNAL when CPU exceeds {args.cpu_limit}% or RAM exceeds {args.ram_limit}%."
    )
    ingest_resp = client.send_command(f"@CMD:INGEST {policy_doc}")
    print(f"[{GUARDIAN_ID}] Policy ingest status: {ingest_resp}")

    try:
        if want_gui:
            if not HAS_TK:
                print(f"[{GUARDIAN_ID}] tkinter not installed; running in CLI mode.")
            else:
                try:
                    gui = GuardianGuiPanel(protector, interval=args.interval)
                    gui.run()
                    return
                except Exception as exc:
                    print(f"[{GUARDIAN_ID}] GUI could not open ({exc}); falling back to CLI mode.")

        tick = 0
        while True:
            tick += 1
            protector.run_cycle(tick)
            time.sleep(max(0.5, args.interval))
    except KeyboardInterrupt:
        print(f"\n[{GUARDIAN_ID}] Shutting down cleanly.")
    finally:
        presence.stop()
        protector.save_all_settings()
        client.close()


if __name__ == "__main__":
    main()