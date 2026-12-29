#!/usr/bin/env python3
"""
Parametric Tesla Shaker & High-Voltage Impulse Simulator GUI (v11.0 - Predictive Reboot Suite)
Self-contained, single-file Tkinter application with:
- Zero file-input dependency: scans all incoming (listening/bound) and outgoing (active/established) TCP/UDP ports
- Optional inbound port filters (TCP/UDP/port allowlist) + non-blocking UDP & TCP telemetry listeners
- Optional outbound UDP & TCP broadcast streams for live closed-loop telemetry
- Adaptive LC resonance tuning + RK2 coupled mechanical shaker physics with zero-division & overflow guards
- Optional snapshot/export directory (OFF by default) plus independent atomic reboot checkpoint JSON
- Persistent online predictive risk model with bounded learning weights and explainable confidence
- Atomic output refreshes (JSON simulation, JSON port snapshot, CSV telemetry, CSV history, Markdown report, PNG waveform)
- Resilient dependency autoloading notes, graceful Tkinter/PIL fallbacks, and persistent JSON config (I:/ drive-aware)
"""

from __future__ import annotations

import csv
import ctypes
import datetime as _dt
import json
import math
import os
import queue
import socket
import subprocess
import sys
import threading
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

try:
    import tkinter as tk
    from tkinter import scrolledtext, ttk
    HAS_TK = True
except Exception:
    tk = None  # type: ignore
    scrolledtext = None  # type: ignore
    ttk = None  # type: ignore
    HAS_TK = False

try:
    from PIL import Image, ImageDraw, ImageTk
    HAS_PIL = True
except Exception:
    Image = None  # type: ignore
    ImageDraw = None  # type: ignore
    ImageTk = None  # type: ignore
    HAS_PIL = False

MU_0 = 4.0 * math.pi * 1e-7
EPS_0 = 8.854187817e-12
APP_VERSION = "11.0-predictive-reboot-snapshot-control"
CONFIG_FILE = Path(__file__).with_name("tesla_shaker_v9_config.json")
REBOOT_STATE_FILE = Path(__file__).with_name("tesla_shaker_reboot_state.json")


def ensure_admin() -> bool:
    """Offer Windows UAC elevation before starting the application.

    Returns True when already elevated or when elevation succeeds. Returns
    False when the user elects to continue without elevation. A failed or
    cancelled UAC launch exits with a clear Codex Sentinel message.
    Non-Windows platforms are left unchanged.
    """
    if os.name != "nt":
        return True

    try:
        if ctypes.windll.shell32.IsUserAnAdmin():
            return True

        # Use the native Windows prompt so this check works before Tk starts.
        answer = ctypes.windll.user32.MessageBoxW(
            None,
            "This simulator can use elevated permissions for certain network "
            "and system operations.\n\n"
            "Do you want to restart it as Administrator?\n\n"
            "Choose No to continue with standard permissions.",
            "Codex Sentinel — Administrator Access",
            0x00000004 | 0x00000020 | 0x00040000,  # YES/NO, question, foreground
        )

        if answer != 6:  # IDYES; IDNO continues without elevation.
            if answer == 7:
                print("[Codex Sentinel] Administrator elevation declined; continuing without elevation.")
            else:
                print("[Codex Sentinel] Elevation prompt could not be completed; continuing without elevation.")
            return True

        if getattr(sys, "frozen", False):
            executable = sys.executable
            parameters = subprocess.list2cmdline(sys.argv[1:])
        else:
            executable = sys.executable
            script = os.path.abspath(sys.argv[0])
            parameters = subprocess.list2cmdline([script, *sys.argv[1:]])

        shell_execute = ctypes.windll.shell32.ShellExecuteW
        shell_execute.restype = ctypes.c_void_p
        result = shell_execute(
            None,
            "runas",
            executable,
            parameters,
            None,
            1,
        )
        if result <= 32:
            if result == 5:
                reason = "UAC request was cancelled or access was denied."
            else:
                reason = f"Windows ShellExecuteW returned error code {result}."
            print(f"[Codex Sentinel] Elevation failed: {reason}")
            raise SystemExit(1)

        # The elevated process is now responsible for running the application.
        raise SystemExit(0)

    except SystemExit:
        raise
    except Exception as exc:
        print(f"[Codex Sentinel] Elevation failed: {exc}")
        raise SystemExit(1)


def _default_output_dir() -> Path:
    if os.name == "nt":
        drive_i = Path("I:/tesla_shaker_autonomous_out")
        if Path("I:/").exists():
            return drive_i
    return Path.cwd() / "tesla_shaker_autonomous_out"


def _parse_port_filter(raw: str) -> Set[int]:
    ports: Set[int] = set()
    for token in (raw or "").replace(";", ",").split(","):
        tok = token.strip()
        if not tok:
            continue
        if "-" in tok:
            parts = tok.split("-", 1)
            if parts[0].strip().isdigit() and parts[1].strip().isdigit():
                a, b = int(parts[0].strip()), int(parts[1].strip())
                lo, hi = max(1, min(a, b)), min(65535, max(a, b))
                if hi - lo <= 4096:
                    ports.update(range(lo, hi + 1))
        elif tok.isdigit():
            p = int(tok)
            if 1 <= p <= 65535:
                ports.add(p)
    return ports


def _parse_payload_text(text: str) -> Dict[str, Any]:
    parsed: Dict[str, Any] = {}
    clean = text.strip()
    if not clean:
        return parsed
    try:
        obj = json.loads(clean)
        if isinstance(obj, dict):
            if isinstance(obj.get("params"), dict):
                parsed.update(obj["params"])
            for k, v in obj.items():
                if k not in ("params", "metrics", "ports"):
                    parsed[k] = v
            return parsed
    except Exception:
        pass
    for line in clean.splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            parsed[k.strip()] = v.strip()
    return parsed


@dataclass
class ShakerParams:
    # Drive & coil
    voltage_v: float = 12000.0
    frequency_hz: float = 65000.0
    turns: int = 420
    coil_radius_m: float = 0.16
    coil_length_m: float = 0.45
    wire_resistance_ohm: float = 1.8
    # Capacitor / impulse
    capacitance_nf: float = 18.0
    spark_gap_losses: float = 0.08
    pulse_width_us: float = 25.0
    rep_rate_hz: float = 120.0
    # Mechanical shaker / mass-spring-damper
    moving_mass_kg: float = 3.2
    spring_stiffness_n_m: float = 48000.0
    damping_ns_m: float = 140.0
    coupling_factor: float = 0.32
    # Load & environment
    load_impedance_ohm: float = 50.0
    ambient_temp_c: float = 22.0
    q_factor_target: float = 85.0
    # Simulation controls
    sim_duration_ms: float = 5.0
    dt_us: float = 2.0
    # Autonomous port-driven loop controls
    auto_enabled: bool = True
    loop_interval_s: float = 2.5
    max_cycles: int = 0  # 0 = infinite until stopped
    adaptive_tuning: bool = True
    # Port-to-physics coupling: a bounded virtual force derived from observed
    # endpoint counts and port-number fingerprint (not physical network energy).
    port_physics_enabled: bool = True
    port_force_gain_n: float = 2.0
    port_force_limit_n: float = 8.0
    port_modulation_hz: float = 18.0
    port_virtual_activity: float = 0.0  # 0..1; controlled laboratory excitation
    port_scan_enabled: bool = True
    inbound_port_filter: str = ""
    outbound_port_filter: str = ""
    listen_host: str = "0.0.0.0"
    listen_port: int = 8765
    ingest_udp_listener: bool = True
    ingest_tcp_listener: bool = True
    tcp_listen_port: int = 8767
    emit_udp_enabled: bool = True
    emit_host: str = "127.0.0.1"
    emit_port: int = 8766
    emit_tcp_enabled: bool = False
    emit_tcp_host: str = "127.0.0.1"
    emit_tcp_port: int = 8768
    # Snapshot/export directory writes are opt-in. Reboot state is stored
    # separately beside the application and remains available when snapshots are OFF.
    snapshot_dir_enabled: bool = False
    output_dir: str = field(default_factory=lambda: str(_default_output_dir()))

    def clamped(self) -> "ShakerParams":
        p = ShakerParams(**asdict(self))
        p.voltage_v = max(1.0, min(1.0e7, float(p.voltage_v)))
        p.frequency_hz = max(1.0, min(5.0e7, float(p.frequency_hz)))
        p.turns = max(1, min(100000, int(p.turns)))
        p.coil_radius_m = max(0.005, min(10.0, float(p.coil_radius_m)))
        p.coil_length_m = max(0.01, min(20.0, float(p.coil_length_m)))
        p.wire_resistance_ohm = max(1e-4, min(1e5, float(p.wire_resistance_ohm)))
        p.capacitance_nf = max(0.01, min(1e6, float(p.capacitance_nf)))
        p.spark_gap_losses = max(0.0, min(0.95, float(p.spark_gap_losses)))
        p.pulse_width_us = max(0.05, min(1e5, float(p.pulse_width_us)))
        p.rep_rate_hz = max(0.1, min(1e6, float(p.rep_rate_hz)))
        p.moving_mass_kg = max(0.01, min(1e4, float(p.moving_mass_kg)))
        p.spring_stiffness_n_m = max(1.0, min(1e9, float(p.spring_stiffness_n_m)))
        p.damping_ns_m = max(0.0, min(1e7, float(p.damping_ns_m)))
        p.coupling_factor = max(0.0, min(1.0, float(p.coupling_factor)))
        p.load_impedance_ohm = max(0.01, min(1e6, float(p.load_impedance_ohm)))
        p.ambient_temp_c = max(-100.0, min(500.0, float(p.ambient_temp_c)))
        p.q_factor_target = max(1.0, min(1e5, float(p.q_factor_target)))
        p.sim_duration_ms = max(0.05, min(500.0, float(p.sim_duration_ms)))
        p.dt_us = max(0.2, min(250.0, float(p.dt_us)))
        p.loop_interval_s = max(0.2, min(3600.0, float(p.loop_interval_s)))
        p.max_cycles = max(0, int(p.max_cycles))
        p.port_force_gain_n = max(0.0, min(1000.0, float(p.port_force_gain_n)))
        p.port_force_limit_n = max(0.0, min(1000.0, float(p.port_force_limit_n)))
        p.port_modulation_hz = max(0.1, min(500.0, float(p.port_modulation_hz)))
        p.port_virtual_activity = max(0.0, min(1.0, float(p.port_virtual_activity)))
        p.listen_port = max(1, min(65535, int(p.listen_port)))
        p.tcp_listen_port = max(1, min(65535, int(p.tcp_listen_port)))
        p.emit_port = max(1, min(65535, int(p.emit_port)))
        p.emit_tcp_port = max(1, min(65535, int(p.emit_tcp_port)))
        return p


@dataclass
class PortSnapshot:
    inbound_listening: List[Dict[str, Any]]
    outbound_active: List[Dict[str, Any]]
    inbound_port_count: int
    outbound_port_count: int
    source_method: str
    inbound_filtered: bool = False
    outbound_filtered: bool = False


@dataclass
class SimResult:
    cycle: int
    timestamp_utc: str
    source_label: str
    inbound_ports: List[int]
    outbound_ports: List[int]
    inductance_uh: float
    resonant_freq_khz: float
    q_factor: float
    peak_current_a: float
    stored_energy_j: float
    delivered_power_w: float
    mech_natural_hz: float
    peak_disp_mm: float
    peak_vel_m_s: float
    peak_accel_g: float
    thermal_rise_c: float
    stability_score: float
    time_ms: List[float]
    current_a: List[float]
    disp_mm: List[float]
    voltage_kv: List[float]
    notes: List[str]
    port_activity_index: float = 0.0
    port_drive_force_peak_n: float = 0.0
    port_drive_frequency_hz: float = 0.0
    port_fingerprint_phase_rad: float = 0.0
    baseline_peak_disp_mm: float = 0.0
    baseline_peak_accel_g: float = 0.0
    port_coupling_delta_accel_g: float = 0.0
    port_coupling_delta_stability: float = 0.0
    predicted_next_risk: float = 0.0
    predicted_next_stability: float = 100.0
    learning_confidence: float = 0.0
    learned_risk_trend: float = 0.0


class PredictiveLearningEngine:
    """Small online risk model with bounded weights and reboot-persistent state.

    It learns from measured simulator outcomes. Predictions are advisory: the
    model never silently changes physical parameters or safety limits.
    """
    FEATURE_NAMES = ("acceleration", "displacement", "port_activity", "force_ratio", "instability")

    def __init__(self) -> None:
        self.weights = [0.18, 0.12, 0.10, 0.12, 0.48]
        self.bias = -0.25
        self.learning_rate = 0.035
        self.samples = 0
        self.previous_risk = 0.0
        self.last_prediction = 0.0
        self.last_error = 0.0

    @staticmethod
    def _sigmoid(value: float) -> float:
        value = max(-20.0, min(20.0, value))
        return 1.0 / (1.0 + math.exp(-value))

    def _features(self, result: "SimResult", params: "ShakerParams") -> List[float]:
        accel = min(1.0, max(0.0, result.peak_accel_g / 100.0))
        disp = min(1.0, max(0.0, result.peak_disp_mm / 10.0))
        activity = min(1.0, max(0.0, result.port_activity_index))
        force_ratio = (result.port_drive_force_peak_n / max(1e-9, params.port_force_limit_n)) if params.port_force_limit_n > 0 else 0.0
        instability = min(1.0, max(0.0, (100.0 - result.stability_score) / 100.0))
        return [accel, disp, activity, min(1.0, max(0.0, force_ratio)), instability]

    def observe(self, result: "SimResult", params: "ShakerParams") -> None:
        x = self._features(result, params)
        prior_samples = self.samples
        prior_risk = self.previous_risk
        # The training target is a transparent blend of measured stress and
        # instability, not an external or hidden label.
        target = min(1.0, max(0.0,
            0.30 * x[0] + 0.15 * x[1] + 0.10 * x[2] + 0.10 * x[3] + 0.35 * x[4]))
        prediction = self._sigmoid(self.bias + sum(w * v for w, v in zip(self.weights, x)))
        error = target - prediction
        self.bias = max(-4.0, min(4.0, self.bias + self.learning_rate * error))
        for i, value in enumerate(x):
            self.weights[i] = max(-2.0, min(2.0, self.weights[i] + self.learning_rate * error * value))
        self.samples += 1
        self.last_error = abs(error)
        self.last_prediction = prediction
        self.previous_risk = target

        # Predict the next cycle using the observed cycle-to-cycle risk trend.
        trend = max(-0.20, min(0.20, target - prior_risk)) if prior_samples else 0.0
        next_risk = min(1.0, max(0.0, prediction + 0.35 * trend))
        result.predicted_next_risk = next_risk
        result.predicted_next_stability = 100.0 * (1.0 - next_risk)
        result.learning_confidence = min(0.99, self.samples / (self.samples + 12.0))
        result.learned_risk_trend = trend
        result.notes.append(
            f"Predictive learner: next-cycle risk={next_risk:.3f}, "
            f"stability outlook={result.predicted_next_stability:.1f}/100, "
            f"confidence={result.learning_confidence:.0%}, samples={self.samples}."
        )

    def to_dict(self) -> Dict[str, Any]:
        return {
            "weights": list(self.weights), "bias": self.bias,
            "learning_rate": self.learning_rate, "samples": self.samples,
            "previous_risk": self.previous_risk,
            "last_prediction": self.last_prediction, "last_error": self.last_error,
            "feature_names": list(self.FEATURE_NAMES),
        }

    def load_dict(self, data: Dict[str, Any]) -> None:
        try:
            weights = data.get("weights", self.weights)
            if isinstance(weights, list) and len(weights) == len(self.weights):
                self.weights = [max(-2.0, min(2.0, float(v))) for v in weights]
            self.bias = max(-4.0, min(4.0, float(data.get("bias", self.bias))))
            self.learning_rate = max(0.001, min(0.1, float(data.get("learning_rate", self.learning_rate))))
            self.samples = max(0, int(data.get("samples", self.samples)))
            self.previous_risk = min(1.0, max(0.0, float(data.get("previous_risk", 0.0))))
            self.last_prediction = min(1.0, max(0.0, float(data.get("last_prediction", 0.0))))
            self.last_error = min(1.0, max(0.0, float(data.get("last_error", 0.0))))
        except Exception:
            # Corrupt/incompatible learner state falls back to safe defaults.
            self.__init__()


class PortInspector:
    """Inspects all incoming (listening/bound) and outgoing (active/established) ports."""

    @staticmethod
    def scan(
        inbound_filter: Optional[Set[int]] = None,
        outbound_filter: Optional[Set[int]] = None,
    ) -> PortSnapshot:
        inbound: List[Dict[str, Any]] = []
        outbound: List[Dict[str, Any]] = []
        method = "proc_net"

        if os.name == "nt":
            method = "netstat"
            inbound, outbound = PortInspector._scan_windows_netstat()
        else:
            inbound, outbound = PortInspector._scan_posix_proc()
            if not inbound and not outbound:
                method = "ss_netstat"
                inbound, outbound = PortInspector._scan_posix_fallback()

        def dedup(rows: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
            seen = set()
            out = []
            for r in rows:
                key = (r.get("proto"), r.get("local_addr"), r.get("remote_addr"), r.get("state"))
                if key not in seen:
                    seen.add(key)
                    out.append(r)
            return out

        inbound = dedup(inbound)
        outbound = dedup(outbound)

        in_filtered = False
        out_filtered = False
        if inbound_filter:
            in_filtered = True
            inbound = [r for r in inbound if r.get("local_port") in inbound_filter]
        if outbound_filter:
            out_filtered = True
            outbound = [r for r in outbound if r.get("remote_port") in outbound_filter]

        in_ports = sorted({int(r["local_port"]) for r in inbound if r.get("local_port") is not None})
        out_ports = sorted({int(r["remote_port"]) for r in outbound if r.get("remote_port") is not None})

        return PortSnapshot(
            inbound_listening=inbound,
            outbound_active=outbound,
            inbound_port_count=len(in_ports),
            outbound_port_count=len(out_ports),
            source_method=method,
            inbound_filtered=in_filtered,
            outbound_filtered=out_filtered,
        )

    @staticmethod
    def _split_host_port(addr: str) -> Tuple[str, Optional[int]]:
        addr = addr.strip()
        if not addr or addr in ("*:*", "0.0.0.0:*", "[::]:*"):
            return addr, None
        if addr.startswith("[") and "]:" in addr:
            h, p = addr.rsplit("]:", 1)
            return h + "]", int(p) if p.isdigit() else None
        if ":" in addr:
            h, p = addr.rsplit(":", 1)
            return h, int(p) if p.isdigit() else None
        return addr, None

    @classmethod
    def _scan_windows_netstat(cls) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
        inbound: List[Dict[str, Any]] = []
        outbound: List[Dict[str, Any]] = []
        try:
            proc = subprocess.run(
                ["netstat", "-ano"],
                capture_output=True,
                text=True,
                timeout=4,
                errors="replace",
            )
            for line in proc.stdout.splitlines():
                parts = line.split()
                if len(parts) < 4:
                    continue
                proto = parts[0].upper()
                if proto not in ("TCP", "UDP"):
                    continue
                local_raw = parts[1]
                local_h, local_p = cls._split_host_port(local_raw)
                if proto == "TCP" and len(parts) >= 5:
                    remote_raw = parts[2]
                    state = parts[3].upper()
                    pid = parts[4] if parts[4].isdigit() else ""
                    remote_h, remote_p = cls._split_host_port(remote_raw)
                    row = {
                        "proto": proto,
                        "local_addr": local_raw,
                        "local_host": local_h,
                        "local_port": local_p,
                        "remote_addr": remote_raw,
                        "remote_host": remote_h,
                        "remote_port": remote_p,
                        "state": state,
                        "pid": pid,
                    }
                    if state in ("LISTENING", "LISTEN"):
                        inbound.append(row)
                    elif state in ("ESTABLISHED", "SYN_SENT", "TIME_WAIT", "FIN_WAIT_1", "FIN_WAIT_2"):
                        outbound.append(row)
                elif proto == "UDP":
                    pid = parts[3] if parts[3].isdigit() else ""
                    inbound.append({
                        "proto": proto,
                        "local_addr": local_raw,
                        "local_host": local_h,
                        "local_port": local_p,
                        "remote_addr": parts[2] if len(parts) > 2 else "*:*",
                        "remote_host": "*",
                        "remote_port": None,
                        "state": "BOUND",
                        "pid": pid,
                    })
        except Exception:
            pass
        return inbound, outbound

    @classmethod
    def _parse_hex_addr(cls, token: str) -> Tuple[str, Optional[int]]:
        if ":" not in token:
            return token, None
        ip_hex, port_hex = token.split(":", 1)
        try:
            port = int(port_hex, 16)
        except ValueError:
            port = None
        if len(ip_hex) == 8:
            try:
                raw = bytes.fromhex(ip_hex)
                ip = socket.inet_ntoa(raw[::-1])
            except Exception:
                ip = ip_hex
        else:
            ip = ip_hex
        return ip, port

    @classmethod
    def _scan_posix_proc(cls) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
        inbound: List[Dict[str, Any]] = []
        outbound: List[Dict[str, Any]] = []
        tcp_states = {
            "0A": "LISTEN",
            "01": "ESTABLISHED",
            "02": "SYN_SENT",
            "06": "TIME_WAIT",
        }
        for path, proto in [("/proc/net/tcp", "TCP"), ("/proc/net/tcp6", "TCP6"), ("/proc/net/udp", "UDP")]:
            p = Path(path)
            if not p.exists():
                continue
            try:
                lines = p.read_text(encoding="utf-8", errors="replace").splitlines()[1:]
            except Exception:
                continue
            for line in lines:
                parts = line.split()
                if len(parts) < 4:
                    continue
                lh, lp = cls._parse_hex_addr(parts[1])
                rh, rp = cls._parse_hex_addr(parts[2])
                st = tcp_states.get(parts[3].upper(), parts[3].upper())
                row = {
                    "proto": proto,
                    "local_addr": f"{lh}:{lp}",
                    "local_host": lh,
                    "local_port": lp,
                    "remote_addr": f"{rh}:{rp}",
                    "remote_host": rh,
                    "remote_port": rp,
                    "state": "BOUND" if proto == "UDP" else st,
                    "pid": "",
                }
                if proto == "UDP" or st == "LISTEN":
                    inbound.append(row)
                elif st in ("ESTABLISHED", "SYN_SENT", "TIME_WAIT"):
                    outbound.append(row)
        return inbound, outbound

    @classmethod
    def _scan_posix_fallback(cls) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
        inbound: List[Dict[str, Any]] = []
        outbound: List[Dict[str, Any]] = []
        for cmd in (["ss", "-tulnp"], ["netstat", "-tuln"]):
            try:
                proc = subprocess.run(cmd, capture_output=True, text=True, timeout=3, errors="replace")
                if proc.returncode != 0:
                    continue
                for line in proc.stdout.splitlines()[1:]:
                    parts = line.split()
                    if len(parts) < 5:
                        continue
                    proto = parts[0].upper()
                    local_raw = parts[4] if cmd[0] == "ss" else parts[3]
                    lh, lp = cls._split_host_port(local_raw)
                    inbound.append({
                        "proto": proto,
                        "local_addr": local_raw,
                        "local_host": lh,
                        "local_port": lp,
                        "remote_addr": "*:*",
                        "remote_host": "*",
                        "remote_port": None,
                        "state": "LISTEN",
                        "pid": "",
                    })
                break
            except Exception:
                continue
        return inbound, outbound


class UdpPortIngestor:
    """Non-blocking UDP socket listener that ingests JSON/key=value telemetry from an incoming port."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._sock: Optional[socket.socket] = None
        self._bound_addr: Optional[Tuple[str, int]] = None
        self._thread: Optional[threading.Thread] = None
        self._stop = threading.Event()
        self._latest_payload: Dict[str, Any] = {}
        self._packets_received = 0
        self._last_error = ""

    def ensure_bound(self, host: str, port: int) -> None:
        target = (host or "0.0.0.0", int(port))
        with self._lock:
            if self._sock is not None and self._bound_addr == target:
                return
            self._close_locked()
            try:
                s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                s.settimeout(0.25)
                s.bind(target)
                self._sock = s
                self._bound_addr = target
                self._last_error = ""
                self._stop.clear()
                self._thread = threading.Thread(target=self._recv_loop, name="UdpPortIngestor", daemon=True)
                self._thread.start()
            except Exception as exc:
                self._last_error = str(exc)
                self._sock = None
                self._bound_addr = None

    def _close_locked(self) -> None:
        self._stop.set()
        if self._sock is not None:
            try:
                self._sock.close()
            except Exception:
                pass
            self._sock = None
        self._bound_addr = None

    def close(self) -> None:
        with self._lock:
            self._close_locked()

    def _recv_loop(self) -> None:
        while not self._stop.is_set():
            with self._lock:
                sock = self._sock
            if sock is None:
                break
            try:
                data, _addr = sock.recvfrom(65535)
            except socket.timeout:
                continue
            except OSError:
                break
            parsed = _parse_payload_text(data.decode("utf-8", errors="replace"))
            if parsed:
                with self._lock:
                    self._latest_payload = parsed
                    self._packets_received += 1

    def consume_payload(self) -> Tuple[Dict[str, Any], int, str]:
        with self._lock:
            payload = dict(self._latest_payload)
            self._latest_payload.clear()
            return payload, self._packets_received, self._last_error


class TcpPortIngestor:
    """Non-blocking TCP listener that ingests newline-delimited JSON/key=value telemetry."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._sock: Optional[socket.socket] = None
        self._bound_addr: Optional[Tuple[str, int]] = None
        self._thread: Optional[threading.Thread] = None
        self._stop = threading.Event()
        self._latest_payload: Dict[str, Any] = {}
        self._frames_received = 0
        self._last_error = ""

    def ensure_bound(self, host: str, port: int) -> None:
        target = (host or "0.0.0.0", int(port))
        with self._lock:
            if self._sock is not None and self._bound_addr == target:
                return
            self._close_locked()
            try:
                s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
                s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                s.settimeout(0.25)
                s.bind(target)
                s.listen(8)
                self._sock = s
                self._bound_addr = target
                self._last_error = ""
                self._stop.clear()
                self._thread = threading.Thread(target=self._accept_loop, name="TcpPortIngestor", daemon=True)
                self._thread.start()
            except Exception as exc:
                self._last_error = str(exc)
                self._sock = None
                self._bound_addr = None

    def _close_locked(self) -> None:
        self._stop.set()
        if self._sock is not None:
            try:
                self._sock.close()
            except Exception:
                pass
            self._sock = None
        self._bound_addr = None

    def close(self) -> None:
        with self._lock:
            self._close_locked()

    def _accept_loop(self) -> None:
        while not self._stop.is_set():
            with self._lock:
                sock = self._sock
            if sock is None:
                break
            try:
                conn, _addr = sock.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            try:
                conn.settimeout(0.5)
                chunks: List[bytes] = []
                while True:
                    data = conn.recv(4096)
                    if not data:
                        break
                    chunks.append(data)
                    if b"\n" in data or sum(len(c) for c in chunks) > 65535:
                        break
                parsed = _parse_payload_text(b"".join(chunks).decode("utf-8", errors="replace"))
                if parsed:
                    with self._lock:
                        self._latest_payload = parsed
                        self._frames_received += 1
            except Exception:
                pass
            finally:
                try:
                    conn.close()
                except Exception:
                    pass

    def consume_payload(self) -> Tuple[Dict[str, Any], int, str]:
        with self._lock:
            payload = dict(self._latest_payload)
            self._latest_payload.clear()
            return payload, self._frames_received, self._last_error


class PortPhysicsCoupler:
    """Maps observed port topology into a bounded, reproducible virtual force."""

    @staticmethod
    def derive(ports: PortSnapshot, params: ShakerParams) -> Tuple[float, float, float]:
        inbound = ports.inbound_listening
        outbound = ports.outbound_active
        # Saturating activity index prevents a large port count from dominating.
        in_score = 1.0 - math.exp(-max(0, len(inbound)) / 8.0)
        out_score = 1.0 - math.exp(-max(0, len(outbound)) / 12.0)
        activity = 0.65 * in_score + 0.35 * out_score
        activity = max(activity, params.port_virtual_activity if params.port_physics_enabled else 0.0)

        # Stable topology fingerprint: endpoint port numbers determine phase.
        numbers = []
        for row in inbound:
            value = row.get("local_port")
            if value is not None:
                numbers.append(int(value))
        for row in outbound:
            value = row.get("remote_port")
            if value is not None:
                numbers.append(int(value))
        if numbers:
            fingerprint = sum((n % 997) * (i + 1) for i, n in enumerate(sorted(numbers)))
            phase = (fingerprint % 6283) / 1000.0
            mean_port = sum(numbers) / len(numbers)
            frequency = params.port_modulation_hz * (0.75 + 0.5 * ((mean_port % 997) / 997.0))
        else:
            phase = 0.0
            frequency = params.port_modulation_hz
        return min(1.0, max(0.0, activity)), frequency, phase


class TeslaShakerSimulator:
    """Physics + coupled mechanical shaker simulator with numerical guards."""

    @staticmethod
    def run(
        params: ShakerParams,
        ports: PortSnapshot,
        cycle: int = 1,
        source_label: str = "ports_stream",
        extra_notes: Optional[List[str]] = None,
    ) -> SimResult:
        p = params.clamped()
        notes: List[str] = list(extra_notes or [])
        port_activity, port_drive_hz, port_phase = PortPhysicsCoupler.derive(ports, p)
        port_force_peak = min(p.port_force_limit_n, p.port_force_gain_n * port_activity) if p.port_physics_enabled else 0.0
        notes.append(
            f"Port physics: {'ON' if p.port_physics_enabled else 'OFF'} | activity={port_activity:.3f} "
            f"| virtual force peak={port_force_peak:.3f} N | modulation={port_drive_hz:.2f} Hz."
        )

        r = p.coil_radius_m
        l = p.coil_length_m
        n = float(p.turns)
        inductance_h = max(1e-9, (MU_0 * (n ** 2) * math.pi * (r ** 2)) / (l + 0.9 * r))

        cap_f = p.capacitance_nf * 1e-9
        res_hz = 1.0 / (2.0 * math.pi * math.sqrt(inductance_h * cap_f))
        omega_drive = 2.0 * math.pi * p.frequency_hz

        skin_factor = 1.0 + 0.05 * math.sqrt(p.frequency_hz / 1000.0)
        r_eff = max(0.05, p.wire_resistance_ohm * skin_factor + p.load_impedance_ohm * 0.02)

        x_l = omega_drive * inductance_h
        x_c = 1.0 / max(1e-12, omega_drive * cap_f)
        z_mag = math.sqrt(r_eff ** 2 + (x_l - x_c) ** 2)

        q_factor = max(0.5, min(5000.0, (math.sqrt(inductance_h / cap_f) / r_eff) * (1.0 - 0.5 * p.spark_gap_losses)))
        v_eff = p.voltage_v * (1.0 - p.spark_gap_losses)
        peak_current_a = min(1e6, v_eff / max(1e-3, z_mag))
        stored_energy_j = 0.5 * cap_f * (p.voltage_v ** 2)
        delivered_power_w = 0.5 * (peak_current_a ** 2) * r_eff * min(1.0, p.pulse_width_us * 1e-6 * p.rep_rate_hz)

        m = p.moving_mass_kg
        k = p.spring_stiffness_n_m
        c = p.damping_ns_m
        mech_natural_hz = math.sqrt(k / m) / (2.0 * math.pi)

        dt = p.dt_us * 1e-6
        total_t = p.sim_duration_ms * 1e-3
        steps = max(10, min(6000, int(total_t / dt)))
        stride = max(1, steps // 400)

        x = 0.0
        v = 0.0
        peak_x = 0.0
        peak_v = 0.0
        peak_a = 0.0

        time_ms: List[float] = []
        current_a: List[float] = []
        disp_mm: List[float] = []
        voltage_kv: List[float] = []

        force_scale = p.coupling_factor * (MU_0 * (n ** 2) / max(0.05, l)) * 0.08

        for i in range(steps):
            t = i * dt
            env = math.exp(-t / max(1e-5, p.pulse_width_us * 2.5e-6))
            i_t = peak_current_a * math.sin(omega_drive * t) * env
            v_t = (v_eff * math.cos(omega_drive * t) * env) / 1000.0

            f_em1 = force_scale * (i_t ** 2) * math.sin(2.0 * math.pi * mech_natural_hz * t + 0.2)
            f_port1 = port_force_peak * math.sin(2.0 * math.pi * port_drive_hz * t + port_phase)
            f1 = f_em1 + f_port1
            a1 = (f1 - c * v - k * x) / m

            x_mid = x + 0.5 * dt * v
            v_mid = v + 0.5 * dt * a1
            t_mid = t + 0.5 * dt
            f_em2 = force_scale * (i_t ** 2) * math.sin(2.0 * math.pi * mech_natural_hz * t_mid + 0.2)
            f_port2 = port_force_peak * math.sin(2.0 * math.pi * port_drive_hz * t_mid + port_phase)
            f2 = f_em2 + f_port2
            a2 = (f2 - c * v_mid - k * x_mid) / m

            x = x + dt * v_mid
            v = v + dt * a2

            if not (math.isfinite(x) and math.isfinite(v)):
                x, v = 0.0, 0.0
                notes.append("Numerical guard reset on shaker state.")
                break

            peak_x = max(peak_x, abs(x))
            peak_v = max(peak_v, abs(v))
            peak_a = max(peak_a, abs(a2))

            if i % stride == 0:
                time_ms.append(round(t * 1000.0, 5))
                current_a.append(round(i_t, 4))
                disp_mm.append(round(x * 1000.0, 5))
                voltage_kv.append(round(v_t, 4))

        accel_g = peak_a / 9.80665
        thermal_rise_c = min(400.0, (delivered_power_w * 0.15) / max(1.0, m * 450.0) * 1000.0)

        q_err = abs(q_factor - p.q_factor_target) / max(1.0, p.q_factor_target)
        thermal_pen = max(0.0, (thermal_rise_c - 45.0) / 150.0)
        accel_pen = max(0.0, (accel_g - 80.0) / 400.0)
        stability = max(0.0, min(100.0, 100.0 * (1.0 - 0.35 * min(1.0, q_err) - 0.35 * thermal_pen - 0.30 * accel_pen)))

        inbound_ports = sorted({int(r["local_port"]) for r in ports.inbound_listening if r.get("local_port") is not None})
        outbound_ports = sorted({int(r["remote_port"]) for r in ports.outbound_active if r.get("remote_port") is not None})

        ts = _dt.datetime.now(_dt.timezone.utc).isoformat(timespec="seconds")
        return SimResult(
            cycle=cycle,
            timestamp_utc=ts,
            source_label=source_label,
            inbound_ports=inbound_ports,
            outbound_ports=outbound_ports,
            inductance_uh=inductance_h * 1e6,
            resonant_freq_khz=res_hz / 1000.0,
            q_factor=q_factor,
            peak_current_a=peak_current_a,
            stored_energy_j=stored_energy_j,
            delivered_power_w=delivered_power_w,
            mech_natural_hz=mech_natural_hz,
            peak_disp_mm=peak_x * 1000.0,
            peak_vel_m_s=peak_v,
            peak_accel_g=accel_g,
            thermal_rise_c=thermal_rise_c,
            stability_score=stability,
            time_ms=time_ms,
            current_a=current_a,
            disp_mm=disp_mm,
            voltage_kv=voltage_kv,
            notes=notes,
            port_activity_index=port_activity,
            port_drive_force_peak_n=port_force_peak,
            port_drive_frequency_hz=port_drive_hz,
            port_fingerprint_phase_rad=port_phase,
        )


class AutonomousPortEngine:
    """Closed-loop port-driven controller: scan ports & ingest UDP/TCP -> adapt -> simulate -> emit & refresh outputs."""

    def __init__(
        self,
        initial_params: ShakerParams,
        on_cycle_complete: Optional[Callable[[ShakerParams, PortSnapshot, SimResult, Dict[str, str]], None]] = None,
    ) -> None:
        self.params = initial_params.clamped()
        self.on_cycle_complete = on_cycle_complete
        self._lock = threading.Lock()
        self._stop_event = threading.Event()
        self._thread: Optional[threading.Thread] = None
        self._cycle = 0
        self._udp_ingestor = UdpPortIngestor()
        self._tcp_ingestor = TcpPortIngestor()
        self._last_ports: Optional[PortSnapshot] = None
        self._last_result: Optional[SimResult] = None
        self._last_paths: Dict[str, str] = {}
        self.learning = PredictiveLearningEngine()
        self._restore_reboot_checkpoint()

    def _restore_reboot_checkpoint(self) -> None:
        if not REBOOT_STATE_FILE.exists():
            return
        try:
            state = json.loads(REBOOT_STATE_FILE.read_text(encoding="utf-8"))
            if isinstance(state, dict):
                self._cycle = max(0, int(state.get("cycle", 0)))
                learner_state = state.get("learning", {})
                if isinstance(learner_state, dict):
                    self.learning.load_dict(learner_state)
        except Exception as exc:
            print(f"[Codex Sentinel] Reboot checkpoint could not be loaded: {exc}", file=sys.stderr)

    def _save_reboot_checkpoint(self, params: ShakerParams) -> None:
        """Atomically persist restart settings and learned model independently of snapshots."""
        try:
            safe_params = asdict(params.clamped())
            # Never auto-resume network listeners after a machine/application reboot.
            safe_params["auto_enabled"] = False
            payload = {
                "schema_version": 1,
                "app_version": APP_VERSION,
                "saved_at_utc": _dt.datetime.now(_dt.timezone.utc).isoformat(timespec="seconds"),
                "cycle": self._cycle,
                "params": safe_params,
                "learning": self.learning.to_dict(),
                "restart_policy": "restore settings and learning; require manual Start Auto Loop",
            }
            tmp = REBOOT_STATE_FILE.with_suffix(REBOOT_STATE_FILE.suffix + ".tmp")
            tmp.write_text(json.dumps(payload, indent=2), encoding="utf-8")
            os.replace(tmp, REBOOT_STATE_FILE)
        except Exception as exc:
            print(f"[Codex Sentinel] Reboot checkpoint save failed: {exc}", file=sys.stderr)

    def update_params(self, new_params: ShakerParams) -> None:
        with self._lock:
            self.params = new_params.clamped()

    def get_params(self) -> ShakerParams:
        with self._lock:
            return self.params.clamped()

    def start(self) -> None:
        if self._thread and self._thread.is_alive():
            return
        self._stop_event.clear()
        self._thread = threading.Thread(target=self._run_loop, name="AutonomousPortLoop", daemon=True)
        self._thread.start()

    def stop(self) -> None:
        self._stop_event.set()
        self._udp_ingestor.close()
        self._tcp_ingestor.close()
        if self._thread and self._thread.is_alive():
            self._thread.join(timeout=3.0)

    def is_running(self) -> bool:
        return bool(self._thread and self._thread.is_alive() and not self._stop_event.is_set())

    @staticmethod
    def _apply_payload(target: ShakerParams, payload: Dict[str, Any]) -> int:
        applied = 0
        protected = {"output_dir", "listen_host", "emit_host", "emit_tcp_host"}
        for k, v in payload.items():
            if hasattr(target, k) and k not in protected:
                cur = getattr(target, k)
                try:
                    if isinstance(cur, bool):
                        setattr(target, k, str(v).strip().lower() in ("1", "true", "yes", "on"))
                    elif isinstance(cur, int):
                        setattr(target, k, int(float(v)))
                    elif isinstance(cur, float):
                        setattr(target, k, float(v))
                    else:
                        setattr(target, k, str(v))
                    applied += 1
                except Exception:
                    pass
        return applied

    def run_once(self) -> Tuple[ShakerParams, PortSnapshot, SimResult, Dict[str, str]]:
        with self._lock:
            self._cycle += 1
            cycle = self._cycle
            base = self.params.clamped()

        notes: List[str] = []
        sources: List[str] = []

        # 1. Inspect all incoming & outgoing ports (with optional allowlist filters)
        in_filter = _parse_port_filter(base.inbound_port_filter)
        out_filter = _parse_port_filter(base.outbound_port_filter)
        if base.port_scan_enabled:
            ports = PortInspector.scan(inbound_filter=in_filter or None, outbound_filter=out_filter or None)
        else:
            ports = PortSnapshot([], [], 0, 0, "disabled")
        notes.append(
            f"Ports ({ports.source_method}): in={ports.inbound_port_count} listening, out={ports.outbound_port_count} active."
        )

        # 2. Ingest live telemetry from incoming UDP and TCP ports
        tuned = base.clamped()
        if base.ingest_udp_listener:
            self._udp_ingestor.ensure_bound(base.listen_host, base.listen_port)
            payload, pkt_count, err = self._udp_ingestor.consume_payload()
            if err:
                notes.append(f"UDP listen warn ({base.listen_host}:{base.listen_port}): {err}")
            elif payload:
                applied = self._apply_payload(tuned, payload)
                sources.append(f"udp:{base.listen_port}")
                notes.append(f"Ingested {applied} param(s) from UDP:{base.listen_port} (pkts={pkt_count}).")
        else:
            self._udp_ingestor.close()

        if base.ingest_tcp_listener:
            self._tcp_ingestor.ensure_bound(base.listen_host, base.tcp_listen_port)
            payload, frame_count, err = self._tcp_ingestor.consume_payload()
            if err:
                notes.append(f"TCP listen warn ({base.listen_host}:{base.tcp_listen_port}): {err}")
            elif payload:
                applied = self._apply_payload(tuned, payload)
                sources.append(f"tcp:{base.tcp_listen_port}")
                notes.append(f"Ingested {applied} param(s) from TCP:{base.tcp_listen_port} (frames={frame_count}).")
        else:
            self._tcp_ingestor.close()

        tuned = tuned.clamped()
        source_label = "+".join(sources) if sources else "ports_scan"

        # 3. Optional closed-loop adaptive resonance tuning
        if tuned.adaptive_tuning:
            l_h = (MU_0 * (tuned.turns ** 2) * math.pi * (tuned.coil_radius_m ** 2)) / (tuned.coil_length_m + 0.9 * tuned.coil_radius_m)
            c_f = tuned.capacitance_nf * 1e-9
            f_res = 1.0 / (2.0 * math.pi * math.sqrt(max(1e-12, l_h * c_f)))
            delta = (f_res - tuned.frequency_hz) * 0.08
            tuned.frequency_hz = max(1.0, min(5.0e7, tuned.frequency_hz + delta))
            notes.append(f"Adaptive loop nudged f_drive -> {tuned.frequency_hz/1000.0:.2f} kHz (f_res={f_res/1000.0:.2f} kHz).")

        # 4. Run simulator
        result = TeslaShakerSimulator.run(tuned, ports, cycle=cycle, source_label=source_label, extra_notes=notes)
        if tuned.port_physics_enabled:
            # Counterfactual digital twin: same inputs, same initial state, but
            # port-derived force disabled. This isolates the effect of coupling.
            baseline_params = ShakerParams(**asdict(tuned))
            baseline_params.port_physics_enabled = False
            baseline_params.port_virtual_activity = 0.0
            baseline = TeslaShakerSimulator.run(
                baseline_params, ports, cycle=cycle, source_label="counterfactual_no_port_force"
            )
            result.baseline_peak_disp_mm = baseline.peak_disp_mm
            result.baseline_peak_accel_g = baseline.peak_accel_g
            result.port_coupling_delta_accel_g = result.peak_accel_g - baseline.peak_accel_g
            result.port_coupling_delta_stability = result.stability_score - baseline.stability_score
            result.notes.append(
                f"Counterfactual twin: port coupling changed peak acceleration by "
                f"{result.port_coupling_delta_accel_g:+.4f} g versus the same run with port force disabled."
            )

        # 5. Learn from this cycle and persist restart state. The learner only
        # predicts; it does not autonomously raise force or voltage settings.
        self.learning.observe(result, tuned)
        self._save_reboot_checkpoint(tuned)

        # 6. Optional snapshot/export directory (OFF by default).
        paths = self._refresh_outputs(tuned, ports, result)
        if tuned.emit_udp_enabled:
            self._emit_udp(tuned, ports, result)
        if tuned.emit_tcp_enabled:
            self._emit_tcp(tuned, ports, result)

        with self._lock:
            self.params = tuned
            self._last_ports = ports
            self._last_result = result
            self._last_paths = paths

        if self.on_cycle_complete:
            try:
                self.on_cycle_complete(tuned, ports, result, paths)
            except Exception:
                pass
        return tuned, ports, result, paths

    def _build_packet(self, params: ShakerParams, ports: PortSnapshot, result: SimResult) -> Dict[str, Any]:
        return {
            "version": APP_VERSION,
            "cycle": result.cycle,
            "timestamp_utc": result.timestamp_utc,
            "source_label": result.source_label,
            "inbound_ports": result.inbound_ports,
            "outbound_ports": result.outbound_ports,
            "metrics": {
                "resonant_freq_khz": round(result.resonant_freq_khz, 4),
                "q_factor": round(result.q_factor, 4),
                "peak_current_a": round(result.peak_current_a, 4),
                "delivered_power_w": round(result.delivered_power_w, 4),
                "peak_disp_mm": round(result.peak_disp_mm, 5),
                "peak_accel_g": round(result.peak_accel_g, 4),
                "stability_score": round(result.stability_score, 2),
                "port_activity_index": round(result.port_activity_index, 4),
                "port_drive_force_peak_n": round(result.port_drive_force_peak_n, 5),
                "port_drive_frequency_hz": round(result.port_drive_frequency_hz, 4),
                "port_coupling_delta_accel_g": round(result.port_coupling_delta_accel_g, 5),
                "baseline_peak_accel_g": round(result.baseline_peak_accel_g, 5),
                "predicted_next_risk": round(result.predicted_next_risk, 5),
                "predicted_next_stability": round(result.predicted_next_stability, 3),
                "learning_confidence": round(result.learning_confidence, 4),
            },
        }

    def _emit_udp(self, params: ShakerParams, ports: PortSnapshot, result: SimResult) -> None:
        raw = (json.dumps(self._build_packet(params, ports, result)) + "\n").encode("utf-8")
        try:
            with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
                s.settimeout(0.25)
                s.sendto(raw, (params.emit_host, int(params.emit_port)))
        except Exception:
            pass

    def _emit_tcp(self, params: ShakerParams, ports: PortSnapshot, result: SimResult) -> None:
        raw = (json.dumps(self._build_packet(params, ports, result)) + "\n").encode("utf-8")
        try:
            with socket.create_connection((params.emit_tcp_host, int(params.emit_tcp_port)), timeout=0.35) as s:
                s.sendall(raw)
        except Exception:
            pass

    def _atomic_write_text(self, target: Path, content: str) -> None:
        target.parent.mkdir(parents=True, exist_ok=True)
        tmp = target.with_suffix(target.suffix + ".tmp")
        tmp.write_text(content, encoding="utf-8")
        os.replace(tmp, target)

    def _refresh_outputs(self, params: ShakerParams, ports: PortSnapshot, result: SimResult) -> Dict[str, str]:
        if not params.snapshot_dir_enabled:
            return {"json": "", "ports": "", "csv": "", "history": "", "md": "", "png": ""}
        out_dir = Path(params.output_dir or _default_output_dir())
        out_dir.mkdir(parents=True, exist_ok=True)

        latest_json = out_dir / "latest_simulation.json"
        ports_json = out_dir / "latest_ports.json"
        latest_csv = out_dir / "latest_telemetry.csv"
        history_csv = out_dir / "autonomous_history.csv"
        latest_md = out_dir / "latest_report.md"
        latest_png = out_dir / "latest_waveform.png"

        payload = {
            "version": APP_VERSION,
            "cycle": result.cycle,
            "timestamp_utc": result.timestamp_utc,
            "source_label": result.source_label,
            "ports": {
                "method": ports.source_method,
                "inbound_port_count": ports.inbound_port_count,
                "outbound_port_count": ports.outbound_port_count,
                "inbound_filtered": ports.inbound_filtered,
                "outbound_filtered": ports.outbound_filtered,
                "inbound_ports": result.inbound_ports,
                "outbound_ports": result.outbound_ports,
            },
            "params": asdict(params),
            "metrics": {
                "inductance_uh": round(result.inductance_uh, 6),
                "resonant_freq_khz": round(result.resonant_freq_khz, 4),
                "q_factor": round(result.q_factor, 4),
                "peak_current_a": round(result.peak_current_a, 4),
                "stored_energy_j": round(result.stored_energy_j, 6),
                "delivered_power_w": round(result.delivered_power_w, 4),
                "mech_natural_hz": round(result.mech_natural_hz, 4),
                "peak_disp_mm": round(result.peak_disp_mm, 5),
                "peak_vel_m_s": round(result.peak_vel_m_s, 5),
                "peak_accel_g": round(result.peak_accel_g, 4),
                "thermal_rise_c": round(result.thermal_rise_c, 4),
                "stability_score": round(result.stability_score, 2),
                "port_activity_index": round(result.port_activity_index, 4),
                "port_drive_force_peak_n": round(result.port_drive_force_peak_n, 5),
                "port_drive_frequency_hz": round(result.port_drive_frequency_hz, 4),
                "port_coupling_delta_accel_g": round(result.port_coupling_delta_accel_g, 5),
                "baseline_peak_accel_g": round(result.baseline_peak_accel_g, 5),
                "predicted_next_risk": round(result.predicted_next_risk, 5),
                "predicted_next_stability": round(result.predicted_next_stability, 3),
                "learning_confidence": round(result.learning_confidence, 4),
                "learned_risk_trend": round(result.learned_risk_trend, 5),
            },
            "learning": self.learning.to_dict(),
            "notes": result.notes,
        }
        self._atomic_write_text(latest_json, json.dumps(payload, indent=2))
        self._atomic_write_text(ports_json, json.dumps(asdict(ports), indent=2))

        csv_lines = ["time_ms,current_a,disp_mm,voltage_kv"]
        for t, i_val, x_val, v_val in zip(result.time_ms, result.current_a, result.disp_mm, result.voltage_kv):
            csv_lines.append(f"{t},{i_val},{x_val},{v_val}")
        self._atomic_write_text(latest_csv, "\n".join(csv_lines) + "\n")

        need_header = not history_csv.exists()
        with history_csv.open("a", encoding="utf-8", newline="") as f:
            w = csv.writer(f)
            if need_header:
                w.writerow([
                    "cycle", "timestamp_utc", "source", "in_ports", "out_ports",
                    "freq_khz", "res_khz", "q_factor", "peak_current_a", "power_w",
                    "disp_mm", "accel_g", "stability", "port_activity", "port_force_n"
                ])
            w.writerow([
                result.cycle, result.timestamp_utc, result.source_label,
                ports.inbound_port_count, ports.outbound_port_count,
                round(params.frequency_hz / 1000.0, 3), round(result.resonant_freq_khz, 3),
                round(result.q_factor, 2), round(result.peak_current_a, 2),
                round(result.delivered_power_w, 2), round(result.peak_disp_mm, 4),
                round(result.peak_accel_g, 2), round(result.stability_score, 1),
                round(result.port_activity_index, 4), round(result.port_drive_force_peak_n, 5),
            ])

        md = (
            "# Tesla Shaker Port-Driven Autonomous Report\n\n"
            f"- **Cycle:** {result.cycle}\n"
            f"- **Timestamp (UTC):** {result.timestamp_utc}\n"
            f"- **Source:** {result.source_label}\n"
            f"- **Inbound Listening Ports:** {ports.inbound_port_count} ({result.inbound_ports[:25]})\n"
            f"- **Outbound Active Ports:** {ports.outbound_port_count} ({result.outbound_ports[:25]})\n"
            f"- **UDP Emit:** {params.emit_host}:{params.emit_port} ({'ON' if params.emit_udp_enabled else 'OFF'})\n"
            f"- **TCP Emit:** {params.emit_tcp_host}:{params.emit_tcp_port} ({'ON' if params.emit_tcp_enabled else 'OFF'})\n"
            f"- **Stability Score:** {result.stability_score:.1f} / 100\n"
            f"- **Port Physics Drive:** {result.port_drive_force_peak_n:.3f} N peak at {result.port_drive_frequency_hz:.2f} Hz\n"
            f"- **Port Activity Index:** {result.port_activity_index:.3f} (0..1)\n"
            f"- **Counterfactual Acceleration Delta:** {result.port_coupling_delta_accel_g:+.4f} g\n"
            f"- **No-Port Baseline Acceleration:** {result.baseline_peak_accel_g:.4f} g\n"
            f"- **Predicted Next-Cycle Risk:** {result.predicted_next_risk:.3f}\n"
            f"- **Predicted Stability:** {result.predicted_next_stability:.1f}/100 "
            f"(confidence {result.learning_confidence:.0%})\n\n"
            "## Key Outputs\n"
            f"- LC Resonance: {result.resonant_freq_khz:.2f} kHz (Drive: {params.frequency_hz/1000.0:.2f} kHz)\n"
            f"- Q Factor: {result.q_factor:.2f}\n"
            f"- Peak Current: {result.peak_current_a:.2f} A\n"
            f"- Delivered Power: {result.delivered_power_w:.2f} W\n"
            f"- Peak Displacement: {result.peak_disp_mm:.4f} mm\n"
            f"- Peak Acceleration: {result.peak_accel_g:.2f} g\n"
        )
        self._atomic_write_text(latest_md, md)

        if HAS_PIL and result.time_ms:
            self._render_png(latest_png, result)

        return {
            "json": str(latest_json),
            "ports": str(ports_json),
            "csv": str(latest_csv),
            "history": str(history_csv),
            "md": str(latest_md),
            "png": str(latest_png) if HAS_PIL else "",
        }

    @staticmethod
    def _render_png(target: Path, result: SimResult) -> None:
        w, h = 900, 360
        img = Image.new("RGB", (w, h), (15, 20, 28))
        draw = ImageDraw.Draw(img)
        pad_x, pad_y = 50, 35
        plot_w, plot_h = w - 2 * pad_x, h - 2 * pad_y
        draw.rectangle([pad_x, pad_y, pad_x + plot_w, pad_y + plot_h], outline=(55, 75, 100))

        def plot_series(vals: List[float], color: Tuple[int, int, int]) -> None:
            if len(vals) < 2:
                return
            vmax = max(max(abs(v) for v in vals), 1e-9)
            pts = [
                (
                    pad_x + (i / (len(vals) - 1)) * plot_w,
                    pad_y + plot_h * 0.5 - (v / vmax) * (plot_h * 0.44),
                )
                for i, v in enumerate(vals)
            ]
            draw.line(pts, fill=color, width=2)

        plot_series(result.current_a, (70, 210, 255))
        plot_series(result.disp_mm, (255, 185, 65))
        draw.text((pad_x, 10), f"Cycle {result.cycle} | IN:{len(result.inbound_ports)} OUT:{len(result.outbound_ports)}", fill=(220, 230, 240))
        tmp = target.with_suffix(".png.tmp")
        img.save(tmp, format="PNG")
        os.replace(tmp, target)

    def _run_loop(self) -> None:
        while not self._stop_event.is_set():
            try:
                params, _ports, result, _paths = self.run_once()
                if params.max_cycles > 0 and result.cycle >= params.max_cycles:
                    break
            except Exception as exc:
                print(f"Autonomous port cycle error: {exc}", file=sys.stderr)
            interval = self.get_params().loop_interval_s
            if self._stop_event.wait(timeout=interval):
                break


class TeslaShakerApp:
    def __init__(self, root: "tk.Tk") -> None:
        self.root = root
        self.root.title(f"Parametric Tesla Shaker Simulator ({APP_VERSION})")
        self.root.geometry("1240x820")

        self.params = self._load_config()
        self.ui_queue: queue.Queue[Tuple[ShakerParams, PortSnapshot, SimResult, Dict[str, str]]] = queue.Queue()
        self.engine = AutonomousPortEngine(self.params, on_cycle_complete=self._on_engine_cycle)

        self.vars: Dict[str, tk.Variable] = {}
        self._build_ui()
        self._sync_vars_from_params(self.params)

        if self.params.auto_enabled:
            self.engine.start()

        self.root.after(150, self._drain_ui_queue)
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

    def _load_config(self) -> ShakerParams:
        p = ShakerParams()
        # Legacy settings remain supported; the reboot checkpoint takes
        # precedence when present because it is refreshed after every cycle.
        for source in (CONFIG_FILE, REBOOT_STATE_FILE):
            if not source.exists():
                continue
            try:
                data = json.loads(source.read_text(encoding="utf-8"))
                if source == REBOOT_STATE_FILE and isinstance(data, dict):
                    data = data.get("params", {})
                if isinstance(data, dict):
                    for k, v in data.items():
                        if hasattr(p, k):
                            setattr(p, k, v)
            except Exception as exc:
                print(f"[Codex Sentinel] Settings restore warning ({source.name}): {exc}", file=sys.stderr)
        # Restore configuration, but never restart network listeners silently.
        p.auto_enabled = False
        return p.clamped()

    def _save_config(self, p: ShakerParams) -> None:
        try:
            CONFIG_FILE.write_text(json.dumps(asdict(p.clamped()), indent=2), encoding="utf-8")
        except Exception:
            pass

    def _on_engine_cycle(self, params: ShakerParams, ports: PortSnapshot, result: SimResult, paths: Dict[str, str]) -> None:
        self.ui_queue.put((params, ports, result, paths))

    def _build_ui(self) -> None:
        top = ttk.Frame(self.root, padding=8)
        top.pack(fill="x")

        self.status_var = tk.StringVar(value="Status: Initializing port-driven loop...")
        ttk.Label(top, textvariable=self.status_var, font=("Segoe UI", 10, "bold")).pack(side="left")

        ttk.Button(top, text="Start Auto Loop", command=self._start_auto).pack(side="right", padx=3)
        ttk.Button(top, text="Stop Auto Loop", command=self._stop_auto).pack(side="right", padx=3)
        ttk.Button(top, text="Run Once", command=self._run_once_async).pack(side="right", padx=3)

        body = ttk.PanedWindow(self.root, orient="horizontal")
        body.pack(fill="both", expand=True, padx=8, pady=4)

        left = ttk.LabelFrame(body, text="Ports & Loop Config", padding=8)
        right = ttk.Frame(body, padding=4)
        body.add(left, weight=1)
        body.add(right, weight=2)

        fields = [
            ("voltage_v", "Voltage (V)"),
            ("frequency_hz", "Drive Freq (Hz)"),
            ("turns", "Coil Turns"),
            ("capacitance_nf", "Capacitance (nF)"),
            ("moving_mass_kg", "Shaker Mass (kg)"),
            ("spring_stiffness_n_m", "Stiffness (N/m)"),
            ("port_force_gain_n", "Port Force Gain (N)"),
            ("port_force_limit_n", "Port Force Limit (N)"),
            ("port_modulation_hz", "Port Modulation (Hz)"),
            ("port_virtual_activity", "Virtual Port Activity (0-1)"),
            ("inbound_port_filter", "IN Filter (e.g. 80,443,8000-9000)"),
            ("outbound_port_filter", "OUT Filter"),
            ("listen_host", "IN Listen Host"),
            ("listen_port", "IN UDP Port"),
            ("tcp_listen_port", "IN TCP Port"),
            ("emit_host", "OUT UDP Host"),
            ("emit_port", "OUT UDP Port"),
            ("emit_tcp_host", "OUT TCP Host"),
            ("emit_tcp_port", "OUT TCP Port"),
            ("loop_interval_s", "Interval (s)"),
            ("max_cycles", "Max Cycles (0=inf)"),
        ]
        for idx, (key, label) in enumerate(fields):
            ttk.Label(left, text=label).grid(row=idx, column=0, sticky="w", pady=2)
            var = tk.StringVar()
            self.vars[key] = var
            ttk.Entry(left, textvariable=var, width=20).grid(row=idx, column=1, sticky="ew", pady=2)

        r_off = len(fields)
        self.scan_var = tk.BooleanVar(value=True)
        self.ingest_udp_var = tk.BooleanVar(value=True)
        self.ingest_tcp_var = tk.BooleanVar(value=True)
        self.emit_udp_var = tk.BooleanVar(value=True)
        self.emit_tcp_var = tk.BooleanVar(value=False)
        self.adapt_var = tk.BooleanVar(value=True)
        self.port_physics_var = tk.BooleanVar(value=True)
        self.snapshot_enabled_var = tk.BooleanVar(value=False)

        ttk.Checkbutton(left, text="Scan All IN/OUT Ports", variable=self.scan_var).grid(row=r_off, column=0, columnspan=2, sticky="w")
        ttk.Checkbutton(left, text="Ingest Incoming UDP Port", variable=self.ingest_udp_var).grid(row=r_off + 1, column=0, columnspan=2, sticky="w")
        ttk.Checkbutton(left, text="Ingest Incoming TCP Port", variable=self.ingest_tcp_var).grid(row=r_off + 2, column=0, columnspan=2, sticky="w")
        ttk.Checkbutton(left, text="Emit Outgoing UDP Port", variable=self.emit_udp_var).grid(row=r_off + 3, column=0, columnspan=2, sticky="w")
        ttk.Checkbutton(left, text="Emit Outgoing TCP Port", variable=self.emit_tcp_var).grid(row=r_off + 4, column=0, columnspan=2, sticky="w")
        ttk.Checkbutton(left, text="Adaptive Resonance Tuning", variable=self.adapt_var).grid(row=r_off + 5, column=0, columnspan=2, sticky="w")
        ttk.Checkbutton(left, text="PORT → PHYSICS COUPLING", variable=self.port_physics_var).grid(row=r_off + 6, column=0, columnspan=2, sticky="w")

        self.out_var = tk.StringVar()
        ttk.Checkbutton(left, text="Snapshot Directory Output (OFF by default)",
                        variable=self.snapshot_enabled_var,
                        command=self._toggle_snapshot_controls).grid(row=r_off + 7, column=0, columnspan=2, sticky="w")
        ttk.Label(left, text="Snapshot Dir:").grid(row=r_off + 8, column=0, sticky="w", pady=2)
        self.snapshot_entry = ttk.Entry(left, textvariable=self.out_var, width=20)
        self.snapshot_entry.grid(row=r_off + 8, column=1, sticky="ew", pady=2)
        ttk.Button(left, text="Apply & Refresh", command=self._apply_params).grid(row=r_off + 9, column=0, columnspan=2, sticky="ew", pady=6)
        ttk.Label(left, text="Reboot state: saved automatically beside this .py file; auto-loop requires manual restart.",
                  wraplength=260).grid(row=r_off + 10, column=0, columnspan=2, sticky="w", pady=4)

        self.canvas = tk.Canvas(right, height=240, bg="#0f141c", highlightthickness=0)
        self.canvas.pack(fill="x", padx=2, pady=2)

        self.ports_box = scrolledtext.ScrolledText(right, height=8, font=("Consolas", 9))
        self.ports_box.pack(fill="x", padx=2, pady=2)

        self.log_box = scrolledtext.ScrolledText(right, height=12, font=("Consolas", 9))
        self.log_box.pack(fill="both", expand=True, padx=2, pady=2)

    def _sync_vars_from_params(self, p: ShakerParams) -> None:
        for k, var in self.vars.items():
            var.set(str(getattr(p, k)))
        self.scan_var.set(p.port_scan_enabled)
        self.ingest_udp_var.set(p.ingest_udp_listener)
        self.ingest_tcp_var.set(p.ingest_tcp_listener)
        self.emit_udp_var.set(p.emit_udp_enabled)
        self.emit_tcp_var.set(p.emit_tcp_enabled)
        self.adapt_var.set(p.adaptive_tuning)
        self.port_physics_var.set(p.port_physics_enabled)
        self.snapshot_enabled_var.set(p.snapshot_dir_enabled)
        self.out_var.set(p.output_dir)
        self._toggle_snapshot_controls()

    def _toggle_snapshot_controls(self) -> None:
        if hasattr(self, "snapshot_entry"):
            self.snapshot_entry.configure(state=("normal" if self.snapshot_enabled_var.get() else "disabled"))

    def _apply_params(self) -> None:
        p = self.engine.get_params()
        for k, var in self.vars.items():
            raw = var.get().strip()
            cur = getattr(p, k)
            try:
                setattr(p, k, int(float(raw)) if isinstance(cur, int) else (float(raw) if isinstance(cur, float) else raw))
            except Exception:
                pass
        p.port_scan_enabled = bool(self.scan_var.get())
        p.ingest_udp_listener = bool(self.ingest_udp_var.get())
        p.ingest_tcp_listener = bool(self.ingest_tcp_var.get())
        p.emit_udp_enabled = bool(self.emit_udp_var.get())
        p.emit_tcp_enabled = bool(self.emit_tcp_var.get())
        p.adaptive_tuning = bool(self.adapt_var.get())
        p.port_physics_enabled = bool(self.port_physics_var.get())
        p.snapshot_dir_enabled = bool(self.snapshot_enabled_var.get())
        p.output_dir = self.out_var.get().strip() or str(_default_output_dir())
        p = p.clamped()
        self.engine.update_params(p)
        self._save_config(p)
        self._run_once_async()

    def _start_auto(self) -> None:
        p = self.engine.get_params()
        p.auto_enabled = True
        self.engine.update_params(p)
        self._save_config(p)
        self.engine._save_reboot_checkpoint(p)
        self.engine.start()

    def _stop_auto(self) -> None:
        self.engine.stop()
        self.status_var.set("Status: Stopped")
        self.engine._save_reboot_checkpoint(self.engine.get_params())

    def _run_once_async(self) -> None:
        threading.Thread(target=self.engine.run_once, daemon=True).start()

    def _drain_ui_queue(self) -> None:
        latest = None
        while True:
            try:
                latest = self.ui_queue.get_nowait()
            except queue.Empty:
                break
        if latest is not None:
            params, ports, result, paths = latest
            self._sync_vars_from_params(params)
            state = "AUTO-PORTS" if self.engine.is_running() else "MANUAL"
            self.status_var.set(
                f"Status: {state} | Cycle {result.cycle} | IN:{ports.inbound_port_count} OUT:{ports.outbound_port_count} "
                f"| f={params.frequency_hz/1000:.2f}kHz | Q={result.q_factor:.1f} | Stability={result.stability_score:.1f} "
                f"| PortForce={result.port_drive_force_peak_n:.2f}N"
                f" | PredRisk={result.predicted_next_risk:.2f}"
            )
            self._draw_waveform(result)
            self.ports_box.delete("1.0", "end")
            self.ports_box.insert(
                "end",
                f"INBOUND LISTENING ({ports.inbound_port_count}): {result.inbound_ports}\n"
                f"OUTBOUND ACTIVE   ({ports.outbound_port_count}): {result.outbound_ports}\n"
                f"UDP IN/OUT: {params.listen_host}:{params.listen_port} -> {params.emit_host}:{params.emit_port}\n"
                f"TCP IN/OUT: {params.listen_host}:{params.tcp_listen_port} -> {params.emit_tcp_host}:{params.emit_tcp_port}\n"
                f"PORT→PHYSICS: activity={result.port_activity_index:.3f} | Fpk={result.port_drive_force_peak_n:.3f} N "
                f"| fport={result.port_drive_frequency_hz:.2f} Hz | phase={result.port_fingerprint_phase_rad:.3f} rad\n"
                f"COUNTERFACTUAL: Δaccel={result.port_coupling_delta_accel_g:+.4f} g "
                f"| no-port baseline={result.baseline_peak_accel_g:.4f} g\n"
                f"PREDICTIVE: next risk={result.predicted_next_risk:.3f} | "
                f"stability outlook={result.predicted_next_stability:.1f}/100 | "
                f"confidence={result.learning_confidence:.0%} | learned trend={result.learned_risk_trend:+.3f}\n"
                f"SNAPSHOT OUTPUT: {'ON' if params.snapshot_dir_enabled else 'OFF'} | "
                f"REBOOT JSON: {REBOOT_STATE_FILE.name}\n",
            )
            self.log_box.insert(
                "end",
                f"[{result.timestamp_utc}] #{result.cycle} src={result.source_label} "
                f"I_pk={result.peak_current_a:.1f}A Accel={result.peak_accel_g:.1f}g "
                f"PortF={result.port_drive_force_peak_n:.2f}N -> {paths.get('ports', '')}\n",
            )
            self.log_box.see("end")
        self.root.after(150, self._drain_ui_queue)

    def _draw_waveform(self, result: SimResult) -> None:
        self.canvas.delete("all")
        w = max(300, self.canvas.winfo_width())
        h = max(140, self.canvas.winfo_height())
        if len(result.current_a) < 2:
            return
        imax = max(max(abs(v) for v in result.current_a), 1e-9)
        xmax = max(max(abs(v) for v in result.disp_mm), 1e-9)
        pts_i, pts_x = [], []
        for idx, (iv, xv) in enumerate(zip(result.current_a, result.disp_mm)):
            x = (idx / (len(result.current_a) - 1)) * w
            pts_i.extend([x, h * 0.5 - (iv / imax) * (h * 0.42)])
            pts_x.extend([x, h * 0.5 - (xv / xmax) * (h * 0.42)])
        self.canvas.create_line(pts_i, fill="#46d2ff", width=2)
        self.canvas.create_line(pts_x, fill="#ffb941", width=2)

    def _on_close(self) -> None:
        self.engine.stop()
        current = self.engine.get_params()
        self._save_config(current)
        self.engine._save_reboot_checkpoint(current)
        self.root.destroy()


def main() -> None:
    if "--headless" in sys.argv or not HAS_TK:
        params = ShakerParams()
        if CONFIG_FILE.exists():
            try:
                data = json.loads(CONFIG_FILE.read_text(encoding="utf-8"))
                for k, v in data.items():
                    if hasattr(params, k):
                        setattr(params, k, v)
            except Exception:
                pass
        if REBOOT_STATE_FILE.exists():
            try:
                state = json.loads(REBOOT_STATE_FILE.read_text(encoding="utf-8"))
                for k, v in state.get("params", {}).items():
                    if hasattr(params, k):
                        setattr(params, k, v)
            except Exception as exc:
                print(f"[Codex Sentinel] Reboot restore warning: {exc}", file=sys.stderr)
        params.auto_enabled = False
        engine = AutonomousPortEngine(params)
        print(f"Starting port-driven autonomous loop -> {engine.get_params().output_dir}")
        engine.start()
        try:
            while engine.is_running():
                time.sleep(0.5)
        except KeyboardInterrupt:
            engine.stop()
        return

    root = tk.Tk()
    TeslaShakerApp(root)
    root.mainloop()


if __name__ == "__main__":
    ensure_admin()
    main()
