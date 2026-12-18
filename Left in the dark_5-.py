"""System Overwatch // Sentinel Edition (AI-Aware Counter-Intrusion, Bot Signature & Predictive Engine).

Preserves 100% of the Shadow Twin & Regime-Adaptive Predictive Engine
(Holt-Winters trend estimation, multi-regime Markov transitions, counterfactual
shadow rollouts, Contextual Multi-Armed Bandit weights, Binary Provenance Guard,
Canary & Hosts Integrity Guard, Epistemic Entropy-Gated Hysteresis, and Windows
Copilot / Local LLM Bridge) and adds:

  1. AI Bot & Automated Network Scanner Sensor (`BotScanSensor`)
     - High-velocity port sweep & host sweep detection (per-PID rolling window
       of unique remote IPs and remote ports).
     - Half-open / failed probe burst detection (`SYN_SENT`, `SYN_RECV`,
       `TIME_WAIT`).
     - Inter-arrival timing regularity / bot cadence detection (Coefficient of
       Variation `CV = std / mean` to spot robotic metronome-like polling).
     - Provenance correlation (elevates risk when non-OS/suspicious binaries
       perform reconnaissance or LAN scanning).
  2. Bot & Automated Agent Signature Scanner (`BotSignatureScanner`)
     - Inspects running process names, executable paths, and command lines
       (when accessible) for known automation frameworks, headless browsers,
       scripting/bot engines, remote-control/tunneling agents, and AI/agentic
       automation signatures (both local/internal and external-facing).
     - Flags suspicious processes running alongside inbound/outbound listeners
       or external sockets.
  3. 6-Arm Contextual Multi-Armed Bandit Weights
     - Expands `FEATURES` to `("cpu", "mem", "conn", "prov", "integrity", "bot_scan")`
       so operator feedback adapts sensitivity across every threat dimension.
  4. 10-Stage Reflective Chain-of-Thought Pipeline
     - Adds dedicated `[8. BOT / SCAN SENSOR]` and `[9. BOT SIGNATURES]` stages
       plus `[10. DECISION & COPILOT]`.
  5. Expanded UI & Copilot Briefing
     - Live `BOT/SCAN` telemetry card, flagged scanning PIDs & bot signature
       matches in the right-hand panel, and automatic inclusion in the Windows
       Copilot / local Ollama prompt.

Requires: pip install psutil
Run: python system_overwatch.py
"""

from __future__ import annotations

import hashlib
import ipaddress
import json
import math
import os
import queue
import socket
import subprocess
import threading
import time
import urllib.error
import urllib.request
from collections import Counter, deque
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
import tkinter as tk
from tkinter import ttk, messagebox, simpledialog

try:
    import psutil
except ImportError as exc:
    raise SystemExit("Missing dependency. Install it with: py -m pip install psutil") from exc

APP_DIR = Path(__file__).resolve().parent
STATE_FILE = APP_DIR / "overwatch_weights.json"
LOG_FILE = APP_DIR / "overwatch_audit.log"
CANARY_DIR = Path.home() / ".overwatch_canary"
POLL_SECONDS = 2.0

# Never automatically suspend these critical operating-system processes.
PROTECTED_PROCESSES = {
    "system", "idle", "smss.exe", "csrss.exe", "wininit.exe",
    "services.exe", "lsass.exe", "svchost.exe", "explorer.exe",
    "systemd", "init", "kthreadd", "sshd", "python.exe", "python3",
    "pythonw.exe", "system_overwatch.py",
}

# Known legitimate tools to ignore in bot/scanner alerts (lowercase process names).
ALLOWLISTED_SCAN_NAMES = {
    "system_overwatch.py",
}

TRUSTED_PATH_PREFIXES_WIN = (
    r"c:\windows",
    r"c:\program files",
    r"c:\program files (x86)",
)
TRUSTED_PATH_PREFIXES_POSIX = (
    "/usr/", "/bin/", "/sbin/", "/lib/", "/opt/", "/system/", "/applications/",
)
SUSPICIOUS_PATH_MARKERS = (
    "\\temp\\", "\\tmp\\", "\\appdata\\local\\temp\\", "\\downloads\\",
    "\\users\\public\\", "/tmp/", "/var/tmp/", "/dev/shm/",
)

# Behavioral & framework signatures indicative of automated bots, scrapers,
# headless browsers, C2/remote-control agents, or third-party AI agent runners.
BOT_SIGNATURE_PATTERNS: dict[str, tuple[str, float]] = {
    # Headless browsers & web automation bots
    "playwright": ("HEADLESS_AUTO", 0.50),
    "selenium": ("HEADLESS_AUTO", 0.50),
    "puppeteer": ("HEADLESS_AUTO", 0.50),
    "chromedriver": ("HEADLESS_AUTO", 0.45),
    "geckodriver": ("HEADLESS_AUTO", 0.45),
    "phantomjs": ("HEADLESS_AUTO", 0.55),
    "--headless": ("HEADLESS_FLAG", 0.45),
    "--remote-debugging-port": ("DEBUG_CONTROL_FLAG", 0.55),
    # Network reconnaissance & scanning tools
    "nmap": ("NET_SCANNER", 0.70),
    "masscan": ("NET_SCANNER", 0.80),
    "zmap": ("NET_SCANNER", 0.80),
    "angryip": ("NET_SCANNER", 0.65),
    "ncat": ("RAW_SOCKET_TOOL", 0.65),
    "netcat": ("RAW_SOCKET_TOOL", 0.65),
    # Reverse tunnels / remote-control agents
    "ngrok": ("REVERSE_TUNNEL", 0.65),
    "cloudflared": ("REVERSE_TUNNEL", 0.55),
    "frpc": ("REVERSE_TUNNEL", 0.70),
    "chisel": ("REVERSE_TUNNEL", 0.75),
    "cobalt": ("C2_SIGNATURE", 0.90),
    "meterpreter": ("C2_SIGNATURE", 0.95),
    # Macro / RPA / autonomous agent frameworks
    "autogpt": ("AI_AGENT_BOT", 0.65),
    "agentgpt": ("AI_AGENT_BOT", 0.65),
    "langchain": ("AI_AGENT_LIB", 0.35),
    "crewai": ("AI_AGENT_BOT", 0.50),
    "openclaw": ("AI_AGENT_BOT", 0.55),
    "pyautogui": ("GUI_BOT_LIB", 0.45),
}

REGIMES = ("IDLE", "WORKLOAD", "SURGE", "ANOMALOUS")
FEATURES = ("cpu", "mem", "conn", "prov", "integrity", "bot_scan")


def _clamp(value: float, low: float, high: float, fallback: float) -> float:
    try:
        v = float(value)
        if math.isnan(v) or math.isinf(v):
            return fallback
        return max(low, min(high, v))
    except (TypeError, ValueError):
        return fallback


def _log_standalone(message: str) -> None:
    try:
        with LOG_FILE.open("a", encoding="utf-8") as handle:
            handle.write(f"{datetime.now().isoformat(timespec='seconds')} [SYSTEM] {message}\n")
    except OSError:
        pass


def _shannon_entropy(data: bytes) -> float:
    """Computes Shannon entropy (0.0 - 8.0 bits/byte) to spot encryption/packing."""
    if not data:
        return 0.0
    counts = Counter(data)
    length = len(data)
    return -sum((c / length) * math.log2(c / length) for c in counts.values())


class HoltWintersFilter:
    """Double exponential smoothing (Holt's linear trend) per telemetry signal."""

    def __init__(self, alpha: float = 0.25, beta: float = 0.12, initial_level: float = 0.0):
        self.alpha = _clamp(alpha, 0.01, 0.99, 0.25)
        self.beta = _clamp(beta, 0.01, 0.99, 0.12)
        self.level = float(initial_level)
        self.trend = 0.0
        self.initialized = False
        self.residuals: deque[float] = deque(maxlen=30)

    def update(self, value: float) -> tuple[float, float, float]:
        v = float(value)
        if not self.initialized:
            self.level = v
            self.trend = 0.0
            self.initialized = True
            return self.level, self.trend, 0.0
        forecast = self.level + self.trend
        residual = v - forecast
        self.residuals.append(residual)
        prev_level = self.level
        self.level = self.alpha * v + (1.0 - self.alpha) * (self.level + self.trend)
        self.trend = self.beta * (self.level - prev_level) + (1.0 - self.beta) * self.trend
        return self.level, self.trend, residual

    def forecast(self, steps: int = 3) -> float:
        return self.level + self.trend * max(1, steps)

    def volatility(self) -> float:
        if len(self.residuals) < 2:
            return 0.0
        mean = sum(self.residuals) / len(self.residuals)
        var = sum((r - mean) ** 2 for r in self.residuals) / len(self.residuals)
        return math.sqrt(var)


class MarkovRegimeTracker:
    """Tracks multi-regime state transitions with Laplace-smoothed transition matrix."""

    def __init__(self, transition_counts: dict | None = None):
        self.current_regime = "IDLE"
        if isinstance(transition_counts, dict) and all(r in transition_counts for r in REGIMES):
            self.counts = {
                r: {c: max(1.0, float(transition_counts[r].get(c, 1.0))) for c in REGIMES}
                for r in REGIMES
            }
        else:
            self.counts = {
                r: {c: (4.0 if r == c else 1.0) for c in REGIMES}
                for r in REGIMES
            }

    @staticmethod
    def classify(score: float, cpu: float, mem: float) -> str:
        if score >= 0.72:
            return "ANOMALOUS"
        if score >= 0.45 or cpu >= 75.0 or mem >= 85.0:
            return "SURGE"
        if cpu >= 25.0 or mem >= 50.0 or score >= 0.18:
            return "WORKLOAD"
        return "IDLE"

    def update(self, score: float, cpu: float, mem: float) -> tuple[str, str, float]:
        prev_r = self.current_regime
        new_r = self.classify(score, cpu, mem)
        probs = self.probabilities(prev_r)
        p_trans = probs[new_r]
        self.counts[prev_r][new_r] += 1.0
        self.current_regime = new_r
        return prev_r, new_r, p_trans

    def probabilities(self, regime: str | None = None) -> dict[str, float]:
        r = regime or self.current_regime
        row = self.counts.get(r, self.counts["IDLE"])
        total = sum(row.values())
        return {k: v / total for k, v in row.items()}

    def transition_entropy(self, regime: str | None = None) -> float:
        """Epistemic uncertainty (normalized 0..1) of the next Markov transition."""
        probs = self.probabilities(regime)
        h = -sum(p * math.log2(p) for p in probs.values() if p > 0)
        return h / math.log2(len(REGIMES))

    def anomaly_risk_horizon(self, horizon_steps: int = 3) -> float:
        dist = self.probabilities(self.current_regime)
        for _ in range(max(1, horizon_steps - 1)):
            next_dist = {c: 0.0 for c in REGIMES}
            for src, p_src in dist.items():
                row_p = self.probabilities(src)
                for dst, p_dst in row_p.items():
                    next_dist[dst] += p_src * p_dst
            dist = next_dist
        return dist["ANOMALOUS"]


class BinaryProvenanceGuard:
    """Classifies processes running outside standard OS directories."""

    def __init__(self) -> None:
        self._exe_cache: dict[int, tuple[str, str]] = {}

    def classify_path(self, exe_path: str | None) -> tuple[str, float]:
        if not exe_path:
            return "UNKNOWN_PATH", 0.35
        low = exe_path.lower()
        if any(m in low for m in SUSPICIOUS_PATH_MARKERS):
            return "SUSPICIOUS_PATH", 0.90
        prefixes = TRUSTED_PATH_PREFIXES_WIN if os.name == "nt" else TRUSTED_PATH_PREFIXES_POSIX
        if any(low.startswith(p) for p in prefixes):
            return "OS_TRUSTED", 0.0
        return "NON_OS_PATH", 0.55

    def inspect_pid(self, pid: int | None) -> tuple[str, str, float]:
        if pid is None or pid <= 4:
            return "", "OS_TRUSTED", 0.0
        cached = self._exe_cache.get(pid)
        if cached:
            exe, label = cached
            _, risk = self.classify_path(exe)
            return exe, label, risk
        try:
            exe = psutil.Process(pid).exe()
        except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.Error, OSError):
            exe = ""
        label, risk = self.classify_path(exe)
        if len(self._exe_cache) > 600:
            self._exe_cache.clear()
        self._exe_cache[pid] = (exe, label)
        return exe, label, risk


class BotScanSensor:
    """Detects automated / AI bot network scanning via sliding-window telemetry.

    Tracks per-PID:
      - Unique remote IPs & ports swept inside a rolling 15s window
      - Half-open / failed probe states (`SYN_SENT`, `SYN_RECV`, `TIME_WAIT`)
      - Inter-arrival timing regularity (`CV = std / mean`) for robotic cadence
      - Provenance correlation with non-OS/suspicious executable paths
    """

    def __init__(self, window_seconds: float = 15.0):
        self.window_seconds = window_seconds
        self.events: dict[int, deque[tuple[float, str, int, str]]] = {}
        self.seen_tuples: dict[int, set[tuple[str, int, str]]] = {}
        self.timestamps: dict[int, deque[float]] = {}

    def update(
        self,
        conn_records: list[tuple[int, str, int, str]],
        prov_guard: BinaryProvenanceGuard,
    ) -> dict:
        now = time.monotonic()
        cutoff = now - self.window_seconds

        # Record new socket tuples per PID
        for pid, rip, rport, status in conn_records:
            if pid is None or pid <= 4:
                continue
            dq = self.events.setdefault(pid, deque(maxlen=250))
            ts_dq = self.timestamps.setdefault(pid, deque(maxlen=60))
            seen = self.seen_tuples.setdefault(pid, set())
            sig = (rip, rport, status)
            if sig not in seen:
                dq.append((now, rip, rport, status))
                ts_dq.append(now)
                seen.add(sig)

        # Prune stale records and score active PIDs
        flagged: list[dict] = []
        max_risk = 0.0
        for pid in list(self.events.keys()):
            dq = self.events[pid]
            while dq and dq[0][0] < cutoff:
                _, rip, rport, status = dq.popleft()
                self.seen_tuples.get(pid, set()).discard((rip, rport, status))
            ts_dq = self.timestamps.get(pid, deque())
            while ts_dq and ts_dq[0] < cutoff:
                ts_dq.popleft()
            if not dq:
                self.events.pop(pid, None)
                self.seen_tuples.pop(pid, None)
                self.timestamps.pop(pid, None)
                continue

            unique_ips = {e[1] for e in dq}
            unique_ports = {e[2] for e in dq}
            syn_count = sum(1 for e in dq if e[3] in ("SYN_SENT", "SYN_RECV"))
            tw_count = sum(1 for e in dq if e[3] == "TIME_WAIT")

            reasons: list[str] = []
            risk = 0.0

            if len(unique_ips) >= 8:
                reasons.append(f"HOST_SWEEP({len(unique_ips)})")
                risk += min(0.45, (len(unique_ips) - 5) * 0.05)
            if len(unique_ports) >= 10:
                reasons.append(f"PORT_SWEEP({len(unique_ports)})")
                risk += min(0.45, (len(unique_ports) - 6) * 0.04)
            if syn_count >= 5:
                reasons.append(f"SYN_BURST({syn_count})")
                risk += min(0.35, syn_count * 0.04)
            elif tw_count >= 12:
                reasons.append(f"TIME_WAIT_BURST({tw_count})")
                risk += 0.20

            # Inter-arrival timing regularity (low CV => metronome-like bot cadence)
            cv_val: float | None = None
            if len(ts_dq) >= 5:
                deltas = [ts_dq[i] - ts_dq[i - 1] for i in range(1, len(ts_dq))]
                deltas = [d for d in deltas if d > 0.01]
                if len(deltas) >= 4:
                    mean_d = sum(deltas) / len(deltas)
                    if mean_d > 0:
                        var_d = sum((d - mean_d) ** 2 for d in deltas) / len(deltas)
                        cv_val = math.sqrt(var_d) / mean_d
                        if cv_val < 0.28:
                            reasons.append(f"BOT_CADENCE(CV={cv_val:.2f})")
                            risk += 0.25

            if reasons:
                _, label, p_risk = prov_guard.inspect_pid(pid)
                if label != "OS_TRUSTED":
                    reasons.append(label)
                    risk += 0.20 * p_risk
                risk = min(1.0, risk)
                max_risk = max(max_risk, risk)
                flagged.append({
                    "pid": pid,
                    "risk": risk,
                    "ips": len(unique_ips),
                    "ports": len(unique_ports),
                    "syn": syn_count,
                    "cv": cv_val,
                    "reasons": reasons,
                })

        flagged.sort(key=lambda item: item["risk"], reverse=True)
        return {
            "scan_risk": max_risk,
            "flagged_scanners": flagged[:8],
        }


class BotSignatureScanner:
    """Scans running processes for known bot, headless browser, tunnel, and AI-agent signatures."""

    def __init__(self) -> None:
        self._last_scan = 0.0
        self._cached_result: dict = {"sig_risk": 0.0, "matches": []}

    def scan(self, force: bool = False) -> dict:
        now = time.monotonic()
        # Throttle full cmdline scan to every 6s to keep CPU overhead minimal
        if not force and (now - self._last_scan) < 6.0:
            return self._cached_result
        self._last_scan = now

        matches: list[dict] = []
        max_risk = 0.0
        my_pid = os.getpid()

        for proc in psutil.process_iter(["pid", "name", "cmdline"]):
            try:
                info = proc.info
                pid = int(info.get("pid") or -1)
                if pid <= 4 or pid == my_pid:
                    continue
                name = str(info.get("name") or "")
                low_name = name.lower()
                if low_name in ALLOWLISTED_SCAN_NAMES:
                    continue
                cmdline_list = info.get("cmdline") or []
                haystack = f"{name} {' '.join(str(x) for x in cmdline_list)}".lower()

                hit_tags: list[str] = []
                proc_risk = 0.0
                for pattern, (tag, weight) in BOT_SIGNATURE_PATTERNS.items():
                    if pattern in haystack:
                        hit_tags.append(f"{tag}:{pattern}")
                        proc_risk = max(proc_risk, weight)

                if hit_tags:
                    max_risk = max(max_risk, proc_risk)
                    matches.append({
                        "pid": pid,
                        "name": name or "?",
                        "risk": proc_risk,
                        "tags": hit_tags[:4],
                    })
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                continue

        matches.sort(key=lambda m: m["risk"], reverse=True)
        self._cached_result = {"sig_risk": max_risk, "matches": matches[:10]}
        return self._cached_result


class CanaryAndRegistryGuard:
    """Detects unexpected file modification, encryption (entropy spikes), and hosts tampering."""

    def __init__(self) -> None:
        self.canary_dir = CANARY_DIR
        self.baseline: dict[str, tuple[str, float]] = {}
        self.hosts_path = (
            Path(os.environ.get("SystemRoot", r"C:\Windows")) / "System32" / "drivers" / "etc" / "hosts"
            if os.name == "nt"
            else Path("/etc/hosts")
        )
        self.hosts_hash: str | None = None
        self._init_canaries()

    def _init_canaries(self) -> None:
        try:
            self.canary_dir.mkdir(parents=True, exist_ok=True)
            samples = {
                "finance_ledger_canary.txt": b"Quarterly ledger reference checksum baseline. Do not modify.\n" * 6,
                "system_config_canary.ini": b"[settings]\nmode=protected\nintegrity=verified\n" * 5,
            }
            for fname, content in samples.items():
                fpath = self.canary_dir / fname
                if not fpath.exists():
                    fpath.write_bytes(content)
                raw = fpath.read_bytes()
                self.baseline[str(fpath)] = (
                    hashlib.sha256(raw).hexdigest(),
                    _shannon_entropy(raw),
                )
        except OSError as exc:
            _log_standalone(f"Canary init skipped: {exc}")

        self.hosts_hash = self._hash_file(self.hosts_path)

    @staticmethod
    def _hash_file(path: Path) -> str | None:
        try:
            return hashlib.sha256(path.read_bytes()).hexdigest()
        except OSError:
            return None

    def check(self) -> dict:
        tampered: list[str] = []
        max_entropy_drift = 0.0
        for fpath_str, (orig_hash, orig_ent) in list(self.baseline.items()):
            fpath = Path(fpath_str)
            if not fpath.exists():
                tampered.append(f"DELETED:{fpath.name}")
                max_entropy_drift = max(max_entropy_drift, 1.0)
                continue
            try:
                raw = fpath.read_bytes()
                cur_hash = hashlib.sha256(raw).hexdigest()
                cur_ent = _shannon_entropy(raw)
                drift = max(0.0, (cur_ent - orig_ent) / 8.0)
                if cur_hash != orig_hash:
                    tag = "ENCRYPT_RISK" if drift >= 0.15 or cur_ent >= 7.2 else "MODIFIED"
                    tampered.append(f"{tag}:{fpath.name}(H={cur_ent:.2f})")
                    max_entropy_drift = max(max_entropy_drift, min(1.0, 0.55 + drift))
            except OSError:
                tampered.append(f"UNREADABLE:{fpath.name}")
                max_entropy_drift = max(max_entropy_drift, 0.65)

        hosts_changed = False
        cur_hosts = self._hash_file(self.hosts_path)
        if self.hosts_hash and cur_hosts and cur_hosts != self.hosts_hash:
            hosts_changed = True
            tampered.append("HOSTS_FILE_MODIFIED")

        integrity_risk = min(1.0, max_entropy_drift + (0.45 if hosts_changed else 0.0))
        return {
            "integrity_risk": integrity_risk,
            "tampered": tampered,
            "hosts_changed": hosts_changed,
            "entropy_drift": max_entropy_drift,
        }

    def rebaseline(self) -> str:
        self._init_canaries()
        return "Canary & hosts file integrity baselines reset."


class CopilotBridge:
    """Offline-first structured briefing generator for Windows Copilot & local Ollama LLMs."""

    def __init__(self, endpoint: str = "http://localhost:11434/api/generate", model: str = "llama3"):
        self.endpoint = endpoint
        self.model = model

    @staticmethod
    def build_prompt(result: dict, telemetry: dict) -> str:
        untrusted = telemetry.get("untrusted_ext_conns", [])[:5]
        tampered = telemetry.get("integrity", {}).get("tampered", [])
        scanners = telemetry.get("bot_scan", {}).get("flagged_scanners", [])[:5]
        bot_sigs = telemetry.get("bot_sigs", {}).get("matches", [])[:5]
        top = result.get("top_proc", {})
        return (
            "You are a Windows defensive security analyst. Analyze this System Overwatch snapshot "
            "and provide (1) likely threat assessment, (2) whether an AI bot, automated scanner, or "
            "non-Windows binary is communicating externally or tampering with files/settings, and "
            "(3) safe step-by-step remediation commands.\n"
            f"Status: {result['status']} | Regime: {result['regime']} | "
            f"Risk: {result['score']:.3f} (Projected: {result['forecast_score']:.3f})\n"
            f"Top Process: PID {top.get('pid')} {top.get('name')} "
            f"(CPU {top.get('cpu_percent', 0):.1f}%, MEM {top.get('memory_percent', 0):.1f}%)\n"
            f"Untrusted External Connections: {untrusted or 'None'}\n"
            f"Bot/Network Scanner Alerts: {scanners or 'None'}\n"
            f"Bot/Agent Signature Matches: {bot_sigs or 'None'}\n"
            f"Integrity/Canary Alerts: {tampered or 'None'}\n"
            f"Recommended Action: {result['action']}\n"
        )

    def query_local_llm(self, prompt: str, timeout: float = 12.0) -> str:
        payload = json.dumps({"model": self.model, "prompt": prompt, "stream": False}).encode("utf-8")
        req = urllib.request.Request(
            self.endpoint, data=payload, headers={"Content-Type": "application/json"}, method="POST"
        )
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                return str(data.get("response") or "(Empty LLM response)").strip()
        except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError) as exc:
            return (
                f"[LOCAL LLM OFFLINE: {exc}]\n"
                "Tip: Copy this prompt to Windows Copilot (Win+C) or start a local Ollama server "
                f"at {self.endpoint} with model '{self.model}'."
            )


@dataclass
class ContextualBanditWeights:
    """6-Arm Regime-aware Contextual Multi-Armed Bandit weights & EMA baselines."""
    alpha: float = 0.08
    hw_alpha: float = 0.25
    hw_beta: float = 0.12
    cpu_baseline: float = 15.0
    mem_baseline: float = 40.0
    conn_baseline: float = 25.0
    threshold: float = 0.72
    exploration_c: float = 0.22
    total_cycles: int = 0
    regime_weights: dict = field(default_factory=lambda: {
        r: {"cpu": 0.18, "mem": 0.12, "conn": 0.18, "prov": 0.17, "integrity": 0.17, "bot_scan": 0.18}
        for r in REGIMES
    })
    regime_pulls: dict = field(default_factory=lambda: {
        r: {f: 1 for f in FEATURES} for r in REGIMES
    })
    markov_counts: dict = field(default_factory=dict)
    history: list = field(default_factory=list)

    def __post_init__(self) -> None:
        self.alpha = _clamp(self.alpha, 0.005, 0.5, 0.08)
        self.hw_alpha = _clamp(self.hw_alpha, 0.05, 0.9, 0.25)
        self.hw_beta = _clamp(self.hw_beta, 0.01, 0.5, 0.12)
        self.cpu_baseline = _clamp(self.cpu_baseline, 0.0, 100.0, 15.0)
        self.mem_baseline = _clamp(self.mem_baseline, 0.0, 100.0, 40.0)
        self.conn_baseline = _clamp(self.conn_baseline, 0.0, 100000.0, 25.0)
        self.threshold = _clamp(self.threshold, 0.10, 0.99, 0.72)
        self.exploration_c = _clamp(self.exploration_c, 0.0, 1.0, 0.22)
        self.total_cycles = max(0, int(self.total_cycles))
        for r in REGIMES:
            if r not in self.regime_weights or not isinstance(self.regime_weights[r], dict):
                self.regime_weights[r] = {
                    "cpu": 0.18, "mem": 0.12, "conn": 0.18, "prov": 0.17, "integrity": 0.17, "bot_scan": 0.18
                }
            if r not in self.regime_pulls or not isinstance(self.regime_pulls[r], dict):
                self.regime_pulls[r] = {f: 1 for f in FEATURES}
            for f in FEATURES:
                self.regime_weights[r].setdefault(f, 0.166)
                self.regime_pulls[r].setdefault(f, 1)
            self._normalize_regime(r)

    def _normalize_regime(self, regime: str) -> None:
        w = self.regime_weights[regime]
        for f in FEATURES:
            w[f] = _clamp(w.get(f, 0.166), 0.04, 0.65, 0.166)
        total = sum(w[f] for f in FEATURES)
        for f in FEATURES:
            w[f] /= total

    def get_weights(self, regime: str) -> dict[str, float]:
        r = regime if regime in self.regime_weights else "IDLE"
        return dict(self.regime_weights[r])

    def update_baselines(self, cpu: float, mem: float, conns: int) -> None:
        a = self.alpha
        self.cpu_baseline = (1.0 - a) * self.cpu_baseline + a * cpu
        self.mem_baseline = (1.0 - a) * self.mem_baseline + a * mem
        self.conn_baseline = (1.0 - a) * self.conn_baseline + a * conns
        self.total_cycles += 1

    def bandit_update(self, regime: str, arm: str, reward: float) -> None:
        if regime not in self.regime_weights or arm not in FEATURES:
            return
        reward = _clamp(reward, -1.0, 1.0, 0.0)
        self.regime_pulls[regime][arm] = int(self.regime_pulls[regime].get(arm, 1)) + 1
        total_pulls = max(1, sum(self.regime_pulls[regime].values()))
        arm_pulls = max(1, self.regime_pulls[regime][arm])
        ucb_bonus = self.exploration_c * math.sqrt(math.log(total_pulls + 1.0) / arm_pulls)
        step = min(0.08, 0.025 + 0.03 * ucb_bonus)
        self.regime_weights[regime][arm] = _clamp(
            self.regime_weights[regime][arm] + step * reward, 0.04, 0.65, 0.166
        )
        self._normalize_regime(regime)

    def save(self, markov_counts: dict | None = None) -> None:
        if markov_counts is not None:
            self.markov_counts = markov_counts
        data = {
            "alpha": self.alpha,
            "hw_alpha": self.hw_alpha,
            "hw_beta": self.hw_beta,
            "cpu_baseline": self.cpu_baseline,
            "mem_baseline": self.mem_baseline,
            "conn_baseline": self.conn_baseline,
            "threshold": self.threshold,
            "exploration_c": self.exploration_c,
            "total_cycles": self.total_cycles,
            "regime_weights": self.regime_weights,
            "regime_pulls": self.regime_pulls,
            "markov_counts": self.markov_counts,
            "history": self.history[-150:],
        }
        temp_path = STATE_FILE.with_suffix(STATE_FILE.suffix + ".tmp")
        try:
            temp_path.write_text(json.dumps(data, indent=2), encoding="utf-8")
            os.replace(temp_path, STATE_FILE)
        except OSError as exc:
            _log_standalone(f"State save failed: {exc}")

    @classmethod
    def load(cls) -> "ContextualBanditWeights":
        try:
            data = json.loads(STATE_FILE.read_text(encoding="utf-8"))
            if not isinstance(data, dict):
                return cls()
            if "w_cpu" in data and "regime_weights" not in data:
                legacy_w = {
                    "cpu": data.get("w_cpu", 0.18),
                    "mem": data.get("w_mem", 0.12),
                    "conn": data.get("w_conn", 0.18),
                    "prov": 0.17,
                    "integrity": 0.17,
                    "bot_scan": 0.18,
                }
                data["regime_weights"] = {r: dict(legacy_w) for r in REGIMES}
            allowed = {
                "alpha", "hw_alpha", "hw_beta", "cpu_baseline", "mem_baseline",
                "conn_baseline", "threshold", "exploration_c", "total_cycles",
                "regime_weights", "regime_pulls", "markov_counts", "history",
            }
            clean = {k: v for k, v in data.items() if k in allowed}
            return cls(**clean)
        except (OSError, json.JSONDecodeError, TypeError, ValueError):
            return cls()


class ShadowTwinEngine:
    """Counterfactual Shadow Twin & 10-Stage Reflective AI-Aware Pipeline."""

    def __init__(self, weights: ContextualBanditWeights):
        self.weights = weights
        self.hw_cpu = HoltWintersFilter(weights.hw_alpha, weights.hw_beta, weights.cpu_baseline)
        self.hw_mem = HoltWintersFilter(weights.hw_alpha, weights.hw_beta, weights.mem_baseline)
        self.hw_conn = HoltWintersFilter(weights.hw_alpha, weights.hw_beta, weights.conn_baseline)
        self.markov = MarkovRegimeTracker(weights.markov_counts or None)
        self.last_dominant = "conn"
        self.last_regime = self.markov.current_regime

    def _compute_deviations(
        self, cpu: float, mem: float, conns: float,
        prov_risk: float, integ_risk: float, bot_risk: float,
    ) -> dict[str, float]:
        cpu_dev = min(1.0, max(0.0, (cpu - self.weights.cpu_baseline) / max(10.0, 100.0 - self.weights.cpu_baseline)))
        mem_dev = min(1.0, max(0.0, (mem - self.weights.mem_baseline) / max(10.0, 100.0 - self.weights.mem_baseline)))
        conn_dev = min(1.0, max(0.0, (conns - self.weights.conn_baseline) / max(10.0, self.weights.conn_baseline * 2.0)))
        return {
            "cpu": cpu_dev,
            "mem": mem_dev,
            "conn": conn_dev,
            "prov": _clamp(prov_risk, 0.0, 1.0, 0.0),
            "integrity": _clamp(integ_risk, 0.0, 1.0, 0.0),
            "bot_scan": _clamp(bot_risk, 0.0, 1.0, 0.0),
        }

    def _score_with_weights(self, devs: dict[str, float], w: dict[str, float]) -> tuple[float, str, dict[str, float]]:
        contrib = {f: devs[f] * w[f] for f in FEATURES}
        dominant = max(contrib, key=contrib.get)
        return sum(contrib.values()), dominant, contrib

    def _shadow_rollout(
        self, cpu_f: float, mem_f: float, conn_f: float,
        prov_risk: float, integ_risk: float, bot_risk: float,
        top_proc: dict, regime: str,
    ) -> dict:
        w = self.weights.get_weights(regime)
        devs_no_act = self._compute_deviations(cpu_f, mem_f, conn_f, prov_risk, integ_risk, bot_risk)
        score_no_act, _, _ = self._score_with_weights(devs_no_act, w)

        proc_cpu = float(top_proc.get("cpu_percent") or 0.0)
        proc_mem = float(top_proc.get("memory_percent") or 0.0)
        cpu_mit = max(self.weights.cpu_baseline * 0.5, cpu_f - 0.85 * proc_cpu)
        mem_mit = max(self.weights.mem_baseline * 0.5, mem_f - 0.85 * proc_mem)
        conn_mit = max(0.0, conn_f * 0.80)
        prov_mit = max(0.0, prov_risk * 0.40)
        bot_mit = max(0.0, bot_risk * 0.25)
        devs_mit = self._compute_deviations(cpu_mit, mem_mit, conn_mit, prov_mit, integ_risk, bot_mit)
        score_mit, _, _ = self._score_with_weights(devs_mit, w)

        return {
            "no_action_score": score_no_act,
            "mitigated_score": score_mit,
            "risk_reduction": score_no_act - score_mit,
        }

    def evaluate(self, telemetry: dict) -> dict:
        cpu = float(telemetry["cpu"])
        mem = float(telemetry["mem"])
        conns = float(telemetry["ext_conns"])
        top_proc = telemetry["top_proc"]
        prov_risk = float(telemetry.get("prov_risk", 0.0))
        untrusted_conns = telemetry.get("untrusted_ext_conns", [])
        integrity = telemetry.get("integrity", {"integrity_risk": 0.0, "tampered": [], "entropy_drift": 0.0})
        integ_risk = float(integrity.get("integrity_risk", 0.0))
        bot_scan = telemetry.get("bot_scan", {"scan_risk": 0.0, "flagged_scanners": []})
        bot_sigs = telemetry.get("bot_sigs", {"sig_risk": 0.0, "matches": []})
        scan_risk = float(bot_scan.get("scan_risk", 0.0))
        sig_risk = float(bot_sigs.get("sig_risk", 0.0))
        combined_bot_risk = max(scan_risk, sig_risk)

        cpu_lvl, cpu_trd, cpu_res = self.hw_cpu.update(cpu)
        mem_lvl, mem_trd, mem_res = self.hw_mem.update(mem)
        conn_lvl, conn_trd, conn_res = self.hw_conn.update(conns)

        cpu_f = _clamp(self.hw_cpu.forecast(3), 0.0, 100.0, cpu)
        mem_f = _clamp(self.hw_mem.forecast(3), 0.0, 100.0, mem)
        conn_f = max(0.0, self.hw_conn.forecast(3))

        active_w = self.weights.get_weights(self.markov.current_regime)
        devs = self._compute_deviations(cpu, mem, conns, prov_risk, integ_risk, combined_bot_risk)
        raw_score, dominant, _ = self._score_with_weights(devs, active_w)

        # Epistemic Entropy-Gated Hysteresis Multiplier
        markov_h = self.markov.transition_entropy()
        epistemic_mult = 1.0 + (0.28 * markov_h * max(prov_risk, integ_risk, combined_bot_risk))
        score = min(1.0, raw_score * epistemic_mult)

        prev_r, new_r, p_trans = self.markov.update(score, cpu, mem)
        p_anom_3 = self.markov.anomaly_risk_horizon(3)

        shadow = self._shadow_rollout(
            cpu_f, mem_f, conn_f, prov_risk, integ_risk, combined_bot_risk, top_proc, new_r
        )
        volatility = (self.hw_cpu.volatility() / 100.0) + (self.hw_mem.volatility() / 100.0)

        preemptive_alert = (
            score < self.weights.threshold
            and (shadow["no_action_score"] >= self.weights.threshold and p_anom_3 >= 0.30)
        )
        hard_tamper = bool(integrity.get("tampered"))

        flagged_scanners = bot_scan.get("flagged_scanners", [])
        top_scan_txt = "None"
        if flagged_scanners:
            s0 = flagged_scanners[0]
            top_scan_txt = f"PID {s0['pid']} ({','.join(s0['reasons'])})"

        sig_matches = bot_sigs.get("matches", [])
        sig_txt = "None"
        if sig_matches:
            m0 = sig_matches[0]
            sig_txt = f"{len(sig_matches)} match(es), top=PID {m0['pid']} {m0['name']} ({','.join(m0['tags'])})"

        trace = [
            f"[1. OBSERVE] CPU={cpu:.1f}% (base {self.weights.cpu_baseline:.1f}%), "
            f"MEM={mem:.1f}% (base {self.weights.mem_baseline:.1f}%), "
            f"EXT_CONNS={int(conns)} (base {self.weights.conn_baseline:.1f})",
            f"[2. FORECAST (HW)] +6s proj -> CPU={cpu_f:.1f}% (trd {cpu_trd:+.2f}), "
            f"MEM={mem_f:.1f}% (trd {mem_trd:+.2f}), CONN={conn_f:.1f} (trd {conn_trd:+.2f})",
            f"[3. REGIME (MARKOV)] {prev_r} -> {new_r} (P={p_trans:.2f}, H={markov_h:.2f}) | "
            f"3-step P(ANOMALOUS)={p_anom_3:.2f}",
            f"[4. SHADOW TWIN] No-Action={shadow['no_action_score']:.3f} vs "
            f"Throttle-Top={shadow['mitigated_score']:.3f} (Δ={shadow['risk_reduction']:+.3f})",
            f"[5. BANDIT SCORE] Raw={raw_score:.3f} × Epistemic({epistemic_mult:.2f}) = {score:.3f} "
            f"vs thr={self.weights.threshold:.2f} | Driver={dominant.upper()}",
            f"[6. REFLECTION] HW res (C={cpu_res:+.1f}, M={mem_res:+.1f}) | Vol={volatility:.3f} | "
            f"Pre-emptive={preemptive_alert}",
            f"[7. PROVENANCE] Non-OS/Suspicious external sockets={len(untrusted_conns)} | "
            f"ProvRisk={prov_risk:.2f}",
            f"[8. INTEGRITY/CANARY] Risk={integ_risk:.2f} | EntropyDrift={integrity.get('entropy_drift', 0.0):.2f} | "
            f"Tampered={integrity.get('tampered') or 'None'}",
            f"[9. BOT/SCAN & SIGS] ScanRisk={scan_risk:.2f} ({top_scan_txt}) | "
            f"SigRisk={sig_risk:.2f} ({sig_txt})",
        ]

        name = str(top_proc.get("name") or "unknown")
        pid = int(top_proc.get("pid") or -1)
        is_protected = name.lower() in PROTECTED_PROCESSES

        if hard_tamper or score >= self.weights.threshold:
            status = "ALERT"
            reason = "FILE/HOSTS TAMPERING" if hard_tamper else "THRESHOLD EXCEEDED"
            action = (
                f"LOG_ONLY (protected: {name}) [{reason}]"
                if is_protected
                else f"REVIEW / QUARANTINE PID {pid} ({name}) [{reason}]"
            )
            trace.append(f"[10. DECISION & COPILOT] {reason} -> {action} (Click 'Copilot Brief' for LLM plan)")
        elif preemptive_alert:
            status = "PRE-ALERT"
            action = (
                f"WATCHLIST (protected: {name})"
                if is_protected
                else f"PRE-EMPTIVE WATCH PID {pid} ({name})"
            )
            trace.append(f"[10. DECISION & COPILOT] Spike predicted before peak -> {action}")
        else:
            status = "NOMINAL"
            action = "UPDATE_BASELINE"
            self.weights.update_baselines(cpu, mem, int(conns))
            trace.append("[10. DECISION & COPILOT] Within normal envelope -> EMA baselines updated.")

        self.last_dominant = dominant
        self.last_regime = new_r
        self.weights.history.append({
            "time": datetime.now().isoformat(timespec="seconds"),
            "score": round(score, 4),
            "forecast_score": round(shadow["no_action_score"], 4),
            "status": status,
            "regime": new_r,
            "dominant": dominant,
        })
        self.weights.history = self.weights.history[-150:]

        return {
            "timestamp": datetime.now().strftime("%H:%M:%S"),
            "status": status,
            "score": score,
            "forecast_score": shadow["no_action_score"],
            "risk_reduction": shadow["risk_reduction"],
            "regime": new_r,
            "p_anom": p_anom_3,
            "dominant": dominant,
            "active_weights": active_w,
            "action": action,
            "trace": trace,
            "top_proc": top_proc,
            "bot_risk": combined_bot_risk,
        }


class OverwatchGUI:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("System Overwatch // Sentinel AI Bot & Counter-Intrusion Console")
        self.root.geometry("1320x860")
        self.root.minsize(980, 640)
        self.root.configure(bg="#0f141a")

        self.weights = ContextualBanditWeights.load()
        self.engine = ShadowTwinEngine(self.weights)
        self.prov_guard = BinaryProvenanceGuard()
        self.canary_guard = CanaryAndRegistryGuard()
        self.bot_sensor = BotScanSensor()
        self.bot_sigs = BotSignatureScanner()
        self.copilot = CopilotBridge()

        self.running = threading.Event()
        self.running.set()
        self.results: queue.Queue = queue.Queue(maxsize=4)
        self.monitor_thread: threading.Thread | None = None
        self.auto_mitigate = tk.BooleanVar(value=False)
        self.flagged_pids: set[int] = set()
        self.latest_telemetry: dict | None = None
        self.latest_result: dict | None = None

        self._build_ui()
        self._start_monitor_thread()
        self.root.after(150, self._drain_results)

    def _build_ui(self) -> None:
        style = ttk.Style()
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure("TFrame", background="#0f141a")
        style.configure("Header.TLabel", background="#0f141a", foreground="#e6edf3",
                        font=("Consolas", 13, "bold"))

        top = ttk.Frame(self.root, padding=10)
        top.pack(fill=tk.X)
        ttk.Label(top, text="SYSTEM OVERWATCH // SENTINEL 10-STAGE AI, BOT & PROVENANCE PIPELINE",
                  style="Header.TLabel").pack(side=tk.LEFT)
        self.status_lbl = tk.Label(top, text=" STATUS: STARTING ", bg="#1f6feb", fg="white",
                                   font=("Consolas", 10, "bold"), padx=10, pady=4)
        self.status_lbl.pack(side=tk.RIGHT)

        metrics = ttk.Frame(self.root, padding=(10, 0, 10, 8))
        metrics.pack(fill=tk.X)
        self.cpu_var = tk.StringVar(value="CPU: --")
        self.mem_var = tk.StringVar(value="MEM: --")
        self.conn_var = tk.StringVar(value="EXT: -- (UNTR --)")
        self.score_var = tk.StringVar(value="RISK: -- (PROJ --)")
        self.regime_var = tk.StringVar(value="REGIME: --")
        self.integ_var = tk.StringVar(value="CANARY: OK")
        self.bot_var = tk.StringVar(value="BOT/SCAN: 0.00")
        for var in (
            self.cpu_var, self.mem_var, self.conn_var,
            self.score_var, self.regime_var, self.integ_var, self.bot_var,
        ):
            card = tk.Frame(metrics, bg="#161b22", bd=1, relief=tk.SOLID, padx=7, pady=8)
            card.pack(side=tk.LEFT, expand=True, fill=tk.X, padx=2)
            tk.Label(card, textvariable=var, bg="#161b22", fg="#79c0ff",
                     font=("Consolas", 8, "bold")).pack()

        controls = tk.Frame(self.root, bg="#161b22", padx=10, pady=7)
        controls.pack(fill=tk.X, padx=10, pady=(0, 6))
        tk.Checkbutton(
            controls, text="Auto-quarantine untrusted (opt-in)",
            variable=self.auto_mitigate, bg="#161b22", fg="#f0883e",
            selectcolor="#0f141a", activebackground="#161b22",
            activeforeground="#f0883e", font=("Consolas", 8, "bold"),
        ).pack(side=tk.LEFT, padx=(0, 8))

        self._make_button(controls, "Reinforce (+)", lambda: self._feedback(1.0), "#238636").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "False Pos (-)", lambda: self._feedback(-1.0), "#da3633").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Resume All", self._resume_all, "#8957e5").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Quarantine PID", self._quarantine_prompt, "#b62324").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Inspect IP", self._inspect_ip_prompt, "#1f6feb").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Reset Canaries", self._reset_canaries, "#6e7681").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Copilot Brief", self._copilot_brief, "#0969da").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Flush DNS", self._flush_dns, "#30363d").pack(side=tk.RIGHT, padx=2)

        sliders = tk.Frame(self.root, bg="#161b22", padx=10, pady=6)
        sliders.pack(fill=tk.X, padx=10, pady=(0, 8))

        tk.Label(sliders, text="Alert Threshold:", bg="#161b22", fg="#c9d1d9",
                 font=("Consolas", 8, "bold")).pack(side=tk.LEFT)
        self.thr_var = tk.DoubleVar(value=self.weights.threshold)
        tk.Scale(
            sliders, from_=0.20, to=0.95, resolution=0.01, orient=tk.HORIZONTAL,
            variable=self.thr_var, command=self._on_threshold_change,
            bg="#161b22", fg="#79c0ff", highlightthickness=0, troughcolor="#0d1117", length=180,
        ).pack(side=tk.LEFT, padx=(4, 18))

        tk.Label(sliders, text="EMA Alpha:", bg="#161b22", fg="#c9d1d9",
                 font=("Consolas", 8, "bold")).pack(side=tk.LEFT)
        self.alpha_var = tk.DoubleVar(value=self.weights.alpha)
        tk.Scale(
            sliders, from_=0.01, to=0.40, resolution=0.01, orient=tk.HORIZONTAL,
            variable=self.alpha_var, command=self._on_alpha_change,
            bg="#161b22", fg="#79c0ff", highlightthickness=0, troughcolor="#0d1117", length=160,
        ).pack(side=tk.LEFT, padx=(4, 18))

        tk.Label(sliders, text="Bandit Explore (c):", bg="#161b22", fg="#c9d1d9",
                 font=("Consolas", 8, "bold")).pack(side=tk.LEFT)
        self.exp_var = tk.DoubleVar(value=self.weights.exploration_c)
        tk.Scale(
            sliders, from_=0.0, to=0.80, resolution=0.02, orient=tk.HORIZONTAL,
            variable=self.exp_var, command=self._on_explore_change,
            bg="#161b22", fg="#79c0ff", highlightthickness=0, troughcolor="#0d1117", length=160,
        ).pack(side=tk.LEFT, padx=(4, 8))

        paned = tk.PanedWindow(self.root, orient=tk.HORIZONTAL, bg="#0f141a", sashwidth=6)
        paned.pack(fill=tk.BOTH, expand=True, padx=10, pady=(0, 10))

        left = tk.Frame(paned, bg="#161b22")
        tk.Label(left, text="10-STAGE REFLECTIVE PIPELINE, BOT SENSOR & AUDIT TRACE",
                 bg="#21262d", fg="#c9d1d9", font=("Consolas", 9, "bold"), anchor="w", padx=8, pady=4).pack(fill=tk.X)
        self.trace_box = tk.Text(left, bg="#0d1117", fg="#c9d1d9", font=("Consolas", 9),
                                 wrap=tk.WORD, state=tk.DISABLED)
        self.trace_box.pack(fill=tk.BOTH, expand=True)
        paned.add(left, width=760)

        right = tk.Frame(paned, bg="#161b22")
        tk.Label(right, text="PROCESSES, BOT SIGNATURES, SCANNERS & SOCKETS",
                 bg="#21262d", fg="#c9d1d9", font=("Consolas", 9, "bold"), anchor="w", padx=8, pady=4).pack(fill=tk.X)
        self.proc_box = tk.Text(right, bg="#0d1117", fg="#a5d6ff", font=("Consolas", 9),
                                wrap=tk.NONE, state=tk.DISABLED)
        self.proc_box.pack(fill=tk.BOTH, expand=True)
        paned.add(right, width=540)

    @staticmethod
    def _make_button(parent, text, command, color):
        return tk.Button(parent, text=text, command=command, bg=color, fg="white",
                         font=("Consolas", 8, "bold"), relief=tk.FLAT, padx=7, pady=4)

    def _on_threshold_change(self, val: str) -> None:
        self.weights.threshold = _clamp(val, 0.10, 0.99, self.weights.threshold)

    def _on_alpha_change(self, val: str) -> None:
        self.weights.alpha = _clamp(val, 0.005, 0.5, self.weights.alpha)

    def _on_explore_change(self, val: str) -> None:
        self.weights.exploration_c = _clamp(val, 0.0, 1.0, self.weights.exploration_c)

    def _collect_telemetry(self) -> dict:
        cpu = psutil.cpu_percent(interval=0.35)
        mem = psutil.virtual_memory().percent
        external: list[str] = []
        untrusted_ext: list[str] = []
        scan_records: list[tuple[int, str, int, str]] = []
        max_prov_risk = 0.0

        try:
            for conn in psutil.net_connections(kind="inet"):
                if not conn.raddr:
                    continue
                ip_text = conn.raddr.ip
                rport = int(conn.raddr.port or 0)
                if conn.pid is not None and conn.status in ("ESTABLISHED", "SYN_SENT", "SYN_RECV", "TIME_WAIT"):
                    scan_records.append((int(conn.pid), ip_text, rport, str(conn.status)))
                if conn.status != psutil.CONN_ESTABLISHED:
                    continue
                try:
                    address = ipaddress.ip_address(ip_text)
                    if not (address.is_private or address.is_loopback or address.is_link_local
                            or address.is_multicast or address.is_unspecified):
                        exe, label, p_risk = self.prov_guard.inspect_pid(conn.pid)
                        entry = f"{ip_text}:{rport} (PID {conn.pid}, {label})"
                        external.append(entry)
                        if label != "OS_TRUSTED":
                            untrusted_ext.append(entry)
                            max_prov_risk = max(max_prov_risk, p_risk)
                except ValueError:
                    continue
        except (psutil.AccessDenied, psutil.Error, OSError):
            pass

        processes = []
        for proc in psutil.process_iter(["pid", "name", "cpu_percent", "memory_percent"]):
            try:
                processes.append(proc.info)
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                continue
        processes.sort(
            key=lambda item: (item.get("cpu_percent") or 0.0) + (item.get("memory_percent") or 0.0),
            reverse=True,
        )
        top_proc = processes[0] if processes else {"pid": -1, "name": "none", "cpu_percent": 0.0, "memory_percent": 0.0}
        integrity = self.canary_guard.check()
        bot_scan = self.bot_sensor.update(scan_records, self.prov_guard)
        bot_sigs = self.bot_sigs.scan()

        return {
            "cpu": cpu,
            "mem": mem,
            "ext_conns": len(external),
            "conn_list": external[:35],
            "untrusted_ext_conns": untrusted_ext[:20],
            "prov_risk": max_prov_risk,
            "integrity": integrity,
            "bot_scan": bot_scan,
            "bot_sigs": bot_sigs,
            "top_procs": processes[:15],
            "top_proc": top_proc,
        }

    def _start_monitor_thread(self) -> None:
        self.monitor_thread = threading.Thread(target=self._monitor_loop, name="OverwatchMonitor", daemon=True)
        self.monitor_thread.start()

    def _monitor_loop(self) -> None:
        while self.running.is_set():
            try:
                telemetry = self._collect_telemetry()
                result = self.engine.evaluate(telemetry)
                item = (telemetry, result)
                try:
                    self.results.put_nowait(item)
                except queue.Full:
                    try:
                        self.results.get_nowait()
                    except queue.Empty:
                        pass
                    try:
                        self.results.put_nowait(item)
                    except queue.Full:
                        pass
                if self.weights.total_cycles and self.weights.total_cycles % 10 == 0:
                    self.weights.save(self.engine.markov.counts)
            except Exception as exc:
                _log_standalone(f"Monitor cycle failed: {type(exc).__name__}: {exc}")
                try:
                    self.results.put_nowait((None, {"error": str(exc)}))
                except queue.Full:
                    pass
            time.sleep(POLL_SECONDS)

    def _drain_results(self) -> None:
        if not self.running.is_set():
            return
        latest = None
        while True:
            try:
                latest = self.results.get_nowait()
            except queue.Empty:
                break
        if latest:
            telemetry, result = latest
            if telemetry is None:
                self.status_lbl.configure(text=" STATUS: TELEMETRY ERROR ", bg="#da3633")
                self._append_trace([f"[MONITOR ERROR] {result.get('error', 'Unknown error')}"])
            else:
                self.latest_telemetry = telemetry
                self.latest_result = result
                self._refresh_ui(telemetry, result)
        self.root.after(150, self._drain_results)

    def _mitigate_process(self, pid: int, name: str) -> str:
        if pid <= 4 or name.lower() in PROTECTED_PROCESSES or pid in self.flagged_pids:
            return f"Skipped PID {pid} ({name}): protected, invalid, or already suspended."
        try:
            proc = psutil.Process(pid)
            if proc.name().lower() in PROTECTED_PROCESSES:
                return f"Skipped PID {pid}: process is protected."
            proc.suspend()
            self.flagged_pids.add(pid)
            return f"QUARANTINED/SUSPENDED PID {pid} ({name}); operator review required."
        except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.Error) as exc:
            return f"Could not suspend PID {pid} ({name}): {exc}"

    def _quarantine_prompt(self) -> None:
        pid_str = simpledialog.askstring("Quarantine Process", "Enter PID to suspend/quarantine:", parent=self.root)
        if not pid_str:
            return
        try:
            pid = int(pid_str.strip())
            name = psutil.Process(pid).name()
        except ValueError:
            self._append_trace([f"[MANUAL ACTION] Invalid PID '{pid_str}'."])
            return
        except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.Error) as exc:
            self._append_trace([f"[MANUAL ACTION] Cannot access PID {pid_str}: {exc}"])
            return
        self._append_trace([f"[MANUAL QUARANTINE] {self._mitigate_process(pid, name)}"])

    def _inspect_ip_prompt(self) -> None:
        ip_str = simpledialog.askstring("Inspect IP", "Enter IPv4/IPv6 address to inspect:", parent=self.root)
        if not ip_str:
            return
        ip_clean = ip_str.strip()
        try:
            addr = ipaddress.ip_address(ip_clean)
            flags = [
                f"private={addr.is_private}",
                f"loopback={addr.is_loopback}",
                f"global={addr.is_global}",
                f"multicast={addr.is_multicast}",
            ]
            try:
                host, _, _ = socket.gethostbyaddr(ip_clean)
            except (socket.herror, socket.gaierror, OSError):
                host = "no reverse DNS"
            self._append_trace([f"[IP INSPECT] {ip_clean} -> rDNS={host} | {', '.join(flags)}"])
        except ValueError:
            self._append_trace([f"[IP INSPECT] Invalid IP address: {ip_clean}"])

    def _copilot_brief(self) -> None:
        if not self.latest_result or not self.latest_telemetry:
            self._append_trace(["[COPILOT BRIEF] Waiting for first telemetry cycle..."])
            return
        prompt = self.copilot.build_prompt(self.latest_result, self.latest_telemetry)
        try:
            self.root.clipboard_clear()
            self.root.clipboard_append(prompt)
        except tk.TclError:
            pass
        self._append_trace([
            "[COPILOT BRIEF] Structured threat prompt copied to clipboard (paste into Windows Copilot Win+C).",
            "Querying optional local Ollama LLM in background...",
        ])

        def _worker() -> None:
            reply = self.copilot.query_local_llm(prompt)
            self.root.after(0, lambda: self._append_trace(["--- LLM / COPILOT RESPONSE ---"] + reply.splitlines()))

        threading.Thread(target=_worker, daemon=True).start()

    def _reset_canaries(self) -> None:
        self._append_trace([f"[MANUAL ACTION] {self.canary_guard.rebaseline()}"])

    def _resume_all(self) -> None:
        resumed, failed = 0, 0
        for pid in list(self.flagged_pids):
            try:
                psutil.Process(pid).resume()
                resumed += 1
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.Error):
                failed += 1
            finally:
                self.flagged_pids.discard(pid)
        self._append_trace([f"[MANUAL ACTION] Resume requested: {resumed} resumed, {failed} unavailable/denied."])

    def _feedback(self, reward: float) -> None:
        dominant = self.engine.last_dominant
        regime = self.engine.last_regime
        self.weights.bandit_update(regime, dominant, reward)
        self.weights.save(self.engine.markov.counts)
        self._append_trace([
            f"[BANDIT FEEDBACK] Reward={reward:+.1f} applied to {dominant.upper()} arm in regime {regime}."
        ])

    def _flush_dns(self) -> None:
        try:
            cmd = ["ipconfig", "/flushdns"] if os.name == "nt" else ["resolvectl", "flush-caches"]
            completed = subprocess.run(cmd, capture_output=True, text=True, timeout=10, check=False)
            output = (completed.stdout or completed.stderr or "Command completed.").strip()
            self._append_trace([f"[MANUAL ACTION] DNS flush exit={completed.returncode}: {output[:400]}"])
        except (OSError, subprocess.SubprocessError) as exc:
            self._append_trace([f"[MANUAL ACTION] DNS flush failed: {exc}"])

    def _append_trace(self, lines: list[str]) -> None:
        self.trace_box.configure(state=tk.NORMAL)
        for line in lines:
            self.trace_box.insert(tk.END, line + "\n")
            try:
                with LOG_FILE.open("a", encoding="utf-8") as handle:
                    handle.write(f"{datetime.now().isoformat(timespec='seconds')} {line}\n")
            except OSError:
                pass
        try:
            line_count = int(self.trace_box.index("end-1c").split(".")[0])
            if line_count > 3200:
                self.trace_box.delete("1.0", f"{line_count - 2400}.0")
        except (tk.TclError, ValueError):
            pass
        self.trace_box.see(tk.END)
        self.trace_box.configure(state=tk.DISABLED)

    def _update_right_panel(self, telemetry: dict) -> None:
        self.proc_box.configure(state=tk.NORMAL)
        self.proc_box.delete("1.0", tk.END)
        self.proc_box.insert(tk.END, "=== TOP PROCESSES (CPU + MEM) ===\n")
        for proc in telemetry["top_procs"]:
            pid = proc.get("pid", -1)
            mark = " [SUSP]" if pid in self.flagged_pids else ""
            self.proc_box.insert(
                tk.END,
                f"PID {pid:<6} | CPU {proc.get('cpu_percent') or 0:>5.1f}% | "
                f"MEM {proc.get('memory_percent') or 0:>5.1f}% | {proc.get('name') or '?'}{mark}\n",
            )
        self.proc_box.insert(tk.END, f"\n=== QUARANTINED PIDS ({len(self.flagged_pids)}) ===\n")
        self.proc_box.insert(tk.END, f" {', '.join(map(str, sorted(self.flagged_pids))) or '(none)'}\n")

        scanners = telemetry.get("bot_scan", {}).get("flagged_scanners", [])
        self.proc_box.insert(tk.END, f"\n=== BOT / NETWORK SCANNERS ({len(scanners)}) ===\n")
        if scanners:
            for s in scanners:
                self.proc_box.insert(
                    tk.END,
                    f" ** PID {s['pid']} (risk {s['risk']:.2f}) IPs={s['ips']} Ports={s['ports']} "
                    f"SYN={s['syn']} | {', '.join(s['reasons'])}\n",
                )
        else:
            self.proc_box.insert(tk.END, " (None detected)\n")

        sig_matches = telemetry.get("bot_sigs", {}).get("matches", [])
        self.proc_box.insert(tk.END, f"\n=== BOT / AI AGENT SIGNATURES ({len(sig_matches)}) ===\n")
        if sig_matches:
            for m in sig_matches:
                self.proc_box.insert(
                    tk.END,
                    f" @@ PID {m['pid']} {m['name']} (risk {m['risk']:.2f}) | {', '.join(m['tags'])}\n",
                )
        else:
            self.proc_box.insert(tk.END, " (None detected)\n")

        self.proc_box.insert(tk.END, f"\n=== UNTRUSTED / NON-OS EXTERNAL SOCKETS ({len(telemetry['untrusted_ext_conns'])}) ===\n")
        if telemetry["untrusted_ext_conns"]:
            for conn in telemetry["untrusted_ext_conns"]:
                self.proc_box.insert(tk.END, f" !! {conn}\n")
        else:
            self.proc_box.insert(tk.END, " (None detected)\n")

        self.proc_box.insert(tk.END, "\n=== ALL ESTABLISHED EXTERNAL SOCKETS ===\n")
        if telemetry["conn_list"]:
            for conn in telemetry["conn_list"]:
                self.proc_box.insert(tk.END, f" -> {conn}\n")
        else:
            self.proc_box.insert(tk.END, " (None detected or insufficient privileges)\n")
        self.proc_box.configure(state=tk.DISABLED)

    def _refresh_ui(self, telemetry: dict, result: dict) -> None:
        mitigation_note = None
        if result["status"] == "ALERT" and self.auto_mitigate.get():
            top = result["top_proc"]
            mitigation_note = self._mitigate_process(int(top.get("pid", -1)), str(top.get("name") or "unknown"))

        tampered = telemetry["integrity"]["tampered"]
        self.cpu_var.set(f"CPU: {telemetry['cpu']:.1f}%")
        self.mem_var.set(f"MEM: {telemetry['mem']:.1f}%")
        self.conn_var.set(f"EXT: {telemetry['ext_conns']} (UNTR {len(telemetry['untrusted_ext_conns'])})")
        self.score_var.set(f"RISK: {result['score']:.3f} (PROJ {result['forecast_score']:.3f})")
        self.regime_var.set(f"REGIME: {result['regime']} (P={result['p_anom']:.2f})")
        self.integ_var.set(f"CANARY: {'ALERT' if tampered else 'OK'}")
        self.bot_var.set(f"BOT/SCAN: {result['bot_risk']:.2f}")

        if result["status"] == "ALERT":
            self.status_lbl.configure(text=" STATUS: ANOMALY ALERT ", bg="#da3633")
        elif result["status"] == "PRE-ALERT":
            self.status_lbl.configure(text=" STATUS: PRE-EMPTIVE WATCH ", bg="#d29922")
        else:
            self.status_lbl.configure(text=" STATUS: NOMINAL ", bg="#238636")

        lines = [f"--- Cycle @ {result['timestamp']} ({result['status']} | {result['regime']}) ---"] + result["trace"]
        if mitigation_note:
            lines.append(f"[AUTO-MITIGATION] {mitigation_note}")
        self._append_trace(lines)
        self._update_right_panel(telemetry)

    def on_close(self) -> None:
        if not messagebox.askyesno("Exit Overwatch", "Close Overwatch and resume processes suspended by this session?"):
            return
        self.running.clear()
        if self.monitor_thread and self.monitor_thread.is_alive():
            self.monitor_thread.join(timeout=2.5)
        self._resume_all()
        self.weights.save(self.engine.markov.counts)
        self.root.destroy()


def main() -> None:
    root = tk.Tk()
    app = OverwatchGUI(root)
    root.protocol("WM_DELETE_WINDOW", app.on_close)
    root.mainloop()


if __name__ == "__main__":
    main()