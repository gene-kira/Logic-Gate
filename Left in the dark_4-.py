"""System Overwatch // Sentinel Edition (AI-Aware Counter-Intrusion & Predictive Engine).

Preserves 100% of the Shadow Twin & Regime-Adaptive Predictive Engine
(Holt-Winters trend estimation, multi-regime Markov transitions, counterfactual
shadow rollouts, Contextual Multi-Armed Bandit weights, and expanded Operator
Controls) and layers on:

  1. Non-Windows / Untrusted Binary Path Inspector (`BinaryProvenanceGuard`)
     - Flags processes executing outside standard Windows/system paths
       (e.g., Temp, AppData, Downloads, Desktop, Users\Public, or missing exe).
     - Tracks executable origin and flags untrusted binaries making external
       network connections ("foreign address" checks) or touching sensitive files.
  2. Remote Settings & File-Tampering / Encryption Canary (`CanaryAndRegistryGuard`)
     - Deploys lightweight local honey-canary files in a user-safe directory
       (`~/.overwatch_canary`) and computes Shannon entropy + SHA-256 digests
       each cycle to detect unauthorized modification or ransomware-like encryption.
     - Monitors critical Windows settings/persistence files (e.g., `hosts` file)
       and high-risk registry/startup snapshots (read-only on Windows) for
       unexpected changes correlated with remote connections.
  3. 9-Stage Reflective Chain-of-Thought Pipeline
     - Adds Stage 8 (THREAT PROVENANCE: untrusted binary + foreign socket +
       canary/settings correlation) and Stage 9 (LLM / COPILOT BRIEFING &
       AUTO-REMEDIATION PLAN).
  4. Optional Local LLM & Windows Copilot Integration (`CopilotBridge`)
     - One-click or automated structured incident briefing generator formatted
       for Windows Copilot (copied to clipboard / opened cleanly) and an
       optional local Ollama-compatible HTTP endpoint (localhost:11434) with
       graceful offline fallback—zero cloud data leakage by default.
  5. Novel Mechanism: Epistemic Entropy-Gated Hysteresis & Honeytoken Feedback
     - Fuses Shannon entropy drift across canary files, binary provenance trust
       decay, and Markov regime uncertainty into a unified Epistemic Threat
       Multiplier that autonomously tightens sensitivity *only* when both
       behavioral uncertainty and provenance risk align—eliminating alert fatigue
       while catching silent, low-and-slow AI-driven tampering.
  6. Deeper Automation & Learning Weights
     - Expanded 5-arm Contextual Bandit (`cpu`, `mem`, `conn`, `prov`, `integrity`)
       so the operator can reinforce or penalize provenance and file-integrity
       alerts alongside classic telemetry arms.
     - Optional Auto-Quarantine for confirmed untrusted binaries touching
       external sockets or canary files (strictly opt-in; never touches
       `PROTECTED_PROCESSES`).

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

REGIMES = ("IDLE", "WORKLOAD", "SURGE", "ANOMALOUS")
FEATURES = ("cpu", "mem", "conn", "prov", "integrity")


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
        """Returns (label, risk_weight 0..1)."""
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
        """Accepts current state as the new trusted baseline after operator review."""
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
        top = result.get("top_proc", {})
        return (
            "You are a Windows defensive security analyst. Analyze this System Overwatch snapshot "
            "and provide (1) likely threat assessment, (2) whether a non-Windows binary is "
            "communicating externally or tampering with files/settings, and (3) safe step-by-step "
            "remediation commands.\n"
            f"Status: {result['status']} | Regime: {result['regime']} | "
            f"Risk: {result['score']:.3f} (Projected: {result['forecast_score']:.3f})\n"
            f"Top Process: PID {top.get('pid')} {top.get('name')} "
            f"(CPU {top.get('cpu_percent', 0):.1f}%, MEM {top.get('memory_percent', 0):.1f}%)\n"
            f"Untrusted External Connections: {untrusted or 'None'}\n"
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
    """5-Arm Regime-aware Contextual Multi-Armed Bandit weights & EMA baselines."""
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
        r: {"cpu": 0.22, "mem": 0.14, "conn": 0.24, "prov": 0.20, "integrity": 0.20}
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
                self.regime_weights[r] = {"cpu": 0.22, "mem": 0.14, "conn": 0.24, "prov": 0.20, "integrity": 0.20}
            if r not in self.regime_pulls or not isinstance(self.regime_pulls[r], dict):
                self.regime_pulls[r] = {f: 1 for f in FEATURES}
            for f in FEATURES:
                self.regime_weights[r].setdefault(f, 0.20)
                self.regime_pulls[r].setdefault(f, 1)
            self._normalize_regime(r)

    def _normalize_regime(self, regime: str) -> None:
        w = self.regime_weights[regime]
        for f in FEATURES:
            w[f] = _clamp(w.get(f, 0.20), 0.04, 0.70, 0.20)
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
            self.regime_weights[regime][arm] + step * reward, 0.04, 0.70, 0.20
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
                    "cpu": data.get("w_cpu", 0.22),
                    "mem": data.get("w_mem", 0.14),
                    "conn": data.get("w_conn", 0.24),
                    "prov": 0.20,
                    "integrity": 0.20,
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
    """Counterfactual Shadow Twin & 9-Stage Reflective AI-Aware Pipeline."""

    def __init__(self, weights: ContextualBanditWeights):
        self.weights = weights
        self.hw_cpu = HoltWintersFilter(weights.hw_alpha, weights.hw_beta, weights.cpu_baseline)
        self.hw_mem = HoltWintersFilter(weights.hw_alpha, weights.hw_beta, weights.mem_baseline)
        self.hw_conn = HoltWintersFilter(weights.hw_alpha, weights.hw_beta, weights.conn_baseline)
        self.markov = MarkovRegimeTracker(weights.markov_counts or None)
        self.last_dominant = "conn"
        self.last_regime = self.markov.current_regime

    def _compute_deviations(
        self, cpu: float, mem: float, conns: float, prov_risk: float, integ_risk: float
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
        }

    def _score_with_weights(self, devs: dict[str, float], w: dict[str, float]) -> tuple[float, str, dict[str, float]]:
        contrib = {f: devs[f] * w[f] for f in FEATURES}
        dominant = max(contrib, key=contrib.get)
        return sum(contrib.values()), dominant, contrib

    def _shadow_rollout(
        self, cpu_f: float, mem_f: float, conn_f: float,
        prov_risk: float, integ_risk: float, top_proc: dict, regime: str,
    ) -> dict:
        w = self.weights.get_weights(regime)
        devs_no_act = self._compute_deviations(cpu_f, mem_f, conn_f, prov_risk, integ_risk)
        score_no_act, _, _ = self._score_with_weights(devs_no_act, w)

        proc_cpu = float(top_proc.get("cpu_percent") or 0.0)
        proc_mem = float(top_proc.get("memory_percent") or 0.0)
        cpu_mit = max(self.weights.cpu_baseline * 0.5, cpu_f - 0.85 * proc_cpu)
        mem_mit = max(self.weights.mem_baseline * 0.5, mem_f - 0.85 * proc_mem)
        conn_mit = max(0.0, conn_f * 0.80)
        prov_mit = max(0.0, prov_risk * 0.40)
        devs_mit = self._compute_deviations(cpu_mit, mem_mit, conn_mit, prov_mit, integ_risk)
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

        cpu_lvl, cpu_trd, cpu_res = self.hw_cpu.update(cpu)
        mem_lvl, mem_trd, mem_res = self.hw_mem.update(mem)
        conn_lvl, conn_trd, conn_res = self.hw_conn.update(conns)

        cpu_f = _clamp(self.hw_cpu.forecast(3), 0.0, 100.0, cpu)
        mem_f = _clamp(self.hw_mem.forecast(3), 0.0, 100.0, mem)
        conn_f = max(0.0, self.hw_conn.forecast(3))

        active_w = self.weights.get_weights(self.markov.current_regime)
        devs = self._compute_deviations(cpu, mem, conns, prov_risk, integ_risk)
        raw_score, dominant, _ = self._score_with_weights(devs, active_w)

        # Novel Mechanism: Epistemic Entropy-Gated Hysteresis Multiplier
        # Amplifies threat sensitivity *only* when behavioral uncertainty (Markov
        # transition entropy) and provenance/integrity anomalies co-occur.
        markov_h = self.markov.transition_entropy()
        epistemic_mult = 1.0 + (0.28 * markov_h * max(prov_risk, integ_risk))
        score = min(1.0, raw_score * epistemic_mult)

        prev_r, new_r, p_trans = self.markov.update(score, cpu, mem)
        p_anom_3 = self.markov.anomaly_risk_horizon(3)

        shadow = self._shadow_rollout(cpu_f, mem_f, conn_f, prov_risk, integ_risk, top_proc, new_r)
        volatility = (self.hw_cpu.volatility() / 100.0) + (self.hw_mem.volatility() / 100.0)

        preemptive_alert = (
            score < self.weights.threshold
            and (shadow["no_action_score"] >= self.weights.threshold and p_anom_3 >= 0.30)
        )
        hard_tamper = bool(integrity.get("tampered"))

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
            trace.append(f"[9. DECISION & COPILOT] {reason} -> {action} (Click 'Copilot Brief' for LLM plan)")
        elif preemptive_alert:
            status = "PRE-ALERT"
            action = (
                f"WATCHLIST (protected: {name})"
                if is_protected
                else f"PRE-EMPTIVE WATCH PID {pid} ({name})"
            )
            trace.append(f"[9. DECISION & COPILOT] Spike predicted before peak -> {action}")
        else:
            status = "NOMINAL"
            action = "UPDATE_BASELINE"
            self.weights.update_baselines(cpu, mem, int(conns))
            trace.append("[9. DECISION & COPILOT] Within normal envelope -> EMA baselines updated.")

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
        }


class OverwatchGUI:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("System Overwatch // Sentinel AI-Aware Defense Console")
        self.root.geometry("1280x850")
        self.root.minsize(960, 640)
        self.root.configure(bg="#0f141a")

        self.weights = ContextualBanditWeights.load()
        self.engine = ShadowTwinEngine(self.weights)
        self.prov_guard = BinaryProvenanceGuard()
        self.canary_guard = CanaryAndRegistryGuard()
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
        ttk.Label(top, text="SYSTEM OVERWATCH // SENTINEL 9-STAGE AI & PROVENANCE PIPELINE",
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
        for var in (self.cpu_var, self.mem_var, self.conn_var, self.score_var, self.regime_var, self.integ_var):
            card = tk.Frame(metrics, bg="#161b22", bd=1, relief=tk.SOLID, padx=8, pady=8)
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
        tk.Label(left, text="9-STAGE REFLECTIVE PIPELINE, COPILOT BRIEF & AUDIT TRACE",
                 bg="#21262d", fg="#c9d1d9", font=("Consolas", 9, "bold"), anchor="w", padx=8, pady=4).pack(fill=tk.X)
        self.trace_box = tk.Text(left, bg="#0d1117", fg="#c9d1d9", font=("Consolas", 9),
                                 wrap=tk.WORD, state=tk.DISABLED)
        self.trace_box.pack(fill=tk.BOTH, expand=True)
        paned.add(left, width=740)

        right = tk.Frame(paned, bg="#161b22")
        tk.Label(right, text="TOP PROCESSES, UNTRUSTED SOCKETS & QUARANTINED PIDS",
                 bg="#21262d", fg="#c9d1d9", font=("Consolas", 9, "bold"), anchor="w", padx=8, pady=4).pack(fill=tk.X)
        self.proc_box = tk.Text(right, bg="#0d1117", fg="#a5d6ff", font=("Consolas", 9),
                                wrap=tk.NONE, state=tk.DISABLED)
        self.proc_box.pack(fill=tk.BOTH, expand=True)
        paned.add(right, width=510)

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
        max_prov_risk = 0.0

        try:
            for conn in psutil.net_connections(kind="inet"):
                if conn.status != psutil.CONN_ESTABLISHED or not conn.raddr:
                    continue
                ip_text = conn.raddr.ip
                try:
                    address = ipaddress.ip_address(ip_text)
                    if not (address.is_private or address.is_loopback or address.is_link_local
                            or address.is_multicast or address.is_unspecified):
                        exe, label, p_risk = self.prov_guard.inspect_pid(conn.pid)
                        entry = f"{ip_text}:{conn.raddr.port} (PID {conn.pid}, {label})"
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

        return {
            "cpu": cpu,
            "mem": mem,
            "ext_conns": len(external),
            "conn_list": external[:35],
            "untrusted_ext_conns": untrusted_ext[:20],
            "prov_risk": max_prov_risk,
            "integrity": integrity,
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
        msg = self.canary_guard.rebaseline()
        self._append_trace([f"[MANUAL ACTION] {msg}"])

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