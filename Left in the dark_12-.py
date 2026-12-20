"""System Overwatch // Sentinel Hyper + BORG + APEX + WEB WEATHER Edition (v6.1.0-apex-weather)
(AI-Aware Counter-Intrusion, Passive Deception, Bayesian Attribution, Causal DNA,
Chrono-Adversarial Twin, Harmonic Echo Forecaster, 7D Phase-Space Time-To-Breach Oracle,
Meta-Learning Self-Healing Weights, Global Web Weather Sensor, GeoIP Country Resolution, Embedded Global Map,
BORG Collective Containment & Safe Self-Updating Defense Engine).

Preserves 100% of Sentinel Hyper + BORG + APEX v6.0.0-apex (Holt-Winters trend estimation,
multi-regime Markov transitions, counterfactual shadow rollouts,
BinaryProvenanceGuard, CanaryAndRegistryGuard, LocalDeceptionHoneySensor,
BotSignatureScanner, BotScanSensor, ThreatIntelForecaster,
CausalCounterfactualDNA, ChronoAdversarialTwin, HarmonicEchoForecaster,
ChronoResonanceOracle, GeoIPResolver, BorgFirewallController, SafeSelfUpdater,
CopilotBridge, Epistemic Entropy-Gated Hysteresis, 7-arm Contextual Bandit, and all Tkinter
operator controls) and adds:

  1. GlobalWebWeatherSensor (Live Global Internet Threat Weather)
     - Polls free, public OSINT telemetry feeds in a non-blocking background thread:
       * SANS Internet Storm Center (ISC) Infocon status (GREEN/YELLOW/ORANGE/RED)
       * CISA Known Exploited Vulnerabilities (KEV) JSON feed
       * abuse.ch Feodo Tracker Botnet C2 IP blocklist
     - Cross-references every established external socket on your PC against the
       live Feodo C2 blocklist and immediately flags any match.
  2. 17-Stage Reflective Chain-of-Thought Pipeline
     - Adds Stage 17 (`[17. GLOBAL WEB WEATHER]`) with live Infocon, latest CISA KEVs,
       Feodo C2 count, and local C2 hit alerts.
  3. Embedded GLOBAL MAP tab
     - Pure Tkinter Canvas; no browser, GIS package, tile service, or map API required.
     - Country markers are colored from observed local telemetry: green quiet,
       yellow observed, orange untrusted/decoy, red Feodo C2 or BORG-blocked.
     - Hover/click readouts show country, evidence, event counts, and confidence.
     - Persistent country risk trend memory and short-horizon trend estimate.
     - Unknown/unresolved locations remain UNKNOWN; no geography is fabricated.
  4. GUI & Operator Enhancements
     - Adds live `WEB:` metric card (Infocon + C2 hit alert indicator).
     - Adds a dedicated `GLOBAL WEB WEATHER` section in the right panel.
     - Adds a `Refresh Web` button to trigger an immediate background feed update.

Requires: pip install psutil
Run: python system_overwatch.py
"""

from __future__ import annotations

import hashlib
import ipaddress
import json
import math
import os
import py_compile
import queue
import shutil
import socket
import subprocess
import threading
import time
import urllib.error
import urllib.request
from collections import Counter, deque
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
import tkinter as tk
from tkinter import ttk, messagebox, simpledialog, filedialog

try:
    import psutil
except ImportError as exc:
    raise SystemExit("Missing dependency. Install it with: py -m pip install psutil") from exc

APP_DIR = Path(__file__).resolve().parent
SELF_FILE = Path(__file__).resolve()
STATE_FILE = APP_DIR / "overwatch_weights.json"
SIGNATURES_FILE = APP_DIR / "overwatch_signatures.json"
UPDATER_CONFIG_FILE = APP_DIR / "overwatch_updater.json"
GEO_CACHE_FILE = APP_DIR / "overwatch_geo_cache.json"
LOG_FILE = APP_DIR / "overwatch_audit.log"
CANARY_DIR = Path.home() / ".overwatch_canary"
IOC_EXPORT_FILE = APP_DIR / "overwatch_iocs_stix.json"
BORG_FIREWALL_FILE = APP_DIR / "overwatch_borg_firewall.json"
POLL_SECONDS = 2.0
APP_VERSION = "6.2.0-apex-global-map"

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
FEATURES = ("cpu", "mem", "conn", "prov", "integrity", "bot_scan", "threat_intel")
CAMPAIGN_CLASSES = (
    "BENIGN",
    "PORT_SWEEP",
    "CREDENTIAL_STUFFING",
    "HEADLESS_SCRAPER",
    "C2_BEACON",
)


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


class GlobalWebWeatherSensor:
    """Non-blocking OSINT sensor pulling live global internet threat weather.

    Feeds:
      - SANS ISC Infocon (https://isc.sans.edu/api/infocon?json)
      - CISA KEV Catalog (https://cves.live/feed/kev.json)
      - abuse.ch Feodo Tracker Botnet C2 IPs (https://feodotracker.abuse.ch/downloads/ipblocklist.txt)
    """

    def __init__(self, refresh_interval_sec: float = 900.0) -> None:
        self.refresh_interval_sec = refresh_interval_sec
        self._lock = threading.Lock()
        self._fetching = False
        self._last_updated: float = 0.0
        self.infocon: str = "PENDING"
        self.kev_total: int = 0
        self.recent_kevs: list[str] = []
        self.feodo_ips: set[str] = set()
        self.status_msg: str = "Waiting for initial OSINT sync"
        self.trigger_refresh(force=True)

    def trigger_refresh(self, force: bool = False) -> None:
        now = time.time()
        with self._lock:
            if self._fetching:
                return
            if not force and (now - self._last_updated) < self.refresh_interval_sec:
                return
            self._fetching = True
        threading.Thread(target=self._fetch_all, name="GlobalWebWeather", daemon=True).start()

    def _fetch_all(self) -> None:
        headers = {"User-Agent": f"SystemOverwatch/{APP_VERSION}"}
        notes: list[str] = []

        # 1. SANS ISC Infocon
        infocon = self.infocon
        try:
            req = urllib.request.Request("https://isc.sans.edu/api/infocon?json", headers=headers)
            with urllib.request.urlopen(req, timeout=6.0) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                st = str(data.get("status", "")).strip().upper()
                if st:
                    infocon = st
                    notes.append(f"ISC={infocon}")
        except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError):
            notes.append("ISC=offline")

        # 2. CISA KEV JSON Feed
        recent_kevs: list[str] = []
        kev_total = self.kev_total
        try:
            req = urllib.request.Request("https://cves.live/feed/kev.json", headers=headers)
            with urllib.request.urlopen(req, timeout=8.0) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                items = data.get("items", [])
                if isinstance(items, list):
                    kev_total = len(items)
                    for item in items[:5]:
                        title = str(item.get("title") or item.get("id") or "").strip()
                        if title:
                            recent_kevs.append(title[:64])
                    notes.append(f"KEV={kev_total}")
        except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError):
            notes.append("KEV=offline")

        # 3. abuse.ch Feodo Tracker Botnet C2 Blocklist
        feodo_ips: set[str] = set()
        try:
            req = urllib.request.Request(
                "https://feodotracker.abuse.ch/downloads/ipblocklist.txt", headers=headers
            )
            with urllib.request.urlopen(req, timeout=8.0) as resp:
                text = resp.read().decode("utf-8", errors="ignore")
                for line in text.splitlines():
                    s = line.strip()
                    if s and not s.startswith("#"):
                        try:
                            ipaddress.ip_address(s)
                            feodo_ips.add(s)
                        except ValueError:
                            continue
            notes.append(f"Feodo={len(feodo_ips)}")
        except (urllib.error.URLError, TimeoutError, OSError):
            notes.append("Feodo=offline")

        with self._lock:
            self.infocon = infocon
            if recent_kevs:
                self.recent_kevs = recent_kevs
                self.kev_total = kev_total
            if feodo_ips:
                self.feodo_ips = feodo_ips
            self._last_updated = time.time()
            self.status_msg = " | ".join(notes) + f" @ {datetime.now().strftime('%H:%M:%S')}"
            self._fetching = False

    def snapshot(self, active_ips: list[str]) -> dict:
        self.trigger_refresh(force=False)
        with self._lock:
            c2_hits = sorted({ip for ip in active_ips if ip in self.feodo_ips})
            return {
                "infocon": self.infocon,
                "kev_total": self.kev_total,
                "recent_kevs": list(self.recent_kevs),
                "feodo_count": len(self.feodo_ips),
                "c2_hits": c2_hits,
                "status_msg": self.status_msg,
            }


class GeoIPResolver:
    """Non-blocking, persistent IP-to-country resolver with fallback providers."""

    def __init__(self) -> None:
        self.enabled = True
        self._lock = threading.Lock()
        self._cache: dict[str, str] = {}
        self._inflight: set[str] = set()
        self._load_cache()

    def _load_cache(self) -> None:
        try:
            data = json.loads(GEO_CACHE_FILE.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                self._cache = {str(k): str(v) for k, v in data.items() if k and v}
        except (OSError, json.JSONDecodeError):
            self._cache = {}

    def _save_cache(self) -> None:
        try:
            tmp = GEO_CACHE_FILE.with_suffix(".json.tmp")
            tmp.write_text(json.dumps(self._cache, indent=2), encoding="utf-8")
            os.replace(tmp, GEO_CACHE_FILE)
        except OSError:
            pass

    def lookup(self, ip: str) -> str:
        if not self.enabled:
            return "GEO-OFF"
        ip = ip.strip()
        try:
            addr = ipaddress.ip_address(ip)
            if addr.is_private or addr.is_loopback:
                return "LAN"
        except ValueError:
            return "UNK"

        with self._lock:
            if ip in self._cache:
                return self._cache[ip]
            if ip in self._inflight or len(self._inflight) >= 8:
                return "..."
            self._inflight.add(ip)

        threading.Thread(target=self._fetch_bg, args=(ip,), name=f"GeoIP-{ip}", daemon=True).start()
        return "..."

    def _fetch_bg(self, ip: str) -> None:
        country = "UNK"
        endpoints = (
            f"https://api.country.is/{ip}",
            f"https://free.freeipapi.com/api/v1/json/{ip}",
        )
        for url in endpoints:
            try:
                req = urllib.request.Request(url, headers={"User-Agent": f"SystemOverwatch/{APP_VERSION}"})
                with urllib.request.urlopen(req, timeout=4.0) as resp:
                    payload = json.loads(resp.read().decode("utf-8"))
                if isinstance(payload, dict):
                    code = (
                        payload.get("country")
                        or payload.get("countryCode")
                        or payload.get("country_code")
                        or ""
                    )
                    code_str = str(code).strip().upper()
                    if code_str:
                        country = code_str[:3]
                        break
            except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError):
                continue

        with self._lock:
            self._inflight.discard(ip)
            self._cache[ip] = country
            if len(self._cache) > 2500:
                for k in list(self._cache.keys())[:500]:
                    self._cache.pop(k, None)
            if len(self._cache) % 5 == 0:
                self._save_cache()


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
        self.extra_suspicious_markers: list[str] = []

    def update_markers(self, markers: list[str]) -> None:
        self.extra_suspicious_markers = [str(m).lower() for m in markers if str(m).strip()]

    def classify_path(self, exe_path: str | None) -> tuple[str, float]:
        if not exe_path:
            return "UNKNOWN_PATH", 0.35
        low = exe_path.lower()
        all_markers = list(SUSPICIOUS_PATH_MARKERS) + self.extra_suspicious_markers
        if any(m in low for m in all_markers):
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
        self._init_canaries()
        return "Canary & hosts file integrity baselines reset."


class LocalDeceptionHoneySensor:
    """Safe, passive local TCP decoy listeners on user-configured high ports."""

    def __init__(self, ports: tuple[int, ...] = (2222, 8080, 8443), bind_host: str = "127.0.0.1"):
        self.ports = list(ports)
        self.bind_host = bind_host
        self._lock = threading.Lock()
        self._running = threading.Event()
        self._sockets: list[socket.socket] = []
        self._threads: list[threading.Thread] = []
        self._events: deque[dict] = deque(maxlen=250)
        self._recent_window: deque[dict] = deque(maxlen=100)

    def start(self, ports: list[int] | None = None, bind_host: str | None = None) -> str:
        self.stop()
        if ports is not None:
            self.ports = [int(p) for p in ports if 1024 <= int(p) <= 65535]
        if bind_host is not None:
            self.bind_host = bind_host
        self._running.set()
        bound: list[int] = []
        errors: list[str] = []
        for port in self.ports:
            try:
                srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
                srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                srv.bind((self.bind_host, port))
                srv.listen(8)
                srv.settimeout(0.6)
                self._sockets.append(srv)
                t = threading.Thread(
                    target=self._accept_loop,
                    args=(srv, port),
                    name=f"HoneyDecoy-{port}",
                    daemon=True,
                )
                t.start()
                self._threads.append(t)
                bound.append(port)
            except OSError as exc:
                errors.append(f"{port}:{exc.strerror or exc}")
        msg = f"Decoy listeners bound on {self.bind_host}: {bound or 'none'}"
        if errors:
            msg += f" (skipped: {', '.join(errors)})"
        return msg

    def stop(self) -> None:
        self._running.clear()
        for srv in self._sockets:
            try:
                srv.close()
            except OSError:
                pass
        self._sockets.clear()
        for t in self._threads:
            if t.is_alive():
                t.join(timeout=1.0)
        self._threads.clear()

    @property
    def active(self) -> bool:
        return self._running.is_set() and bool(self._sockets)

    def _accept_loop(self, srv: socket.socket, port: int) -> None:
        while self._running.is_set():
            try:
                conn, addr = srv.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            try:
                conn.settimeout(0.5)
                try:
                    raw = conn.recv(512)
                except (socket.timeout, OSError):
                    raw = b""
                ent = _shannon_entropy(raw)
                banner = raw[:120].decode("utf-8", errors="replace").replace("\r", " ").replace("\n", " ").strip()
                event = {
                    "ts": time.time(),
                    "iso": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                    "src_ip": addr[0],
                    "src_port": addr[1],
                    "decoy_port": port,
                    "bytes": len(raw),
                    "entropy": round(ent, 3),
                    "banner": banner,
                }
                with self._lock:
                    self._events.append(event)
                    self._recent_window.append(event)
            finally:
                try:
                    conn.close()
                except OSError:
                    pass

    def pop_summary(self, window_sec: float = 30.0) -> dict:
        now = time.time()
        with self._lock:
            recent = [e for e in self._recent_window if now - e["ts"] <= window_sec]
            all_count = len(self._events)
            latest_events = list(self._events)[-20:]
        unique_ips = {e["src_ip"] for e in recent}
        unique_ports = {e["decoy_port"] for e in recent}
        max_entropy = max((e["entropy"] for e in recent), default=0.0)
        return {
            "active": self.active,
            "ports": list(self.ports),
            "hits_window": len(recent),
            "hits_total": all_count,
            "unique_ips": sorted(unique_ips),
            "unique_ports": sorted(unique_ports),
            "max_entropy": max_entropy,
            "recent_events": recent[-10:],
            "all_events": latest_events,
        }


class BotSignatureScanner:
    """Classifies decoy banners & payload patterns into passive threat signatures."""

    BASE_SIGNATURES = {
        "HEADLESS_SCRAPER": (
            "python-requests", "curl/", "wget/", "scrapy", "go-http-client",
            "headlesschrome", "phantomjs", "selenium", "bot/", "spider",
        ),
        "CREDENTIAL_STUFFING": (
            "authorization: basic", "login", "signin", "wp-login", "ssh-2.0-",
            "user ", "pass ", "passwd", "oauth", "token",
        ),
        "PORT_SWEEP": (
            "nmap", "masscan", "zgrab", "shodan", "censys", "nessus",
        ),
        "C2_BEACON": (
            "beacon", "cmd=", "exec=", "shell", "powershell", "base64",
        ),
    }

    def __init__(self) -> None:
        self.signatures: dict[str, set[str]] = {
            k: set(v) for k, v in self.BASE_SIGNATURES.items()
        }

    def merge_dynamic_signatures(self, extra: dict) -> int:
        added = 0
        if not isinstance(extra, dict):
            return 0
        for label, tokens in extra.items():
            if label in self.signatures and isinstance(tokens, list):
                for tok in tokens:
                    t = str(tok).lower().strip()
                    if t and t not in self.signatures[label]:
                        self.signatures[label].add(t)
                        added += 1
        return added

    def rule_count(self) -> int:
        return sum(len(v) for v in self.signatures.values())

    def scan_events(self, decoy_events: list[dict]) -> dict:
        hits: dict[str, int] = {k: 0 for k in self.signatures}
        matched_markers: list[str] = []
        bot_ips: set[str] = set()
        for ev in decoy_events:
            src_ip = str(ev.get("src_ip") or "")
            banner_low = (ev.get("banner") or "").lower()
            matched = False
            for label, tokens in self.signatures.items():
                for tok in tokens:
                    if tok in banner_low:
                        hits[label] += 1
                        matched = True
                        if len(matched_markers) < 12:
                            matched_markers.append(f"{label}:{tok}@{ev.get('decoy_port')}")
                        break
            if ev.get("bytes", 0) >= 64 and ev.get("entropy", 0.0) >= 5.8:
                hits["C2_BEACON"] += 1
                matched = True
                if len(matched_markers) < 12:
                    matched_markers.append(f"C2_BEACON:HIGH_ENTROPY({ev.get('entropy'):.2f})")
            if matched and src_ip:
                bot_ips.add(src_ip)
        return {"sig_hits": hits, "markers": matched_markers, "bot_ips": sorted(bot_ips)}


class BotScanSensor:
    """Passively tracks connection velocity, port spread, C2 beacon periodicity & bot swarm."""

    def __init__(self) -> None:
        self._conn_history: deque[tuple[float, int, set[int]]] = deque(maxlen=40)
        self._ip_timestamps: dict[str, deque[float]] = {}
        self._bot_registry: dict[str, float] = {}

    def update(
        self,
        ext_conns: int,
        active_ips: list[str],
        untrusted_ips: list[str],
        decoy_summary: dict,
        sig_bot_ips: list[str],
    ) -> dict:
        now = time.time()
        unique_ports = set(decoy_summary.get("unique_ports", []))
        self._conn_history.append((now, ext_conns, unique_ports))

        for ip in active_ips[:50]:
            dq = self._ip_timestamps.setdefault(ip, deque(maxlen=12))
            dq.append(now)
        if len(self._ip_timestamps) > 300:
            stale = [ip for ip, dq in self._ip_timestamps.items() if not dq or now - dq[-1] > 180]
            for ip in stale[:150]:
                self._ip_timestamps.pop(ip, None)

        beacon_score = 0.0
        beacon_ips: list[str] = []
        for ip, dq in self._ip_timestamps.items():
            if len(dq) >= 4:
                intervals = [dq[i] - dq[i - 1] for i in range(1, len(dq))]
                mean_iv = sum(intervals) / len(intervals)
                if mean_iv >= 1.0:
                    var_iv = sum((x - mean_iv) ** 2 for x in intervals) / len(intervals)
                    cv = math.sqrt(var_iv) / max(mean_iv, 0.1)
                    if cv <= 0.18:
                        s = min(1.0, 1.0 - cv * 2.5)
                        beacon_score = max(beacon_score, s)
                        beacon_ips.append(ip)

        for ip in list(decoy_summary.get("unique_ips", [])) + list(sig_bot_ips) + list(beacon_ips) + list(untrusted_ips):
            if ip:
                self._bot_registry[ip] = now

        stale_bots = [ip for ip, ts in self._bot_registry.items() if now - ts > 180.0]
        for ip in stale_bots:
            self._bot_registry.pop(ip, None)

        if len(self._conn_history) >= 2:
            prev_ts, prev_cnt, _ = self._conn_history[-2]
            dt = max(0.5, now - prev_ts)
            burst_rate = max(0.0, (ext_conns - prev_cnt) / dt)
        else:
            burst_rate = 0.0

        decoy_hits = decoy_summary.get("hits_window", 0)
        port_spread = len(decoy_summary.get("unique_ports", []))
        bot_scan_risk = _clamp(
            0.35 * min(1.0, burst_rate / 5.0)
            + 0.35 * min(1.0, decoy_hits / 6.0)
            + 0.15 * min(1.0, port_spread / 3.0)
            + 0.15 * beacon_score,
            0.0, 1.0, 0.0,
        )
        return {
            "bot_scan_risk": bot_scan_risk,
            "burst_rate": round(burst_rate, 3),
            "beacon_score": round(beacon_score, 3),
            "decoy_hits": decoy_hits,
            "port_spread": port_spread,
            "bot_count": len(self._bot_registry),
            "bot_ips": sorted(self._bot_registry.keys()),
        }


class ThreatIntelForecaster:
    """Bayesian Bot Attribution & 30-second Escalation Campaign Forecaster."""

    def __init__(self) -> None:
        self.prior: dict[str, float] = {
            "BENIGN": 0.62,
            "PORT_SWEEP": 0.12,
            "CREDENTIAL_STUFFING": 0.10,
            "HEADLESS_SCRAPER": 0.09,
            "C2_BEACON": 0.07,
        }
        self.belief: dict[str, float] = dict(self.prior)

    def update_priors(self, extra_priors: dict) -> None:
        if not isinstance(extra_priors, dict):
            return
        merged = {k: max(0.01, float(extra_priors.get(k, self.prior[k]))) for k in CAMPAIGN_CLASSES}
        total = sum(merged.values())
        self.prior = {k: v / total for k, v in merged.items()}

    def update(self, bot_scan: dict, sig_scan: dict, decoy_summary: dict, prov_risk: float) -> dict:
        hits = sig_scan.get("sig_hits", {})
        decoy_hits = decoy_summary.get("hits_window", 0)
        port_spread = bot_scan.get("port_spread", 0)
        beacon_score = bot_scan.get("beacon_score", 0.0)
        burst_rate = bot_scan.get("burst_rate", 0.0)

        blended = {k: 0.78 * self.belief[k] + 0.22 * self.prior[k] for k in CAMPAIGN_CLASSES}
        lik = {
            "BENIGN": 1.0 / (1.0 + 0.9 * decoy_hits + 1.5 * prov_risk + 0.6 * burst_rate),
            "PORT_SWEEP": 1.0 + 1.4 * port_spread + 1.2 * hits.get("PORT_SWEEP", 0) + 0.5 * burst_rate,
            "CREDENTIAL_STUFFING": 1.0 + 1.8 * hits.get("CREDENTIAL_STUFFING", 0) + 0.6 * decoy_hits,
            "HEADLESS_SCRAPER": 1.0 + 1.9 * hits.get("HEADLESS_SCRAPER", 0) + 0.35 * decoy_hits,
            "C2_BEACON": 1.0 + 2.2 * beacon_score + 1.8 * hits.get("C2_BEACON", 0) + 1.1 * prov_risk,
        }

        unnorm = {k: max(1e-6, blended[k] * lik[k]) for k in CAMPAIGN_CLASSES}
        total = sum(unnorm.values())
        self.belief = {k: v / total for k, v in unnorm.items()}

        top_class = max(self.belief, key=self.belief.get)
        non_benign = 1.0 - self.belief["BENIGN"]
        p_escalate_30s = _clamp(
            0.60 * non_benign + 0.25 * min(1.0, decoy_hits / 8.0) + 0.15 * beacon_score,
            0.0, 1.0, 0.0,
        )
        threat_intel_risk = _clamp(0.55 * non_benign + 0.45 * p_escalate_30s, 0.0, 1.0, 0.0)
        return {
            "belief": {k: round(v, 4) for k, v in self.belief.items()},
            "top_class": top_class,
            "p_escalate_30s": round(p_escalate_30s, 4),
            "threat_intel_risk": round(threat_intel_risk, 4),
            "markers": sig_scan.get("markers", []),
        }


class CausalCounterfactualDNA:
    """Rolling lag-1 Granger-style causal influence matrix & DNA hash."""

    def __init__(self, maxlen: int = 40):
        self.history: deque[dict[str, float]] = deque(maxlen=maxlen)
        self.last_dna: str = "DNA-INIT"
        self.last_driver: str = "conn"
        self.last_strength: float = 0.0

    def update(self, devs: dict[str, float], target_arm: str) -> dict:
        self.history.append({f: float(devs.get(f, 0.0)) for f in FEATURES})
        if len(self.history) < 8:
            return {
                "dna_hash": self.last_dna,
                "precursor_arm": target_arm,
                "causal_strength": 0.0,
            }

        target_series = [row[target_arm] for row in list(self.history)[1:]]
        t_mean = sum(target_series) / len(target_series)
        t_var = sum((y - t_mean) ** 2 for y in target_series)

        best_arm = target_arm
        best_corr = 0.0
        signature_parts: list[str] = []

        for f in FEATURES:
            src_series = [row[f] for row in list(self.history)[:-1]]
            s_mean = sum(src_series) / len(src_series)
            s_var = sum((x - s_mean) ** 2 for x in src_series)
            if s_var <= 1e-6 or t_var <= 1e-6:
                corr = 0.0
            else:
                cov = sum((x - s_mean) * (y - t_mean) for x, y in zip(src_series, target_series))
                corr = max(0.0, cov / math.sqrt(s_var * t_var))
            signature_parts.append(f"{f}:{int(corr * 10)}")
            if corr > best_corr:
                best_corr = corr
                best_arm = f

        dna_raw = f"{target_arm}|{best_arm}|{'-'.join(signature_parts)}"
        dna_hash = "DNA-" + hashlib.sha256(dna_raw.encode("utf-8")).hexdigest()[:10].upper()
        self.last_dna = dna_hash
        self.last_driver = best_arm
        self.last_strength = round(best_corr, 3)
        return {
            "dna_hash": dna_hash,
            "precursor_arm": best_arm,
            "causal_strength": self.last_strength,
        }


class HarmonicEchoForecaster:
    """Zero-FFT phase-drift & lag-harmonic resonance detector."""

    def __init__(self, maxlen: int = 24):
        self.series: deque[float] = deque(maxlen=maxlen)

    def update(self, score: float) -> dict:
        self.series.append(float(score))
        n = len(self.series)
        if n < 8:
            return {"coherence": 0.0, "best_lag": 0, "echo_boost": 0.0}
        arr = list(self.series)
        mean = sum(arr) / n
        denom = sum((x - mean) ** 2 for x in arr)
        if denom <= 1e-6:
            return {"coherence": 0.0, "best_lag": 0, "echo_boost": 0.0}
        best_lag = 0
        best_r = 0.0
        for lag in range(2, min(7, n // 2)):
            num = sum((arr[i] - mean) * (arr[i - lag] - mean) for i in range(lag, n))
            r = max(0.0, num / denom)
            if r > best_r:
                best_r = r
                best_lag = lag
        echo_boost = 0.06 if (best_r >= 0.65 and mean >= 0.25) else 0.0
        return {
            "coherence": round(best_r, 3),
            "best_lag": best_lag,
            "echo_boost": echo_boost,
        }


class ChronoResonanceOracle:
    """7D Phase-Space Kinematics & Time-To-Breach (TTB) Oracle."""

    def __init__(self) -> None:
        self._prev_ts: float | None = None
        self._prev_vec: list[float] | None = None
        self._prev_vel: list[float] | None = None
        self._brier_errors: deque[float] = deque(maxlen=40)
        self._last_predicted_risk: float = 0.0

    def update(self, devs: dict[str, float], active_w: dict[str, float], threshold: float, current_score: float) -> dict:
        now = time.time()
        vec = [float(devs.get(f, 0.0)) for f in FEATURES]
        w_vec = [float(active_w.get(f, 1.0 / len(FEATURES))) for f in FEATURES]

        if self._prev_ts is not None:
            brier = (self._last_predicted_risk - current_score) ** 2
            self._brier_errors.append(brier)

        if self._prev_ts is None or self._prev_vec is None:
            self._prev_ts = now
            self._prev_vec = vec
            self._prev_vel = [0.0] * len(FEATURES)
            self._last_predicted_risk = current_score
            return {
                "speed": 0.0,
                "normal_vel": 0.0,
                "normal_acc": 0.0,
                "curvature": 0.0,
                "ttb_sec": None,
                "kinetic_boost": 0.0,
                "meta_confidence": 1.0,
                "brier_mae": 0.0,
            }

        dt = max(0.5, now - self._prev_ts)
        vel = [(vec[i] - self._prev_vec[i]) / dt for i in range(len(FEATURES))]
        acc = [(vel[i] - self._prev_vel[i]) / dt for i in range(len(FEATURES))]

        speed = math.sqrt(sum(v * v for v in vel))
        acc_norm = math.sqrt(sum(a * a for a in acc))
        w_norm = max(1e-6, math.sqrt(sum(w * w for w in w_vec)))

        normal_vel = sum(w_vec[i] * vel[i] for i in range(len(FEATURES))) / w_norm
        normal_acc = sum(w_vec[i] * acc[i] for i in range(len(FEATURES))) / w_norm
        curvature = (acc_norm / max(speed, 1e-3)) if speed > 1e-3 else 0.0

        gap = threshold - current_score
        ttb_sec: float | None = None
        if gap <= 0.0:
            ttb_sec = 0.0
        elif normal_vel > 0.002:
            a_term = 0.5 * normal_acc
            if abs(a_term) < 1e-5:
                ttb_sec = gap / normal_vel
            else:
                disc = normal_vel * normal_vel + 4.0 * a_term * gap
                if disc >= 0.0:
                    sqrt_d = math.sqrt(disc)
                    r1 = (-normal_vel + sqrt_d) / (2.0 * a_term)
                    r2 = (-normal_vel - sqrt_d) / (2.0 * a_term)
                    pos = [r for r in (r1, r2) if r > 0.0]
                    ttb_sec = min(pos) if pos else (gap / normal_vel)
                else:
                    ttb_sec = gap / normal_vel
            ttb_sec = round(min(999.0, max(0.0, ttb_sec)), 1)

        kinetic_boost = 0.0
        if ttb_sec is not None and 0.0 < ttb_sec <= 18.0 and normal_vel > 0.008:
            kinetic_boost = round(min(0.08, (18.0 - ttb_sec) / 18.0 * 0.08), 4)

        brier_mean = sum(self._brier_errors) / len(self._brier_errors) if self._brier_errors else 0.0
        meta_confidence = _clamp(1.0 - math.sqrt(brier_mean) * 1.8, 0.15, 1.0, 0.85)

        self._prev_ts = now
        self._prev_vec = vec
        self._prev_vel = vel
        self._last_predicted_risk = _clamp(current_score + normal_vel * POLL_SECONDS, 0.0, 1.0, current_score)

        return {
            "speed": round(speed, 4),
            "normal_vel": round(normal_vel, 4),
            "normal_acc": round(normal_acc, 4),
            "curvature": round(curvature, 3),
            "ttb_sec": ttb_sec,
            "kinetic_boost": kinetic_boost,
            "meta_confidence": round(meta_confidence, 3),
            "brier_mae": round(brier_mean, 4),
        }


class ChronoAdversarialTwin:
    """In-memory synthetic red-team twin that finds blind spots in current bandit weights."""

    SCENARIOS = {
        "LOW_AND_SLOW_C2": {"conn": 0.45, "bot_scan": 0.55, "threat_intel": 0.85, "prov": 0.65},
        "CRED_STUFF_BURST": {"conn": 0.70, "bot_scan": 0.85, "threat_intel": 0.75},
        "SILENT_RANSOMWARE": {"integrity": 0.90, "prov": 0.70},
        "UNTRUSTED_DROPPER": {"prov": 0.95, "conn": 0.60, "cpu": 0.35},
    }

    def probe(self, base_devs: dict[str, float], active_w: dict[str, float], threshold: float) -> dict:
        worst_name = "NONE"
        worst_margin = 999.0
        weakest_arm = "prov"
        for name, deltas in self.SCENARIOS.items():
            sim = dict(base_devs)
            for k, v in deltas.items():
                sim[k] = min(1.0, max(sim.get(k, 0.0), v))
            sim_score = sum(sim[f] * active_w[f] for f in FEATURES)
            margin = sim_score - threshold
            if margin < worst_margin:
                worst_margin = margin
                worst_name = name
                weakest_arm = max(deltas.keys(), key=lambda arm: deltas[arm] * (1.0 - active_w.get(arm, 0.14)))

        blind_spot = max(0.0, min(1.0, -worst_margin)) if worst_margin < 0 else 0.0
        return {
            "worst_scenario": worst_name,
            "blind_spot_score": round(blind_spot, 3),
            "weakest_arm": weakest_arm,
            "margin": round(worst_margin, 3),
        }


class SafeSelfUpdater:
    """Safe, verified threat-intel signature hot-reloader & opt-in code updater."""

    def __init__(self, sig_scanner: BotSignatureScanner, prov_guard: BinaryProvenanceGuard, ti_forecaster: ThreatIntelForecaster):
        self.sig_scanner = sig_scanner
        self.prov_guard = prov_guard
        self.ti_forecaster = ti_forecaster
        self.last_status = "Rules ready"
        self.staged_update: str | None = None
        self.feed_url = ""
        self.manifest_url = ""
        self._load_config()
        self.reload_local_signatures()

    def _load_config(self) -> None:
        if not UPDATER_CONFIG_FILE.exists():
            default_cfg = {
                "signature_feed_url": "",
                "code_manifest_url": "",
                "auto_sync_hours": 12,
            }
            try:
                UPDATER_CONFIG_FILE.write_text(json.dumps(default_cfg, indent=2), encoding="utf-8")
            except OSError:
                pass
            return
        try:
            cfg = json.loads(UPDATER_CONFIG_FILE.read_text(encoding="utf-8"))
            self.feed_url = str(cfg.get("signature_feed_url") or "").strip()
            self.manifest_url = str(cfg.get("code_manifest_url") or "").strip()
        except (OSError, json.JSONDecodeError):
            pass

    def reload_local_signatures(self) -> str:
        if not SIGNATURES_FILE.exists():
            sample = {
                "version": APP_VERSION,
                "signatures": {
                    "HEADLESS_SCRAPER": ["playwright", "puppeteer"],
                    "CREDENTIAL_STUFFING": ["hydra", "medusa"],
                    "PORT_SWEEP": ["rustscan", "unicornscan"],
                    "C2_BEACON": ["cobalt", "sliver"],
                },
                "suspicious_path_markers": ["\\appdata\\roaming\\"],
                "bayesian_priors": {},
            }
            try:
                SIGNATURES_FILE.write_text(json.dumps(sample, indent=2), encoding="utf-8")
            except OSError:
                return "Local signatures file could not be created."
        try:
            data = json.loads(SIGNATURES_FILE.read_text(encoding="utf-8"))
            added = self.sig_scanner.merge_dynamic_signatures(data.get("signatures", {}))
            self.prov_guard.update_markers(data.get("suspicious_path_markers", []))
            if data.get("bayesian_priors"):
                self.ti_forecaster.update_priors(data["bayesian_priors"])
            self.last_status = f"Loaded {self.sig_scanner.rule_count()} rules (+{added} new)"
            return self.last_status
        except (OSError, json.JSONDecodeError) as exc:
            self.last_status = f"Signature reload error: {exc}"
            return self.last_status

    def sync_all(self) -> str:
        self._load_config()
        messages = [self.reload_local_signatures()]

        if self.feed_url.startswith("https://"):
            try:
                with urllib.request.urlopen(self.feed_url, timeout=8.0) as resp:
                    remote = json.loads(resp.read().decode("utf-8"))
                if isinstance(remote, dict) and isinstance(remote.get("signatures"), dict):
                    tmp = SIGNATURES_FILE.with_suffix(".json.tmp")
                    tmp.write_text(json.dumps(remote, indent=2), encoding="utf-8")
                    os.replace(tmp, SIGNATURES_FILE)
                    messages.append(f"Synced remote feed: {self.reload_local_signatures()}")
                else:
                    messages.append("Remote feed rejected: invalid schema.")
            except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError) as exc:
                messages.append(f"Remote feed skipped: {exc}")
        else:
            messages.append("No HTTPS signature_feed_url configured (using local rules).")

        if self.manifest_url.startswith("https://"):
            try:
                with urllib.request.urlopen(self.manifest_url, timeout=8.0) as resp:
                    manifest = json.loads(resp.read().decode("utf-8"))
                r_ver = str(manifest.get("version") or "")
                r_url = str(manifest.get("code_url") or "")
                r_sha = str(manifest.get("sha256") or "").lower().strip()
                if r_ver and r_ver != APP_VERSION and r_url.startswith("https://") and len(r_sha) == 64:
                    with urllib.request.urlopen(r_url, timeout=12.0) as resp:
                        raw = resp.read()
                    if hashlib.sha256(raw).hexdigest().lower() != r_sha:
                        messages.append("Code update rejected: SHA-256 mismatch!")
                    else:
                        staged = APP_DIR / "system_overwatch.py.staged"
                        staged.write_bytes(raw)
                        py_compile.compile(str(staged), doraise=True)
                        backup = SELF_FILE.with_suffix(".py.bak")
                        shutil.copy2(SELF_FILE, backup)
                        self.staged_update = str(staged)
                        messages.append(f"Verified v{r_ver} staged at {staged.name} (backup saved).")
                else:
                    messages.append(f"Code is up-to-date (v{APP_VERSION}).")
            except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError, py_compile.PyCompileError) as exc:
                messages.append(f"Code manifest check skipped: {exc}")

        self.last_status = " | ".join(messages)
        return self.last_status


class BorgFirewallController:
    """Reversible Windows Defender Firewall containment for explicitly approved public IPs."""

    RULE_PREFIX = "SystemOverwatch-BORG-"

    def __init__(self) -> None:
        self._lock = threading.RLock()
        self._blocked: dict[str, dict] = {}
        self._load()

    @staticmethod
    def _validate_ip(value: str) -> str:
        addr = ipaddress.ip_address(str(value).strip())
        if not addr.is_global:
            raise ValueError("Only globally routable public IP addresses can be blocked.")
        return str(addr)

    def _load(self) -> None:
        try:
            data = json.loads(BORG_FIREWALL_FILE.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                clean = {}
                for ip, record in data.items():
                    try:
                        normalized = self._validate_ip(ip)
                        if isinstance(record, dict):
                            clean[normalized] = record
                    except ValueError:
                        continue
                self._blocked = clean
        except (OSError, json.JSONDecodeError):
            self._blocked = {}

    def _save(self) -> None:
        temp = BORG_FIREWALL_FILE.with_suffix(".json.tmp")
        try:
            temp.write_text(json.dumps(self._blocked, indent=2), encoding="utf-8")
            os.replace(temp, BORG_FIREWALL_FILE)
        except OSError as exc:
            _log_standalone(f"BORG firewall ledger save failed: {exc}")

    @staticmethod
    def _run_netsh(args: list[str]) -> tuple[bool, str]:
        if os.name != "nt":
            return False, "Windows Defender Firewall containment is available only on Windows."
        try:
            result = subprocess.run(
                ["netsh", "advfirewall", "firewall", *args],
                capture_output=True, text=True, timeout=12, check=False,
                creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
            )
            output = (result.stdout or result.stderr or "").strip()
            return result.returncode == 0, output[:500]
        except (OSError, subprocess.SubprocessError) as exc:
            return False, str(exc)

    def block_ip(self, value: str) -> tuple[bool, str]:
        try:
            ip = self._validate_ip(value)
        except ValueError as exc:
            return False, str(exc)

        with self._lock:
            if ip in self._blocked:
                return True, f"{ip} is already in the BORG block ledger."
            token = hashlib.sha256(ip.encode("utf-8")).hexdigest()[:12].upper()
            names = [f"{self.RULE_PREFIX}{token}-IN", f"{self.RULE_PREFIX}{token}-OUT"]
            created: list[str] = []
            for direction, name in zip(("in", "out"), names):
                ok, detail = self._run_netsh([
                    "add", "rule", f"name={name}", f"dir={direction}",
                    "action=block", f"remoteip={ip}", "profile=any", "enable=yes",
                ])
                if not ok:
                    for old_name in created:
                        self._run_netsh(["delete", "rule", f"name={old_name}"])
                    return False, (
                        f"Could not create {direction} firewall rule. "
                        f"Run Overwatch as Administrator. {detail}"
                    )
                created.append(name)

            self._blocked[ip] = {
                "rules": names,
                "blocked_at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                "source": "operator-approved",
            }
            self._save()
            _log_standalone(f"BORG containment added inbound/outbound firewall blocks for {ip}")
            return True, f"BORG containment active for {ip} (inbound + outbound)."

    def unblock_all(self) -> tuple[int, int, str]:
        removed = failed = 0
        with self._lock:
            for ip, record in list(self._blocked.items()):
                names = record.get("rules", []) if isinstance(record, dict) else []
                ip_ok = True
                for name in names:
                    ok, _ = self._run_netsh(["delete", "rule", f"name={name}"])
                    if ok:
                        removed += 1
                    else:
                        failed += 1
                        ip_ok = False
                if ip_ok:
                    self._blocked.pop(ip, None)
            self._save()
        return removed, failed, f"BORG rule removal: {removed} rule(s) removed, {failed} failed."

    def blocked_ips(self) -> list[str]:
        with self._lock:
            return sorted(self._blocked)


class CopilotBridge:
    """Offline-first structured briefing generator for Windows Copilot & local Ollama LLMs."""

    def __init__(self, endpoint: str = "http://localhost:11434/api/generate", model: str = "llama3"):
        self.endpoint = endpoint
        self.model = model

    @staticmethod
    def build_prompt(result: dict, telemetry: dict) -> str:
        untrusted = telemetry.get("untrusted_ext_conns", [])[:5]
        tampered = telemetry.get("integrity", {}).get("tampered", [])
        ti = result.get("threat_intel", {})
        adv = result.get("adversarial", {})
        oracle = result.get("oracle", {})
        ww = telemetry.get("web_weather", {})
        top = result.get("top_proc", {})
        bots = telemetry.get("bot_scan", {}).get("bot_count", 0)
        top_countries = telemetry.get("top_countries", [])
        ttb_str = f"{oracle.get('ttb_sec')}s" if oracle.get("ttb_sec") is not None else "STABLE"
        return (
            "You are a Windows defensive security analyst. Analyze this System Overwatch "
            "Sentinel Hyper + APEX + Web Weather snapshot and provide (1) likely threat assessment, "
            "(2) whether a non-Windows binary is communicating externally or tampering with "
            "files/settings, (3) campaign attribution, global web weather context & geographic origin, "
            "and (4) safe step-by-step remediation commands.\n"
            f"Status: {result['status']} | Regime: {result['regime']} | "
            f"Risk: {result['score']:.3f} (Projected: {result['forecast_score']:.3f} | TTB: {ttb_str})\n"
            f"Global Web Weather: Infocon={ww.get('infocon', 'UNKNOWN')} | "
            f"Feodo C2 DB={ww.get('feodo_count', 0)} | Local C2 Hits={ww.get('c2_hits') or 'None'}\n"
            f"Meta-Confidence: {oracle.get('meta_confidence', 1.0):.2f} | "
            f"7D Velocity: {oracle.get('normal_vel', 0.0):+.4f}/s\n"
            f"Observed Bots: {bots} | Top Countries: {top_countries or 'None'}\n"
            f"Top Process: PID {top.get('pid')} {top.get('name')} "
            f"(CPU {top.get('cpu_percent', 0):.1f}%, MEM {top.get('memory_percent', 0):.1f}%)\n"
            f"Untrusted External Connections: {untrusted or 'None'}\n"
            f"Integrity/Canary Alerts: {tampered or 'None'}\n"
            f"Bayesian Attribution: {ti.get('top_class', 'BENIGN')} "
            f"(30s Escalation P={ti.get('p_escalate_30s', 0.0):.2f})\n"
            f"Causal DNA: {result.get('causal', {}).get('dna_hash', 'N/A')} "
            f"(Precursor: {result.get('causal', {}).get('precursor_arm', 'N/A')})\n"
            f"Adversarial Blind-Spot: {adv.get('blind_spot_score', 0.0):.2f} "
            f"(Worst: {adv.get('worst_scenario', 'NONE')})\n"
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


def _default_weights() -> dict[str, float]:
    return {
        "cpu": 0.17,
        "mem": 0.11,
        "conn": 0.17,
        "prov": 0.15,
        "integrity": 0.15,
        "bot_scan": 0.12,
        "threat_intel": 0.13,
    }


@dataclass
class ContextualBanditWeights:
    """7-Arm Regime-aware Contextual Multi-Armed Bandit weights & EMA baselines."""
    alpha: float = 0.08
    hw_alpha: float = 0.25
    hw_beta: float = 0.12
    cpu_baseline: float = 15.0
    mem_baseline: float = 40.0
    conn_baseline: float = 25.0
    threshold: float = 0.72
    exploration_c: float = 0.22
    total_cycles: int = 0
    meta_confidence: float = 1.0
    regime_weights: dict = field(default_factory=lambda: {r: _default_weights() for r in REGIMES})
    regime_pulls: dict = field(default_factory=lambda: {r: {f: 1 for f in FEATURES} for r in REGIMES})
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
        self.meta_confidence = _clamp(self.meta_confidence, 0.15, 1.0, 1.0)
        self.total_cycles = max(0, int(self.total_cycles))
        defaults = _default_weights()
        for r in REGIMES:
            if r not in self.regime_weights or not isinstance(self.regime_weights[r], dict):
                self.regime_weights[r] = dict(defaults)
            if r not in self.regime_pulls or not isinstance(self.regime_pulls[r], dict):
                self.regime_pulls[r] = {f: 1 for f in FEATURES}
            for f in FEATURES:
                self.regime_weights[r].setdefault(f, defaults[f])
                self.regime_pulls[r].setdefault(f, 1)
            self._normalize_regime(r)

    def _normalize_regime(self, regime: str) -> None:
        w = self.regime_weights[regime]
        for f in FEATURES:
            w[f] = _clamp(w.get(f, 1.0 / len(FEATURES)), 0.03, 0.65, 1.0 / len(FEATURES))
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
        step = min(0.08, (0.025 + 0.03 * ucb_bonus) * (0.7 + 0.6 * self.meta_confidence))
        self.regime_weights[regime][arm] = _clamp(
            self.regime_weights[regime][arm] + step * reward, 0.03, 0.65, 1.0 / len(FEATURES)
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
            "meta_confidence": self.meta_confidence,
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
                legacy_w = _default_weights()
                legacy_w["cpu"] = data.get("w_cpu", 0.17)
                legacy_w["mem"] = data.get("w_mem", 0.11)
                legacy_w["conn"] = data.get("w_conn", 0.17)
                data["regime_weights"] = {r: dict(legacy_w) for r in REGIMES}
            allowed = {
                "alpha", "hw_alpha", "hw_beta", "cpu_baseline", "mem_baseline",
                "conn_baseline", "threshold", "exploration_c", "total_cycles",
                "meta_confidence", "regime_weights", "regime_pulls", "markov_counts", "history",
            }
            clean = {k: v for k, v in data.items() if k in allowed}
            return cls(**clean)
        except (OSError, json.JSONDecodeError, TypeError, ValueError):
            return cls()


class ShadowTwinEngine:
    """Counterfactual Shadow Twin & 17-Stage Reflective AI-Aware Pipeline."""

    def __init__(self, weights: ContextualBanditWeights, updater: SafeSelfUpdater):
        self.weights = weights
        self.updater = updater
        self.hw_cpu = HoltWintersFilter(weights.hw_alpha, weights.hw_beta, weights.cpu_baseline)
        self.hw_mem = HoltWintersFilter(weights.hw_alpha, weights.hw_beta, weights.mem_baseline)
        self.hw_conn = HoltWintersFilter(weights.hw_alpha, weights.hw_beta, weights.conn_baseline)
        self.markov = MarkovRegimeTracker(weights.markov_counts or None)
        self.causal_dna = CausalCounterfactualDNA()
        self.adv_twin = ChronoAdversarialTwin()
        self.harmonic = HarmonicEchoForecaster()
        self.oracle = ChronoResonanceOracle()
        self.auto_tune_enabled = True
        self.last_dominant = "conn"
        self.last_regime = self.markov.current_regime

    def _compute_deviations(
        self, cpu: float, mem: float, conns: float,
        prov_risk: float, integ_risk: float, bot_scan_risk: float, threat_intel_risk: float,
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
            "bot_scan": _clamp(bot_scan_risk, 0.0, 1.0, 0.0),
            "threat_intel": _clamp(threat_intel_risk, 0.0, 1.0, 0.0),
        }

    def _score_with_weights(self, devs: dict[str, float], w: dict[str, float]) -> tuple[float, str, dict[str, float]]:
        contrib = {f: devs[f] * w[f] for f in FEATURES}
        dominant = max(contrib, key=contrib.get)
        return sum(contrib.values()), dominant, contrib

    def _shadow_rollout(
        self, cpu_f: float, mem_f: float, conn_f: float,
        prov_risk: float, integ_risk: float, bot_scan_risk: float, threat_intel_risk: float,
        top_proc: dict, regime: str,
    ) -> dict:
        w = self.weights.get_weights(regime)
        devs_no_act = self._compute_deviations(
            cpu_f, mem_f, conn_f, prov_risk, integ_risk, bot_scan_risk, threat_intel_risk
        )
        score_no_act, _, _ = self._score_with_weights(devs_no_act, w)

        proc_cpu = float(top_proc.get("cpu_percent") or 0.0)
        proc_mem = float(top_proc.get("memory_percent") or 0.0)
        cpu_mit = max(self.weights.cpu_baseline * 0.5, cpu_f - 0.85 * proc_cpu)
        mem_mit = max(self.weights.mem_baseline * 0.5, mem_f - 0.85 * proc_mem)
        conn_mit = max(0.0, conn_f * 0.80)
        prov_mit = max(0.0, prov_risk * 0.40)
        devs_mit = self._compute_deviations(
            cpu_mit, mem_mit, conn_mit, prov_mit, integ_risk, bot_scan_risk * 0.85, threat_intel_risk * 0.90
        )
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
        bot_scan = telemetry.get("bot_scan", {"bot_scan_risk": 0.0, "burst_rate": 0.0, "beacon_score": 0.0, "bot_count": 0})
        bot_scan_risk = float(bot_scan.get("bot_scan_risk", 0.0))
        threat_intel = telemetry.get("threat_intel", {"threat_intel_risk": 0.0, "top_class": "BENIGN", "p_escalate_30s": 0.0, "markers": []})
        ti_risk = float(threat_intel.get("threat_intel_risk", 0.0))
        decoy = telemetry.get("decoy", {"active": False, "hits_window": 0, "ports": []})
        top_countries = telemetry.get("top_countries", [])
        ww = telemetry.get("web_weather", {"infocon": "PENDING", "kev_total": 0, "feodo_count": 0, "c2_hits": []})
        c2_hits = ww.get("c2_hits", [])

        cpu_lvl, cpu_trd, cpu_res = self.hw_cpu.update(cpu)
        mem_lvl, mem_trd, mem_res = self.hw_mem.update(mem)
        conn_lvl, conn_trd, conn_res = self.hw_conn.update(conns)

        cpu_f = _clamp(self.hw_cpu.forecast(3), 0.0, 100.0, cpu)
        mem_f = _clamp(self.hw_mem.forecast(3), 0.0, 100.0, mem)
        conn_f = max(0.0, self.hw_conn.forecast(3))

        active_w = self.weights.get_weights(self.markov.current_regime)
        devs = self._compute_deviations(cpu, mem, conns, prov_risk, integ_risk, bot_scan_risk, ti_risk)
        raw_score, dominant, _ = self._score_with_weights(devs, active_w)

        markov_h = self.markov.transition_entropy()
        epistemic_mult = 1.0 + (0.28 * markov_h * max(prov_risk, integ_risk, ti_risk))
        harmonic = self.harmonic.update(raw_score)
        c2_boost = 0.25 if c2_hits else 0.0
        pre_oracle_score = min(1.0, raw_score * epistemic_mult + harmonic["echo_boost"] + c2_boost)

        oracle = self.oracle.update(devs, active_w, self.weights.threshold, pre_oracle_score)
        score = min(1.0, pre_oracle_score + oracle["kinetic_boost"])
        self.weights.meta_confidence = oracle["meta_confidence"]

        prev_r, new_r, p_trans = self.markov.update(score, cpu, mem)
        p_anom_3 = self.markov.anomaly_risk_horizon(3)

        causal = self.causal_dna.update(devs, dominant)
        adversarial = self.adv_twin.probe(devs, active_w, self.weights.threshold)
        hardened_note = "weights solid"
        if self.auto_tune_enabled and adversarial["blind_spot_score"] >= 0.25:
            self.weights.bandit_update(new_r, adversarial["weakest_arm"], 0.08)
            hardened_note = f"micro-hardened {adversarial['weakest_arm'].upper()}"

        shadow = self._shadow_rollout(
            cpu_f, mem_f, conn_f, prov_risk, integ_risk, bot_scan_risk, ti_risk, top_proc, new_r
        )
        volatility = (self.hw_cpu.volatility() / 100.0) + (self.hw_mem.volatility() / 100.0)

        preemptive_alert = (
            score < self.weights.threshold
            and (
                (shadow["no_action_score"] >= self.weights.threshold and p_anom_3 >= 0.30)
                or threat_intel.get("p_escalate_30s", 0.0) >= 0.65
                or harmonic["echo_boost"] > 0.0
                or (oracle["ttb_sec"] is not None and 0.0 < oracle["ttb_sec"] <= 15.0)
            )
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
            f"[5. 7-ARM BANDIT] Raw={raw_score:.3f} × Epistemic({epistemic_mult:.2f}) "
            f"+ Echo({harmonic['echo_boost']:+.2f}) + Kinetic({oracle['kinetic_boost']:+.3f}) "
            f"+ C2({c2_boost:+.2f}) = {score:.3f} vs thr={self.weights.threshold:.2f} | Driver={dominant.upper()}",
            f"[6. REFLECTION] HW res (C={cpu_res:+.1f}, M={mem_res:+.1f}) | Vol={volatility:.3f} | "
            f"Harmonic(lag={harmonic['best_lag']}, r={harmonic['coherence']:.2f}) | Pre-emptive={preemptive_alert}",
            f"[7. PROVENANCE] Non-OS/Suspicious external sockets={len(untrusted_conns)} | "
            f"ProvRisk={prov_risk:.2f}",
            f"[8. INTEGRITY/CANARY] Risk={integ_risk:.2f} | EntropyDrift={integrity.get('entropy_drift', 0.0):.2f} | "
            f"Tampered={integrity.get('tampered') or 'None'}",
        ]

        name = str(top_proc.get("name") or "unknown")
        pid = int(top_proc.get("pid") or -1)
        is_protected = name.lower() in PROTECTED_PROCESSES

        if hard_tamper or c2_hits or score >= self.weights.threshold:
            status = "ALERT"
            reason = (
                "KNOWN BOTNET C2 HIT" if c2_hits
                else ("FILE/HOSTS TAMPERING" if hard_tamper else "THRESHOLD EXCEEDED")
            )
            action = (
                f"LOG_ONLY (protected: {name}) [{reason}]"
                if is_protected
                else f"REVIEW / QUARANTINE PID {pid} ({name}) [{reason}]"
            )
            trace.append(f"[9. DECISION & COPILOT] {reason} -> {action} (Click 'Copilot Brief' for LLM plan)")
            if self.auto_tune_enabled and causal["causal_strength"] >= 0.45 and causal["precursor_arm"] != dominant:
                self.weights.bandit_update(new_r, causal["precursor_arm"], 0.15)
        elif preemptive_alert:
            status = "PRE-ALERT"
            action = (
                f"WATCHLIST (protected: {name})"
                if is_protected
                else f"PRE-EMPTIVE WATCH PID {pid} ({name})"
            )
            trace.append(f"[9. DECISION & COPILOT] Escalation predicted -> {action}")
        else:
            status = "NOMINAL"
            action = "UPDATE_BASELINE"
            self.weights.update_baselines(cpu, mem, int(conns))
            trace.append("[9. DECISION & COPILOT] Within normal envelope -> EMA baselines updated.")

        trace.append(
            f"[10. THREAT INTEL & DECEPTION] Decoys={'ON' if decoy.get('active') else 'OFF'} "
            f"(hits={decoy.get('hits_window', 0)}, ports={decoy.get('ports', [])}) | "
            f"Bots={bot_scan.get('bot_count', 0)} | BotScan={bot_scan_risk:.2f} "
            f"(burst={bot_scan.get('burst_rate', 0.0):.2f}/s, beacon={bot_scan.get('beacon_score', 0.0):.2f}) | "
            f"Attribution={threat_intel.get('top_class', 'BENIGN')} (30s P={threat_intel.get('p_escalate_30s', 0.0):.2f})"
        )
        trace.append(
            f"[11. CAUSAL DNA & REMEDIATION] {causal['dna_hash']} | "
            f"Lag-1 Precursor={causal['precursor_arm'].upper()} (r={causal['causal_strength']:.2f}) | "
            f"Markers={threat_intel.get('markers') or 'None'}"
        )
        trace.append(
            f"[12. ADVERSARIAL TWIN] Worst={adversarial['worst_scenario']} | "
            f"BlindSpot={adversarial['blind_spot_score']:.2f} (margin={adversarial['margin']:+.2f}) | "
            f"AutoTune={hardened_note}"
        )
        trace.append(
            f"[13. SELF-UPDATE & EVOLUTION] v{APP_VERSION} | Status={self.updater.last_status}"
            + (f" | STAGED={self.updater.staged_update}" if self.updater.staged_update else "")
        )
        trace.append(
            f"[14. GEO-CORRIDOR & BOT SWARM] Bots={bot_scan.get('bot_count', 0)} | "
            f"TopCountries={', '.join(f'{c}({n})' for c, n in top_countries) or 'None'}"
        )
        ttb_disp = f"{oracle['ttb_sec']:.1f}s" if oracle["ttb_sec"] is not None else "STABLE"
        trace.append(
            f"[15. 7D PHASE-SPACE & TTB ORACLE] Speed={oracle['speed']:.4f} | "
            f"Vel_n={oracle['normal_vel']:+.4f}/s | Acc_n={oracle['normal_acc']:+.4f}/s² | "
            f"Curv={oracle['curvature']:.2f} | TTB={ttb_disp}"
        )
        trace.append(
            f"[16. META-LEARNING & SELF-HEALING] Confidence={oracle['meta_confidence']*100:.1f}% | "
            f"BrierMAE={oracle['brier_mae']:.4f} | AutoTune={'ON' if self.auto_tune_enabled else 'OFF'}"
        )
        trace.append(
            f"[17. GLOBAL WEB WEATHER] Infocon={ww.get('infocon', 'PENDING')} | "
            f"KEVs={ww.get('kev_total', 0)} | FeodoC2={ww.get('feodo_count', 0)} | "
            f"LocalC2Hits={c2_hits or 'None'}"
        )

        self.last_dominant = dominant
        self.last_regime = new_r
        self.weights.history.append({
            "time": datetime.now().isoformat(timespec="seconds"),
            "score": round(score, 4),
            "forecast_score": round(shadow["no_action_score"], 4),
            "ttb_sec": oracle["ttb_sec"],
            "meta_confidence": oracle["meta_confidence"],
            "infocon": ww.get("infocon", "PENDING"),
            "c2_hits": len(c2_hits),
            "status": status,
            "regime": new_r,
            "dominant": dominant,
            "attribution": threat_intel.get("top_class", "BENIGN"),
            "bots": bot_scan.get("bot_count", 0),
            "dna": causal["dna_hash"],
            "blind_spot": adversarial["blind_spot_score"],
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
            "threat_intel": threat_intel,
            "causal": causal,
            "adversarial": adversarial,
            "harmonic": harmonic,
            "oracle": oracle,
        }


# Offline country-marker atlas. Coordinates are approximate marker positions,
# not political boundaries. The map deliberately labels its limited coverage.
MAP_COUNTRIES = {
    "US": ("United States", 0.19, 0.43), "CA": ("Canada", 0.18, 0.25),
    "MX": ("Mexico", 0.21, 0.56), "BR": ("Brazil", 0.31, 0.76),
    "AR": ("Argentina", 0.29, 0.91), "GB": ("United Kingdom", 0.47, 0.31),
    "FR": ("France", 0.49, 0.37), "DE": ("Germany", 0.52, 0.33),
    "ES": ("Spain", 0.47, 0.43), "IT": ("Italy", 0.52, 0.43),
    "NO": ("Norway", 0.51, 0.20), "UA": ("Ukraine", 0.57, 0.37),
    "RU": ("Russia", 0.69, 0.24), "TR": ("Türkiye", 0.58, 0.45),
    "EG": ("Egypt", 0.54, 0.54), "ZA": ("South Africa", 0.54, 0.82),
    "NG": ("Nigeria", 0.48, 0.62), "KE": ("Kenya", 0.57, 0.67),
    "SA": ("Saudi Arabia", 0.59, 0.54), "IN": ("India", 0.67, 0.56),
    "PK": ("Pakistan", 0.64, 0.49), "CN": ("China", 0.75, 0.43),
    "JP": ("Japan", 0.87, 0.47), "KR": ("South Korea", 0.83, 0.46),
    "TH": ("Thailand", 0.73, 0.61), "VN": ("Vietnam", 0.77, 0.60),
    "SG": ("Singapore", 0.76, 0.68), "ID": ("Indonesia", 0.80, 0.75),
    "AU": ("Australia", 0.84, 0.84), "NZ": ("New Zealand", 0.92, 0.91),
    "IR": ("Iran", 0.62, 0.48), "NL": ("Netherlands", 0.50, 0.31),
    "SE": ("Sweden", 0.53, 0.22), "CH": ("Switzerland", 0.51, 0.38),
    "PL": ("Poland", 0.55, 0.33), "IE": ("Ireland", 0.45, 0.30),
    "CL": ("Chile", 0.27, 0.83), "CO": ("Colombia", 0.25, 0.61),
    "PE": ("Peru", 0.26, 0.68), "AE": ("UAE", 0.61, 0.53),
    "IL": ("Israel", 0.56, 0.49), "TW": ("Taiwan", 0.81, 0.52),
}

class CountryRiskMemory:
    """Persistent, conservative EWMA/trend memory; predictions are not alerts."""
    def __init__(self):
        self.path = APP_DIR / "overwatch_country_risk.json"
        self.data = {}
        try:
            raw = json.loads(self.path.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                self.data = raw
        except (OSError, json.JSONDecodeError):
            self.data = {}

    def update(self, country: str, evidence_score: float) -> dict:
        now = time.time()
        rec = self.data.get(country, {})
        old = _clamp(rec.get("risk", 0.0), 0.0, 1.0, 0.0)
        previous = _clamp(rec.get("previous", old), 0.0, 1.0, old)
        value = _clamp(evidence_score, 0.0, 1.0, 0.0)
        # A fast rise is retained; decay is intentionally slower to avoid flicker.
        alpha = 0.42 if value >= old else 0.16
        risk = old + alpha * (value - old)
        trend = risk - old
        rec = {"risk": round(risk, 4), "previous": round(old, 4),
               "trend": round(trend, 4), "updated": now,
               "observations": int(rec.get("observations", 0)) + 1}
        self.data[country] = rec
        if len(self.data) > 80:
            self.data = dict(list(self.data.items())[-80:])
        try:
            tmp = self.path.with_suffix(".json.tmp")
            tmp.write_text(json.dumps(self.data, indent=2), encoding="utf-8")
            os.replace(tmp, self.path)
        except OSError:
            pass
        return rec

class GlobalMapPanel:
    """Lightweight Canvas world overview with country marker evidence readouts."""
    BG = "#0b1220"
    COLORS = {"QUIET": "#238636", "OBSERVED": "#d29922",
              "UNTRUSTED": "#f0883e", "CRITICAL": "#f85149",
              "UNKNOWN": "#6e7681"}

    def __init__(self, parent, root):
        self.root = root
        self.frame = tk.Frame(parent, bg=self.BG)
        header = tk.Frame(self.frame, bg="#161b22", padx=10, pady=8)
        header.pack(fill=tk.X)
        tk.Label(header, text="GLOBAL MAP // LOCAL TELEMETRY ATTRIBUTION",
                 bg="#161b22", fg="#e6edf3",
                 font=("Consolas", 12, "bold")).pack(side=tk.LEFT)
        self.summary = tk.StringVar(value="Waiting for telemetry...")
        tk.Label(header, textvariable=self.summary, bg="#161b22", fg="#8b949e",
                 font=("Consolas", 9)).pack(side=tk.RIGHT)

        legend = tk.Frame(self.frame, bg=self.BG, padx=10, pady=6)
        legend.pack(fill=tk.X)
        for status, label in (("QUIET", "GREEN · quiet/no observed alerts"),
                              ("OBSERVED", "YELLOW · observed traffic"),
                              ("UNTRUSTED", "ORANGE · untrusted socket/decoy"),
                              ("CRITICAL", "RED · Feodo C2/BORG blocked")):
            tk.Label(legend, text=label, bg=self.BG, fg=self.COLORS[status],
                     font=("Consolas", 8, "bold")).pack(side=tk.LEFT, padx=(0, 12))

        body = tk.Frame(self.frame, bg=self.BG)
        body.pack(fill=tk.BOTH, expand=True, padx=10, pady=(0, 10))
        self.canvas = tk.Canvas(body, bg=self.BG, highlightthickness=1,
                                highlightbackground="#30363d", height=500)
        self.canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        side = tk.Frame(body, bg="#161b22", width=300, padx=10, pady=10)
        side.pack(side=tk.RIGHT, fill=tk.Y, padx=(8, 0))
        side.pack_propagate(False)
        tk.Label(side, text="COUNTRY INTELLIGENCE", bg="#161b22", fg="#79c0ff",
                 font=("Consolas", 10, "bold")).pack(anchor="w")
        self.detail = tk.Text(side, bg="#0d1117", fg="#c9d1d9", wrap=tk.WORD,
                              font=("Consolas", 9), relief=tk.FLAT, height=20,
                              padx=8, pady=8)
        self.detail.pack(fill=tk.BOTH, expand=True, pady=(8, 8))
        self.detail.configure(state=tk.DISABLED)
        self._draw_base()
        self.markers = {}
        self.data = {}
        self.memory = CountryRiskMemory()
        self.canvas.bind("<Configure>", lambda _e: self.render(self.data))
        self._set_detail("No active country selected. Hover over or click a country marker.")

    def _draw_base(self):
        c = self.canvas
        c.delete("base")
        # Subtle graticule and schematic continent silhouettes. These are visual
        # context only; country locations are separate labeled markers below.
        for x in range(0, 1100, 70):
            c.create_line(x, 0, x, 650, fill="#172334", tags="base")
        for y in range(0, 650, 55):
            c.create_line(0, y, 1100, y, fill="#172334", tags="base")
        shapes = [
            [(0.08,.20),(.14,.12),(.24,.14),(.29,.24),(.26,.38),(.22,.48),(.17,.43),(.13,.31)],
            [(.22,.49),(.30,.53),(.34,.68),(.30,.88),(.26,.83),(.24,.65)],
            [(.43,.19),(.51,.15),(.58,.20),(.61,.31),(.57,.40),(.53,.48),(.48,.43),(.44,.31)],
            [(.47,.44),(.56,.46),(.60,.59),(.57,.78),(.52,.86),(.47,.69),(.44,.55)],
            [(.57,.17),(.72,.12),(.89,.18),(.96,.31),(.91,.43),(.80,.45),(.73,.37),(.64,.34)],
            [(.69,.44),(.81,.46),(.84,.62),(.78,.71),(.72,.62)],
            [(.79,.75),(.89,.76),(.92,.88),(.86,.93),(.80,.87)],
        ]
        w = max(800, c.winfo_width()); h = max(430, c.winfo_height())
        for poly in shapes:
            pts = [v for x, y in poly for v in (x*w, y*h)]
            c.create_polygon(*pts, fill="#142536", outline="#28445b",
                             width=1, tags="base")
        c.create_text(12, 12, anchor="nw", fill="#526579",
                      text="OFFLINE VECTOR OVERVIEW · MARKERS ARE APPROXIMATE COUNTRY CENTROIDS",
                      font=("Consolas", 8), tags="base")
        c.tag_lower("base")

    def _set_detail(self, text):
        self.detail.configure(state=tk.NORMAL)
        self.detail.delete("1.0", tk.END)
        self.detail.insert(tk.END, text)
        self.detail.configure(state=tk.DISABLED)

    def render(self, country_data):
        self.data = country_data or {}
        self.canvas.delete("country")
        self._draw_base()
        self.markers.clear()
        w = max(800, self.canvas.winfo_width())
        h = max(430, self.canvas.winfo_height())
        counts = {"QUIET": 0, "OBSERVED": 0, "UNTRUSTED": 0, "CRITICAL": 0}
        for cc, (name, px, py) in MAP_COUNTRIES.items():
            rec = self.data.get(cc, {})
            status = rec.get("status", "QUIET")
            counts[status] = counts.get(status, 0) + 1
            x, y = px*w, py*h
            radius = 9 if rec.get("count", 0) else 6
            color = self.COLORS.get(status, self.COLORS["UNKNOWN"])
            oval = self.canvas.create_oval(x-radius, y-radius, x+radius, y+radius,
                                           fill=color, outline="#d8dee9", width=1,
                                           tags=("country", "cc_"+cc))
            label = self.canvas.create_text(x+10, y-8, text=cc, anchor="w",
                                            fill="#c9d1d9", font=("Consolas", 8, "bold"),
                                            tags=("country", "cc_"+cc))
            self.markers[cc] = (oval, label)
            for item in (oval, label):
                self.canvas.tag_bind(item, "<Enter>", lambda _e, code=cc: self.show_country(code))
                self.canvas.tag_bind(item, "<Button-1>", lambda _e, code=cc: self.show_country(code))
        self.summary.set("  ".join(f"{k}: {v}" for k, v in counts.items()) +
                         f"  |  observed countries: {sum(1 for v in self.data.values() if v.get('count',0))}")

    def show_country(self, cc):
        name = MAP_COUNTRIES.get(cc, (cc, 0, 0))[0]
        rec = self.data.get(cc, {})
        status = rec.get("status", "QUIET")
        reasons = rec.get("reasons", [])
        count = rec.get("count", 0)
        risk = rec.get("risk", 0.0)
        trend = rec.get("trend", 0.0)
        lines = [f"{name} ({cc})", f"STATUS: {status}",
                 f"Observed connections/events: {count}",
                 f"Learned risk index: {risk:.2f}  |  trend: {trend:+.3f}", "",
                 "EVIDENCE / PROBLEM:"]
        lines.extend(f" • {r}" for r in reasons[:12])
        if not reasons:
            lines.append(" • NO ACTIVE DATA / QUIET")
        lines += ["", "DATA LIMITS:",
                  " • Based on this PC's observed sockets, decoy events, Feodo matches and BORG ledger.",
                  " • Country is inferred from public-IP GeoIP; VPNs, proxies and cloud hosts can mislead.",
                  " • No evidence here does not mean the country is threat-free.",
                  " • Marker position is approximate; this is not a boundary map.",
                  "", "PREDICTION:",
                  " • Trend is an EWMA of observed evidence, not a forecast of attacks in that country."]
        self._set_detail("\\n".join(lines))

    def update_telemetry(self, telemetry):
        by_country = {}
        ww = telemetry.get("web_weather", {})
        c2 = set(ww.get("c2_hits", []))
        blocked = set(telemetry.get("borg_blocked_ips", []))
        # Use the connection records collected by this local sensor only.
        for item in telemetry.get("country_observations", []):
            cc = item.get("country", "")
            if cc not in MAP_COUNTRIES:
                continue
            rec = by_country.setdefault(cc, {"count": 0, "reasons": [], "status": "OBSERVED", "score": 0.12})
            rec["count"] += 1
            ip = item.get("ip", "")
            label = item.get("label", "")
            if ip in c2:
                rec["status"] = "CRITICAL"; rec["score"] = 1.0
                rec["reasons"].append(f"ACTIVE FEODO TRACKER C2 MATCH: {ip}")
            elif ip in blocked:
                rec["status"] = "CRITICAL"; rec["score"] = 1.0
                rec["reasons"].append(f"BORG-managed firewall block recorded for {ip}")
            elif label != "OS_TRUSTED":
                if rec["status"] != "CRITICAL":
                    rec["status"] = "UNTRUSTED"
                rec["score"] = max(rec["score"], 0.72)
                rec["reasons"].append(f"Untrusted/non-OS process socket: {ip} ({label})")
            else:
                rec["reasons"].append(f"Established external socket observed: {ip}")
        for ev in telemetry.get("decoy", {}).get("recent_events", []):
            cc = ev.get("country", "")
            if cc not in MAP_COUNTRIES:
                continue
            rec = by_country.setdefault(cc, {"count": 0, "reasons": [], "status": "OBSERVED", "score": 0.12})
            rec["count"] += 1
            if rec["status"] != "CRITICAL":
                rec["status"] = "UNTRUSTED"
            rec["score"] = max(rec["score"], 0.82)
            rec["reasons"].append(f"Local decoy port {ev.get('decoy_port')} hit from {ev.get('src_ip')}")
        for cc, rec in by_country.items():
            learned = self.memory.update(cc, rec["score"])
            rec["risk"] = learned["risk"]
            rec["trend"] = learned["trend"]
        self.render(by_country)
        if not by_country:
            self._set_detail("No mapped-country telemetry observed. All displayed countries remain GREEN / QUIET.\\n\\n"
                             "No country-level threat feed is being inferred from silence.")


class OverwatchGUI:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title(f"System Overwatch // Sentinel Hyper + APEX + WEB WEATHER v{APP_VERSION}")
        self.root.geometry("1500x950")
        self.root.minsize(1080, 700)
        self.root.configure(bg="#0f141a")

        self.weights = ContextualBanditWeights.load()
        self.web_weather = GlobalWebWeatherSensor()
        self.geo = GeoIPResolver()
        self.prov_guard = BinaryProvenanceGuard()
        self.canary_guard = CanaryAndRegistryGuard()
        self.honey_sensor = LocalDeceptionHoneySensor()
        self.bot_scanner = BotScanSensor()
        self.sig_scanner = BotSignatureScanner()
        self.ti_forecaster = ThreatIntelForecaster()
        self.updater = SafeSelfUpdater(self.sig_scanner, self.prov_guard, self.ti_forecaster)
        self.engine = ShadowTwinEngine(self.weights, self.updater)
        self.copilot = CopilotBridge()
        self.borg_firewall = BorgFirewallController()

        self.running = threading.Event()
        self.running.set()
        self.results: queue.Queue = queue.Queue(maxsize=4)
        self.monitor_thread: threading.Thread | None = None
        self.auto_mitigate = tk.BooleanVar(value=False)
        self.auto_tune_var = tk.BooleanVar(value=True)
        self.geo_enabled_var = tk.BooleanVar(value=True)
        self.decoy_enabled = tk.BooleanVar(value=False)
        self.decoy_ports_var = tk.StringVar(value="2222,8080,8443")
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
        ttk.Label(top, text="SYSTEM OVERWATCH // SENTINEL HYPER + BORG + APEX + WEB WEATHER",
                  style="Header.TLabel").pack(side=tk.LEFT)
        self.status_lbl = tk.Label(top, text=" STATUS: STARTING ", bg="#1f6feb", fg="white",
                                   font=("Consolas", 10, "bold"), padx=10, pady=4)
        self.status_lbl.pack(side=tk.RIGHT)

        metrics = ttk.Frame(self.root, padding=(10, 0, 10, 8))
        metrics.pack(fill=tk.X)
        self.cpu_var = tk.StringVar(value="CPU: --")
        self.mem_var = tk.StringVar(value="MEM: --")
        self.conn_var = tk.StringVar(value="EXT: -- (UNTR --)")
        self.bots_var = tk.StringVar(value="BOTS: 0")
        self.web_var = tk.StringVar(value="WEB: SYNCING")
        self.score_var = tk.StringVar(value="RISK: -- (PROJ --)")
        self.ttb_var = tk.StringVar(value="TTB: --")
        self.meta_var = tk.StringVar(value="META: 100%")
        self.regime_var = tk.StringVar(value="REGIME: --")
        self.integ_var = tk.StringVar(value="CANARY: OK")
        self.ti_var = tk.StringVar(value="TI: BENIGN (0%)")
        self.borg_var = tk.StringVar(value=f"BORG: {len(self.borg_firewall.blocked_ips())}")
        for var in (
            self.cpu_var, self.mem_var, self.conn_var, self.bots_var,
            self.web_var, self.score_var, self.ttb_var, self.meta_var,
            self.regime_var, self.integ_var, self.ti_var, self.borg_var,
        ):
            card = tk.Frame(metrics, bg="#161b22", bd=1, relief=tk.SOLID, padx=4, pady=6)
            card.pack(side=tk.LEFT, expand=True, fill=tk.X, padx=2)
            tk.Label(card, textvariable=var, bg="#161b22", fg="#79c0ff",
                     font=("Consolas", 8, "bold")).pack()

        controls = tk.Frame(self.root, bg="#161b22", padx=10, pady=7)
        controls.pack(fill=tk.X, padx=10, pady=(0, 6))
        tk.Checkbutton(
            controls, text="Auto-quarantine",
            variable=self.auto_mitigate, bg="#161b22", fg="#f0883e",
            selectcolor="#0f141a", activebackground="#161b22",
            activeforeground="#f0883e", font=("Consolas", 8, "bold"),
        ).pack(side=tk.LEFT, padx=(0, 4))
        tk.Checkbutton(
            controls, text="Auto-Tune",
            variable=self.auto_tune_var, command=self._toggle_autotune,
            bg="#161b22", fg="#a371f7", selectcolor="#0f141a",
            activebackground="#161b22", activeforeground="#a371f7",
            font=("Consolas", 8, "bold"),
        ).pack(side=tk.LEFT, padx=(0, 4))
        tk.Checkbutton(
            controls, text="GeoIP",
            variable=self.geo_enabled_var, command=self._toggle_geo,
            bg="#161b22", fg="#3fb950", selectcolor="#0f141a",
            activebackground="#161b22", activeforeground="#3fb950",
            font=("Consolas", 8, "bold"),
        ).pack(side=tk.LEFT, padx=(0, 4))

        self._make_button(controls, "Reinforce (+)", lambda: self._feedback(1.0), "#238636").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "False Pos (-)", lambda: self._feedback(-1.0), "#da3633").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Resume All", self._resume_all, "#8957e5").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Quarantine PID", self._quarantine_prompt, "#b62324").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Inspect IP", self._inspect_ip_prompt, "#1f6feb").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Refresh Web", self._refresh_web_weather, "#0e8a16").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Sync/Update", self._sync_updates, "#388bfd").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Export STIX", self._export_stix_iocs, "#1a7f37").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Copy IOCs", self._copy_ioc_summary, "#2f81f7").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Copy CoT", self._copy_cot_trace, "#6e40c9").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Reset Canaries", self._reset_canaries, "#6e7681").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Copilot Brief", self._copilot_brief, "#0969da").pack(side=tk.RIGHT, padx=2)
        self._make_button(controls, "Flush DNS", self._flush_dns, "#30363d").pack(side=tk.RIGHT, padx=2)

        borg_bar = tk.Frame(self.root, bg="#1b2633", padx=10, pady=5)
        borg_bar.pack(fill=tk.X, padx=10, pady=(0, 6))
        tk.Label(
            borg_bar, text="BORG COLLECTIVE DEFENSE // LOCAL FIREWALL CONTAINMENT",
            bg="#1b2633", fg="#ff7b72", font=("Consolas", 8, "bold"),
        ).pack(side=tk.LEFT)
        self._make_button(
            borg_bar, "Block Public IP", self._borg_block_ip_prompt, "#a40e26"
        ).pack(side=tk.RIGHT, padx=3)
        self._make_button(
            borg_bar, "Undo BORG Blocks", self._borg_unblock_prompt, "#8957e5"
        ).pack(side=tk.RIGHT, padx=3)

        sliders = tk.Frame(self.root, bg="#161b22", padx=10, pady=6)
        sliders.pack(fill=tk.X, padx=10, pady=(0, 8))

        tk.Label(sliders, text="Threshold:", bg="#161b22", fg="#c9d1d9",
                 font=("Consolas", 8, "bold")).pack(side=tk.LEFT)
        self.thr_var = tk.DoubleVar(value=self.weights.threshold)
        tk.Scale(
            sliders, from_=0.20, to=0.95, resolution=0.01, orient=tk.HORIZONTAL,
            variable=self.thr_var, command=self._on_threshold_change,
            bg="#161b22", fg="#79c0ff", highlightthickness=0, troughcolor="#0d1117", length=140,
        ).pack(side=tk.LEFT, padx=(4, 12))

        tk.Label(sliders, text="EMA Alpha:", bg="#161b22", fg="#c9d1d9",
                 font=("Consolas", 8, "bold")).pack(side=tk.LEFT)
        self.alpha_var = tk.DoubleVar(value=self.weights.alpha)
        tk.Scale(
            sliders, from_=0.01, to=0.40, resolution=0.01, orient=tk.HORIZONTAL,
            variable=self.alpha_var, command=self._on_alpha_change,
            bg="#161b22", fg="#79c0ff", highlightthickness=0, troughcolor="#0d1117", length=130,
        ).pack(side=tk.LEFT, padx=(4, 12))

        tk.Label(sliders, text="Explore (c):", bg="#161b22", fg="#c9d1d9",
                 font=("Consolas", 8, "bold")).pack(side=tk.LEFT)
        self.exp_var = tk.DoubleVar(value=self.weights.exploration_c)
        tk.Scale(
            sliders, from_=0.0, to=0.80, resolution=0.02, orient=tk.HORIZONTAL,
            variable=self.exp_var, command=self._on_explore_change,
            bg="#161b22", fg="#79c0ff", highlightthickness=0, troughcolor="#0d1117", length=130,
        ).pack(side=tk.LEFT, padx=(4, 16))

        tk.Checkbutton(
            sliders, text="Local Decoy Ports:", variable=self.decoy_enabled,
            command=self._toggle_decoys, bg="#161b22", fg="#3fb950",
            selectcolor="#0f141a", activebackground="#161b22",
            activeforeground="#3fb950", font=("Consolas", 8, "bold"),
        ).pack(side=tk.LEFT)
        tk.Entry(
            sliders, textvariable=self.decoy_ports_var, width=16,
            bg="#0d1117", fg="#a5d6ff", insertbackground="#a5d6ff",
            font=("Consolas", 8),
        ).pack(side=tk.LEFT, padx=(4, 4))

        self.main_notebook = ttk.Notebook(self.root)
        self.main_notebook.pack(fill=tk.BOTH, expand=True, padx=10, pady=(0, 10))
        live_tab = tk.Frame(self.main_notebook, bg="#0f141a")
        map_tab = tk.Frame(self.main_notebook, bg="#0b1220")
        self.main_notebook.add(live_tab, text="LIVE TELEMETRY")
        self.main_notebook.add(map_tab, text="GLOBAL MAP")
        self.global_map = GlobalMapPanel(map_tab, self.root)
        self.global_map.frame.pack(fill=tk.BOTH, expand=True)
        self._make_button(controls, "Refresh Map",
                          lambda: self.global_map.update_telemetry(self.latest_telemetry or {}),
                          "#1f6feb").pack(side=tk.LEFT, padx=4)

        paned = tk.PanedWindow(live_tab, orient=tk.HORIZONTAL, bg="#0f141a", sashwidth=6)
        paned.pack(fill=tk.BOTH, expand=True, padx=2, pady=2)

        left = tk.Frame(paned, bg="#161b22")
        tk.Label(left, text="17-STAGE REFLECTIVE PIPELINE, 7D TTB ORACLE, WEB WEATHER & AUDIT TRACE",
                 bg="#21262d", fg="#c9d1d9", font=("Consolas", 9, "bold"), anchor="w", padx=8, pady=4).pack(fill=tk.X)
        self.trace_box = tk.Text(left, bg="#0d1117", fg="#c9d1d9", font=("Consolas", 9),
                                 wrap=tk.WORD, state=tk.DISABLED)
        self.trace_box.pack(fill=tk.BOTH, expand=True)
        paned.add(left, width=870)

        right = tk.Frame(paned, bg="#161b22")
        tk.Label(right, text="GLOBAL WEB WEATHER, PROCESSES, GEO-SOCKETS, SWARM & DECOYS",
                 bg="#21262d", fg="#c9d1d9", font=("Consolas", 9, "bold"), anchor="w", padx=8, pady=4).pack(fill=tk.X)
        self.proc_box = tk.Text(right, bg="#0d1117", fg="#a5d6ff", font=("Consolas", 9),
                                wrap=tk.NONE, state=tk.DISABLED)
        self.proc_box.pack(fill=tk.BOTH, expand=True)
        paned.add(right, width=570)

    @staticmethod
    def _make_button(parent, text, command, color):
        return tk.Button(parent, text=text, command=command, bg=color, fg="white",
                         font=("Consolas", 8, "bold"), relief=tk.FLAT, padx=5, pady=4)

    def _refresh_web_weather(self) -> None:
        self.web_weather.trigger_refresh(force=True)
        self._append_trace(["[WEB WEATHER] Triggered background refresh of SANS ISC, CISA KEV & Feodo C2 feeds."])

    def _toggle_autotune(self) -> None:
        self.engine.auto_tune_enabled = bool(self.auto_tune_var.get())
        self._append_trace([f"[META-LEARNING] Auto-tuning weights {'ENABLED' if self.engine.auto_tune_enabled else 'PAUSED'}."])

    def _toggle_geo(self) -> None:
        self.geo.enabled = bool(self.geo_enabled_var.get())
        self._append_trace([f"[GEOIP] Country resolution {'ENABLED' if self.geo.enabled else 'DISABLED'}."])

    def _copy_cot_trace(self) -> None:
        if not self.latest_result:
            return
        text = "\n".join(self.latest_result.get("trace", []))
        try:
            self.root.clipboard_clear()
            self.root.clipboard_append(text)
            self._append_trace(["[COT COPY] Latest 17-stage reasoning trace copied to clipboard."])
        except tk.TclError:
            pass

    def _copy_ioc_summary(self) -> None:
        if not self.latest_telemetry:
            return
        bots = self.latest_telemetry.get("bot_scan", {}).get("bot_ips", [])
        untr = self.latest_telemetry.get("untrusted_ext_conns", [])
        countries = self.latest_telemetry.get("top_countries", [])
        ww = self.latest_telemetry.get("web_weather", {})
        summary = (
            f"Web Weather: Infocon={ww.get('infocon', 'UNKNOWN')} | C2 Hits={ww.get('c2_hits') or 'None'}\n"
            f"Bots ({len(bots)}): {', '.join(bots) or 'None'}\n"
            f"Top Countries: {', '.join(f'{c}:{n}' for c, n in countries) or 'None'}\n"
            f"Untrusted Sockets: {' | '.join(untr) or 'None'}"
        )
        try:
            self.root.clipboard_clear()
            self.root.clipboard_append(summary)
            self._append_trace(["[IOC COPY] Bot IPs, countries, C2 hits, and untrusted sockets copied to clipboard."])
        except tk.TclError:
            pass

    def _sync_updates(self) -> None:
        self._append_trace(["[SELF-UPDATE] Checking local rules, signature feed, and code manifest..."])

        def _worker() -> None:
            msg = self.updater.sync_all()
            self.root.after(0, lambda: self._append_trace([f"[SELF-UPDATE] {msg}"]))

        threading.Thread(target=_worker, daemon=True).start()

    def _toggle_decoys(self) -> None:
        if self.decoy_enabled.get():
            raw = self.decoy_ports_var.get()
            ports: list[int] = []
            for part in raw.split(","):
                part = part.strip()
                if part.isdigit():
                    p = int(part)
                    if 1024 <= p <= 65535:
                        ports.append(p)
            if not ports:
                self.decoy_enabled.set(False)
                self._append_trace(["[DECOY SENSOR] Provide valid high ports (1024-65535), e.g. 2222,8080,8443."])
                return
            msg = self.honey_sensor.start(ports=ports, bind_host="127.0.0.1")
            self._append_trace([f"[DECOY SENSOR] {msg}"])
        else:
            self.honey_sensor.stop()
            self._append_trace(["[DECOY SENSOR] Local passive decoy listeners stopped."])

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
        active_ips: list[str] = []
        untrusted_ips: list[str] = []
        country_counts: Counter[str] = Counter()
        country_observations: list[dict] = []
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
                        cc = self.geo.lookup(ip_text)
                        country_counts[cc] += 1
                        exe, label, p_risk = self.prov_guard.inspect_pid(conn.pid)
                        country_observations.append({"country": cc, "ip": ip_text, "label": label,
                                                     "pid": conn.pid, "port": conn.raddr.port})
                        entry = f"{ip_text}:{conn.raddr.port} [{cc}] (PID {conn.pid}, {label})"
                        external.append(entry)
                        active_ips.append(ip_text)
                        if label != "OS_TRUSTED":
                            untrusted_ext.append(entry)
                            untrusted_ips.append(ip_text)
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

        decoy_summary = self.honey_sensor.pop_summary(window_sec=30.0)
        for ev in decoy_summary.get("recent_events", []):
            ev["country"] = self.geo.lookup(str(ev.get("src_ip") or ""))
        sig_scan = self.sig_scanner.scan_events(decoy_summary.get("recent_events", []))
        bot_scan = self.bot_scanner.update(
            len(external), active_ips, untrusted_ips, decoy_summary, sig_scan.get("bot_ips", [])
        )
        for bip in bot_scan.get("bot_ips", []):
            country_counts[self.geo.lookup(bip)] += 1
        threat_intel = self.ti_forecaster.update(bot_scan, sig_scan, decoy_summary, max_prov_risk)
        web_weather = self.web_weather.snapshot(active_ips)

        bot_geo = [f"{ip}[{self.geo.lookup(ip)}]" for ip in bot_scan.get("bot_ips", [])[:15]]

        return {
            "cpu": cpu,
            "mem": mem,
            "ext_conns": len(external),
            "conn_list": external[:35],
            "untrusted_ext_conns": untrusted_ext[:20],
            "prov_risk": max_prov_risk,
            "integrity": integrity,
            "decoy": decoy_summary,
            "bot_scan": bot_scan,
            "bot_geo": bot_geo,
            "top_countries": country_counts.most_common(6),
            "country_observations": country_observations,
            "borg_blocked_ips": self.borg_firewall.blocked_ips(),
            "threat_intel": threat_intel,
            "web_weather": web_weather,
            "top_procs": processes[:15],
            "top_proc": top_proc,
        }

    def _export_stix_iocs(self) -> None:
        if not self.latest_telemetry or not self.latest_result:
            self._append_trace(["[STIX EXPORT] Waiting for first telemetry cycle..."])
            return
        now_iso = datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")
        objects: list[dict] = []
        decoy = self.latest_telemetry.get("decoy", {})
        ti = self.latest_result.get("threat_intel", {})
        causal = self.latest_result.get("causal", {})
        ww = self.latest_telemetry.get("web_weather", {})

        for ev in decoy.get("all_events", []):
            src_ip = ev.get("src_ip", "127.0.0.1")
            ioc_id = "indicator--" + hashlib.sha256(f"{src_ip}:{ev.get('decoy_port')}:{ev.get('iso')}".encode()).hexdigest()[:32]
            objects.append({
                "type": "indicator",
                "spec_version": "2.1",
                "id": ioc_id,
                "created": now_iso,
                "modified": now_iso,
                "name": f"Local Decoy Hit ({ti.get('top_class', 'UNKNOWN')})",
                "description": f"Passive decoy probe on port {ev.get('decoy_port')} country={ev.get('country', 'UNK')} entropy={ev.get('entropy')}",
                "pattern": f"[ipv4-addr:value = '{src_ip}']",
                "pattern_type": "stix",
                "valid_from": ev.get("iso", now_iso),
                "labels": ["local-deception", ti.get("top_class", "unknown").lower()],
                "x_overwatch_country": ev.get("country", "UNK"),
                "x_overwatch_causal_dna": causal.get("dna_hash", "DNA-INIT"),
            })

        for entry in self.latest_telemetry.get("untrusted_ext_conns", []):
            endpoint = entry.split(" [", 1)[0]
            ip_part = endpoint.rsplit(":", 1)[0].strip()
            try:
                ip_obj = ipaddress.ip_address(ip_part)
                stix_addr_type = "ipv6-addr" if ip_obj.version == 6 else "ipv4-addr"
            except ValueError:
                continue
            ioc_id = "indicator--" + hashlib.sha256(f"untr:{entry}".encode()).hexdigest()[:32]
            objects.append({
                "type": "indicator",
                "spec_version": "2.1",
                "id": ioc_id,
                "created": now_iso,
                "modified": now_iso,
                "name": "Untrusted Binary External Socket",
                "description": entry,
                "pattern": f"[{stix_addr_type}:value = '{ip_part}']",
                "pattern_type": "stix",
                "valid_from": now_iso,
                "labels": ["untrusted-provenance", self.latest_result.get("regime", "IDLE").lower()],
                "x_overwatch_country": self.geo.lookup(ip_part),
            })

        bundle = {
            "type": "bundle",
            "id": "bundle--" + hashlib.sha256(now_iso.encode()).hexdigest()[:32],
            "objects": objects,
            "x_overwatch_summary": {
                "exported_at": now_iso,
                "version": APP_VERSION,
                "global_infocon": ww.get("infocon", "PENDING"),
                "c2_hits": ww.get("c2_hits", []),
                "attribution": ti.get("top_class", "BENIGN"),
                "p_escalate_30s": ti.get("p_escalate_30s", 0.0),
                "bots_observed": self.latest_telemetry.get("bot_scan", {}).get("bot_count", 0),
                "causal_dna": causal.get("dna_hash", "DNA-INIT"),
                "ioc_count": len(objects),
            },
        }
        out_path = filedialog.asksaveasfilename(
            parent=self.root,
            title="Export STIX-Style Threat Intel IOCs",
            initialfile=IOC_EXPORT_FILE.name,
            defaultextension=".json",
            filetypes=[("JSON files", "*.json"), ("All files", "*.*")],
        )
        if not out_path:
            return
        try:
            Path(out_path).write_text(json.dumps(bundle, indent=2), encoding="utf-8")
            self._append_trace([f"[STIX EXPORT] Saved {len(objects)} indicator(s) to {out_path}"])
        except OSError as exc:
            self._append_trace([f"[STIX EXPORT] Failed: {exc}"])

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

    def _borg_block_ip_prompt(self) -> None:
        ip_text = simpledialog.askstring(
            "BORG Collective Containment",
            "Enter the public IP to block on THIS Windows computer:\n"
            "This creates inbound AND outbound Windows Firewall rules.",
            parent=self.root,
        )
        if not ip_text:
            return
        try:
            ip = BorgFirewallController._validate_ip(ip_text)
        except ValueError as exc:
            messagebox.showerror("BORG Block Rejected", str(exc), parent=self.root)
            return
        if not messagebox.askyesno(
            "Confirm BORG Containment",
            f"Block {ip} in both directions on this computer?\n\n"
            "This may interrupt legitimate services using that IP.",
            parent=self.root,
        ):
            return
        ok, message = self.borg_firewall.block_ip(ip)
        self.borg_var.set(f"BORG: {len(self.borg_firewall.blocked_ips())}")
        self._append_trace([f"[BORG CONTAINMENT] {message}"])
        if not ok:
            messagebox.showwarning("BORG Containment Not Applied", message, parent=self.root)

    def _borg_unblock_prompt(self) -> None:
        blocked = self.borg_firewall.blocked_ips()
        if not blocked:
            self._append_trace(["[BORG RECOVERY] No BORG-managed firewall blocks are recorded."])
            return
        preview = ", ".join(blocked[:12])
        if len(blocked) > 12:
            preview += f", ... (+{len(blocked) - 12} more)"
        if not messagebox.askyesno(
            "Undo BORG Firewall Blocks",
            f"Remove only the firewall rules created by System Overwatch?\n\n{preview}",
            parent=self.root,
        ):
            return
        removed, failed, message = self.borg_firewall.unblock_all()
        self.borg_var.set(f"BORG: {len(self.borg_firewall.blocked_ips())}")
        self._append_trace([f"[BORG RECOVERY] {message}"])
        if failed:
            messagebox.showwarning("Some Rules Remain", message, parent=self.root)

    def _inspect_ip_prompt(self) -> None:
        ip_str = simpledialog.askstring("Inspect IP", "Enter IPv4/IPv6 address to inspect:", parent=self.root)
        if not ip_str:
            return
        ip_clean = ip_str.strip()
        try:
            addr = ipaddress.ip_address(ip_clean)
            cc = self.geo.lookup(ip_clean)
            flags = [
                f"country={cc}",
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

        ww = telemetry.get("web_weather", {})
        self.proc_box.insert(tk.END, f"=== GLOBAL WEB WEATHER ({ww.get('infocon', 'PENDING')}) ===\n")
        self.proc_box.insert(tk.END, f" Feed Status: {ww.get('status_msg', 'Pending')}\n")
        c2_hits = ww.get("c2_hits", [])
        if c2_hits:
            self.proc_box.insert(tk.END, f" !! LOCAL BOTNET C2 HITS: {', '.join(c2_hits)}\n")
        else:
            self.proc_box.insert(tk.END, f" Local C2 Matches: None (vs {ww.get('feodo_count', 0)} active Feodo C2s)\n")
        recent_kevs = ww.get("recent_kevs", [])
        if recent_kevs:
            self.proc_box.insert(tk.END, " Latest CISA KEVs:\n")
            for k in recent_kevs[:4]:
                self.proc_box.insert(tk.END, f"  - {k}\n")

        self.proc_box.insert(tk.END, "\n=== TOP PROCESSES (CPU + MEM) ===\n")
        for proc in telemetry["top_procs"][:10]:
            pid = proc.get("pid", -1)
            mark = " [SUSP]" if pid in self.flagged_pids else ""
            self.proc_box.insert(
                tk.END,
                f"PID {pid:<6} | CPU {proc.get('cpu_percent') or 0:>5.1f}% | "
                f"MEM {proc.get('memory_percent') or 0:>5.1f}% | {proc.get('name') or '?'}{mark}\n",
            )

        bot_scan = telemetry.get("bot_scan", {})
        bot_geo = telemetry.get("bot_geo", [])
        top_countries = telemetry.get("top_countries", [])
        self.proc_box.insert(tk.END, f"\n=== BOT SWARM ({bot_scan.get('bot_count', 0)} OBSERVED) ===\n")
        self.proc_box.insert(tk.END, f" {', '.join(bot_geo) or '(none)'}\n")
        self.proc_box.insert(
            tk.END,
            f" Top Countries: {', '.join(f'{c}({n})' for c, n in top_countries) or '(none)'}\n",
        )

        self.proc_box.insert(tk.END, f"\n=== QUARANTINED PIDS ({len(self.flagged_pids)}) ===\n")
        self.proc_box.insert(tk.END, f" {', '.join(map(str, sorted(self.flagged_pids))) or '(none)'}\n")

        decoy = telemetry.get("decoy", {})
        self.proc_box.insert(
            tk.END,
            f"\n=== LOCAL DECOY SENSOR ({'ON' if decoy.get('active') else 'OFF'} | HITS={decoy.get('hits_window', 0)}/30s) ===\n",
        )
        for ev in decoy.get("recent_events", [])[-5:]:
            self.proc_box.insert(
                tk.END,
                f" -> {ev.get('src_ip')}:{ev.get('src_port')} [{ev.get('country', 'UNK')}] -> :{ev.get('decoy_port')} "
                f"({ev.get('bytes')}B H={ev.get('entropy')}) {ev.get('banner', '')[:30]}\n",
            )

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
            mitigation_note = (
                "Automatic suspension withheld: no process-specific malicious "
                "attribution. Review the PID and use Quarantine PID if confirmed."
            )

        tampered = telemetry["integrity"]["tampered"]
        ti = result.get("threat_intel", {})
        oracle = result.get("oracle", {})
        ww = telemetry.get("web_weather", {})
        c2_hits = ww.get("c2_hits", [])
        bots = telemetry.get("bot_scan", {}).get("bot_count", 0)
        ttb_val = oracle.get("ttb_sec")
        ttb_str = f"{ttb_val:.1f}s" if ttb_val is not None else "STABLE"

        self.cpu_var.set(f"CPU: {telemetry['cpu']:.1f}%")
        self.mem_var.set(f"MEM: {telemetry['mem']:.1f}%")
        self.conn_var.set(f"EXT: {telemetry['ext_conns']} (UNTR {len(telemetry['untrusted_ext_conns'])})")
        self.bots_var.set(f"BOTS: {bots}")
        self.web_var.set(f"WEB: {ww.get('infocon', 'SYNC')}{' !C2' if c2_hits else ''}")
        self.score_var.set(f"RISK: {result['score']:.3f} (PROJ {result['forecast_score']:.3f})")
        self.ttb_var.set(f"TTB: {ttb_str}")
        self.meta_var.set(f"META: {oracle.get('meta_confidence', 1.0)*100:.0f}%")
        self.regime_var.set(f"REGIME: {result['regime']} (P={result['p_anom']:.2f})")
        self.integ_var.set(f"CANARY: {'ALERT' if tampered else 'OK'}")
        self.ti_var.set(f"TI: {ti.get('top_class', 'BENIGN')} ({int(ti.get('p_escalate_30s', 0.0) * 100)}%)")
        self.borg_var.set(f"BORG: {len(self.borg_firewall.blocked_ips())}")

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
        if hasattr(self, "global_map"):
            self.global_map.update_telemetry(telemetry)

    def on_close(self) -> None:
        if not messagebox.askyesno("Exit Overwatch", "Close Overwatch and resume processes suspended by this session?"):
            return
        self.running.clear()
        self.honey_sensor.stop()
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