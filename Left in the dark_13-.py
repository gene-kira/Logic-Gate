"""System Overwatch // Sentinel Hyper + BORG + APEX + WEB WEATHER + GLOBAL ATLAS (v6.3.0-apex-atlas)
(AI-Aware Counter-Intrusion, Passive Deception, Bayesian Attribution, Causal DNA,
Chrono-Adversarial Twin, Harmonic Echo Forecaster, 7D Phase-Space Time-To-Breach Oracle,
Meta-Learning Self-Healing Weights, Global Web Weather Sensor, Pure Tkinter Global Map Tab,
GeoIP + ASN/Org Resolution, BORG Collective Containment & Safe Self-Updating Defense Engine).

Upgrades in v6.3.0-apex-atlas:
  1. PID 0 (System Idle Process) filtered out of top_procs sorting in _collect_telemetry().
  2. ASN / Organization lookup via ip-api.com (countryCode, org, as) with persistent cache.
  3. BinaryProvenanceGuard allowlists standard user-installed app folders (AppData\\Local\\Programs).
  4. ThreatIntelForecaster weights unusual ports (e.g. 5665) higher than port 443 to known cloud/CDN ASNs.
  5. Expanded WORLD_REGIONS to 75+ countries across all continents on the GLOBAL MAP tab.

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
APP_VERSION = "6.3.0-apex-atlas"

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
TRUSTED_USER_APP_MARKERS_WIN = (
    r"\appdata\local\programs\\",
    r"\appdata\local\microsoft\windowsapps\\",
)
TRUSTED_PATH_PREFIXES_POSIX = (
    "/usr/", "/bin/", "/sbin/", "/lib/", "/opt/", "/system/", "/applications/",
)
TRUSTED_USER_APP_MARKERS_POSIX = (
    "/.local/share/", "/.local/bin/",
)
SUSPICIOUS_PATH_MARKERS = (
    "\\temp\\", "\\tmp\\", "\\appdata\\local\\temp\\", "\\downloads\\",
    "\\users\\public\\", "/tmp/", "/var/tmp/", "/dev/shm/",
)

KNOWN_CLOUD_ASN_KEYWORDS = (
    "amazon", "aws", "google", "cloudflare", "microsoft", "azure",
    "fastly", "akamai", "meta", "facebook", "apple", "github", "valve",
    "steam", "oracle", "ibm", "digitalocean", "linode", "hetzner", "ovh",
)
STANDARD_WEB_PORTS = {80, 443, 8443, 53, 123}

REGIMES = ("IDLE", "WORKLOAD", "SURGE", "ANOMALOUS")
FEATURES = ("cpu", "mem", "conn", "prov", "integrity", "bot_scan", "threat_intel")
CAMPAIGN_CLASSES = (
    "BENIGN",
    "PORT_SWEEP",
    "CREDENTIAL_STUFFING",
    "HEADLESS_SCRAPER",
    "C2_BEACON",
)

# Expanded equirectangular world map polygons (lon, lat) — 75+ countries/regions
WORLD_REGIONS: list[dict] = [
    # North America
    {"code": "US", "name": "United States", "poly": [(-165, 65), (-141, 60), (-125, 49), (-124, 32), (-106, 31), (-97, 26), (-81, 25), (-80, 32), (-70, 44), (-67, 47), (-83, 46), (-95, 49), (-130, 62)]},
    {"code": "CA", "name": "Canada", "poly": [(-141, 69), (-95, 70), (-64, 60), (-55, 51), (-67, 47), (-83, 46), (-95, 49), (-125, 49), (-141, 60)]},
    {"code": "GL", "name": "Greenland", "poly": [(-55, 60), (-42, 60), (-20, 72), (-32, 82), (-62, 78), (-55, 68)]},
    {"code": "MX", "name": "Mexico", "poly": [(-117, 32), (-106, 31), (-97, 26), (-90, 21), (-87, 21), (-92, 15), (-105, 19)]},
    {"code": "CU", "name": "Cuba", "poly": [(-85, 22), (-74, 20), (-75, 22), (-84, 23)]},
    {"code": "GT", "name": "Guatemala", "poly": [(-92, 15), (-89, 17), (-89, 14), (-92, 14)]},
    {"code": "CO", "name": "Colombia", "poly": [(-79, 2), (-75, 11), (-71, 11), (-67, 2), (-75, 0)]},
    {"code": "VE", "name": "Venezuela", "poly": [(-73, 11), (-61, 10), (-60, 4), (-67, 2), (-71, 11)]},
    {"code": "EC", "name": "Ecuador", "poly": [(-81, 1), (-75, 0), (-76, -5), (-80, -4)]},
    {"code": "PE", "name": "Peru", "poly": [(-81, -4), (-76, -5), (-69, -12), (-70, -18), (-76, -15)]},
    {"code": "BO", "name": "Bolivia", "poly": [(-69, -10), (-58, -16), (-62, -22), (-69, -20)]},
    {"code": "BR", "name": "Brazil", "poly": [(-73, 4), (-51, 3), (-35, -6), (-39, -18), (-48, -25), (-54, -33), (-60, -22), (-70, -10)]},
    {"code": "CL", "name": "Chile", "poly": [(-71, -18), (-69, -18), (-70, -35), (-72, -55), (-75, -45), (-72, -30)]},
    {"code": "PY", "name": "Paraguay", "poly": [(-62, -19), (-55, -22), (-56, -27), (-61, -24)]},
    {"code": "UY", "name": "Uruguay", "poly": [(-58, -30), (-53, -33), (-55, -35), (-58, -34)]},
    {"code": "AR", "name": "Argentina", "poly": [(-68, -22), (-58, -26), (-54, -33), (-65, -42), (-72, -54), (-73, -40), (-70, -32)]},
    # Europe
    {"code": "IS", "name": "Iceland", "poly": [(-24, 64), (-14, 64), (-14, 66.5), (-23, 66)]},
    {"code": "IE", "name": "Ireland", "poly": [(-10, 52), (-6, 52), (-6, 55), (-10, 54.5)]},
    {"code": "GB", "name": "United Kingdom", "poly": [(-6, 50), (2, 51), (1, 58), (-6, 58)]},
    {"code": "PT", "name": "Portugal", "poly": [(-9.5, 37), (-7, 37), (-6.5, 42), (-9, 41.5)]},
    {"code": "ES", "name": "Spain", "poly": [(-9, 36), (3, 39), (3, 43), (-9, 43)]},
    {"code": "FR", "name": "France", "poly": [(-5, 43), (7, 44), (8, 49), (2, 51), (-4, 48)]},
    {"code": "BE", "name": "Belgium", "poly": [(2.5, 50), (6, 50), (6, 51.5), (3, 51.5)]},
    {"code": "NL", "name": "Netherlands", "poly": [(3.5, 51), (7, 51), (7, 53.5), (4, 53.5)]},
    {"code": "CH", "name": "Switzerland", "poly": [(6, 46), (10.5, 46), (10.5, 47.7), (6, 47.7)]},
    {"code": "IT", "name": "Italy", "poly": [(7, 45), (13, 46), (18, 40), (15, 38), (11, 42)]},
    {"code": "DE", "name": "Germany", "poly": [(6, 47), (15, 49), (14, 54.5), (8, 54.5), (6, 51)]},
    {"code": "DK", "name": "Denmark", "poly": [(8, 54.5), (11, 54.5), (11, 57.5), (8.5, 57)]},
    {"code": "NO", "name": "Norway", "poly": [(5, 59), (11, 60), (16, 68), (28, 70), (20, 70), (5, 62)]},
    {"code": "SE", "name": "Sweden", "poly": [(11, 56), (18, 56), (24, 66), (19, 69), (12, 60)]},
    {"code": "FI", "name": "Finland", "poly": [(21, 60), (31, 61), (30, 70), (21, 69)]},
    {"code": "PL", "name": "Poland", "poly": [(14, 49), (24, 49.5), (23.5, 54.5), (14.5, 54)]},
    {"code": "CZ", "name": "Czechia", "poly": [(12, 49), (18.5, 49), (18.5, 51), (12.5, 50.5)]},
    {"code": "AT", "name": "Austria", "poly": [(10, 46.5), (17, 47), (17, 49), (10, 47.5)]},
    {"code": "HU", "name": "Hungary", "poly": [(16, 46), (22.5, 46), (22.5, 48.5), (16.5, 48)]},
    {"code": "RO", "name": "Romania", "poly": [(20, 44), (29, 44), (29, 48), (21, 47.5)]},
    {"code": "BG", "name": "Bulgaria", "poly": [(22, 41.5), (28.5, 42), (28, 44), (22.5, 44)]},
    {"code": "GR", "name": "Greece", "poly": [(20, 38), (26, 39), (26, 41.5), (20, 40)]},
    {"code": "UA", "name": "Ukraine", "poly": [(22, 48), (32, 46), (40, 47), (40, 52), (24, 52)]},
    {"code": "BY", "name": "Belarus", "poly": [(23, 51.5), (32, 51.5), (32, 56), (24, 55.5)]},
    {"code": "LT", "name": "Lithuania", "poly": [(21, 54), (26.5, 54), (26.5, 56.5), (21, 56)]},
    {"code": "LV", "name": "Latvia", "poly": [(21, 56), (28, 56), (28, 58), (21.5, 57.5)]},
    {"code": "EE", "name": "Estonia", "poly": [(22, 58), (28, 58), (28, 59.8), (22, 59.5)]},
    {"code": "RS", "name": "Serbia", "poly": [(19, 42), (23, 42.5), (23, 46), (19, 45.5)]},
    {"code": "HR", "name": "Croatia", "poly": [(13.5, 45), (19, 45), (18, 42.5), (14, 44)]},
    {"code": "SK", "name": "Slovakia", "poly": [(17, 48), (22.5, 48), (22.5, 49.5), (17, 49)]},
    {"code": "RU", "name": "Russia", "poly": [(28, 69), (60, 69), (105, 74), (170, 67), (160, 55), (135, 45), (100, 50), (60, 52), (30, 55)]},
    # Middle East & Africa
    {"code": "TR", "name": "Turkey", "poly": [(26, 36), (44, 37), (44, 41.5), (26, 41.5)]},
    {"code": "IL", "name": "Israel", "poly": [(34.2, 29.5), (35.8, 29.5), (35.8, 33.3), (34.5, 32)]},
    {"code": "SA", "name": "Saudi Arabia", "poly": [(35, 29), (47, 30), (55, 22), (43, 16), (39, 21)]},
    {"code": "AE", "name": "UAE", "poly": [(51.5, 23), (56.5, 24), (56, 26), (52, 24.5)]},
    {"code": "IR", "name": "Iran", "poly": [(44, 39), (63, 35), (61, 25), (48, 30)]},
    {"code": "IQ", "name": "Iraq", "poly": [(39, 33), (48, 30), (46, 37), (40, 36)]},
    {"code": "EG", "name": "Egypt", "poly": [(25, 22), (35, 22), (35, 31.5), (25, 31.5)]},
    {"code": "MA", "name": "Morocco", "poly": [(-13, 27), (-1, 32), (-2, 35), (-10, 33)]},
    {"code": "DZ", "name": "Algeria", "poly": [(-8, 27), (10, 20), (12, 36), (-2, 35)]},
    {"code": "LY", "name": "Libya", "poly": [(10, 20), (25, 20), (25, 32), (10, 33)]},
    {"code": "NG", "name": "Nigeria", "poly": [(3, 4), (14, 4), (14, 14), (3, 13.5)]},
    {"code": "GH", "name": "Ghana", "poly": [(-3, 5), (1, 5), (1, 11), (-3, 11)]},
    {"code": "KE", "name": "Kenya", "poly": [(34, -4.5), (41, -2), (41, 4.5), (34, 4.5)]},
    {"code": "ET", "name": "Ethiopia", "poly": [(33, 3.5), (48, 7), (43, 15), (36, 14)]},
    {"code": "TZ", "name": "Tanzania", "poly": [(29, -11), (40, -10), (39, -1), (30, -1)]},
    {"code": "ZA", "name": "South Africa", "poly": [(16, -28), (28, -22), (33, -26), (28, -34), (18, -34)]},
    # Asia & Oceania
    {"code": "KZ", "name": "Kazakhstan", "poly": [(47, 46), (87, 49), (80, 41), (50, 41)]},
    {"code": "PK", "name": "Pakistan", "poly": [(61, 25), (75, 24), (77, 36), (69, 34)]},
    {"code": "IN", "name": "India", "poly": [(68, 24), (80, 29), (89, 22), (80, 8), (73, 15)]},
    {"code": "BD", "name": "Bangladesh", "poly": [(88, 21), (92.5, 21), (92, 26), (88, 26)]},
    {"code": "CN", "name": "China", "poly": [(74, 38), (95, 45), (122, 40), (122, 31), (109, 20), (98, 24), (80, 29)]},
    {"code": "MN", "name": "Mongolia", "poly": [(88, 43), (120, 44), (118, 50), (88, 50)]},
    {"code": "KP", "name": "North Korea", "poly": [(124, 38), (130, 38), (130, 43), (124, 41)]},
    {"code": "KR", "name": "South Korea", "poly": [(126, 34), (129.5, 35), (129.5, 38), (126, 37.5)]},
    {"code": "JP", "name": "Japan", "poly": [(130, 31), (136, 34), (141, 38), (145, 44), (139, 41), (132, 35)]},
    {"code": "TW", "name": "Taiwan", "poly": [(120, 22), (122, 22.5), (122, 25.3), (120.5, 25)]},
    {"code": "VN", "name": "Vietnam", "poly": [(103, 22), (109, 21), (109, 10), (105, 9), (106, 17)]},
    {"code": "TH", "name": "Thailand", "poly": [(98, 19), (105, 18), (102, 12), (99, 7), (98, 12)]},
    {"code": "MY", "name": "Malaysia", "poly": [(100, 1), (104, 1), (103, 6), (100, 6)]},
    {"code": "SG", "name": "Singapore", "poly": [(103.6, 1.1), (104.2, 1.1), (104.2, 1.6), (103.6, 1.6)]},
    {"code": "PH", "name": "Philippines", "poly": [(120, 18), (123, 14), (126, 6), (122, 8), (119, 14)]},
    {"code": "ID", "name": "Indonesia", "poly": [(95, 5), (118, -2), (138, -5), (135, -9), (110, -8), (98, -2)]},
    {"code": "AU", "name": "Australia", "poly": [(114, -22), (131, -12), (143, -11), (153, -28), (147, -39), (131, -32), (115, -34)]},
    {"code": "NZ", "name": "New Zealand", "poly": [(167, -46), (173, -41), (178, -37), (174, -34), (168, -42)]},
]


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
    if not data:
        return 0.0
    counts = Counter(data)
    length = len(data)
    return -sum((c / length) * math.log2(c / length) for c in counts.values())


class GlobalWebWeatherSensor:
    """Non-blocking OSINT sensor pulling live global internet threat weather."""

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
    """Non-blocking, persistent IP-to-country + ASN/Org resolver via ip-api.com."""

    def __init__(self) -> None:
        self.enabled = True
        self._lock = threading.Lock()
        self._cache: dict[str, dict] = {}
        self._inflight: set[str] = set()
        self._load_cache()

    def _load_cache(self) -> None:
        try:
            data = json.loads(GEO_CACHE_FILE.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                normalized: dict[str, dict] = {}
                for k, v in data.items():
                    if isinstance(v, dict):
                        normalized[str(k)] = {
                            "cc": str(v.get("cc", "UNK")).upper()[:3],
                            "org": str(v.get("org", ""))[:40],
                            "as": str(v.get("as", ""))[:40],
                        }
                    elif isinstance(v, str):
                        normalized[str(k)] = {"cc": v.upper()[:3], "org": "", "as": ""}
                self._cache = normalized
        except (OSError, json.JSONDecodeError):
            self._cache = {}

    def _save_cache(self) -> None:
        try:
            tmp = GEO_CACHE_FILE.with_suffix(".json.tmp")
            tmp.write_text(json.dumps(self._cache, indent=2), encoding="utf-8")
            os.replace(tmp, GEO_CACHE_FILE)
        except OSError:
            pass

    def lookup_info(self, ip: str) -> dict:
        if not self.enabled:
            return {"cc": "GEO-OFF", "org": "", "as": ""}
        ip = ip.strip()
        try:
            addr = ipaddress.ip_address(ip)
            if addr.is_private or addr.is_loopback:
                return {"cc": "LAN", "org": "Local Network", "as": ""}
        except ValueError:
            return {"cc": "UNK", "org": "", "as": ""}

        with self._lock:
            if ip in self._cache:
                return self._cache[ip]
            if ip in self._inflight or len(self._inflight) >= 8:
                return {"cc": "...", "org": "", "as": ""}
            self._inflight.add(ip)

        threading.Thread(target=self._fetch_bg, args=(ip,), name=f"GeoASN-{ip}", daemon=True).start()
        return {"cc": "...", "org": "", "as": ""}

    def lookup(self, ip: str) -> str:
        return self.lookup_info(ip)["cc"]

    def is_known_cloud(self, ip: str) -> bool:
        info = self.lookup_info(ip)
        blob = f"{info.get('org', '')} {info.get('as', '')}".lower()
        return any(kw in blob for kw in KNOWN_CLOUD_ASN_KEYWORDS)

    def _fetch_bg(self, ip: str) -> None:
        info = {"cc": "UNK", "org": "", "as": ""}
        try:
            req = urllib.request.Request(
                f"http://ip-api.com/json/{ip}?fields=countryCode,org,as",
                headers={"User-Agent": f"SystemOverwatch/{APP_VERSION}"},
            )
            with urllib.request.urlopen(req, timeout=4.0) as resp:
                payload = json.loads(resp.read().decode("utf-8"))
            if isinstance(payload, dict) and payload.get("countryCode"):
                info = {
                    "cc": str(payload.get("countryCode", "UNK")).strip().upper()[:3],
                    "org": str(payload.get("org", "")).strip()[:40],
                    "as": str(payload.get("as", "")).strip()[:40],
                }
        except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError):
            pass

        if info["cc"] == "UNK":
            try:
                req = urllib.request.Request(
                    f"https://api.country.is/{ip}",
                    headers={"User-Agent": f"SystemOverwatch/{APP_VERSION}"},
                )
                with urllib.request.urlopen(req, timeout=4.0) as resp:
                    payload = json.loads(resp.read().decode("utf-8"))
                if isinstance(payload, dict) and payload.get("country"):
                    info["cc"] = str(payload.get("country")).strip().upper()[:3]
            except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError):
                pass

        with self._lock:
            self._inflight.discard(ip)
            self._cache[ip] = info
            if len(self._cache) > 2500:
                for k in list(self._cache.keys())[:500]:
                    self._cache.pop(k, None)
            if len(self._cache) % 5 == 0:
                self._save_cache()


class HoltWintersFilter:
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
        residual = v - (self.level + self.trend)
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
        return math.sqrt(sum((r - mean) ** 2 for r in self.residuals) / len(self.residuals))


class MarkovRegimeTracker:
    def __init__(self, transition_counts: dict | None = None):
        self.current_regime = "IDLE"
        if isinstance(transition_counts, dict) and all(r in transition_counts for r in REGIMES):
            self.counts = {
                r: {c: max(1.0, float(transition_counts[r].get(c, 1.0))) for c in REGIMES}
                for r in REGIMES
            }
        else:
            self.counts = {r: {c: (4.0 if r == c else 1.0) for c in REGIMES} for r in REGIMES}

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
        p_trans = self.probabilities(prev_r)[new_r]
        self.counts[prev_r][new_r] += 1.0
        self.current_regime = new_r
        return prev_r, new_r, p_trans

    def probabilities(self, regime: str | None = None) -> dict[str, float]:
        row = self.counts.get(regime or self.current_regime, self.counts["IDLE"])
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
    """Classifies binaries, allowlisting OS paths & standard user-installed app folders."""

    def __init__(self) -> None:
        self._exe_cache: dict[int, tuple[str, str]] = {}
        self.extra_suspicious_markers: list[str] = []

    def update_markers(self, markers: list[str]) -> None:
        self.extra_suspicious_markers = [str(m).lower() for m in markers if str(m).strip()]

    def classify_path(self, exe_path: str | None) -> tuple[str, float]:
        if not exe_path:
            return "UNKNOWN_PATH", 0.35
        low = exe_path.lower()
        if any(m in low for m in list(SUSPICIOUS_PATH_MARKERS) + self.extra_suspicious_markers):
            return "SUSPICIOUS_PATH", 0.90
        prefixes = TRUSTED_PATH_PREFIXES_WIN if os.name == "nt" else TRUSTED_PATH_PREFIXES_POSIX
        if any(low.startswith(p) for p in prefixes):
            return "OS_TRUSTED", 0.0
        user_markers = TRUSTED_USER_APP_MARKERS_WIN if os.name == "nt" else TRUSTED_USER_APP_MARKERS_POSIX
        if any(m in low for m in user_markers):
            return "USER_APP_TRUSTED", 0.05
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
                self.baseline[str(fpath)] = (hashlib.sha256(raw).hexdigest(), _shannon_entropy(raw))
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
                cur_ent = _shannon_entropy(raw)
                drift = max(0.0, (cur_ent - orig_ent) / 8.0)
                if hashlib.sha256(raw).hexdigest() != orig_hash:
                    tag = "ENCRYPT_RISK" if drift >= 0.15 or cur_ent >= 7.2 else "MODIFIED"
                    tampered.append(f"{tag}:{fpath.name}(H={cur_ent:.2f})")
                    max_entropy_drift = max(max_entropy_drift, min(1.0, 0.55 + drift))
            except OSError:
                tampered.append(f"UNREADABLE:{fpath.name}")
                max_entropy_drift = max(max_entropy_drift, 0.65)
        cur_hosts = self._hash_file(self.hosts_path)
        hosts_changed = bool(self.hosts_hash and cur_hosts and cur_hosts != self.hosts_hash)
        if hosts_changed:
            tampered.append("HOSTS_FILE_MODIFIED")
        return {
            "integrity_risk": min(1.0, max_entropy_drift + (0.45 if hosts_changed else 0.0)),
            "tampered": tampered,
            "hosts_changed": hosts_changed,
            "entropy_drift": max_entropy_drift,
        }

    def rebaseline(self) -> str:
        self._init_canaries()
        return "Canary & hosts file integrity baselines reset."


class LocalDeceptionHoneySensor:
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
                t = threading.Thread(target=self._accept_loop, args=(srv, port), name=f"HoneyDecoy-{port}", daemon=True)
                t.start()
                self._threads.append(t)
                bound.append(port)
            except OSError as exc:
                errors.append(f"{port}:{exc.strerror or exc}")
        msg = f"Decoy listeners bound on {self.bind_host}: {bound or 'none'}"
        return msg + (f" (skipped: {', '.join(errors)})" if errors else "")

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
                event = {
                    "ts": time.time(),
                    "iso": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                    "src_ip": addr[0],
                    "src_port": addr[1],
                    "decoy_port": port,
                    "bytes": len(raw),
                    "entropy": round(_shannon_entropy(raw), 3),
                    "banner": raw[:120].decode("utf-8", errors="replace").replace("\r", " ").replace("\n", " ").strip(),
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
        return {
            "active": self.active,
            "ports": list(self.ports),
            "hits_window": len(recent),
            "hits_total": all_count,
            "unique_ips": sorted({e["src_ip"] for e in recent}),
            "unique_ports": sorted({e["decoy_port"] for e in recent}),
            "max_entropy": max((e["entropy"] for e in recent), default=0.0),
            "recent_events": recent[-10:],
            "all_events": latest_events,
        }


class BotSignatureScanner:
    BASE_SIGNATURES = {
        "HEADLESS_SCRAPER": ("python-requests", "curl/", "wget/", "scrapy", "go-http-client", "headlesschrome", "phantomjs", "selenium", "bot/", "spider"),
        "CREDENTIAL_STUFFING": ("authorization: basic", "login", "signin", "wp-login", "ssh-2.0-", "user ", "pass ", "passwd", "oauth", "token"),
        "PORT_SWEEP": ("nmap", "masscan", "zgrab", "shodan", "censys", "nessus"),
        "C2_BEACON": ("beacon", "cmd=", "exec=", "shell", "powershell", "base64"),
    }

    def __init__(self) -> None:
        self.signatures: dict[str, set[str]] = {k: set(v) for k, v in self.BASE_SIGNATURES.items()}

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
        markers: list[str] = []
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
                        if len(markers) < 12:
                            markers.append(f"{label}:{tok}@{ev.get('decoy_port')}")
                        break
            if ev.get("bytes", 0) >= 64 and ev.get("entropy", 0.0) >= 5.8:
                hits["C2_BEACON"] += 1
                matched = True
                if len(markers) < 12:
                    markers.append(f"C2_BEACON:HIGH_ENTROPY({ev.get('entropy'):.2f})")
            if matched and src_ip:
                bot_ips.add(src_ip)
        return {"sig_hits": hits, "markers": markers, "bot_ips": sorted(bot_ips)}


class BotScanSensor:
    def __init__(self) -> None:
        self._conn_history: deque[tuple[float, int, set[int]]] = deque(maxlen=40)
        self._ip_timestamps: dict[str, deque[float]] = {}
        self._bot_registry: dict[str, float] = {}

    def update(self, ext_conns: int, active_ips: list[str], untrusted_ips: list[str], decoy_summary: dict, sig_bot_ips: list[str]) -> dict:
        now = time.time()
        self._conn_history.append((now, ext_conns, set(decoy_summary.get("unique_ports", []))))
        for ip in active_ips[:50]:
            self._ip_timestamps.setdefault(ip, deque(maxlen=12)).append(now)
        beacon_score = 0.0
        beacon_ips: list[str] = []
        for ip, dq in list(self._ip_timestamps.items()):
            if len(dq) >= 4:
                intervals = [dq[i] - dq[i - 1] for i in range(1, len(dq))]
                mean_iv = sum(intervals) / len(intervals)
                if mean_iv >= 1.0:
                    cv = math.sqrt(sum((x - mean_iv) ** 2 for x in intervals) / len(intervals)) / max(mean_iv, 0.1)
                    if cv <= 0.18:
                        beacon_score = max(beacon_score, min(1.0, 1.0 - cv * 2.5))
                        beacon_ips.append(ip)
        for ip in list(decoy_summary.get("unique_ips", [])) + list(sig_bot_ips) + beacon_ips + list(untrusted_ips):
            if ip:
                self._bot_registry[ip] = now
        for ip in [k for k, ts in self._bot_registry.items() if now - ts > 180.0]:
            self._bot_registry.pop(ip, None)
        burst_rate = 0.0
        if len(self._conn_history) >= 2:
            prev_ts, prev_cnt, _ = self._conn_history[-2]
            burst_rate = max(0.0, (ext_conns - prev_cnt) / max(0.5, now - prev_ts))
        decoy_hits = decoy_summary.get("hits_window", 0)
        port_spread = len(decoy_summary.get("unique_ports", []))
        bot_scan_risk = _clamp(
            0.35 * min(1.0, burst_rate / 5.0) + 0.35 * min(1.0, decoy_hits / 6.0)
            + 0.15 * min(1.0, port_spread / 3.0) + 0.15 * beacon_score,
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
    """Bayesian attribution with port- & cloud-ASN-aware C2 weighting."""

    def __init__(self) -> None:
        self.prior = {"BENIGN": 0.62, "PORT_SWEEP": 0.12, "CREDENTIAL_STUFFING": 0.10, "HEADLESS_SCRAPER": 0.09, "C2_BEACON": 0.07}
        self.belief = dict(self.prior)

    def update_priors(self, extra_priors: dict) -> None:
        if not isinstance(extra_priors, dict):
            return
        merged = {k: max(0.01, float(extra_priors.get(k, self.prior[k]))) for k in CAMPAIGN_CLASSES}
        total = sum(merged.values())
        self.prior = {k: v / total for k, v in merged.items()}

    def update(
        self, bot_scan: dict, sig_scan: dict, decoy_summary: dict,
        prov_risk: float, unusual_port_risk: float = 0.0, cloud_https_ratio: float = 0.0,
    ) -> dict:
        hits = sig_scan.get("sig_hits", {})
        decoy_hits = decoy_summary.get("hits_window", 0)
        port_spread = bot_scan.get("port_spread", 0)
        beacon_score = bot_scan.get("beacon_score", 0.0)
        burst_rate = bot_scan.get("burst_rate", 0.0)

        # Standard HTTPS to known cloud/CDN ASNs dampens false C2 suspicion
        c2_dampener = 1.0 - 0.55 * _clamp(cloud_https_ratio, 0.0, 1.0, 0.0)
        effective_beacon = beacon_score * c2_dampener

        blended = {k: 0.78 * self.belief[k] + 0.22 * self.prior[k] for k in CAMPAIGN_CLASSES}
        lik = {
            "BENIGN": (1.0 + 0.8 * cloud_https_ratio) / (1.0 + 0.9 * decoy_hits + 1.5 * prov_risk + 0.6 * burst_rate + 1.6 * unusual_port_risk),
            "PORT_SWEEP": 1.0 + 1.4 * port_spread + 1.2 * hits.get("PORT_SWEEP", 0) + 0.5 * burst_rate,
            "CREDENTIAL_STUFFING": 1.0 + 1.8 * hits.get("CREDENTIAL_STUFFING", 0) + 0.6 * decoy_hits,
            "HEADLESS_SCRAPER": 1.0 + 1.9 * hits.get("HEADLESS_SCRAPER", 0) + 0.35 * decoy_hits,
            "C2_BEACON": 1.0 + 2.2 * effective_beacon + 1.8 * hits.get("C2_BEACON", 0) + 1.1 * prov_risk + 2.4 * unusual_port_risk,
        }
        unnorm = {k: max(1e-6, blended[k] * lik[k]) for k in CAMPAIGN_CLASSES}
        total = sum(unnorm.values())
        self.belief = {k: v / total for k, v in unnorm.items()}
        top_class = max(self.belief, key=self.belief.get)
        p_escalate_30s = _clamp(
            0.55 * (1.0 - self.belief["BENIGN"]) + 0.20 * min(1.0, decoy_hits / 8.0)
            + 0.10 * effective_beacon + 0.15 * unusual_port_risk,
            0.0, 1.0, 0.0,
        )
        return {
            "belief": {k: round(v, 4) for k, v in self.belief.items()},
            "top_class": top_class,
            "p_escalate_30s": round(p_escalate_30s, 4),
            "threat_intel_risk": round(_clamp(0.55 * (1.0 - self.belief["BENIGN"]) + 0.45 * p_escalate_30s, 0.0, 1.0, 0.0), 4),
            "markers": sig_scan.get("markers", []),
            "unusual_port_risk": round(unusual_port_risk, 3),
            "cloud_https_ratio": round(cloud_https_ratio, 3),
        }


class CausalCounterfactualDNA:
    def __init__(self, maxlen: int = 40):
        self.history: deque[dict[str, float]] = deque(maxlen=maxlen)
        self.last_dna = "DNA-INIT"
        self.last_driver = "conn"
        self.last_strength = 0.0

    def update(self, devs: dict[str, float], target_arm: str) -> dict:
        self.history.append({f: float(devs.get(f, 0.0)) for f in FEATURES})
        if len(self.history) < 8:
            return {"dna_hash": self.last_dna, "precursor_arm": target_arm, "causal_strength": 0.0}
        target_series = [row[target_arm] for row in list(self.history)[1:]]
        t_mean = sum(target_series) / len(target_series)
        t_var = sum((y - t_mean) ** 2 for y in target_series)
        best_arm, best_corr, parts = target_arm, 0.0, []
        for f in FEATURES:
            src_series = [row[f] for row in list(self.history)[:-1]]
            s_mean = sum(src_series) / len(src_series)
            s_var = sum((x - s_mean) ** 2 for x in src_series)
            corr = 0.0 if (s_var <= 1e-6 or t_var <= 1e-6) else max(0.0, sum((x - s_mean) * (y - t_mean) for x, y in zip(src_series, target_series)) / math.sqrt(s_var * t_var))
            parts.append(f"{f}:{int(corr * 10)}")
            if corr > best_corr:
                best_corr, best_arm = corr, f
        self.last_dna = "DNA-" + hashlib.sha256(f"{target_arm}|{best_arm}|{'-'.join(parts)}".encode()).hexdigest()[:10].upper()
        self.last_driver, self.last_strength = best_arm, round(best_corr, 3)
        return {"dna_hash": self.last_dna, "precursor_arm": best_arm, "causal_strength": self.last_strength}


class HarmonicEchoForecaster:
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
        best_lag, best_r = 0, 0.0
        for lag in range(2, min(7, n // 2)):
            r = max(0.0, sum((arr[i] - mean) * (arr[i - lag] - mean) for i in range(lag, n)) / denom)
            if r > best_r:
                best_r, best_lag = r, lag
        return {"coherence": round(best_r, 3), "best_lag": best_lag, "echo_boost": 0.06 if (best_r >= 0.65 and mean >= 0.25) else 0.0}


class ChronoResonanceOracle:
    def __init__(self) -> None:
        self._prev_ts: float | None = None
        self._prev_vec: list[float] | None = None
        self._prev_vel: list[float] | None = None
        self._brier_errors: deque[float] = deque(maxlen=40)
        self._last_predicted_risk = 0.0

    def update(self, devs: dict[str, float], active_w: dict[str, float], threshold: float, current_score: float) -> dict:
        now = time.time()
        vec = [float(devs.get(f, 0.0)) for f in FEATURES]
        w_vec = [float(active_w.get(f, 1.0 / len(FEATURES))) for f in FEATURES]
        if self._prev_ts is not None:
            self._brier_errors.append((self._last_predicted_risk - current_score) ** 2)
        if self._prev_ts is None or self._prev_vec is None:
            self._prev_ts, self._prev_vec, self._prev_vel = now, vec, [0.0] * len(FEATURES)
            self._last_predicted_risk = current_score
            return {"speed": 0.0, "normal_vel": 0.0, "normal_acc": 0.0, "curvature": 0.0, "ttb_sec": None, "kinetic_boost": 0.0, "meta_confidence": 1.0, "brier_mae": 0.0}
        dt = max(0.5, now - self._prev_ts)
        vel = [(vec[i] - self._prev_vec[i]) / dt for i in range(len(FEATURES))]
        acc = [(vel[i] - self._prev_vel[i]) / dt for i in range(len(FEATURES))]
        speed = math.sqrt(sum(v * v for v in vel))
        acc_norm = math.sqrt(sum(a * a for a in acc))
        w_norm = max(1e-6, math.sqrt(sum(w * w for w in w_vec)))
        normal_vel = sum(w_vec[i] * vel[i] for i in range(len(FEATURES))) / w_norm
        normal_acc = sum(w_vec[i] * acc[i] for i in range(len(FEATURES))) / w_norm
        gap = threshold - current_score
        ttb_sec: float | None = 0.0 if gap <= 0.0 else (round(min(999.0, max(0.0, gap / normal_vel)), 1) if normal_vel > 0.002 else None)
        kinetic_boost = round(min(0.08, (18.0 - ttb_sec) / 18.0 * 0.08), 4) if (ttb_sec is not None and 0.0 < ttb_sec <= 18.0 and normal_vel > 0.008) else 0.0
        brier_mean = sum(self._brier_errors) / len(self._brier_errors) if self._brier_errors else 0.0
        meta_confidence = _clamp(1.0 - math.sqrt(brier_mean) * 1.8, 0.15, 1.0, 0.85)
        self._prev_ts, self._prev_vec, self._prev_vel = now, vec, vel
        self._last_predicted_risk = _clamp(current_score + normal_vel * POLL_SECONDS, 0.0, 1.0, current_score)
        return {"speed": round(speed, 4), "normal_vel": round(normal_vel, 4), "normal_acc": round(normal_acc, 4), "curvature": round((acc_norm / max(speed, 1e-3)) if speed > 1e-3 else 0.0, 3), "ttb_sec": ttb_sec, "kinetic_boost": kinetic_boost, "meta_confidence": round(meta_confidence, 3), "brier_mae": round(brier_mean, 4)}


class ChronoAdversarialTwin:
    SCENARIOS = {
        "LOW_AND_SLOW_C2": {"conn": 0.45, "bot_scan": 0.55, "threat_intel": 0.85, "prov": 0.65},
        "CRED_STUFF_BURST": {"conn": 0.70, "bot_scan": 0.85, "threat_intel": 0.75},
        "SILENT_RANSOMWARE": {"integrity": 0.90, "prov": 0.70},
        "UNTRUSTED_DROPPER": {"prov": 0.95, "conn": 0.60, "cpu": 0.35},
    }

    def probe(self, base_devs: dict[str, float], active_w: dict[str, float], threshold: float) -> dict:
        worst_name, worst_margin, weakest_arm = "NONE", 999.0, "prov"
        for name, deltas in self.SCENARIOS.items():
            sim = dict(base_devs)
            for k, v in deltas.items():
                sim[k] = min(1.0, max(sim.get(k, 0.0), v))
            margin = sum(sim[f] * active_w[f] for f in FEATURES) - threshold
            if margin < worst_margin:
                worst_margin, worst_name = margin, name
                weakest_arm = max(deltas.keys(), key=lambda arm: deltas[arm] * (1.0 - active_w.get(arm, 0.14)))
        return {"worst_scenario": worst_name, "blind_spot_score": round(max(0.0, min(1.0, -worst_margin)) if worst_margin < 0 else 0.0, 3), "weakest_arm": weakest_arm, "margin": round(worst_margin, 3)}


class SafeSelfUpdater:
    def __init__(self, sig_scanner: BotSignatureScanner, prov_guard: BinaryProvenanceGuard, ti_forecaster: ThreatIntelForecaster):
        self.sig_scanner, self.prov_guard, self.ti_forecaster = sig_scanner, prov_guard, ti_forecaster
        self.last_status, self.staged_update = "Rules ready", None
        self.feed_url, self.manifest_url = "", ""
        self._load_config()
        self.reload_local_signatures()

    def _load_config(self) -> None:
        if not UPDATER_CONFIG_FILE.exists():
            try:
                UPDATER_CONFIG_FILE.write_text(json.dumps({"signature_feed_url": "", "code_manifest_url": "", "auto_sync_hours": 12}, indent=2), encoding="utf-8")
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
            sample = {"version": APP_VERSION, "signatures": {"HEADLESS_SCRAPER": ["playwright", "puppeteer"], "CREDENTIAL_STUFFING": ["hydra", "medusa"], "PORT_SWEEP": ["rustscan", "unicornscan"], "C2_BEACON": ["cobalt", "sliver"]}, "suspicious_path_markers": ["\\appdata\\roaming\\"], "bayesian_priors": {}}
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
            except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError) as exc:
                messages.append(f"Remote feed skipped: {exc}")
        self.last_status = " | ".join(messages)
        return self.last_status


class BorgFirewallController:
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
                self._blocked = {str(ipaddress.ip_address(ip)): rec for ip, rec in data.items() if isinstance(rec, dict)}
        except (OSError, json.JSONDecodeError, ValueError):
            self._blocked = {}

    def _save(self) -> None:
        tmp = BORG_FIREWALL_FILE.with_suffix(".json.tmp")
        try:
            tmp.write_text(json.dumps(self._blocked, indent=2), encoding="utf-8")
            os.replace(tmp, BORG_FIREWALL_FILE)
        except OSError:
            pass

    @staticmethod
    def _run_netsh(args: list[str]) -> tuple[bool, str]:
        if os.name != "nt":
            return False, "Windows Defender Firewall containment is available only on Windows."
        try:
            res = subprocess.run(["netsh", "advfirewall", "firewall", *args], capture_output=True, text=True, timeout=12, check=False, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
            return res.returncode == 0, (res.stdout or res.stderr or "").strip()[:500]
        except (OSError, subprocess.SubprocessError) as exc:
            return False, str(exc)

    def block_ip(self, value: str) -> tuple[bool, str]:
        ip = self._validate_ip(value)
        with self._lock:
            if ip in self._blocked:
                return True, f"{ip} is already in the BORG block ledger."
            token = hashlib.sha256(ip.encode()).hexdigest()[:12].upper()
            names = [f"{self.RULE_PREFIX}{token}-IN", f"{self.RULE_PREFIX}{token}-OUT"]
            created = []
            for direction, name in zip(("in", "out"), names):
                ok, detail = self._run_netsh(["add", "rule", f"name={name}", f"dir={direction}", "action=block", f"remoteip={ip}", "profile=any", "enable=yes"])
                if not ok:
                    for old in created:
                        self._run_netsh(["delete", "rule", f"name={old}"])
                    return False, f"Could not create {direction} rule. Run as Administrator. {detail}"
                created.append(name)
            self._blocked[ip] = {"rules": names, "blocked_at": datetime.now(timezone.utc).isoformat(timespec="seconds")}
            self._save()
            return True, f"BORG containment active for {ip}."

    def unblock_all(self) -> tuple[int, int, str]:
        removed = failed = 0
        with self._lock:
            for ip, rec in list(self._blocked.items()):
                ok_all = True
                for name in rec.get("rules", []):
                    ok, _ = self._run_netsh(["delete", "rule", f"name={name}"])
                    if ok:
                        removed += 1
                    else:
                        failed += 1
                        ok_all = False
                if ok_all:
                    self._blocked.pop(ip, None)
            self._save()
        return removed, failed, f"BORG rule removal: {removed} removed, {failed} failed."

    def blocked_ips(self) -> list[str]:
        with self._lock:
            return sorted(self._blocked)


class CopilotBridge:
    def __init__(self, endpoint: str = "http://localhost:11434/api/generate", model: str = "llama3"):
        self.endpoint, self.model = endpoint, model

    @staticmethod
    def build_prompt(result: dict, telemetry: dict) -> str:
        ww = telemetry.get("web_weather", {})
        oracle = result.get("oracle", {})
        return (
            "Analyze this System Overwatch snapshot and provide threat assessment, attribution, and remediation.\n"
            f"Status: {result['status']} | Regime: {result['regime']} | Risk: {result['score']:.3f}\n"
            f"Web Weather: Infocon={ww.get('infocon', 'PENDING')} | C2 Hits={ww.get('c2_hits') or 'None'}\n"
            f"Meta-Confidence: {oracle.get('meta_confidence', 1.0):.2f} | Action: {result['action']}\n"
        )


def _default_weights() -> dict[str, float]:
    return {"cpu": 0.17, "mem": 0.11, "conn": 0.17, "prov": 0.15, "integrity": 0.15, "bot_scan": 0.12, "threat_intel": 0.13}


@dataclass
class ContextualBanditWeights:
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
        self.threshold = _clamp(self.threshold, 0.10, 0.99, 0.72)
        self.exploration_c = _clamp(self.exploration_c, 0.0, 1.0, 0.22)
        for r in REGIMES:
            self.regime_weights.setdefault(r, _default_weights())
            self.regime_pulls.setdefault(r, {f: 1 for f in FEATURES})
            self._normalize_regime(r)

    def _normalize_regime(self, regime: str) -> None:
        w = self.regime_weights[regime]
        for f in FEATURES:
            w[f] = _clamp(w.get(f, 1.0 / len(FEATURES)), 0.03, 0.65, 1.0 / len(FEATURES))
        total = sum(w[f] for f in FEATURES)
        for f in FEATURES:
            w[f] /= total

    def get_weights(self, regime: str) -> dict[str, float]:
        return dict(self.regime_weights.get(regime, self.regime_weights["IDLE"]))

    def update_baselines(self, cpu: float, mem: float, conns: int) -> None:
        a = self.alpha
        self.cpu_baseline = (1.0 - a) * self.cpu_baseline + a * cpu
        self.mem_baseline = (1.0 - a) * self.mem_baseline + a * mem
        self.conn_baseline = (1.0 - a) * self.conn_baseline + a * conns
        self.total_cycles += 1

    def bandit_update(self, regime: str, arm: str, reward: float) -> None:
        if regime not in self.regime_weights or arm not in FEATURES:
            return
        self.regime_pulls[regime][arm] += 1
        total_pulls = max(1, sum(self.regime_pulls[regime].values()))
        ucb = self.exploration_c * math.sqrt(math.log(total_pulls + 1.0) / max(1, self.regime_pulls[regime][arm]))
        step = min(0.08, (0.025 + 0.03 * ucb) * (0.7 + 0.6 * self.meta_confidence))
        self.regime_weights[regime][arm] = _clamp(self.regime_weights[regime][arm] + step * _clamp(reward, -1.0, 1.0, 0.0), 0.03, 0.65, 1.0 / len(FEATURES))
        self._normalize_regime(regime)

    def save(self, markov_counts: dict | None = None) -> None:
        if markov_counts is not None:
            self.markov_counts = markov_counts
        tmp = STATE_FILE.with_suffix(".json.tmp")
        try:
            tmp.write_text(json.dumps({
                "alpha": self.alpha, "hw_alpha": self.hw_alpha, "hw_beta": self.hw_beta,
                "cpu_baseline": self.cpu_baseline, "mem_baseline": self.mem_baseline, "conn_baseline": self.conn_baseline,
                "threshold": self.threshold, "exploration_c": self.exploration_c, "total_cycles": self.total_cycles,
                "meta_confidence": self.meta_confidence, "regime_weights": self.regime_weights,
                "regime_pulls": self.regime_pulls, "markov_counts": self.markov_counts, "history": self.history[-150:],
            }, indent=2), encoding="utf-8")
            os.replace(tmp, STATE_FILE)
        except OSError:
            pass

    @classmethod
    def load(cls) -> "ContextualBanditWeights":
        try:
            data = json.loads(STATE_FILE.read_text(encoding="utf-8"))
            allowed = {"alpha", "hw_alpha", "hw_beta", "cpu_baseline", "mem_baseline", "conn_baseline", "threshold", "exploration_c", "total_cycles", "meta_confidence", "regime_weights", "regime_pulls", "markov_counts", "history"}
            return cls(**{k: v for k, v in data.items() if k in allowed})
        except (OSError, json.JSONDecodeError, TypeError, ValueError):
            return cls()


class ShadowTwinEngine:
    def __init__(self, weights: ContextualBanditWeights, updater: SafeSelfUpdater):
        self.weights, self.updater = weights, updater
        self.hw_cpu = HoltWintersFilter(weights.hw_alpha, weights.hw_beta, weights.cpu_baseline)
        self.hw_mem = HoltWintersFilter(weights.hw_alpha, weights.hw_beta, weights.mem_baseline)
        self.hw_conn = HoltWintersFilter(weights.hw_alpha, weights.hw_beta, weights.conn_baseline)
        self.markov = MarkovRegimeTracker(weights.markov_counts or None)
        self.causal_dna = CausalCounterfactualDNA()
        self.adv_twin = ChronoAdversarialTwin()
        self.harmonic = HarmonicEchoForecaster()
        self.oracle = ChronoResonanceOracle()
        self.auto_tune_enabled = True
        self.last_dominant, self.last_regime = "conn", self.markov.current_regime

    def evaluate(self, telemetry: dict) -> dict:
        cpu, mem, conns = float(telemetry["cpu"]), float(telemetry["mem"]), float(telemetry["ext_conns"])
        top_proc = telemetry["top_proc"]
        prov_risk = float(telemetry.get("prov_risk", 0.0))
        integrity = telemetry.get("integrity", {"integrity_risk": 0.0, "tampered": []})
        integ_risk = float(integrity.get("integrity_risk", 0.0))
        bot_scan = telemetry.get("bot_scan", {"bot_scan_risk": 0.0, "bot_count": 0})
        ti = telemetry.get("threat_intel", {"threat_intel_risk": 0.0, "top_class": "BENIGN", "p_escalate_30s": 0.0})
        ww = telemetry.get("web_weather", {"infocon": "PENDING", "kev_total": 0, "feodo_count": 0, "c2_hits": []})
        c2_hits = ww.get("c2_hits", [])

        self.hw_cpu.update(cpu)
        self.hw_mem.update(mem)
        self.hw_conn.update(conns)
        cpu_f = _clamp(self.hw_cpu.forecast(3), 0.0, 100.0, cpu)
        mem_f = _clamp(self.hw_mem.forecast(3), 0.0, 100.0, mem)

        devs = {
            "cpu": min(1.0, max(0.0, (cpu - self.weights.cpu_baseline) / max(10.0, 100.0 - self.weights.cpu_baseline))),
            "mem": min(1.0, max(0.0, (mem - self.weights.mem_baseline) / max(10.0, 100.0 - self.weights.mem_baseline))),
            "conn": min(1.0, max(0.0, (conns - self.weights.conn_baseline) / max(10.0, self.weights.conn_baseline * 2.0))),
            "prov": _clamp(prov_risk, 0.0, 1.0, 0.0),
            "integrity": _clamp(integ_risk, 0.0, 1.0, 0.0),
            "bot_scan": _clamp(float(bot_scan.get("bot_scan_risk", 0.0)), 0.0, 1.0, 0.0),
            "threat_intel": _clamp(float(ti.get("threat_intel_risk", 0.0)), 0.0, 1.0, 0.0),
        }
        active_w = self.weights.get_weights(self.markov.current_regime)
        contrib = {f: devs[f] * active_w[f] for f in FEATURES}
        dominant = max(contrib, key=contrib.get)
        raw_score = sum(contrib.values())

        markov_h = self.markov.transition_entropy()
        epistemic_mult = 1.0 + (0.28 * markov_h * max(prov_risk, integ_risk, float(ti.get("threat_intel_risk", 0.0))))
        harmonic = self.harmonic.update(raw_score)
        c2_boost = 0.25 if c2_hits else 0.0
        pre_oracle = min(1.0, raw_score * epistemic_mult + harmonic["echo_boost"] + c2_boost)
        oracle = self.oracle.update(devs, active_w, self.weights.threshold, pre_oracle)
        score = min(1.0, pre_oracle + oracle["kinetic_boost"])
        self.weights.meta_confidence = oracle["meta_confidence"]

        prev_r, new_r, p_trans = self.markov.update(score, cpu, mem)
        p_anom_3 = self.markov.anomaly_risk_horizon(3)
        causal = self.causal_dna.update(devs, dominant)
        adversarial = self.adv_twin.probe(devs, active_w, self.weights.threshold)

        hard_tamper = bool(integrity.get("tampered"))
        if hard_tamper or c2_hits or score >= self.weights.threshold:
            status = "ALERT"
            action = f"REVIEW / QUARANTINE PID {top_proc.get('pid')} ({top_proc.get('name')})"
        elif ti.get("p_escalate_30s", 0.0) >= 0.65 or (oracle["ttb_sec"] is not None and 0.0 < oracle["ttb_sec"] <= 15.0):
            status = "PRE-ALERT"
            action = f"PRE-EMPTIVE WATCH PID {top_proc.get('pid')} ({top_proc.get('name')})"
        else:
            status = "NOMINAL"
            action = "UPDATE_BASELINE"
            self.weights.update_baselines(cpu, mem, int(conns))

        trace = [
            f"[1. OBSERVE] CPU={cpu:.1f}% MEM={mem:.1f}% EXT={int(conns)} PROJ_CPU={cpu_f:.1f}% PROJ_MEM={mem_f:.1f}%",
            f"[3. REGIME] {prev_r} -> {new_r} (P={p_trans:.2f}) | Score={score:.3f} vs {self.weights.threshold:.2f} | Driver={dominant.upper()}",
            f"[10. TI/PORTS] Class={ti.get('top_class', 'BENIGN')} | Cloud443={ti.get('cloud_https_ratio', 0.0):.2f} | UnusualPortRisk={ti.get('unusual_port_risk', 0.0):.2f}",
            f"[11. CAUSAL DNA] {causal['dna_hash']} | BlindSpot={adversarial['worst_scenario']} ({adversarial['blind_spot_score']:.2f})",
            f"[17. GLOBAL WEB WEATHER] Infocon={ww.get('infocon', 'PENDING')} | KEVs={ww.get('kev_total', 0)} | FeodoC2={ww.get('feodo_count', 0)} | Hits={c2_hits or 'None'}",
        ]
        self.last_dominant, self.last_regime = dominant, new_r
        return {
            "timestamp": datetime.now().strftime("%H:%M:%S"),
            "status": status, "score": score, "forecast_score": pre_oracle,
            "regime": new_r, "p_anom": p_anom_3, "dominant": dominant,
            "action": action, "trace": trace, "top_proc": top_proc,
            "threat_intel": ti, "causal": causal, "adversarial": adversarial, "oracle": oracle,
        }


class OverwatchGUI:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title(f"System Overwatch // Sentinel Hyper + APEX + ATLAS v{APP_VERSION}")
        self.root.geometry("1540x960")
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
        self.auto_tune_var = tk.BooleanVar(value=True)
        self.geo_enabled_var = tk.BooleanVar(value=True)
        self.decoy_enabled = tk.BooleanVar(value=False)
        self.decoy_ports_var = tk.StringVar(value="2222,8080,8443")
        self.latest_telemetry: dict | None = None
        self.latest_result: dict | None = None
        self.country_records: dict[str, dict] = {}
        self.selected_country: str = "US"
        self.poly_to_code: dict[int, str] = {}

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
        style.configure("TNotebook", background="#0f141a", borderwidth=0)
        style.configure("TNotebook.Tab", background="#161b22", foreground="#c9d1d9", padding=[14, 6], font=("Consolas", 9, "bold"))
        style.map("TNotebook.Tab", background=[("selected", "#1f6feb")], foreground=[("selected", "white")])

        top = tk.Frame(self.root, bg="#0f141a", padx=10, pady=8)
        top.pack(fill=tk.X)
        tk.Label(top, text="SYSTEM OVERWATCH // SENTINEL HYPER + BORG + APEX + GLOBAL ATLAS", bg="#0f141a", fg="#e6edf3", font=("Consolas", 13, "bold")).pack(side=tk.LEFT)
        self.status_lbl = tk.Label(top, text=" STATUS: STARTING ", bg="#1f6feb", fg="white", font=("Consolas", 10, "bold"), padx=10, pady=4)
        self.status_lbl.pack(side=tk.RIGHT)

        metrics = tk.Frame(self.root, bg="#0f141a", padx=10)
        metrics.pack(fill=tk.X, pady=(0, 6))
        self.cpu_var = tk.StringVar(value="CPU: --")
        self.mem_var = tk.StringVar(value="MEM: --")
        self.conn_var = tk.StringVar(value="EXT: --")
        self.bots_var = tk.StringVar(value="BOTS: 0")
        self.web_var = tk.StringVar(value="WEB: SYNCING")
        self.score_var = tk.StringVar(value="RISK: --")
        self.borg_var = tk.StringVar(value=f"BORG: {len(self.borg_firewall.blocked_ips())}")
        for var in (self.cpu_var, self.mem_var, self.conn_var, self.bots_var, self.web_var, self.score_var, self.borg_var):
            card = tk.Frame(metrics, bg="#161b22", bd=1, relief=tk.SOLID, padx=6, pady=5)
            card.pack(side=tk.LEFT, expand=True, fill=tk.X, padx=2)
            tk.Label(card, textvariable=var, bg="#161b22", fg="#79c0ff", font=("Consolas", 9, "bold")).pack()

        self.notebook = ttk.Notebook(self.root)
        self.notebook.pack(fill=tk.BOTH, expand=True, padx=10, pady=(0, 10))
        self.tab_telemetry = ttk.Frame(self.notebook)
        self.tab_map = ttk.Frame(self.notebook)
        self.notebook.add(self.tab_telemetry, text="LIVE TELEMETRY")
        self.notebook.add(self.tab_map, text=f"GLOBAL MAP ({len(WORLD_REGIONS)} REGIONS)")

        self._build_telemetry_tab()
        self._build_map_tab()

    def _build_telemetry_tab(self) -> None:
        controls = tk.Frame(self.tab_telemetry, bg="#161b22", padx=8, pady=6)
        controls.pack(fill=tk.X, pady=(6, 6))
        tk.Checkbutton(controls, text="Auto-Tune", variable=self.auto_tune_var, command=self._toggle_autotune, bg="#161b22", fg="#a371f7", selectcolor="#0f141a", font=("Consolas", 8, "bold")).pack(side=tk.LEFT, padx=4)
        tk.Checkbutton(controls, text="GeoIP+ASN", variable=self.geo_enabled_var, command=self._toggle_geo, bg="#161b22", fg="#3fb950", selectcolor="#0f141a", font=("Consolas", 8, "bold")).pack(side=tk.LEFT, padx=4)
        tk.Checkbutton(controls, text="Decoys", variable=self.decoy_enabled, command=self._toggle_decoys, bg="#161b22", fg="#79c0ff", selectcolor="#0f141a", font=("Consolas", 8, "bold")).pack(side=tk.LEFT, padx=4)
        tk.Entry(controls, textvariable=self.decoy_ports_var, width=14, bg="#0d1117", fg="#a5d6ff", font=("Consolas", 8)).pack(side=tk.LEFT, padx=2)

        for label, cmd, col in (
            ("Reinforce (+)", lambda: self._feedback(1.0), "#238636"),
            ("False Pos (-)", lambda: self._feedback(-1.0), "#da3633"),
            ("Refresh Web", self._refresh_web_weather, "#0e8a16"),
            ("Sync/Update", self._sync_updates, "#388bfd"),
            ("Block IP", self._borg_block_ip_prompt, "#a40e26"),
            ("Undo BORG", self._borg_unblock_prompt, "#8957e5"),
            ("Copilot Brief", self._copilot_brief, "#0969da"),
            ("Flush DNS", self._flush_dns, "#30363d"),
        ):
            tk.Button(controls, text=label, command=cmd, bg=col, fg="white", font=("Consolas", 8, "bold"), relief=tk.FLAT, padx=6, pady=3).pack(side=tk.RIGHT, padx=2)

        paned = tk.PanedWindow(self.tab_telemetry, orient=tk.HORIZONTAL, bg="#0f141a", sashwidth=6)
        paned.pack(fill=tk.BOTH, expand=True)

        left = tk.Frame(paned, bg="#161b22")
        tk.Label(left, text="REFLECTIVE PIPELINE & AUDIT TRACE", bg="#21262d", fg="#c9d1d9", font=("Consolas", 9, "bold"), anchor="w", padx=8, pady=4).pack(fill=tk.X)
        self.trace_box = tk.Text(left, bg="#0d1117", fg="#c9d1d9", font=("Consolas", 9), wrap=tk.WORD, state=tk.DISABLED)
        self.trace_box.pack(fill=tk.BOTH, expand=True)
        paned.add(left, width=720)

        right = tk.Frame(paned, bg="#161b22")
        tk.Label(right, text="GLOBAL WEB WEATHER, PROCESSES, SOCKETS (COUNTRY + ASN/ORG)", bg="#21262d", fg="#c9d1d9", font=("Consolas", 9, "bold"), anchor="w", padx=8, pady=4).pack(fill=tk.X)
        self.proc_box = tk.Text(right, bg="#0d1117", fg="#a5d6ff", font=("Consolas", 9), wrap=tk.NONE, state=tk.DISABLED)
        self.proc_box.pack(fill=tk.BOTH, expand=True)
        paned.add(right, width=760)

    def _build_map_tab(self) -> None:
        header = tk.Frame(self.tab_map, bg="#161b22", padx=10, pady=8)
        header.pack(fill=tk.X, pady=(6, 6))
        tk.Label(
            header,
            text="GLOBAL COUNTRY THREAT ATLAS  |  RED: C2/BLOCKED   AMBER: UNTRUSTED/BOT   BLUE: ACTIVE   SLATE: QUIET",
            bg="#161b22", fg="#e6edf3", font=("Consolas", 9, "bold"),
        ).pack(side=tk.LEFT)
        tk.Button(header, text="Refresh Feeds", command=self._refresh_web_weather, bg="#0e8a16", fg="white", font=("Consolas", 8, "bold"), relief=tk.FLAT, padx=8, pady=3).pack(side=tk.RIGHT)

        split = tk.PanedWindow(self.tab_map, orient=tk.HORIZONTAL, bg="#0f141a", sashwidth=6)
        split.pack(fill=tk.BOTH, expand=True)

        map_frame = tk.Frame(split, bg="#0d1117")
        self.map_canvas = tk.Canvas(map_frame, bg="#090d14", highlightthickness=1, highlightbackground="#21262d")
        self.map_canvas.pack(fill=tk.BOTH, expand=True)
        self.map_canvas.bind("<Configure>", lambda _e: self._redraw_world_map())
        self.map_canvas.bind("<Button-1>", self._on_map_click)
        split.add(map_frame, width=960)

        side = tk.Frame(split, bg="#161b22")
        self.country_detail_lbl = tk.Label(
            side, text="Select a country on the map or table", bg="#21262d", fg="#79c0ff",
            font=("Consolas", 9, "bold"), justify=tk.LEFT, anchor="w", padx=8, pady=8, wraplength=480,
        )
        self.country_detail_lbl.pack(fill=tk.X)

        cols = ("country", "status", "conns", "problem")
        self.country_tree = ttk.Treeview(side, columns=cols, show="headings", height=24)
        self.country_tree.heading("country", text="Code")
        self.country_tree.heading("status", text="Status")
        self.country_tree.heading("conns", text="Conns")
        self.country_tree.heading("problem", text="Observed Problem / Org")
        self.country_tree.column("country", width=60, anchor="center")
        self.country_tree.column("status", width=108, anchor="center")
        self.country_tree.column("conns", width=55, anchor="center")
        self.country_tree.column("problem", width=290, anchor="w")
        self.country_tree.pack(fill=tk.BOTH, expand=True)
        self.country_tree.bind("<<TreeviewSelect>>", self._on_tree_select)
        split.add(side, width=520)

    def _lonlat_to_canvas(self, lon: float, lat: float, w: int, h: int) -> tuple[float, float]:
        return (lon + 180.0) / 360.0 * w, (90.0 - lat) / 180.0 * h

    @staticmethod
    def _status_color(status: str) -> str:
        return {"C2/BLOCKED": "#da3633", "UNTRUSTED/BOT": "#d29922", "ACTIVE": "#1f6feb", "QUIET": "#21262d"}.get(status, "#21262d")

    def _redraw_world_map(self) -> None:
        if not hasattr(self, "map_canvas"):
            return
        c = self.map_canvas
        c.delete("all")
        w, h = max(400, c.winfo_width()), max(260, c.winfo_height())
        self.poly_to_code.clear()
        for lon in range(-150, 181, 30):
            x, _ = self._lonlat_to_canvas(lon, 0, w, h)
            c.create_line(x, 0, x, h, fill="#161b22", dash=(2, 4))
        for lat in range(-60, 91, 30):
            _, y = self._lonlat_to_canvas(0, lat, w, h)
            c.create_line(0, y, w, y, fill="#161b22", dash=(2, 4))
        for reg in WORLD_REGIONS:
            code = reg["code"]
            rec = self.country_records.get(code, {"status": "QUIET", "conns": 0, "problem": "No active data / quiet"})
            coords = []
            for lon, lat in reg["poly"]:
                x, y = self._lonlat_to_canvas(lon, lat, w, h)
                coords.extend([x, y])
            item_id = c.create_polygon(coords, fill=self._status_color(rec["status"]), outline="#58a6ff" if code == self.selected_country else "#30363d", width=2.5 if code == self.selected_country else 1.0)
            self.poly_to_code[item_id] = code
            cx = sum(coords[0::2]) / (len(coords) / 2)
            cy = sum(coords[1::2]) / (len(coords) / 2)
            c.create_text(cx, cy, text=code, fill="#e6edf3", font=("Consolas", 7, "bold"))

    def _on_map_click(self, event: tk.Event) -> None:
        for item_id in reversed(self.map_canvas.find_overlapping(event.x - 2, event.y - 2, event.x + 2, event.y + 2)):
            if item_id in self.poly_to_code:
                self.selected_country = self.poly_to_code[item_id]
                self._refresh_country_panel()
                self._redraw_world_map()
                return

    def _on_tree_select(self, _event: tk.Event) -> None:
        sel = self.country_tree.selection()
        if sel:
            self.selected_country = self.country_tree.item(sel[0], "values")[0]
            self._refresh_country_panel()
            self._redraw_world_map()

    def _refresh_country_panel(self) -> None:
        rec = self.country_records.get(self.selected_country, {"name": self.selected_country, "status": "QUIET", "conns": 0, "problem": "No active data / quiet"})
        self.country_detail_lbl.configure(
            text=f"Selected: {rec.get('name', self.selected_country)} ({self.selected_country})  |  Status: {rec['status']}  |  Sockets/Hits: {rec['conns']}\nProblem: {rec['problem']}"
        )

    def _build_country_records(self, telemetry: dict) -> dict[str, dict]:
        records: dict[str, dict] = {reg["code"]: {"name": reg["name"], "status": "QUIET", "conns": 0, "problem": "No active data / quiet"} for reg in WORLD_REGIONS}
        ww = telemetry.get("web_weather", {})
        c2_set = set(ww.get("c2_hits", []))
        blocked_set = set(self.borg_firewall.blocked_ips())
        bot_set = set(telemetry.get("bot_scan", {}).get("bot_ips", []))

        def _bump(code: str, level: str, reason: str) -> None:
            if not code or code in ("LAN", "...", "UNK", "GEO-OFF"):
                return
            entry = records.setdefault(code, {"name": code, "status": "QUIET", "conns": 0, "problem": ""})
            entry["conns"] += 1
            rank = {"QUIET": 0, "ACTIVE": 1, "UNTRUSTED/BOT": 2, "C2/BLOCKED": 3}
            if rank.get(level, 0) > rank.get(entry["status"], 0):
                entry["status"] = level
            if reason and reason not in entry["problem"]:
                entry["problem"] = (entry["problem"] + "; " + reason).strip("; ")

        for conn_str in telemetry.get("conn_list", []):
            code = conn_str.split("[", 1)[1].split("]", 1)[0] if "[" in conn_str and "]" in conn_str else ""
            ip = conn_str.split(":", 1)[0]
            if ip in c2_set or ip in blocked_set:
                _bump(code, "C2/BLOCKED", f"Feodo C2 / BORG block ({ip})")
            elif ip in bot_set or "NON_OS_PATH" in conn_str or "SUSPICIOUS_PATH" in conn_str:
                _bump(code, "UNTRUSTED/BOT", f"Non-OS/Bot ({ip})")
            else:
                org = self.geo.lookup_info(ip).get("org") or "Active socket"
                _bump(code, "ACTIVE", org)

        for ev in telemetry.get("decoy", {}).get("recent_events", []):
            _bump(str(ev.get("country") or ""), "UNTRUSTED/BOT", f"Decoy probe :{ev.get('decoy_port')}")

        return records

    def _refresh_web_weather(self) -> None:
        self.web_weather.trigger_refresh(force=True)
        self._append_trace(["[WEB WEATHER] Manual refresh requested."])

    def _toggle_autotune(self) -> None:
        self.engine.auto_tune_enabled = bool(self.auto_tune_var.get())

    def _toggle_geo(self) -> None:
        self.geo.enabled = bool(self.geo_enabled_var.get())

    def _toggle_decoys(self) -> None:
        if self.decoy_enabled.get():
            ports = [int(p.strip()) for p in self.decoy_ports_var.get().split(",") if p.strip().isdigit() and 1024 <= int(p.strip()) <= 65535]
            self._append_trace([f"[DECOY] {self.honey_sensor.start(ports=ports or [2222, 8080, 8443])}"])
        else:
            self.honey_sensor.stop()

    def _sync_updates(self) -> None:
        threading.Thread(target=lambda: self.root.after(0, lambda: self._append_trace([f"[UPDATE] {self.updater.sync_all()}"])), daemon=True).start()

    def _borg_block_ip_prompt(self) -> None:
        ip_text = simpledialog.askstring("BORG Containment", "Enter public IP to block:", parent=self.root)
        if not ip_text:
            return
        try:
            ip = BorgFirewallController._validate_ip(ip_text)
        except ValueError as exc:
            messagebox.showerror("Invalid IP", str(exc), parent=self.root)
            return
        ok, msg = self.borg_firewall.block_ip(ip)
        self.borg_var.set(f"BORG: {len(self.borg_firewall.blocked_ips())}")
        self._append_trace([f"[BORG] {msg}"])

    def _borg_unblock_prompt(self) -> None:
        _, _, msg = self.borg_firewall.unblock_all()
        self.borg_var.set(f"BORG: {len(self.borg_firewall.blocked_ips())}")
        self._append_trace([f"[BORG] {msg}"])

    def _copilot_brief(self) -> None:
        if not self.latest_result or not self.latest_telemetry:
            return
        try:
            self.root.clipboard_clear()
            self.root.clipboard_append(self.copilot.build_prompt(self.latest_result, self.latest_telemetry))
            self._append_trace(["[COPILOT] Brief copied to clipboard."])
        except tk.TclError:
            pass

    def _feedback(self, reward: float) -> None:
        self.weights.bandit_update(self.engine.last_regime, self.engine.last_dominant, reward)
        self.weights.save(self.engine.markov.counts)

    def _flush_dns(self) -> None:
        cmd = ["ipconfig", "/flushdns"] if os.name == "nt" else ["resolvectl", "flush-caches"]
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=10, check=False)
        self._append_trace([f"[DNS] exit={res.returncode}"])

    def _append_trace(self, lines: list[str]) -> None:
        self.trace_box.configure(state=tk.NORMAL)
        for line in lines:
            self.trace_box.insert(tk.END, line + "\n")
        self.trace_box.see(tk.END)
        self.trace_box.configure(state=tk.DISABLED)

    def _collect_telemetry(self) -> dict:
        cpu = psutil.cpu_percent(interval=0.35)
        mem = psutil.virtual_memory().percent
        external, untrusted_ext, active_ips, untrusted_ips = [], [], [], []
        country_counts: Counter[str] = Counter()
        max_prov_risk = 0.0
        cloud_https_count = 0
        unusual_port_count = 0

        try:
            for conn in psutil.net_connections(kind="inet"):
                if conn.status != psutil.CONN_ESTABLISHED or not conn.raddr:
                    continue
                ip_text = conn.raddr.ip
                port = conn.raddr.port
                try:
                    addr = ipaddress.ip_address(ip_text)
                    if not (addr.is_private or addr.is_loopback or addr.is_link_local or addr.is_multicast or addr.is_unspecified):
                        info = self.geo.lookup_info(ip_text)
                        cc = info["cc"]
                        org_tag = f" | {info['org']}" if info.get("org") else ""
                        country_counts[cc] += 1
                        _, label, p_risk = self.prov_guard.inspect_pid(conn.pid)
                        is_cloud = self.geo.is_known_cloud(ip_text)
                        if port in STANDARD_WEB_PORTS and is_cloud:
                            cloud_https_count += 1
                        elif port not in STANDARD_WEB_PORTS and label not in ("OS_TRUSTED", "USER_APP_TRUSTED"):
                            unusual_port_count += 1
                        entry = f"{ip_text}:{port} [{cc}]{org_tag} (PID {conn.pid}, {label})"
                        external.append(entry)
                        active_ips.append(ip_text)
                        if label not in ("OS_TRUSTED", "USER_APP_TRUSTED"):
                            untrusted_ext.append(entry)
                            untrusted_ips.append(ip_text)
                            max_prov_risk = max(max_prov_risk, p_risk)
                except ValueError:
                    continue
        except (psutil.AccessDenied, psutil.Error, OSError):
            pass

        # Filter out PID 0 (System Idle Process) so idle ticks never trigger false surges
        procs = []
        for proc in psutil.process_iter(["pid", "name", "cpu_percent", "memory_percent"]):
            try:
                if proc.info.get("pid") == 0:
                    continue
                procs.append(proc.info)
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                continue
        procs.sort(key=lambda item: (item.get("cpu_percent") or 0.0) + (item.get("memory_percent") or 0.0), reverse=True)

        total_ext = max(1, len(external))
        cloud_https_ratio = cloud_https_count / total_ext
        unusual_port_risk = min(1.0, unusual_port_count * 0.35)

        integrity = self.canary_guard.check()
        decoy = self.honey_sensor.pop_summary(window_sec=30.0)
        for ev in decoy.get("recent_events", []):
            ev["country"] = self.geo.lookup(str(ev.get("src_ip") or ""))
        sig_scan = self.sig_scanner.scan_events(decoy.get("recent_events", []))
        bot_scan = self.bot_scanner.update(len(external), active_ips, untrusted_ips, decoy, sig_scan.get("bot_ips", []))
        ti = self.ti_forecaster.update(bot_scan, sig_scan, decoy, max_prov_risk, unusual_port_risk, cloud_https_ratio)
        ww = self.web_weather.snapshot(active_ips)
        return {
            "cpu": cpu, "mem": mem, "ext_conns": len(external), "conn_list": external[:35],
            "untrusted_ext_conns": untrusted_ext[:20], "prov_risk": max_prov_risk,
            "integrity": integrity, "decoy": decoy, "bot_scan": bot_scan,
            "top_countries": country_counts.most_common(6), "threat_intel": ti,
            "web_weather": ww, "top_procs": procs[:15],
            "top_proc": procs[0] if procs else {"pid": -1, "name": "none"},
        }

    def _start_monitor_thread(self) -> None:
        self.monitor_thread = threading.Thread(target=self._monitor_loop, name="OverwatchMonitor", daemon=True)
        self.monitor_thread.start()

    def _monitor_loop(self) -> None:
        while self.running.is_set():
            try:
                telemetry = self._collect_telemetry()
                result = self.engine.evaluate(telemetry)
                try:
                    self.results.put_nowait((telemetry, result))
                except queue.Full:
                    pass
            except Exception as exc:
                _log_standalone(f"Monitor error: {exc}")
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
            self.latest_telemetry, self.latest_result = latest
            self._refresh_ui(*latest)
        self.root.after(150, self._drain_results)

    def _refresh_ui(self, telemetry: dict, result: dict) -> None:
        ww = telemetry.get("web_weather", {})
        c2_hits = ww.get("c2_hits", [])
        self.cpu_var.set(f"CPU: {telemetry['cpu']:.1f}%")
        self.mem_var.set(f"MEM: {telemetry['mem']:.1f}%")
        self.conn_var.set(f"EXT: {telemetry['ext_conns']}")
        self.bots_var.set(f"BOTS: {telemetry.get('bot_scan', {}).get('bot_count', 0)}")
        self.web_var.set(f"WEB: {ww.get('infocon', 'SYNC')}{' !C2' if c2_hits else ''}")
        self.score_var.set(f"RISK: {result['score']:.3f}")
        self.borg_var.set(f"BORG: {len(self.borg_firewall.blocked_ips())}")

        if result["status"] == "ALERT":
            self.status_lbl.configure(text=" STATUS: ANOMALY ALERT ", bg="#da3633")
        elif result["status"] == "PRE-ALERT":
            self.status_lbl.configure(text=" STATUS: PRE-EMPTIVE WATCH ", bg="#d29922")
        else:
            self.status_lbl.configure(text=" STATUS: NOMINAL ", bg="#238636")

        self._append_trace([f"--- {result['timestamp']} ({result['status']} | {result['regime']}) ---"] + result["trace"])

        self.proc_box.configure(state=tk.NORMAL)
        self.proc_box.delete("1.0", tk.END)
        self.proc_box.insert(tk.END, f"=== GLOBAL WEB WEATHER ({ww.get('infocon', 'PENDING')}) ===\n {ww.get('status_msg', '')}\n")
        if c2_hits:
            self.proc_box.insert(tk.END, f" !! C2 HITS: {', '.join(c2_hits)}\n")
        self.proc_box.insert(tk.END, "\n=== TOP PROCESSES (PID 0 FILTERED) ===\n")
        for p in telemetry["top_procs"][:8]:
            self.proc_box.insert(tk.END, f" PID {p.get('pid'):<6} CPU {p.get('cpu_percent') or 0:>5.1f}%  {p.get('name')}\n")
        self.proc_box.insert(tk.END, "\n=== EXTERNAL SOCKETS (COUNTRY + ASN/ORG) ===\n")
        for s in telemetry["conn_list"]:
            self.proc_box.insert(tk.END, f" -> {s}\n")
        self.proc_box.configure(state=tk.DISABLED)

        self.country_records = self._build_country_records(telemetry)
        self.country_tree.delete(*self.country_tree.get_children())
        ordered = sorted(
            self.country_records.items(),
            key=lambda kv: ({"C2/BLOCKED": 3, "UNTRUSTED/BOT": 2, "ACTIVE": 1, "QUIET": 0}.get(kv[1]["status"], 0), kv[1]["conns"]),
            reverse=True,
        )
        for code, rec in ordered:
            self.country_tree.insert("", tk.END, values=(code, rec["status"], rec["conns"], rec["problem"]))
        self._refresh_country_panel()
        self._redraw_world_map()

    def on_close(self) -> None:
        self.running.clear()
        self.honey_sensor.stop()
        self.weights.save(self.engine.markov.counts)
        self.root.destroy()


def main() -> None:
    root = tk.Tk()
    app = OverwatchGUI(root)
    root.protocol("WM_DELETE_WINDOW", app.on_close)
    root.mainloop()


if __name__ == "__main__":
    main()