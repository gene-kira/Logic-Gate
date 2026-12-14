from collections import deque
import ctypes
import ipaddress
import json
import os
import platform
import random
import re
import shutil
import subprocess
import sys
import threading
import time
import tkinter as tk
from tkinter import messagebox, scrolledtext, ttk

try:
    from openai import OpenAI
except ImportError:
    OpenAI = None

try:
    import psutil
except ImportError:
    psutil = None

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
STATE_FILE = os.path.join(BASE_DIR, "rotator_state.json")
WEIGHTS_FILE = os.path.join(BASE_DIR, "learning_weights.json")
AUDIT_LOG_FILE = os.path.join(BASE_DIR, "rotation_audit.jsonl")
BASELINE_IP_FILE = os.path.join(BASE_DIR, "daily_ip_baseline.json")
SUSPICIOUS_IP_FILE = os.path.join(BASE_DIR, "suspicious_ips.json")
BLOCKED_IP_FILE = os.path.join(BASE_DIR, "blocked_ips.json")


def ensure_admin(elevated_flag: str = "--codex-elevated") -> None:
    """On Windows, relaunch with Administrator privileges once if not already elevated."""
    if platform.system() != "Windows":
        return

    args = sys.argv[1:]
    already_tried = elevated_flag in args

    try:
        if not ctypes.windll.shell32.IsUserAnAdmin():
            if already_tried:
                print("[Codex Sentinel] Elevation attempted, but process is not running as Administrator.")
                sys.exit(1)

            script = os.path.abspath(sys.argv[0])
            forwarded = [f'"{a}"' for a in args if a != elevated_flag]
            params = " ".join([f'"{script}"', *forwarded, elevated_flag])

            rc = ctypes.windll.shell32.ShellExecuteW(
                None,
                "runas",
                sys.executable,
                params,
                BASE_DIR,
                1,
            )
            if rc <= 32:
                print(f"[Codex Sentinel] Elevation declined or failed (code {rc}).")
                sys.exit(1)
            sys.exit(0)
    except Exception as exc:
        print(f"[Codex Sentinel] Elevation failed: {exc}")
        sys.exit(1)


def generate_valid_mac() -> str:
    """Generate a random locally administered unicast MAC address."""
    first_octet = (random.randint(0x00, 0xFF) & 0xFC) | 0x02
    octets = [first_octet] + [random.randint(0x00, 0xFF) for _ in range(5)]
    return ":".join(f"{b:02X}" for b in octets)


def normalize_mac(mac: str) -> str:
    cleaned = re.sub(r"[^0-9A-Fa-f]", "", mac).upper()
    if len(cleaned) != 12:
        raise ValueError("MAC address must contain 12 hexadecimal characters.")
    return ":".join(cleaned[i : i + 2] for i in range(0, 12, 2))


def is_valid_unicast_mac(mac: str) -> bool:
    try:
        norm = normalize_mac(mac)
        first_byte = int(norm.split(":")[0], 16)
        return (first_byte & 0x01) == 0
    except ValueError:
        return False


def get_current_mac(interface: str) -> str:
    """Best-effort lookup of current MAC address for an interface."""
    system = platform.system()
    try:
        if system == "Linux":
            path = f"/sys/class/net/{interface}/address"
            if os.path.exists(path):
                with open(path, "r", encoding="utf-8") as f:
                    return f.read().strip().upper()
        elif system == "Darwin":
            out = subprocess.check_output(["ifconfig", interface], text=True, stderr=subprocess.DEVNULL, timeout=4)
            match = re.search(r"ether\s+([0-9a-fA-F:]{17})", out)
            if match:
                return match.group(1).upper()
        elif system == "Windows":
            ps = subprocess.check_output(
                [
                    "powershell",
                    "-NoProfile",
                    "-Command",
                    f"(Get-NetAdapter -Name '{interface}' -ErrorAction SilentlyContinue).MacAddress",
                ],
                text=True,
                stderr=subprocess.DEVNULL,
                timeout=6,
            ).strip()
            if ps:
                return normalize_mac(ps)
    except Exception:
        pass
    return "Unknown"


def get_permanent_mac(interface: str) -> str | None:
    """Best-effort lookup of hardware/permanent MAC address when available."""
    system = platform.system()
    try:
        if system == "Linux":
            if shutil.which("ethtool"):
                out = subprocess.check_output(
                    ["ethtool", "-P", interface], text=True, stderr=subprocess.DEVNULL, timeout=4
                )
                m = re.search(r"Permanent address:\s*([0-9a-fA-F:]{17})", out)
                if m:
                    return m.group(1).upper()
        elif system == "Windows":
            ps = subprocess.check_output(
                [
                    "powershell",
                    "-NoProfile",
                    "-Command",
                    f"(Get-NetAdapter -Name '{interface}' -ErrorAction SilentlyContinue).PermanentMacAddress",
                ],
                text=True,
                stderr=subprocess.DEVNULL,
                timeout=6,
            ).strip()
            if ps:
                return normalize_mac(ps)
    except Exception:
        pass
    return None


def get_wifi_ssid(interface: str) -> str | None:
    """Best-effort lookup of connected Wi-Fi SSID."""
    system = platform.system()
    try:
        if system == "Linux":
            if shutil.which("iwgetid"):
                out = subprocess.check_output(
                    ["iwgetid", interface, "-r"], text=True, stderr=subprocess.DEVNULL, timeout=3
                ).strip()
                if out:
                    return out
            if shutil.which("nmcli"):
                out = subprocess.check_output(
                    ["nmcli", "-t", "-f", "ACTIVE,SSID", "dev", "wifi"],
                    text=True,
                    stderr=subprocess.DEVNULL,
                    timeout=4,
                )
                for line in out.splitlines():
                    if line.startswith("yes:"):
                        return line.split(":", 1)[1].strip() or None
        elif system == "Darwin":
            out = subprocess.check_output(
                ["networksetup", "-getairportnetwork", interface], text=True, stderr=subprocess.DEVNULL, timeout=4
            ).strip()
            if "Current Wi-Fi Network:" in out:
                return out.split(":", 1)[1].strip() or None
        elif system == "Windows":
            out = subprocess.check_output(
                ["netsh", "wlan", "show", "interfaces"], text=True, stderr=subprocess.DEVNULL, timeout=5
            )
            for line in out.splitlines():
                if re.match(r"^\s*SSID\s*:", line):
                    val = line.split(":", 1)[1].strip()
                    if val:
                        return val
    except Exception:
        pass
    return None


def _linux_is_usb_device(iface: str) -> bool:
    """Check sysfs device path/modalias/uevent on Linux to detect USB Ethernet or USB Wi-Fi."""
    dev_link = f"/sys/class/net/{iface}/device"
    if not os.path.exists(dev_link):
        return False
    try:
        real_dev = os.path.realpath(dev_link)
        if "/usb" in real_dev:
            return True
        for rel in ("uevent", "modalias"):
            p = os.path.join(real_dev, rel)
            if os.path.exists(p):
                txt = open(p, "r", encoding="utf-8", errors="ignore").read().lower()
                if "usb" in txt or "driver=usb" in txt:
                    return True
    except Exception:
        pass
    return False


def list_all_interfaces_with_macs() -> list[dict]:
    """Return all detected interfaces with name, is_wifi, is_usb, kind, mac, and status."""
    system = platform.system()
    entries: list[dict] = []

    if system == "Linux":
        net_dir = "/sys/class/net"
        if os.path.isdir(net_dir):
            for iface in sorted(os.listdir(net_dir)):
                if iface == "lo":
                    continue
                is_wifi = os.path.isdir(os.path.join(net_dir, iface, "wireless")) or iface.startswith("wl")
                is_usb = _linux_is_usb_device(iface)
                if is_wifi:
                    kind = "USB Wi-Fi" if is_usb else "Wi-Fi"
                else:
                    kind = "USB Ethernet" if is_usb else "Ethernet"
                operstate = "unknown"
                op_path = os.path.join(net_dir, iface, "operstate")
                if os.path.exists(op_path):
                    try:
                        operstate = open(op_path, "r", encoding="utf-8").read().strip()
                    except Exception:
                        pass
                entries.append(
                    {
                        "name": iface,
                        "is_wifi": is_wifi,
                        "is_usb": is_usb,
                        "kind": kind,
                        "mac": get_current_mac(iface),
                        "status": operstate,
                    }
                )

    elif system == "Darwin":
        try:
            out = subprocess.check_output(
                ["networksetup", "-listallhardwareports"], text=True, stderr=subprocess.DEVNULL, timeout=5
            )
            current_port = ""
            for line in out.splitlines():
                if line.startswith("Hardware Port:"):
                    current_port = line.split(":", 1)[1].strip()
                elif line.startswith("Device:"):
                    dev = line.split(":", 1)[1].strip()
                    low = current_port.lower()
                    is_wifi = ("wi-fi" in low) or ("airport" in low) or dev == "en0"
                    is_usb = "usb" in low
                    if is_wifi:
                        kind = "USB Wi-Fi" if is_usb else "Wi-Fi"
                    elif is_usb:
                        kind = "USB Ethernet"
                    elif "ethernet" in low or "lan" in low:
                        kind = "Ethernet"
                    else:
                        kind = current_port or "Other"
                    entries.append(
                        {
                            "name": dev,
                            "is_wifi": is_wifi,
                            "is_usb": is_usb,
                            "kind": kind,
                            "mac": get_current_mac(dev),
                            "status": "detected",
                        }
                    )
        except Exception:
            pass

    elif system == "Windows":
        try:
            ps = subprocess.check_output(
                [
                    "powershell",
                    "-NoProfile",
                    "-Command",
                    "Get-NetAdapter | ForEach-Object { \"$($_.Name)|$($_.Status)|$($_.MacAddress)|$($_.InterfaceDescription)|$($_.MediaType)|$($_.PnPDeviceID)\" }",
                ],
                text=True,
                stderr=subprocess.DEVNULL,
                timeout=7,
            )
            for line in ps.splitlines():
                parts = line.strip().split("|")
                if len(parts) >= 3 and parts[0]:
                    name = parts[0].strip()
                    status = parts[1].strip()
                    raw_mac = parts[2].strip()
                    desc_media = " ".join(parts[3:5]).lower()
                    pnp = parts[5].strip().upper() if len(parts) > 5 else ""
                    is_wifi = ("wi-fi" in desc_media) or ("wireless" in desc_media) or ("802.11" in desc_media)
                    is_usb = pnp.startswith("USB\\") or ("usb" in desc_media)
                    if is_wifi:
                        kind = "USB Wi-Fi" if is_usb else "Wi-Fi"
                    elif is_usb:
                        kind = "USB Ethernet"
                    elif "ethernet" in desc_media or "802.3" in desc_media:
                        kind = "Ethernet"
                    else:
                        kind = "Adapter"
                    mac = normalize_mac(raw_mac) if raw_mac else get_current_mac(name)
                    entries.append(
                        {
                            "name": name,
                            "is_wifi": is_wifi,
                            "is_usb": is_usb,
                            "kind": kind,
                            "mac": mac,
                            "status": status or "unknown",
                        }
                    )
        except Exception:
            pass

    if not entries:
        entries = [
            {"name": "eth0", "is_wifi": False, "is_usb": False, "kind": "Ethernet", "mac": get_current_mac("eth0"), "status": "fallback"},
            {"name": "wlan0", "is_wifi": True, "is_usb": False, "kind": "Wi-Fi", "mac": get_current_mac("wlan0"), "status": "fallback"},
        ]
    return entries


def describe_connection_target(interface: str, is_wifi: bool, status: str = "") -> str:
    """Describe what the interface is connected to (SSID/gateway/link status)."""
    gw_ip, gw_mac = get_gateway_and_mac(interface)
    parts: list[str] = []
    if is_wifi:
        ssid = get_wifi_ssid(interface)
        if ssid:
            parts.append(f"SSID: {ssid}")
    if gw_ip:
        parts.append(f"GW {gw_ip}" + (f" ({gw_mac})" if gw_mac else ""))
    if not parts:
        st_low = status.lower()
        if st_low in ("up", "connected"):
            parts.append("Link up (no default gateway)")
        elif st_low in ("down", "disconnected", "dormant", "not present"):
            parts.append(f"Disconnected ({status})")
        else:
            parts.append(status or "Not connected")
    return " | ".join(parts)


def parse_allowlist(raw_text: str) -> tuple[set[str], list[ipaddress._BaseNetwork]]:
    """Parse comma/newline/space separated IPs or CIDRs into exact IP strings and networks."""
    exact_ips: set[str] = set()
    networks: list[ipaddress._BaseNetwork] = []
    tokens = re.split(r"[\s,;]+", raw_text.strip())
    for tok in tokens:
        t = tok.strip()
        if not t:
            continue
        if "/" in t:
            try:
                networks.append(ipaddress.ip_network(t, strict=False))
                continue
            except ValueError:
                pass
        clean = t.split("%", 1)[0].strip("[]")
        try:
            exact_ips.add(str(ipaddress.ip_address(clean)))
        except ValueError:
            pass
    return exact_ips, networks


def _is_foreign_ip(
    ip_str: str,
    allow_ips: set[str] | None = None,
    allow_nets: list[ipaddress._BaseNetwork] | None = None,
) -> bool:
    """Return True if ip_str is a non-loopback, non-private, non-link-local, non-multicast, non-allowlisted address."""
    if not ip_str:
        return False
    clean_ip = ip_str.split("%", 1)[0].strip("[]")
    try:
        addr = ipaddress.ip_address(clean_ip)
    except ValueError:
        return False
    if addr.is_loopback or addr.is_private or addr.is_link_local or addr.is_multicast or addr.is_reserved or addr.is_unspecified:
        return False
    if allow_ips and str(addr) in allow_ips:
        return False
    if allow_nets:
        for net in allow_nets:
            if addr.version == net.version and addr in net:
                return False
    return True


def collect_foreign_ips(
    allow_ips: set[str] | None = None,
    allow_nets: list[ipaddress._BaseNetwork] | None = None,
) -> tuple[int, list[str]]:
    """Return (total_foreign_sockets, unique_foreign_ips) across active inet sockets."""
    unique_ips: set[str] = set()
    total_foreign = 0

    if psutil is not None:
        try:
            for conn in psutil.net_connections(kind="inet"):
                raddr = getattr(conn, "raddr", None)
                if not raddr:
                    continue
                ip = raddr.ip if hasattr(raddr, "ip") else (raddr[0] if len(raddr) > 0 else "")
                if _is_foreign_ip(ip, allow_ips, allow_nets):
                    total_foreign += 1
                    unique_ips.add(ip)
            return total_foreign, sorted(unique_ips)
        except Exception:
            pass

    if platform.system() == "Linux":
        for path in ("/proc/net/tcp", "/proc/net/tcp6"):
            if not os.path.exists(path):
                continue
            try:
                with open(path, "r", encoding="utf-8") as f:
                    lines = f.readlines()[1:]
                for line in lines:
                    cols = line.split()
                    if len(cols) < 4:
                        continue
                    rem_hex = cols[2].split(":", 1)[0]
                    try:
                        if len(rem_hex) == 8:
                            raw = bytes.fromhex(rem_hex)[::-1]
                            ip = str(ipaddress.IPv4Address(raw))
                        elif len(rem_hex) == 32:
                            chunks = [bytes.fromhex(rem_hex[i : i + 8])[::-1] for i in range(0, 32, 8)]
                            ip = str(ipaddress.IPv6Address(b"".join(chunks)))
                        else:
                            continue
                        if _is_foreign_ip(ip, allow_ips, allow_nets):
                            total_foreign += 1
                            unique_ips.add(ip)
                    except Exception:
                        continue
            except Exception:
                pass

    return total_foreign, sorted(unique_ips)


def block_ip_on_os(ip_str: str) -> str:
    """Best-effort OS firewall block for a suspicious IP."""
    clean_ip = ip_str.split("%", 1)[0].strip("[]")
    try:
        ipaddress.ip_address(clean_ip)
    except ValueError:
        return "invalid IP"

    system = platform.system()
    rule_name = f"MacRotatorBlock_{clean_ip.replace(':', '_')}"
    try:
        if system == "Windows":
            cmd = [
                "netsh",
                "advfirewall",
                "firewall",
                "add",
                "rule",
                f"name={rule_name}",
                "dir=in",
                "action=block",
                f"remoteip={clean_ip}",
            ]
            res = subprocess.run(cmd, capture_output=True, text=True, check=False, timeout=8)
            subprocess.run(
                [
                    "netsh",
                    "advfirewall",
                    "firewall",
                    "add",
                    "rule",
                    f"name={rule_name}_OUT",
                    "dir=out",
                    "action=block",
                    f"remoteip={clean_ip}",
                ],
                capture_output=True,
                text=True,
                check=False,
                timeout=8,
            )
            return "netsh rule added" if res.returncode == 0 else f"netsh note: {res.stderr.strip() or res.stdout.strip()}"

        elif system == "Linux":
            if shutil.which("iptables"):
                res = subprocess.run(
                    ["iptables", "-C", "INPUT", "-s", clean_ip, "-j", "DROP"],
                    capture_output=True,
                    text=True,
                    check=False,
                    timeout=5,
                )
                if res.returncode != 0:
                    add_r = subprocess.run(
                        ["iptables", "-A", "INPUT", "-s", clean_ip, "-j", "DROP"],
                        capture_output=True,
                        text=True,
                        check=False,
                        timeout=5,
                    )
                    subprocess.run(
                        ["iptables", "-A", "OUTPUT", "-d", clean_ip, "-j", "DROP"],
                        capture_output=True,
                        text=True,
                        check=False,
                        timeout=5,
                    )
                    return "iptables DROP added" if add_r.returncode == 0 else "iptables restricted"
                return "iptables rule exists"
            return "no iptables found"

        elif system == "Darwin":
            return "recorded in blocked_ips.json (macOS pf requires anchor config)"
    except Exception as exc:
        return f"firewall error: {exc}"
    return "recorded in blocked_ips.json"


class BaselineAndSuspiciousIPManager:
    """
    Maintains:
    1) Daily normal IP baseline (IPs seen repeatedly across days/hits are considered normal).
    2) Suspicious IP queue with Keep (trust into baseline) / Override (block now) / 2-3 day auto-action.
    """

    def __init__(
        self,
        baseline_path: str = BASELINE_IP_FILE,
        suspicious_path: str = SUSPICIOUS_IP_FILE,
        blocked_path: str = BLOCKED_IP_FILE,
    ):
        self.baseline_path = baseline_path
        self.suspicious_path = suspicious_path
        self.blocked_path = blocked_path
        self.baseline: dict[str, dict] = {}
        self.suspicious: dict[str, dict] = {}
        self.blocked: dict[str, dict] = {}
        self.load()

    def load(self) -> None:
        for attr, path in (
            ("baseline", self.baseline_path),
            ("suspicious", self.suspicious_path),
            ("blocked", self.blocked_path),
        ):
            if os.path.exists(path):
                try:
                    with open(path, "r", encoding="utf-8") as f:
                        data = json.load(f)
                    if isinstance(data, dict):
                        setattr(self, attr, data)
                except Exception:
                    pass

    def save(self) -> None:
        for data, path in (
            (self.baseline, self.baseline_path),
            (self.suspicious, self.suspicious_path),
            (self.blocked, self.blocked_path),
        ):
            try:
                with open(path, "w", encoding="utf-8") as f:
                    json.dump(data, f, indent=2)
            except Exception:
                pass

    def is_normal_baseline_ip(self, ip: str, min_days: int = 1, min_hits: int = 3) -> bool:
        rec = self.baseline.get(ip)
        if not rec:
            return False
        if rec.get("pinned", False):
            return True
        days_seen = len(rec.get("days", []))
        hits = int(rec.get("hits", 0))
        return days_seen >= min_days and hits >= min_hits

    def observe_active_ips(
        self,
        unique_foreign_ips: list[str],
        min_baseline_days: int = 1,
        min_baseline_hits: int = 3,
        high_activity_mode: bool = False,
        now_ts: float | None = None,
    ) -> list[str]:
        now = now_ts if now_ts is not None else time.time()
        day_str = time.strftime("%Y-%m-%d", time.localtime(now))
        newly_flagged: list[str] = []

        for ip in unique_foreign_ips:
            if ip in self.blocked:
                continue

            if ip in self.suspicious and self.suspicious[ip].get("status") == "pending":
                self.suspicious[ip]["last_seen"] = now
                self.suspicious[ip]["seen_count"] = int(self.suspicious[ip].get("seen_count", 1)) + 1
                continue

            rec = self.baseline.get(ip)
            if rec is None:
                self.baseline[ip] = {
                    "first_seen": now,
                    "last_seen": now,
                    "hits": 1,
                    "days": [day_str],
                    "pinned": False,
                }
                if high_activity_mode:
                    self.suspicious[ip] = {
                        "ip": ip,
                        "flagged_at": now,
                        "last_seen": now,
                        "seen_count": 1,
                        "reason": "Unfamiliar IP during elevated/anomalous network activity",
                        "status": "pending",
                    }
                    newly_flagged.append(ip)
            else:
                rec["hits"] = int(rec.get("hits", 0)) + 1
                rec["last_seen"] = now
                days = list(dict.fromkeys(rec.get("days", []) + [day_str]))
                rec["days"] = days
                if not self.is_normal_baseline_ip(ip, min_days=min_days, min_hits=min_hits):
                    if rec["hits"] >= min_baseline_hits or high_activity_mode:
                        self.suspicious[ip] = {
                            "ip": ip,
                            "flagged_at": now,
                            "last_seen": now,
                            "seen_count": rec["hits"],
                            "reason": "Non-baseline foreign IP (awaiting user Keep or Override)",
                            "status": "pending",
                        }
                        newly_flagged.append(ip)

        self.save()
        return newly_flagged

    def keep_ip(self, ip: str) -> None:
        now = time.time()
        day_str = time.strftime("%Y-%m-%d", time.localtime(now))
        rec = self.baseline.get(ip, {"first_seen": now, "hits": 1, "days": [day_str]})
        rec["last_seen"] = now
        rec["hits"] = max(int(rec.get("hits", 1)), 5)
        rec["days"] = list(dict.fromkeys(rec.get("days", []) + [day_str]))
        rec["pinned"] = True
        self.baseline[ip] = rec
        if ip in self.suspicious:
            self.suspicious[ip]["status"] = "kept"
            self.suspicious[ip]["resolved_at"] = now
        self.blocked.pop(ip, None)
        self.save()

    def block_ip(self, ip: str, reason: str, auto_enforced: bool = False) -> str:
        now = time.time()
        fw_status = block_ip_on_os(ip)
        self.blocked[ip] = {
            "ip": ip,
            "blocked_at": now,
            "reason": reason,
            "auto_enforced": auto_enforced,
            "firewall": fw_status,
        }
        if ip in self.suspicious:
            self.suspicious[ip]["status"] = "blocked_auto" if auto_enforced else "blocked_override"
            self.suspicious[ip]["resolved_at"] = now
        self.save()
        return fw_status

    def get_expired_unreviewed_ips(self, unreviewed_hours: float, now_ts: float | None = None) -> list[dict]:
        now = now_ts if now_ts is not None else time.time()
        cutoff_sec = max(1.0, unreviewed_hours) * 3600.0
        expired: list[dict] = []
        for ip, info in self.suspicious.items():
            if info.get("status") != "pending":
                continue
            flagged_at = float(info.get("flagged_at", now))
            if (now - flagged_at) >= cutoff_sec:
                expired.append(dict(info))
        return expired


def get_gateway_and_mac(interface: str) -> tuple[str | None, str | None]:
    """Return (gateway_ip, gateway_mac) if detectable."""
    system = platform.system()
    gw_ip: str | None = None
    gw_mac: str | None = None

    try:
        if system == "Linux":
            out = subprocess.check_output(["ip", "route", "show", "default"], text=True, stderr=subprocess.DEVNULL, timeout=4)
            for line in out.splitlines():
                if f"dev {interface}" in line or "default via" in line:
                    m = re.search(r"default\s+via\s+([0-9.]+)", line)
                    if m:
                        gw_ip = m.group(1)
                        break
            if gw_ip:
                neigh = subprocess.check_output(["ip", "neigh", "show", gw_ip], text=True, stderr=subprocess.DEVNULL, timeout=4)
                mm = re.search(r"lladdr\s+([0-9a-fA-F:]{17})", neigh)
                if mm:
                    gw_mac = mm.group(1).upper()

        elif system == "Darwin":
            out = subprocess.check_output(["route", "-n", "get", "default"], text=True, stderr=subprocess.DEVNULL, timeout=4)
            m = re.search(r"gateway:\s+([0-9.]+)", out)
            if m:
                gw_ip = m.group(1)
                arp_out = subprocess.check_output(["arp", "-n", gw_ip], text=True, stderr=subprocess.DEVNULL, timeout=4)
                mm = re.search(r"\(([0-9.]+)\)\s+at\s+([0-9a-fA-F:]+)", arp_out)
                if mm:
                    gw_mac = normalize_mac(mm.group(2))

        elif system == "Windows":
            ps = subprocess.check_output(
                [
                    "powershell",
                    "-NoProfile",
                    "-Command",
                    f"(Get-NetRoute -InterfaceAlias '{interface}' -DestinationPrefix '0.0.0.0/0' -ErrorAction SilentlyContinue | Select-Object -First 1).NextHop",
                ],
                text=True,
                stderr=subprocess.DEVNULL,
                timeout=6,
            ).strip()
            if ps:
                gw_ip = ps
                arp_out = subprocess.check_output(["arp", "-a"], text=True, stderr=subprocess.DEVNULL, timeout=5)
                for line in arp_out.splitlines():
                    if gw_ip in line:
                        mm = re.search(r"([0-9a-fA-F]{2}(?:-[0-9a-fA-F]{2}){5})", line)
                        if mm:
                            gw_mac = normalize_mac(mm.group(1))
                            break
    except Exception:
        pass

    return gw_ip, gw_mac


def get_interface_bytes_and_conns(interface: str) -> tuple[int, int]:
    """Return (total_bytes, active_connections_count) best-effort."""
    total_bytes = 0
    conn_count = 0
    system = platform.system()

    if psutil is not None:
        try:
            io = psutil.net_io_counters(pernic=True)
            if interface in io:
                total_bytes = int(io[interface].bytes_sent + io[interface].bytes_recv)
            conn_count = len(psutil.net_connections(kind="inet"))
            return total_bytes, conn_count
        except Exception:
            pass

    if system == "Linux":
        rx_p = f"/sys/class/net/{interface}/statistics/rx_bytes"
        tx_p = f"/sys/class/net/{interface}/statistics/tx_bytes"
        try:
            rx = int(open(rx_p, "r", encoding="utf-8").read().strip()) if os.path.exists(rx_p) else 0
            tx = int(open(tx_p, "r", encoding="utf-8").read().strip()) if os.path.exists(tx_p) else 0
            total_bytes = rx + tx
        except Exception:
            pass
        try:
            with open("/proc/net/tcp", "r", encoding="utf-8") as f:
                conn_count += max(0, len(f.readlines()) - 1)
        except Exception:
            pass

    return total_bytes, conn_count


def renew_dhcp(interface: str, is_wifi: bool) -> str:
    """Best-effort DHCP refresh so Wi-Fi/LAN gets a fresh lease after MAC change."""
    system = platform.system()
    notes: list[str] = []
    if system == "Linux":
        if shutil.which("dhclient"):
            subprocess.run(["dhclient", "-r", interface], capture_output=True, text=True, check=False, timeout=8)
            res = subprocess.run(["dhclient", interface], capture_output=True, text=True, check=False, timeout=10)
            if res.returncode == 0:
                notes.append("dhclient renewed")
        elif shutil.which("nmcli") and is_wifi:
            subprocess.run(["nmcli", "dev", "disconnect", interface], capture_output=True, text=True, check=False, timeout=8)
            res = subprocess.run(["nmcli", "dev", "connect", interface], capture_output=True, text=True, check=False, timeout=10)
            if res.returncode == 0:
                notes.append("nmcli reconnected")
    elif system == "Windows":
        subprocess.run(["ipconfig", "/release"], capture_output=True, text=True, check=False, timeout=8)
        res = subprocess.run(["ipconfig", "/renew"], capture_output=True, text=True, check=False, timeout=10)
        if res.returncode == 0:
            notes.append("ipconfig /renew ran")
    return ", ".join(notes)


def set_mac_address(interface: str, new_mac: str, is_wifi: bool = False, refresh_dhcp: bool = True) -> tuple[bool, str]:
    """Apply a MAC address on Linux, macOS, or Windows with Wi-Fi reconnection support."""
    norm_mac = normalize_mac(new_mac)
    if not is_valid_unicast_mac(norm_mac):
        return False, f"Refused multicast MAC {norm_mac} (least-significant bit of first byte must be 0)."

    system = platform.system()
    try:
        if system == "Linux":
            mac_lower = norm_mac.lower()
            commands = [
                ["ip", "link", "set", "dev", interface, "down"],
                ["ip", "link", "set", "dev", interface, "address", mac_lower],
                ["ip", "link", "set", "dev", interface, "up"],
            ]
            for cmd in commands:
                res = subprocess.run(cmd, capture_output=True, text=True, check=False, timeout=8)
                if res.returncode != 0:
                    return False, f"{' '.join(cmd)} failed: {res.stderr.strip() or res.stdout.strip()}"

            dhcp_note = ""
            if refresh_dhcp:
                time.sleep(1.5)
                dhcp_note = renew_dhcp(interface, is_wifi)
            suffix = f" ({dhcp_note})" if dhcp_note else ""
            return True, f"Updated {'Wi-Fi ' if is_wifi else ''}{interface} MAC to {norm_mac} on Linux{suffix}."

        elif system == "Darwin":
            mac_lower = norm_mac.lower()
            res = subprocess.run(
                ["sudo", "-n", "ifconfig", interface, "ether", mac_lower],
                capture_output=True,
                text=True,
                check=False,
                timeout=8,
            )
            if res.returncode != 0:
                res = subprocess.run(
                    ["ifconfig", interface, "ether", mac_lower],
                    capture_output=True,
                    text=True,
                    check=False,
                    timeout=8,
                )
            if res.returncode != 0:
                err = res.stderr.strip() or res.stdout.strip()
                wifi_hint = " (macOS Wi-Fi drivers/Private Wi-Fi settings may block manual ifconfig changes)" if is_wifi else ""
                return False, f"ifconfig failed: {err}{wifi_hint}"
            return True, f"Updated {'Wi-Fi ' if is_wifi else ''}{interface} MAC to {norm_mac} on macOS."

        elif system == "Windows":
            win_mac = norm_mac.replace(":", "")
            ps_cmd = (
                f"$adapter = Get-NetAdapter -Name '{interface}' -ErrorAction Stop; "
                f"Disable-NetAdapter -Name $adapter.Name -Confirm:$false; "
                f"Set-NetAdapter -Name $adapter.Name -MacAddress '{win_mac}' -Confirm:$false; "
                f"Enable-NetAdapter -Name $adapter.Name -Confirm:$false"
            )
            res = subprocess.run(
                ["powershell", "-NoProfile", "-Command", ps_cmd],
                capture_output=True,
                text=True,
                check=False,
                timeout=15,
            )
            if res.returncode != 0:
                return False, f"PowerShell failed: {res.stderr.strip() or res.stdout.strip()}"

            dhcp_note = ""
            if refresh_dhcp:
                time.sleep(2.0)
                dhcp_note = renew_dhcp(interface, is_wifi)
            suffix = f" ({dhcp_note})" if dhcp_note else ""
            return True, f"Updated {'Wi-Fi ' if is_wifi else ''}{interface} MAC to {norm_mac} on Windows{suffix}."

        else:
            return False, f"Unsupported operating system: {system}"

    except FileNotFoundError as exc:
        return False, f"Required system tool not found: {exc.filename}"
    except Exception as exc:
        return False, f"Error setting MAC: {exc}"


def self_heal_interface(
    interface: str,
    is_wifi: bool,
    fallback_mac: str | None = None,
    rollback_mac: str | None = None,
) -> tuple[bool, str]:
    """Auto-fix broken link state, missing MAC readback, or stale DHCP lease; roll back if needed."""
    system = platform.system()
    actions: list[str] = []

    try:
        if system == "Linux":
            subprocess.run(["ip", "link", "set", "dev", interface, "up"], capture_output=True, text=True, check=False, timeout=6)
            actions.append("ip link up")
            if fallback_mac and get_current_mac(interface) == "Unknown":
                subprocess.run(
                    ["ip", "link", "set", "dev", interface, "address", fallback_mac.lower()],
                    capture_output=True,
                    text=True,
                    check=False,
                    timeout=6,
                )
                actions.append(f"re-applied {fallback_mac}")
            dhcp = renew_dhcp(interface, is_wifi)
            if dhcp:
                actions.append(dhcp)
        elif system == "Windows":
            ps_cmd = (
                f"$a = Get-NetAdapter -Name '{interface}' -ErrorAction SilentlyContinue; "
                "if ($a -and $a.Status -ne 'Up') { Enable-NetAdapter -Name $a.Name -Confirm:$false }"
            )
            subprocess.run(["powershell", "-NoProfile", "-Command", ps_cmd], capture_output=True, text=True, check=False, timeout=12)
            actions.append("ensured adapter enabled")
            dhcp = renew_dhcp(interface, is_wifi)
            if dhcp:
                actions.append(dhcp)
        elif system == "Darwin":
            if shutil.which("networksetup") and is_wifi:
                subprocess.run(["networksetup", "-setairportpower", interface, "on"], capture_output=True, text=True, check=False, timeout=6)
                actions.append("wifi power on")
    except Exception as exc:
        return False, f"Self-heal error: {exc}"

    mac_now = get_current_mac(interface)
    if mac_now == "Unknown" and rollback_mac and is_valid_unicast_mac(rollback_mac):
        try:
            if platform.system() == "Linux":
                subprocess.run(
                    ["ip", "link", "set", "dev", interface, "address", normalize_mac(rollback_mac).lower()],
                    capture_output=True,
                    text=True,
                    check=False,
                    timeout=6,
                )
                subprocess.run(["ip", "link", "set", "dev", interface, "up"], capture_output=True, text=True, check=False, timeout=6)
                actions.append(f"rolled back to {normalize_mac(rollback_mac)}")
                mac_now = get_current_mac(interface)
        except Exception:
            pass

    ok = mac_now != "Unknown"
    summary = ", ".join(actions) if actions else "checked link"
    return ok, f"Self-heal ({summary}) -> MAC={mac_now}"


class PredictiveThreatEngine:
    """
    Computes a predictive threat score (0.0 - 1.0) using online-learned feature weights,
    tracks short-term connection/traffic velocity and acceleration, runs counterfactual
    pre-flight reasoning, and reinforces/decays weights based on post-rotation outcomes.
    """

    DEFAULT_WEIGHTS = {
        "foreign_ratio": 0.30,
        "foreign_velocity": 0.20,
        "gateway_drift": 0.25,
        "traffic_spike": 0.15,
        "socket_surge": 0.10,
    }

    def __init__(self, weights_path: str = WEIGHTS_FILE):
        self.weights_path = weights_path
        self.weights = dict(self.DEFAULT_WEIGHTS)
        self.history_foreign: list[tuple[float, int]] = []
        self.prev_velocity_10s: float = 0.0
        self.pending_outcome: dict | None = None
        self.learning_steps = 0
        self.successful_stabilizations = 0
        self.load_weights()

    def load_weights(self) -> None:
        if not os.path.exists(self.weights_path):
            return
        try:
            with open(self.weights_path, "r", encoding="utf-8") as f:
                data = json.load(f)
            w = data.get("weights", {})
            for k in self.DEFAULT_WEIGHTS:
                if isinstance(w.get(k), (int, float)):
                    self.weights[k] = float(w[k])
            self.learning_steps = int(data.get("learning_steps", 0))
            self.successful_stabilizations = int(data.get("successful_stabilizations", 0))
            self._normalize_weights()
        except Exception:
            pass

    def save_weights(self) -> None:
        try:
            payload = {
                "weights": self.weights,
                "learning_steps": self.learning_steps,
                "successful_stabilizations": self.successful_stabilizations,
            }
            with open(self.weights_path, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
        except Exception:
            pass

    def _normalize_weights(self) -> None:
        total = sum(max(0.02, v) for v in self.weights.values())
        for k in self.weights:
            self.weights[k] = round(max(0.02, self.weights[k]) / total, 4)

    def record_foreign_sample(self, count: int, now: float | None = None) -> tuple[float, float]:
        """Return (velocity_per_10s, acceleration_per_10s_sq)."""
        ts = now if now is not None else time.time()
        self.history_foreign.append((ts, count))
        self.history_foreign = [(t, c) for t, c in self.history_foreign if ts - t <= 120.0]
        if len(self.history_foreign) < 2:
            self.prev_velocity_10s = 0.0
            return 0.0, 0.0
        t0, c0 = self.history_foreign[0]
        dt = max(1.0, ts - t0)
        vel = (count - c0) / (dt / 10.0)
        accel = vel - self.prev_velocity_10s
        self.prev_velocity_10s = vel
        return vel, accel

    def register_rotation_outcome(self, foreign_before: int, features_active: list[str]) -> None:
        self.pending_outcome = {
            "ts": time.time(),
            "foreign_before": foreign_before,
            "features_active": features_active,
        }

    def evaluate_outcome(self, foreign_now: int, anomalies_now: list[str]) -> str | None:
        if not self.pending_outcome:
            return None
        elapsed = time.time() - self.pending_outcome["ts"]
        if elapsed < 12.0:
            return None

        before = self.pending_outcome["foreign_before"]
        active = self.pending_outcome["features_active"]
        self.pending_outcome = None
        self.learning_steps += 1

        improved = (foreign_now <= before) and (len(anomalies_now) == 0)
        lr = 0.04
        if improved:
            self.successful_stabilizations += 1
            for feat in active:
                if feat in self.weights:
                    self.weights[feat] += lr
            for k in self.weights:
                if k not in active:
                    self.weights[k] -= lr * 0.35
            self._normalize_weights()
            self.save_weights()
            return (
                f"Outcome +: foreign {before}->{foreign_now}, clear anomalies. "
                f"Reinforced {active or ['baseline']}; weights={self.weights}"
            )
        else:
            for feat in active:
                if feat in self.weights:
                    self.weights[feat] -= lr * 0.6
            self.weights["gateway_drift"] += lr * 0.4
            self._normalize_weights()
            self.save_weights()
            return (
                f"Outcome ~: foreign {before}->{foreign_now}, anomalies={len(anomalies_now)}. "
                f"Adjusted weights={self.weights}"
            )

    def predict(
        self,
        foreign_count: int,
        max_foreign: int,
        velocity_per_10s: float,
        anomaly_reasons: list[str],
        accel_per_10s: float = 0.0,
    ) -> dict:
        denom = max(1, max_foreign)
        f_ratio = min(1.5, foreign_count / denom)
        f_norm = min(1.0, max(0.0, (f_ratio - 0.5) / 1.0)) if foreign_count > 0 else 0.0
        vel_norm = min(1.0, max(0.0, (velocity_per_10s + max(0.0, accel_per_10s * 0.5)) / 8.0))

        gw_active = any("Gateway" in r or "MAC flipped" in r for r in anomaly_reasons)
        spike_active = any("Traffic burst" in r for r in anomaly_reasons)
        sock_active = any("Connection surge" in r for r in anomaly_reasons)

        gw_norm = 1.0 if gw_active else 0.0
        spike_norm = 1.0 if spike_active else 0.0
        sock_norm = 1.0 if sock_active else 0.0

        active_features: list[str] = []
        if foreign_count > max_foreign or f_norm >= 0.75:
            active_features.append("foreign_ratio")
        if vel_norm >= 0.4:
            active_features.append("foreign_velocity")
        if gw_active:
            active_features.append("gateway_drift")
        if spike_active:
            active_features.append("traffic_spike")
        if sock_active:
            active_features.append("socket_surge")

        raw_score = (
            self.weights["foreign_ratio"] * f_norm
            + self.weights["foreign_velocity"] * vel_norm
            + self.weights["gateway_drift"] * gw_norm
            + self.weights["traffic_spike"] * spike_norm
            + self.weights["socket_surge"] * sock_norm
        )
        co_signals = sum(1 for x in (f_norm >= 0.6, vel_norm >= 0.4, gw_active, spike_active, sock_active) if x)
        boost = 0.08 * max(0, co_signals - 1)
        score = round(min(1.0, raw_score + boost), 3)
        projected_foreign_20s = max(
            0, int(round(foreign_count + velocity_per_10s * 2.0 + 0.5 * accel_per_10s * 4.0))
        )
        hold_risk = round(min(1.0, score * (1.15 if velocity_per_10s > 0 else 0.85)), 3)
        rotate_gain = round(max(0.0, score - 0.12), 3)

        cot_steps = [
            f"1. Telemetry: foreign={foreign_count} (cap={max_foreign}), vel={velocity_per_10s:+.2f}/10s, accel={accel_per_10s:+.2f}, anomalies={len(anomaly_reasons)}.",
            f"2. Signals: foreign_norm={f_norm:.2f}, vel_norm={vel_norm:.2f}, gw={gw_norm:.1f}, spike={spike_norm:.1f}, sock={sock_norm:.1f}.",
            f"3. Counterfactuals: if HOLD -> projected_20s={projected_foreign_20s} (risk={hold_risk:.3f}); if ROTATE -> expected_risk_drop={rotate_gain:.3f}.",
            f"4. Weighted Forecast: score={score:.3f} (boost=+{boost:.2f}), weights={self.weights}.",
        ]

        return {
            "score": score,
            "projected_foreign_20s": projected_foreign_20s,
            "hold_risk": hold_risk,
            "rotate_gain": rotate_gain,
            "active_features": active_features,
            "cot_steps": cot_steps,
        }


def append_audit_record(record: dict) -> None:
    record["ts"] = time.strftime("%Y-%m-%d %H:%M:%S")
    try:
        with open(AUDIT_LOG_FILE, "a", encoding="utf-8") as f:
            f.write(json.dumps(record) + "\n")
    except Exception:
        pass


class AIAssistant:
    """Uses an OpenAI-compatible chat endpoint if configured, with a deterministic local fallback."""

    def __init__(self, api_key: str = "", base_url: str = "", model: str = "gpt-4o-mini"):
        self.api_key = api_key.strip()
        self.base_url = base_url.strip()
        self.model = model.strip() or "gpt-4o-mini"

    def ask(self, prompt: str, context: dict) -> str:
        if OpenAI is not None and self.api_key:
            client_kwargs = {"api_key": self.api_key}
            if self.base_url:
                client_kwargs["base_url"] = self.base_url
            client = OpenAI(**client_kwargs)
            system_msg = (
                "You are a concise networking & reasoning assistant inside a MAC address rotation utility with "
                "a scrollable Main Menu HUD showing all adapters (Ethernet, Wi-Fi, USB Ethernet, USB Wi-Fi), "
                "their connection targets, real MAC, rotated/current MAC, and last-changed timestamps, plus "
                "secondary tabs, persistent reboot memory, daily IP baseline tracking, suspicious IP triage, "
                "foreign connection gating, anomaly detection, counterfactual predictive scoring, online learning "
                "weights, and self-healing recovery."
            )
            user_msg = f"Context: {context}\n\nUser request: {prompt}"
            resp = client.chat.completions.create(
                model=self.model,
                messages=[
                    {"role": "system", "content": system_msg},
                    {"role": "user", "content": user_msg},
                ],
                temperature=0.4,
            )
            return resp.choices[0].message.content.strip()

        lower = prompt.lower()
        suggested_mac = generate_valid_mac()
        foreign_cnt = context.get("foreign_connections", 0)
        max_foreign = context.get("max_foreign_connections", 25)
        score = context.get("predictive_score", 0.0)
        susp_cnt = context.get("pending_suspicious_ips", 0)
        if "suspicious" in lower or "baseline" in lower or "block" in lower or "keep" in lower:
            return (
                f"[Local AI Reasoning] Baseline IPs={context.get('baseline_ip_count', 0)}, "
                f"pending suspicious IPs={susp_cnt}. Manage details in the IP Baseline & Triage tab."
            )
        return (
            f"[Local AI Reasoning] Active '{context.get('interface')}': Real MAC={context.get('real_mac')}, "
            f"Rotated/Current MAC={context.get('current_mac')}, Last Changed={context.get('last_mac_changed')}, "
            f"foreign={foreign_cnt}/{max_foreign}, score={score}, est_20s={context.get('projected_foreign_20s')}. "
            f"Sample MAC: {suggested_mac}."
        )


class MacRotatorApp:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("Auto MAC Rotator — Non-Blocking HUD & Tabs")
        self.root.geometry("980x640")
        self.root.minsize(780, 500)

        self.running = False
        self.anomaly_running = False
        self.stop_event = threading.Event()
        self.anomaly_stop_event = threading.Event()
        self.iface_map: dict[str, bool] = {}
        self.saved_state: dict = self._load_saved_state()

        self._hud_refresh_lock = threading.Lock()
        self._hud_refresh_active = False
        self._save_lock = threading.Lock()
        self._last_save_ts = 0.0
        self.recent_log_lines: deque[str] = deque(maxlen=40)

        self.engine = PredictiveThreatEngine(WEIGHTS_FILE)
        self.ip_mgr = BaselineAndSuspiciousIPManager(BASELINE_IP_FILE, SUSPICIOUS_IP_FILE, BLOCKED_IP_FILE)

        mem = self.saved_state.get("memory", {})
        self.real_mac_by_iface: dict[str, str] = dict(mem.get("real_mac_by_iface", {}))
        self.prev_mac_by_iface: dict[str, str] = dict(mem.get("prev_mac_by_iface", {}))
        self.last_changed_by_iface: dict[str, str] = dict(mem.get("last_changed_by_iface", {}))
        self.interface_overrides: dict[str, dict] = dict(self.saved_state.get("interface_overrides", {}))
        self.last_mac_changed: str = str(mem.get("last_mac_changed", "Never"))
        self.last_gw_ip: str | None = mem.get("last_gw_ip")
        self.last_gw_mac: str | None = mem.get("last_gw_mac")
        self.last_bytes: int | None = None
        self.last_conns: int | None = None
        self.anomaly_streak: int = 0
        self.last_anomaly_rotation_ts: float = float(mem.get("last_anomaly_rotation_ts", 0.0))
        self.current_foreign_count: int = int(mem.get("current_foreign_count", 0))
        self.current_foreign_samples: list[str] = list(mem.get("current_foreign_samples", []))
        self.current_velocity_10s: float = 0.0
        self.current_accel_10s: float = 0.0
        self.last_prediction: dict = self.engine.predict(0, 25, 0.0, [], 0.0)
        self.last_cot_summary: str = mem.get("last_cot_summary", "Awaiting telemetry evaluation.")

        self._build_ui()
        self._apply_saved_settings()
        self._update_weights_label()

        for prev_line in self.saved_state.get("recent_logs", [])[-25:]:
            self._append_log_direct(f"[memory] {prev_line}")

        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

        # Kick off initial scans & connection stats on worker threads so window opens instantaneously
        self.reload_interfaces()
        threading.Thread(target=self._refresh_foreign_stats_worker, daemon=True).start()
        self.refresh_suspicious_tree()
        self.root.after(250, self._maybe_auto_resume_modes)
        self.root.after(6000, self._schedule_hud_auto_refresh)

    def _load_saved_state(self) -> dict:
        if not os.path.exists(STATE_FILE):
            return {}
        try:
            with open(STATE_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            return data if isinstance(data, dict) else {}
        except Exception:
            return {}

    def _build_state_payload(self) -> dict:
        return {
            "saved_at": time.strftime("%Y-%m-%d %H:%M:%S"),
            "settings": {
                "interface": self.iface_var.get().strip(),
                "target_mac": self.target_mac_var.get().strip(),
                "wifi_mode": bool(self.wifi_mode_var.get()),
                "dhcp_refresh": bool(self.dhcp_refresh_var.get()),
                "auto_heal": bool(self.auto_heal_var.get()),
                "auto_resume_on_boot": bool(self.auto_resume_var.get()),
                "hud_auto_refresh": bool(self.hud_auto_refresh_var.get()),
                "require_trigger": bool(self.require_trigger_var.get()),
                "min_streak": self.min_streak_var.get().strip(),
                "policy": self.policy_var.get(),
                "max_foreign": self.max_foreign_var.get().strip(),
                "pred_cutoff": self.pred_cutoff_var.get().strip(),
                "allowlist": self.allowlist_var.get().strip(),
                "interval": self.interval_var.get().strip(),
                "base_days": self.base_days_var.get().strip(),
                "base_hits": self.base_hits_var.get().strip(),
                "unreviewed_hours": self.unreviewed_hours_var.get().strip(),
                "auto_rotate_stale_ip": bool(self.auto_rotate_stale_var.get()),
                "auto_block_stale_ip": bool(self.auto_block_stale_var.get()),
                "detect_gw": bool(self.detect_gw_var.get()),
                "detect_spike": bool(self.detect_spike_var.get()),
                "poll_sec": self.poll_sec_var.get().strip(),
                "mb_spike": self.mb_spike_var.get().strip(),
                "cooldown": self.cooldown_var.get().strip(),
                "base_url": self.base_url_var.get().strip(),
                "model": self.model_var.get().strip(),
            },
            "interface_overrides": self.interface_overrides,
            "active_modes": {
                "guard_running": bool(self.running),
                "anomaly_running": bool(self.anomaly_running),
            },
            "memory": {
                "real_mac_by_iface": self.real_mac_by_iface,
                "prev_mac_by_iface": self.prev_mac_by_iface,
                "last_changed_by_iface": self.last_changed_by_iface,
                "last_mac_changed": self.last_mac_changed,
                "last_gw_ip": self.last_gw_ip,
                "last_gw_mac": self.last_gw_mac,
                "last_anomaly_rotation_ts": self.last_anomaly_rotation_ts,
                "current_foreign_count": self.current_foreign_count,
                "current_foreign_samples": self.current_foreign_samples,
                "last_cot_summary": self.last_cot_summary,
            },
            "recent_logs": list(self.recent_log_lines),
        }

    def save_state(self, force: bool = False) -> None:
        """Persist settings, per-interface overrides, active modes, and memory off the UI thread."""
        now = time.time()
        with self._save_lock:
            if not force and (now - self._last_save_ts) < 4.0:
                return
            self._last_save_ts = now
            payload = self._build_state_payload()

        def _write():
            try:
                with open(STATE_FILE, "w", encoding="utf-8") as f:
                    json.dump(payload, f, indent=2)
            except Exception:
                pass

        if force:
            _write()
        else:
            threading.Thread(target=_write, daemon=True).start()

    def _apply_saved_settings(self) -> None:
        s = self.saved_state.get("settings", {})
        if not s:
            return
        if s.get("interface"):
            self.iface_var.set(s["interface"])
        if s.get("target_mac") and is_valid_unicast_mac(s["target_mac"]):
            self.target_mac_var.set(s["target_mac"])
        if "wifi_mode" in s:
            self.wifi_mode_var.set(bool(s["wifi_mode"]))
        if "dhcp_refresh" in s:
            self.dhcp_refresh_var.set(bool(s["dhcp_refresh"]))
        if "auto_heal" in s:
            self.auto_heal_var.set(bool(s["auto_heal"]))
        if "auto_resume_on_boot" in s:
            self.auto_resume_var.set(bool(s["auto_resume_on_boot"]))
        if "hud_auto_refresh" in s:
            self.hud_auto_refresh_var.set(bool(s["hud_auto_refresh"]))
        if "require_trigger" in s:
            self.require_trigger_var.set(bool(s["require_trigger"]))
        if s.get("min_streak"):
            self.min_streak_var.set(s["min_streak"])
        if s.get("policy"):
            self.policy_var.set(s["policy"])
        if s.get("max_foreign"):
            self.max_foreign_var.set(s["max_foreign"])
        if s.get("pred_cutoff"):
            self.pred_cutoff_var.set(s["pred_cutoff"])
        if "allowlist" in s:
            self.allowlist_var.set(s["allowlist"])
        if s.get("interval"):
            self.interval_var.set(s["interval"])
        if s.get("base_days"):
            self.base_days_var.set(s["base_days"])
        if s.get("base_hits"):
            self.base_hits_var.set(s["base_hits"])
        if s.get("unreviewed_hours"):
            self.unreviewed_hours_var.set(s["unreviewed_hours"])
        if "auto_rotate_stale_ip" in s:
            self.auto_rotate_stale_var.set(bool(s["auto_rotate_stale_ip"]))
        if "auto_block_stale_ip" in s:
            self.auto_block_stale_var.set(bool(s["auto_block_stale_ip"]))
        if "detect_gw" in s:
            self.detect_gw_var.set(bool(s["detect_gw"]))
        if "detect_spike" in s:
            self.detect_spike_var.set(bool(s["detect_spike"]))
        if s.get("poll_sec"):
            self.poll_sec_var.set(s["poll_sec"])
        if s.get("mb_spike"):
            self.mb_spike_var.set(s["mb_spike"])
        if s.get("cooldown"):
            self.cooldown_var.set(s["cooldown"])
        if "base_url" in s:
            self.base_url_var.set(s["base_url"])
        if s.get("model"):
            self.model_var.set(s["model"])

    def _schedule_hud_auto_refresh(self):
        if getattr(self, "hud_auto_refresh_var", None) and self.hud_auto_refresh_var.get():
            self.refresh_main_status()
        self.root.after(6000, self._schedule_hud_auto_refresh)

    def _maybe_auto_resume_modes(self) -> None:
        if not self.auto_resume_var.get():
            return
        modes = self.saved_state.get("active_modes", {})
        if modes.get("guard_running"):
            self.log("[memory] Resuming Guard mode from saved state.")
            self.start_rotation()
        if modes.get("anomaly_running"):
            self.log("[memory] Resuming Anomaly mode from saved state.")
            self.start_anomaly_mode()

    def _on_close(self):
        self.stop_event.set()
        self.anomaly_stop_event.set()
        self.save_state(force=True)
        self.root.destroy()

    def _build_ui(self):
        outer = ttk.Frame(self.root, padding=8)
        outer.pack(fill=tk.BOTH, expand=True)

        notebook = ttk.Notebook(outer)
        notebook.pack(fill=tk.BOTH, expand=True)

        tab_main = ttk.Frame(notebook, padding=8)
        tab_interfaces = ttk.Frame(notebook, padding=8)
        tab_ips = ttk.Frame(notebook, padding=8)
        tab_guard = ttk.Frame(notebook, padding=8)
        tab_ai_log = ttk.Frame(notebook, padding=8)

        notebook.add(tab_main, text="Main Menu")
        notebook.add(tab_interfaces, text="Interfaces")
        notebook.add(tab_ips, text="IP Baseline & Triage")
        notebook.add(tab_guard, text="Guard & Anomaly")
        notebook.add(tab_ai_log, text="AI & Logs")

        self._build_tab_main(tab_main)
        self._build_tab_interfaces(tab_interfaces)
        self._build_tab_ips(tab_ips)
        self._build_tab_guard(tab_guard)
        self._build_tab_ai_log(tab_ai_log)

    def _build_tab_main(self, parent: ttk.Frame):
        top_bar = ttk.Frame(parent)
        top_bar.pack(fill=tk.X, pady=(0, 6))

        ttk.Label(top_bar, text="Selected:", font=("TkDefaultFont", 9, "bold")).pack(side=tk.LEFT)
        self.iface_var = tk.StringVar()
        ttk.Label(top_bar, textvariable=self.iface_var, font=("Consolas", 9, "bold")).pack(side=tk.LEFT, padx=(4, 12))

        ttk.Button(top_bar, text="Refresh HUD", command=self.refresh_main_status).pack(side=tk.LEFT, padx=2)
        ttk.Button(top_bar, text="Rotate MAC Now", command=self.apply_once).pack(side=tk.LEFT, padx=4)
        ttk.Button(top_bar, text="Restore Real MAC", command=self.restore_real_mac).pack(side=tk.LEFT, padx=2)

        self.hud_auto_refresh_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(top_bar, text="Auto-Refresh HUD", variable=self.hud_auto_refresh_var).pack(side=tk.LEFT, padx=(10, 0))

        self.foreign_stat_var = tk.StringVar(value="Foreign: 0 | Threat: 0.00")
        ttk.Label(top_bar, textvariable=self.foreign_stat_var, font=("Consolas", 9)).pack(side=tk.RIGHT)

        hud_frame = ttk.LabelFrame(
            parent,
            text="Heads-Up Display — All Adapters (Ethernet, Wi-Fi, USB Ethernet & USB Wi-Fi) — Click row to select",
            padding=6,
        )
        hud_frame.pack(fill=tk.BOTH, expand=True)

        hud_cols = ("interface", "kind", "connected_to", "real_mac", "rotated_mac", "last_changed")
        self.hud_tree = ttk.Treeview(hud_frame, columns=hud_cols, show="headings", height=12)

        self.hud_tree.heading("interface", text="Interface")
        self.hud_tree.heading("kind", text="Type / Bus")
        self.hud_tree.heading("connected_to", text="Connected To")
        self.hud_tree.heading("real_mac", text="Real MAC")
        self.hud_tree.heading("rotated_mac", text="Rotated / Current MAC")
        self.hud_tree.heading("last_changed", text="Last Changed")

        self.hud_tree.column("interface", width=115, anchor=tk.W)
        self.hud_tree.column("kind", width=120, anchor=tk.W)
        self.hud_tree.column("connected_to", width=235, anchor=tk.W)
        self.hud_tree.column("real_mac", width=145, anchor=tk.W)
        self.hud_tree.column("rotated_mac", width=175, anchor=tk.W)
        self.hud_tree.column("last_changed", width=145, anchor=tk.W)

        vsb = ttk.Scrollbar(hud_frame, orient=tk.VERTICAL, command=self.hud_tree.yview)
        hsb = ttk.Scrollbar(hud_frame, orient=tk.HORIZONTAL, command=self.hud_tree.xview)
        self.hud_tree.configure(yscrollcommand=vsb.set, xscrollcommand=hsb.set)

        self.hud_tree.grid(row=0, column=0, sticky="nsew")
        vsb.grid(row=0, column=1, sticky="ns")
        hsb.grid(row=1, column=0, sticky="ew")
        hud_frame.rowconfigure(0, weight=1)
        hud_frame.columnconfigure(0, weight=1)

        self.hud_tree.bind("<<TreeviewSelect>>", self._on_hud_select)

        self.current_mac_var = tk.StringVar(value="Detecting...")
        self.target_mac_var = tk.StringVar(value=generate_valid_mac())
        self.wifi_mode_var = tk.BooleanVar(value=True)
        self.dhcp_refresh_var = tk.BooleanVar(value=True)
        self.auto_heal_var = tk.BooleanVar(value=True)
        self.auto_resume_var = tk.BooleanVar(value=True)

    def _on_hud_select(self, _event):
        sel = self.hud_tree.selection()
        if not sel:
            return
        vals = self.hud_tree.item(sel[0], "values")
        if vals:
            iface_name = str(vals[0])
            self.iface_var.set(iface_name)
            if iface_name in self.iface_map:
                self.wifi_mode_var.set(self.iface_map[iface_name])
            self._apply_interface_override_if_any(iface_name)

    def _apply_interface_override_if_any(self, iface_name: str):
        ov = self.interface_overrides.get(iface_name)
        if not ov:
            return
        if "max_foreign" in ov:
            self.max_foreign_var.set(str(ov["max_foreign"]))
        if "pred_cutoff" in ov:
            self.pred_cutoff_var.set(str(ov["pred_cutoff"]))

    def save_interface_override(self):
        iface = self.iface_var.get().strip()
        if not iface:
            return
        try:
            max_f = self._parse_max_foreign()
            cutoff = self._parse_pred_cutoff()
        except ValueError as exc:
            messagebox.showerror("Invalid Override", str(exc))
            return
        self.interface_overrides[iface] = {"max_foreign": max_f, "pred_cutoff": cutoff}
        self.save_state(force=True)
        self.log(f"[override] Saved per-interface thresholds for {iface}: max_foreign={max_f}, cutoff={cutoff:.2f}.")

    def _build_tab_interfaces(self, parent: ttk.Frame):
        top = ttk.Frame(parent)
        top.pack(fill=tk.X, pady=(0, 6))
        ttk.Button(top, text="Rescan Interfaces", command=self.reload_interfaces).pack(side=tk.LEFT)
        ttk.Label(top, text="Next MAC:").pack(side=tk.LEFT, padx=(16, 4))
        ttk.Entry(top, textvariable=self.target_mac_var, width=20).pack(side=tk.LEFT)
        ttk.Button(top, text="Randomize", command=self.randomize_target_mac).pack(side=tk.LEFT, padx=6)
        ttk.Checkbutton(top, text="Renew DHCP", variable=self.dhcp_refresh_var).pack(side=tk.LEFT, padx=6)
        ttk.Checkbutton(top, text="Auto-Heal & Rollback", variable=self.auto_heal_var).pack(side=tk.LEFT, padx=6)
        ttk.Button(top, text="Self-Heal Now", command=self.manual_self_heal).pack(side=tk.RIGHT)

        all_mac_frame = ttk.LabelFrame(
            parent, text="All Detected Interfaces (Double-click to set Active Interface)", padding=8
        )
        all_mac_frame.pack(fill=tk.BOTH, expand=True)

        cols = ("interface", "type", "mac", "status")
        self.iface_tree = ttk.Treeview(all_mac_frame, columns=cols, show="headings", height=10)
        self.iface_tree.heading("interface", text="Interface")
        self.iface_tree.heading("type", text="Type / Bus")
        self.iface_tree.heading("mac", text="MAC Address")
        self.iface_tree.heading("status", text="Status")
        self.iface_tree.column("interface", width=160, anchor=tk.W)
        self.iface_tree.column("type", width=140, anchor=tk.W)
        self.iface_tree.column("mac", width=210, anchor=tk.W)
        self.iface_tree.column("status", width=140, anchor=tk.W)
        self.iface_tree.pack(fill=tk.BOTH, expand=True)
        self.iface_tree.bind("<Double-1>", self._on_tree_double_click)

    def _build_tab_ips(self, parent: ttk.Frame):
        susp_frame = ttk.LabelFrame(
            parent,
            text="Daily Normal IP Baseline & Suspicious IP Triage (Keep = Trust | Override = Block | Untouched 2-3d = Auto-Action)",
            padding=8,
        )
        susp_frame.pack(fill=tk.BOTH, expand=True)

        susp_ctrl = ttk.Frame(susp_frame)
        susp_ctrl.pack(fill=tk.X, pady=(0, 4))

        ttk.Label(susp_ctrl, text="Baseline Days:").pack(side=tk.LEFT)
        self.base_days_var = tk.StringVar(value="1")
        ttk.Entry(susp_ctrl, textvariable=self.base_days_var, width=4).pack(side=tk.LEFT, padx=(2, 8))

        ttk.Label(susp_ctrl, text="Baseline Hits:").pack(side=tk.LEFT)
        self.base_hits_var = tk.StringVar(value="3")
        ttk.Entry(susp_ctrl, textvariable=self.base_hits_var, width=4).pack(side=tk.LEFT, padx=(2, 8))

        ttk.Label(susp_ctrl, text="Auto-Action After (h):").pack(side=tk.LEFT)
        self.unreviewed_hours_var = tk.StringVar(value="60")
        ttk.Entry(susp_ctrl, textvariable=self.unreviewed_hours_var, width=5).pack(side=tk.LEFT, padx=(2, 8))

        ttk.Button(susp_ctrl, text="Keep IP (Baseline)", command=self.keep_selected_suspicious_ip).pack(side=tk.LEFT, padx=2)
        ttk.Button(susp_ctrl, text="Override & Block IP", command=self.override_block_selected_ip).pack(side=tk.LEFT, padx=2)
        ttk.Button(susp_ctrl, text="Check Conns Now", command=self.refresh_foreign_stats).pack(side=tk.LEFT, padx=6)

        self.baseline_summary_var = tk.StringVar(value="Baseline: 0 | Blocked: 0")
        ttk.Label(susp_ctrl, textvariable=self.baseline_summary_var, font=("Consolas", 9)).pack(side=tk.RIGHT)

        auto_row = ttk.Frame(susp_frame)
        auto_row.pack(fill=tk.X, pady=(0, 6))
        self.auto_rotate_stale_var = tk.BooleanVar(value=True)
        self.auto_block_stale_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(
            auto_row, text="Auto-rotate MAC on expired unreviewed IPs", variable=self.auto_rotate_stale_var
        ).pack(side=tk.LEFT, padx=(0, 12))
        ttk.Checkbutton(
            auto_row, text="Auto-block expired unreviewed IPs", variable=self.auto_block_stale_var
        ).pack(side=tk.LEFT)

        scols = ("ip", "age_h", "seen", "status", "reason")
        self.susp_tree = ttk.Treeview(susp_frame, columns=scols, show="headings", height=11)
        self.susp_tree.heading("ip", text="Suspicious IP")
        self.susp_tree.heading("age_h", text="Untouched (h)")
        self.susp_tree.heading("seen", text="Seen")
        self.susp_tree.heading("status", text="Status")
        self.susp_tree.heading("reason", text="Reason")
        self.susp_tree.column("ip", width=150, anchor=tk.W)
        self.susp_tree.column("age_h", width=95, anchor=tk.W)
        self.susp_tree.column("seen", width=65, anchor=tk.W)
        self.susp_tree.column("status", width=120, anchor=tk.W)
        self.susp_tree.column("reason", width=360, anchor=tk.W)
        self.susp_tree.pack(fill=tk.BOTH, expand=True)

    def _build_tab_guard(self, parent: ttk.Frame):
        preset_row = ttk.Frame(parent)
        preset_row.pack(fill=tk.X, pady=(0, 6))
        ttk.Label(preset_row, text="Quick Presets:").pack(side=tk.LEFT)
        ttk.Button(preset_row, text="Stealth / Low-Noise", command=lambda: self._apply_preset("stealth")).pack(side=tk.LEFT, padx=4)
        ttk.Button(preset_row, text="Balanced Home/Office", command=lambda: self._apply_preset("balanced")).pack(side=tk.LEFT, padx=2)
        ttk.Button(preset_row, text="High-Alert / Public Wi-Fi", command=lambda: self._apply_preset("alert")).pack(side=tk.LEFT, padx=4)
        ttk.Button(preset_row, text="Save Per-Interface Override", command=self.save_interface_override).pack(side=tk.RIGHT)

        trig_frame = ttk.LabelFrame(parent, text="Rotation Policy, Foreign-Conn Gate & Predictive Threshold", padding=8)
        trig_frame.pack(fill=tk.X)

        self.require_trigger_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(
            trig_frame,
            text="Gate rotation on triggers (off = rotate every interval)",
            variable=self.require_trigger_var,
        ).grid(row=0, column=0, columnspan=2, sticky=tk.W)

        ttk.Label(trig_frame, text="Policy:").grid(row=0, column=2, sticky=tk.E, padx=(6, 3))
        self.policy_var = tk.StringVar(value="Balanced (Foreign OR Anomaly)")
        policy_box = ttk.Combobox(
            trig_frame,
            textvariable=self.policy_var,
            values=[
                "Balanced (Foreign OR Anomaly)",
                "Strict Anomaly Only",
                "High-Foreign Surge Only",
                "Predictive Score Threshold",
                "Acceleration Surge",
            ],
            width=26,
            state="readonly",
        )
        policy_box.grid(row=0, column=3, columnspan=3, sticky=tk.W)

        ttk.Label(trig_frame, text="Max Foreign:").grid(row=1, column=0, sticky=tk.W, pady=(6, 0))
        self.max_foreign_var = tk.StringVar(value="25")
        ttk.Entry(trig_frame, textvariable=self.max_foreign_var, width=6).grid(row=1, column=1, sticky=tk.W, pady=(6, 0))

        ttk.Label(trig_frame, text="Pred Cutoff:").grid(row=1, column=2, sticky=tk.E, pady=(6, 0))
        self.pred_cutoff_var = tk.StringVar(value="0.65")
        ttk.Entry(trig_frame, textvariable=self.pred_cutoff_var, width=6).grid(row=1, column=3, sticky=tk.W, padx=(3, 0), pady=(6, 0))

        ttk.Label(trig_frame, text="Allow IPs/CIDRs:").grid(row=1, column=4, sticky=tk.E, pady=(6, 0))
        self.allowlist_var = tk.StringVar(value="")
        ttk.Entry(trig_frame, textvariable=self.allowlist_var, width=22).grid(row=1, column=5, sticky=tk.W, padx=(4, 0), pady=(6, 0))

        ttk.Label(trig_frame, text="Interval (s):").grid(row=2, column=0, sticky=tk.W, pady=(6, 0))
        self.interval_var = tk.StringVar(value="60")
        ttk.Entry(trig_frame, textvariable=self.interval_var, width=7).grid(row=2, column=1, sticky=tk.W, pady=(6, 0))

        self.start_btn = ttk.Button(trig_frame, text="Start Guard", command=self.start_rotation)
        self.start_btn.grid(row=2, column=2, padx=4, pady=(6, 0))

        self.stop_btn = ttk.Button(trig_frame, text="Stop Guard", command=self.stop_rotation, state=tk.DISABLED)
        self.stop_btn.grid(row=2, column=3, padx=4, pady=(6, 0))

        self.countdown_var = tk.StringVar(value="Guard: Idle")
        ttk.Label(trig_frame, textvariable=self.countdown_var).grid(row=2, column=4, columnspan=2, padx=(8, 0), sticky=tk.W, pady=(6, 0))

        anom_frame = ttk.LabelFrame(parent, text="Anomaly Detection Mode (Screwy Network Shifts + Cooldown)", padding=8)
        anom_frame.pack(fill=tk.X, pady=(8, 0))

        self.detect_gw_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(anom_frame, text="Gateway/ARP MAC Flip", variable=self.detect_gw_var).grid(row=0, column=0, sticky=tk.W)

        self.detect_spike_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(anom_frame, text="Traffic/Conn Spike", variable=self.detect_spike_var).grid(row=0, column=1, sticky=tk.W, padx=(8, 0))

        ttk.Label(anom_frame, text="Poll (s):").grid(row=0, column=2, sticky=tk.E, padx=(10, 2))
        self.poll_sec_var = tk.StringVar(value="5")
        ttk.Entry(anom_frame, textvariable=self.poll_sec_var, width=5).grid(row=0, column=3, sticky=tk.W)

        ttk.Label(anom_frame, text="MB Spike:").grid(row=0, column=4, sticky=tk.E, padx=(8, 2))
        self.mb_spike_var = tk.StringVar(value="50")
        ttk.Entry(anom_frame, textvariable=self.mb_spike_var, width=6).grid(row=0, column=5, sticky=tk.W)

        ttk.Label(anom_frame, text="Cooldown (s):").grid(row=1, column=0, sticky=tk.W, pady=(6, 0))
        self.cooldown_var = tk.StringVar(value="90")
        ttk.Entry(anom_frame, textvariable=self.cooldown_var, width=7).grid(row=1, column=1, sticky=tk.W, pady=(6, 0))

        ttk.Label(anom_frame, text="Streak:").grid(row=1, column=2, sticky=tk.E, padx=(8, 2), pady=(6, 0))
        self.min_streak_var = tk.StringVar(value="1")
        ttk.Entry(anom_frame, textvariable=self.min_streak_var, width=4).grid(row=1, column=3, sticky=tk.W, pady=(6, 0))

        self.anom_start_btn = ttk.Button(anom_frame, text="Enable Anomaly Mode", command=self.start_anomaly_mode)
        self.anom_start_btn.grid(row=1, column=4, padx=4, pady=(6, 0))

        self.anom_stop_btn = ttk.Button(anom_frame, text="Disable", command=self.stop_anomaly_mode, state=tk.DISABLED)
        self.anom_stop_btn.grid(row=1, column=5, padx=4, sticky=tk.W, pady=(6, 0))

        self.anom_status_var = tk.StringVar(value="Anomaly: Off")
        ttk.Label(anom_frame, textvariable=self.anom_status_var).grid(row=2, column=0, columnspan=3, padx=(0, 8), pady=(4, 0), sticky=tk.W)

        cot_frame = ttk.LabelFrame(parent, text="Chain-of-Thought Reasoning, Counterfactuals & Online Learning Weights", padding=8)
        cot_frame.pack(fill=tk.BOTH, expand=True, pady=(8, 0))

        top_cot = ttk.Frame(cot_frame)
        top_cot.pack(fill=tk.X)
        self.weights_var = tk.StringVar(value="Weights: loading...")
        ttk.Label(top_cot, textvariable=self.weights_var, font=("Consolas", 8)).pack(side=tk.LEFT, fill=tk.X, expand=True)
        ttk.Button(top_cot, text="Reset Weights", command=self.reset_weights).pack(side=tk.RIGHT)

        self.cot_box = scrolledtext.ScrolledText(cot_frame, height=6, state=tk.DISABLED, wrap=tk.WORD)
        self.cot_box.pack(fill=tk.BOTH, expand=True, pady=(4, 0))

    def _apply_preset(self, name: str):
        if name == "stealth":
            self.policy_var.set("Strict Anomaly Only")
            self.max_foreign_var.set("45")
            self.pred_cutoff_var.set("0.80")
            self.min_streak_var.set("2")
            self.cooldown_var.set("180")
        elif name == "alert":
            self.policy_var.set("Balanced (Foreign OR Anomaly)")
            self.max_foreign_var.set("12")
            self.pred_cutoff_var.set("0.50")
            self.min_streak_var.set("1")
            self.cooldown_var.set("45")
        else:
            self.policy_var.set("Balanced (Foreign OR Anomaly)")
            self.max_foreign_var.set("25")
            self.pred_cutoff_var.set("0.65")
            self.min_streak_var.set("1")
            self.cooldown_var.set("90")
        self.save_state(force=True)
        self.log(f"[preset] Applied '{name}' profile.")

    def _build_tab_ai_log(self, parent: ttk.Frame):
        mem_row = ttk.Frame(parent)
        mem_row.pack(fill=tk.X, pady=(0, 6))
        ttk.Checkbutton(mem_row, text="Resume active modes after reboot", variable=self.auto_resume_var).pack(side=tk.LEFT)
        ttk.Button(mem_row, text="Save Memory Now", command=self._manual_save_state).pack(side=tk.RIGHT)

        ai_frame = ttk.LabelFrame(parent, text="AI Assistant", padding=8)
        ai_frame.pack(fill=tk.BOTH, expand=True)

        cfg_row = ttk.Frame(ai_frame)
        cfg_row.pack(fill=tk.X, pady=(0, 6))

        ttk.Label(cfg_row, text="API Key:").pack(side=tk.LEFT)
        self.api_key_var = tk.StringVar(value=os.environ.get("OPENAI_API_KEY", ""))
        ttk.Entry(cfg_row, textvariable=self.api_key_var, show="*", width=18).pack(side=tk.LEFT, padx=(4, 8))

        ttk.Label(cfg_row, text="Base URL:").pack(side=tk.LEFT)
        self.base_url_var = tk.StringVar(value=os.environ.get("OPENAI_BASE_URL", ""))
        ttk.Entry(cfg_row, textvariable=self.base_url_var, width=18).pack(side=tk.LEFT, padx=(4, 8))

        ttk.Label(cfg_row, text="Model:").pack(side=tk.LEFT)
        self.model_var = tk.StringVar(value="gpt-4o-mini")
        ttk.Entry(cfg_row, textvariable=self.model_var, width=14).pack(side=tk.LEFT, padx=(4, 0))

        self.ai_chat = scrolledtext.ScrolledText(ai_frame, height=6, state=tk.DISABLED, wrap=tk.WORD)
        self.ai_chat.pack(fill=tk.BOTH, expand=True)

        ask_row = ttk.Frame(ai_frame)
        ask_row.pack(fill=tk.X, pady=(6, 0))

        self.ai_prompt_var = tk.StringVar()
        prompt_entry = ttk.Entry(ask_row, textvariable=self.ai_prompt_var)
        prompt_entry.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 6))
        prompt_entry.bind("<Return>", lambda _e: self.ask_ai())

        ttk.Button(ask_row, text="Ask AI", command=self.ask_ai).pack(side=tk.LEFT)
        ttk.Button(ask_row, text="AI Reasoning Audit", command=self.ai_reasoning_audit).pack(side=tk.LEFT, padx=(6, 0))

        log_frame = ttk.LabelFrame(parent, text="Activity Log", padding=8)
        log_frame.pack(fill=tk.BOTH, expand=True, pady=(8, 0))

        self.log_box = scrolledtext.ScrolledText(log_frame, height=6, state=tk.DISABLED, wrap=tk.WORD)
        self.log_box.pack(fill=tk.BOTH, expand=True)

    def _manual_save_state(self):
        self.save_state(force=True)
        self.log(f"[memory] Saved state to {os.path.basename(STATE_FILE)}.")

    def refresh_main_status(self):
        """Non-blocking HUD refresh: gathers adapter/connection info on a background worker."""
        with self._hud_refresh_lock:
            if self._hud_refresh_active:
                return
            self._hud_refresh_active = True

        preferred_iface = self.iface_var.get().strip()
        known_real = dict(self.real_mac_by_iface)
        known_changed = dict(self.last_changed_by_iface)
        fallback_changed = self.last_mac_changed

        def _worker():
            try:
                detected = list_all_interfaces_with_macs()
                names = [item["name"] for item in detected]
                chosen_iface = preferred_iface
                if chosen_iface not in names and names:
                    eth_first = next((item["name"] for item in detected if not item["is_wifi"]), names[0])
                    chosen_iface = eth_first

                rows: list[tuple[str, tuple[str, str, str, str, str, str]]] = []
                updated_real: dict[str, str] = {}

                for item in detected:
                    iface_name = item["name"]
                    cur_mac = item["mac"]
                    perm_mac = get_permanent_mac(iface_name)
                    base_real = known_real.get(iface_name)
                    if not base_real and cur_mac != "Unknown":
                        base_real = perm_mac or cur_mac
                        updated_real[iface_name] = base_real
                    real_mac = perm_mac or base_real or cur_mac

                    if cur_mac != "Unknown" and real_mac != "Unknown" and cur_mac.upper() != real_mac.upper():
                        rot_display = f"{cur_mac} (Rotated)"
                    else:
                        rot_display = f"{cur_mac} (Real)"

                    conn_target = describe_connection_target(iface_name, bool(item["is_wifi"]), item["status"])
                    last_chg = known_changed.get(
                        iface_name, fallback_changed if iface_name == chosen_iface else "Never"
                    )
                    rows.append(
                        (
                            iface_name,
                            (iface_name, item["kind"], conn_target, real_mac, rot_display, last_chg),
                        )
                    )

                def _apply_to_ui():
                    self.iface_map = {item["name"]: bool(item["is_wifi"]) for item in detected}
                    if chosen_iface and chosen_iface != self.iface_var.get().strip():
                        self.iface_var.set(chosen_iface)
                    for k, v in updated_real.items():
                        self.real_mac_by_iface.setdefault(k, v)

                    for row_id in self.hud_tree.get_children():
                        self.hud_tree.delete(row_id)

                    active_now = self.iface_var.get().strip()
                    for iface_name, vals in rows:
                        item_id = self.hud_tree.insert("", tk.END, values=vals)
                        if iface_name == active_now:
                            self.hud_tree.selection_set(item_id)
                            self.current_mac_var.set(vals[4])

                self.root.after(0, _apply_to_ui)
            finally:
                with self._hud_refresh_lock:
                    self._hud_refresh_active = False

        threading.Thread(target=_worker, daemon=True).start()

    def restore_real_mac(self):
        iface = self.iface_var.get().strip()
        if not iface:
            return
        real_mac = get_permanent_mac(iface) or self.real_mac_by_iface.get(iface)
        if not real_mac or real_mac == "Unknown":
            messagebox.showwarning("Real MAC Unknown", f"No saved real MAC recorded for {iface}.")
            return
        threading.Thread(
            target=self._perform_rotation,
            args=(iface, real_mac, self.wifi_mode_var.get(), self.dhcp_refresh_var.get(), "restore-real-mac", []),
            daemon=True,
        ).start()

    def refresh_suspicious_tree(self):
        now = time.time()
        snapshot = sorted(
            ((ip, dict(info)) for ip, info in self.ip_mgr.suspicious.items()),
            key=lambda kv: float(kv[1].get("flagged_at", 0.0)),
            reverse=True,
        )
        summary_txt = f"Baseline: {len(self.ip_mgr.baseline)} | Blocked: {len(self.ip_mgr.blocked)}"

        def _update():
            for row_id in self.susp_tree.get_children():
                self.susp_tree.delete(row_id)
            for ip, info in snapshot:
                age_h = (now - float(info.get("flagged_at", now))) / 3600.0
                self.susp_tree.insert(
                    "",
                    tk.END,
                    values=(
                        ip,
                        f"{age_h:.1f}h",
                        info.get("seen_count", 1),
                        info.get("status", "pending"),
                        info.get("reason", ""),
                    ),
                )
            self.baseline_summary_var.set(summary_txt)

        self.root.after(0, _update)

    def _get_selected_suspicious_ip(self) -> str | None:
        sel = self.susp_tree.selection()
        if not sel:
            return None
        vals = self.susp_tree.item(sel[0], "values")
        return str(vals[0]) if vals else None

    def keep_selected_suspicious_ip(self):
        ip = self._get_selected_suspicious_ip()
        if not ip:
            messagebox.showinfo("Select IP", "Select a suspicious IP row first to keep it in your daily baseline.")
            return
        self.ip_mgr.keep_ip(ip)
        self.log(f"[baseline] Kept & trusted IP {ip} into daily normal baseline.")
        self.refresh_suspicious_tree()
        self.save_state(force=True)

    def override_block_selected_ip(self):
        ip = self._get_selected_suspicious_ip()
        if not ip:
            messagebox.showinfo("Select IP", "Select a suspicious IP row first to override and block it.")
            return
        threading.Thread(
            target=self._override_block_worker,
            args=(ip,),
            daemon=True,
        ).start()

    def _override_block_worker(self, ip: str):
        fw = self.ip_mgr.block_ip(ip, reason="Manual override block by user", auto_enforced=False)
        self.log(f"[block] Overrode & blocked IP {ip} ({fw}).")
        self.refresh_suspicious_tree()
        self.save_state(force=True)

    def _parse_baseline_params(self) -> tuple[int, int, float]:
        b_days = max(1, int(self.base_days_var.get().strip()))
        b_hits = max(1, int(self.base_hits_var.get().strip()))
        unrev_h = float(self.unreviewed_hours_var.get().strip())
        if unrev_h < 0.01:
            raise ValueError("Auto-action hours must be positive.")
        return b_days, b_hits, unrev_h

    def _parse_min_streak(self) -> int:
        return max(1, int(self.min_streak_var.get().strip()))

    def _process_ip_intelligence(self, iface: str, is_wifi: bool, refresh_dhcp: bool, anom_reasons: list[str]) -> list[str]:
        allow_ips, allow_nets = self._get_allowlist()
        f_cnt, unique_ips = collect_foreign_ips(allow_ips, allow_nets)
        vel, accel = self.engine.record_foreign_sample(f_cnt)
        self.current_foreign_count = f_cnt
        self.current_foreign_samples = unique_ips[:8]
        self.current_velocity_10s = vel
        self.current_accel_10s = accel

        try:
            max_f = self._parse_max_foreign()
            b_days, b_hits, unrev_h = self._parse_baseline_params()
        except Exception:
            max_f, b_days, b_hits, unrev_h = 25, 1, 3, 60.0

        high_activity = (f_cnt > max_f) or (len(anom_reasons) > 0)
        newly_flagged = self.ip_mgr.observe_active_ips(
            unique_ips,
            min_baseline_days=b_days,
            min_baseline_hits=b_hits,
            high_activity_mode=high_activity,
        )
        if newly_flagged:
            self.log(f"[suspicious] Flagged unfamiliar foreign IP(s): {', '.join(newly_flagged)}")

        expired = self.ip_mgr.get_expired_unreviewed_ips(unrev_h)
        auto_triggers: list[str] = []
        if expired:
            expired_ips = [item["ip"] for item in expired]
            if self.auto_rotate_stale_var.get():
                self.log(
                    f"[auto-enforce] {len(expired_ips)} suspicious IP(s) untouched >= {unrev_h}h: "
                    f"{', '.join(expired_ips)} -> rotating MAC."
                )
                next_mac = generate_valid_mac()
                self.root.after(0, lambda m=next_mac: self.target_mac_var.set(m))
                self._perform_rotation(
                    iface,
                    next_mac,
                    is_wifi,
                    refresh_dhcp,
                    f"unreviewed suspicious IP >= {unrev_h}h ({', '.join(expired_ips[:3])})",
                    active_features=["foreign_ratio"],
                )
            if self.auto_block_stale_var.get():
                for exp_ip in expired_ips:
                    fw = self.ip_mgr.block_ip(
                        exp_ip,
                        reason=f"Untouched suspicious IP >= {unrev_h}h (auto-enforced)",
                        auto_enforced=True,
                    )
                    self.log(f"[block] Auto-blocked IP {exp_ip} ({fw}).")
                    auto_triggers.append(f"blocked stale IP {exp_ip}")

        self.refresh_suspicious_tree()
        return auto_triggers

    def _update_weights_label(self):
        w = self.engine.weights
        txt = (
            f"Weights (steps={self.engine.learning_steps}, stabilized={self.engine.successful_stabilizations}): "
            f"foreign={w['foreign_ratio']:.2f}, vel={w['foreign_velocity']:.2f}, "
            f"gw={w['gateway_drift']:.2f}, spike={w['traffic_spike']:.2f}, sock={w['socket_surge']:.2f}"
        )
        self.root.after(0, lambda t=txt: self.weights_var.set(t))

    def _set_cot_lines(self, lines: list[str]):
        joined = "\n".join(lines)
        self.last_cot_summary = joined

        def _write():
            self.cot_box.configure(state=tk.NORMAL)
            self.cot_box.delete("1.0", tk.END)
            self.cot_box.insert(tk.END, joined)
            self.cot_box.configure(state=tk.DISABLED)

        self.root.after(0, _write)

    def reset_weights(self):
        self.engine.weights = dict(PredictiveThreatEngine.DEFAULT_WEIGHTS)
        self.engine.learning_steps = 0
        self.engine.successful_stabilizations = 0
        self.engine.save_weights()
        self._update_weights_label()
        self.log("Reset online learning weights to defaults.")
        self.save_state(force=True)

    def reload_interfaces(self):
        """Non-blocking interface rescan on a background worker."""
        preferred = self.iface_var.get().strip()

        def _worker():
            detected = list_all_interfaces_with_macs()
            names = [item["name"] for item in detected]
            chosen = preferred
            if chosen not in names and names:
                eth_first = next((item["name"] for item in detected if not item["is_wifi"]), names[0])
                chosen = eth_first

            def _apply():
                self.iface_map = {item["name"]: bool(item["is_wifi"]) for item in detected}
                for row_id in self.iface_tree.get_children():
                    self.iface_tree.delete(row_id)
                for item in detected:
                    self.iface_tree.insert(
                        "",
                        tk.END,
                        values=(item["name"], item["kind"], item["mac"], item["status"]),
                    )
                if chosen:
                    self.iface_var.set(chosen)
                self._on_iface_change()

            self.root.after(0, _apply)

        threading.Thread(target=_worker, daemon=True).start()

    def _on_tree_double_click(self, _event):
        sel = self.iface_tree.selection()
        if not sel:
            return
        vals = self.iface_tree.item(sel[0], "values")
        if vals:
            self.iface_var.set(vals[0])
            self._on_iface_change()
            self.log(f"Selected interface '{vals[0]}' ({vals[1]}) from list.")
            self.save_state(force=True)

    def _on_iface_change(self):
        iface = self.iface_var.get().strip()
        if iface in self.iface_map:
            self.wifi_mode_var.set(self.iface_map[iface])
        self._apply_interface_override_if_any(iface)
        self.last_gw_ip = None
        self.last_gw_mac = None
        self.last_bytes = None
        self.last_conns = None
        self.anomaly_streak = 0
        self.refresh_main_status()

    def _get_allowlist(self) -> tuple[set[str], list[ipaddress._BaseNetwork]]:
        return parse_allowlist(self.allowlist_var.get())

    def refresh_foreign_stats(self):
        threading.Thread(target=self._refresh_foreign_stats_worker, daemon=True).start()

    def _refresh_foreign_stats_worker(self):
        allow_ips, allow_nets = self._get_allowlist()
        cnt, samples = collect_foreign_ips(allow_ips, allow_nets)
        vel, accel = self.engine.record_foreign_sample(cnt)
        self.current_foreign_count = cnt
        self.current_foreign_samples = samples[:8]
        self.current_velocity_10s = vel
        self.current_accel_10s = accel

        try:
            max_f = self._parse_max_foreign()
        except Exception:
            max_f = 25

        pred = self.engine.predict(cnt, max_f, vel, [], accel)
        self.last_prediction = pred
        sample_str = f" [{', '.join(samples[:2])}]" if samples else ""
        stat_txt = f"Foreign: {cnt} (d/10s:{vel:+.1f}) | Threat: {pred['score']:.2f}{sample_str}"
        self.root.after(0, lambda t=stat_txt: self.foreign_stat_var.set(t))
        self._set_cot_lines(pred["cot_steps"])
        return cnt, samples

    def _append_log_direct(self, line: str):
        self.recent_log_lines.append(line)
        self.log_box.configure(state=tk.NORMAL)
        self.log_box.insert(tk.END, f"{line}\n")
        self.log_box.see(tk.END)
        self.log_box.configure(state=tk.DISABLED)

    def log(self, msg: str):
        ts = time.strftime("%H:%M:%S")
        self.root.after(0, lambda m=f"[{ts}] {msg}": self._append_log_direct(m))

    def append_ai(self, speaker: str, text: str):
        def _append():
            self.ai_chat.configure(state=tk.NORMAL)
            self.ai_chat.insert(tk.END, f"{speaker}: {text}\n\n")
            self.ai_chat.see(tk.END)
            self.ai_chat.configure(state=tk.DISABLED)

        self.root.after(0, _append)

    def randomize_target_mac(self):
        self.target_mac_var.set(generate_valid_mac())

    def manual_self_heal(self):
        iface = self.iface_var.get().strip()
        if not iface:
            return
        target = self.target_mac_var.get().strip() or None
        rollback = self.prev_mac_by_iface.get(iface) or self.real_mac_by_iface.get(iface)
        threading.Thread(
            target=self._run_self_heal,
            args=(iface, self.wifi_mode_var.get(), target, rollback),
            daemon=True,
        ).start()

    def _run_self_heal(self, iface: str, is_wifi: bool, fallback_mac: str | None, rollback_mac: str | None = None):
        ok, msg = self_heal_interface(iface, is_wifi, fallback_mac, rollback_mac=rollback_mac)
        self.log(f"[self-heal] {msg}")
        self.refresh_main_status()
        return ok

    def apply_once(self):
        iface = self.iface_var.get().strip()
        target = self.target_mac_var.get().strip() or generate_valid_mac()
        if not iface:
            messagebox.showwarning("Missing Interface", "Please click an adapter row in the HUD first.")
            return
        threading.Thread(
            target=self._perform_rotation,
            args=(iface, target, self.wifi_mode_var.get(), self.dhcp_refresh_var.get(), "manual", []),
            daemon=True,
        ).start()

    def _perform_rotation(
        self,
        iface: str,
        target_mac: str,
        is_wifi: bool,
        refresh_dhcp: bool,
        reason: str,
        active_features: list[str] | None = None,
    ):
        foreign_before = self.current_foreign_count
        prior_mac = get_current_mac(iface)
        ok, msg = set_mac_address(iface, target_mac, is_wifi=is_wifi, refresh_dhcp=refresh_dhcp)
        self.log(f"[{reason}] {msg}")

        if not ok and self.auto_heal_var.get():
            rb = prior_mac if prior_mac != "Unknown" else self.real_mac_by_iface.get(iface)
            healed, h_msg = self_heal_interface(iface, is_wifi, fallback_mac=target_mac, rollback_mac=rb)
            self.log(f"[auto-fix] {h_msg}")
            if healed and get_current_mac(iface).upper() == normalize_mac(target_mac):
                ok = True
                msg = f"{msg} [recovered via auto-fix]"

        append_audit_record(
            {
                "interface": iface,
                "target_mac": target_mac,
                "reason": reason,
                "success": ok,
                "detail": msg,
                "foreign_before": foreign_before,
                "threat_score": self.last_prediction.get("score", 0.0),
                "weights": self.engine.weights,
            }
        )

        if ok:
            if prior_mac != "Unknown":
                self.prev_mac_by_iface[iface] = prior_mac
            stamp = time.strftime("%Y-%m-%d %H:%M:%S")
            self.last_mac_changed = stamp
            self.last_changed_by_iface[iface] = stamp
            self.anomaly_streak = 0
            self.engine.register_rotation_outcome(foreign_before, active_features or [])
            self.last_gw_ip = None
            self.last_gw_mac = None
            self.last_bytes = None
            self.last_conns = None
            self.refresh_main_status()
            self.root.after(0, self.randomize_target_mac)
            self.save_state(force=True)
        elif reason == "manual":
            self.root.after(0, lambda: messagebox.showerror("MAC Rotation Failed", msg))

    def _parse_max_foreign(self) -> int:
        val = int(self.max_foreign_var.get().strip())
        if val < 0:
            raise ValueError("Max foreign connections must be 0 or greater.")
        return val

    def _parse_pred_cutoff(self) -> float:
        val = float(self.pred_cutoff_var.get().strip())
        if not (0.05 <= val <= 0.99):
            raise ValueError("Predictive cutoff must be between 0.05 and 0.99.")
        return val

    def _evaluate_policy_triggers(
        self,
        policy: str,
        foreign_cnt: int,
        max_foreign: int,
        pred_cutoff: float,
        anom_reasons: list[str],
        pred: dict,
        accel: float = 0.0,
    ) -> list[str]:
        triggers: list[str] = []
        foreign_exceeded = foreign_cnt > max_foreign
        has_anom = len(anom_reasons) > 0
        pred_hit = pred["score"] >= pred_cutoff
        accel_hit = accel >= 2.0

        if policy == "Strict Anomaly Only":
            if has_anom:
                triggers.extend(anom_reasons)
        elif policy == "High-Foreign Surge Only":
            if foreign_exceeded:
                triggers.append(f"foreign conns {foreign_cnt} > {max_foreign}")
        elif policy == "Predictive Score Threshold":
            if pred_hit:
                triggers.append(f"predictive score {pred['score']:.3f} >= {pred_cutoff:.2f}")
        elif policy == "Acceleration Surge":
            if accel_hit or pred_hit:
                triggers.append(f"accel={accel:+.1f}/10s, score={pred['score']:.3f}")
        else:
            if foreign_exceeded:
                triggers.append(f"foreign conns {foreign_cnt} > {max_foreign}")
            if has_anom:
                triggers.extend(anom_reasons)
            if pred_hit and not triggers:
                triggers.append(f"predictive score {pred['score']:.3f} >= {pred_cutoff:.2f}")

        return triggers

    def start_rotation(self):
        try:
            interval = int(self.interval_var.get().strip())
            max_foreign = self._parse_max_foreign()
            pred_cutoff = self._parse_pred_cutoff()
            self._parse_baseline_params()
            self._parse_min_streak()
            if interval < 15 and self.wifi_mode_var.get():
                raise ValueError("For Wi-Fi mode, use at least 15s so Wi-Fi/DHCP can settle.")
            if interval < 5:
                raise ValueError("Check interval must be at least 5 seconds.")
        except ValueError as exc:
            messagebox.showerror("Invalid Guard Settings", str(exc))
            return

        iface = self.iface_var.get().strip()
        if not iface:
            messagebox.showwarning("Missing Interface", "Please enter a network interface.")
            return

        self.running = True
        self.stop_event.clear()
        self.start_btn.configure(state=tk.DISABLED)
        self.stop_btn.configure(state=tk.NORMAL)
        self.save_state(force=True)
        self.log(
            f"Started Guard on {iface} (every {interval}s, policy='{self.policy_var.get()}', "
            f"max_foreign={max_foreign}, pred_cutoff={pred_cutoff:.2f})."
        )

        threading.Thread(
            target=self._rotation_loop,
            args=(iface, interval, max_foreign, pred_cutoff, self.wifi_mode_var.get(), self.dhcp_refresh_var.get()),
            daemon=True,
        ).start()

    def stop_rotation(self):
        self.running = False
        self.stop_event.set()
        self.start_btn.configure(state=tk.NORMAL)
        self.stop_btn.configure(state=tk.DISABLED)
        self.countdown_var.set("Guard: Stopped")
        self.log("Stopped Guard loop.")
        self.save_state(force=True)

    def _rotation_loop(
        self, iface: str, interval: int, max_foreign: int, pred_cutoff: float, is_wifi: bool, refresh_dhcp: bool
    ):
        while not self.stop_event.is_set():
            anom_reasons = self._detect_anomaly_reasons(iface, self._get_byte_spike_threshold_default())
            self._process_ip_intelligence(iface, is_wifi, refresh_dhcp, anom_reasons)

            f_cnt = self.current_foreign_count
            vel = self.current_velocity_10s
            accel = self.current_accel_10s
            f_samples = self.current_foreign_samples

            outcome_note = self.engine.evaluate_outcome(f_cnt, anom_reasons)
            if outcome_note:
                self.log(f"[learn] {outcome_note}")
                self._update_weights_label()

            pred = self.engine.predict(f_cnt, max_foreign, vel, anom_reasons, accel)
            self.last_prediction = pred

            policy = self.policy_var.get()
            triggers = self._evaluate_policy_triggers(policy, f_cnt, max_foreign, pred_cutoff, anom_reasons, pred, accel)
            decision_line = (
                f"5. Decision: ROTATE via [{', '.join(triggers)}]."
                if (not self.require_trigger_var.get() or triggers)
                else f"5. Decision: HOLD MAC (score={pred['score']:.3f} < {pred_cutoff:.2f}, no policy trigger)."
            )
            self._set_cot_lines(pred["cot_steps"] + [decision_line])

            self.root.after(
                0,
                lambda c=f_cnt, v=vel, sc=pred["score"], s=f_samples: self.foreign_stat_var.set(
                    f"Foreign: {c} (d/10s:{v:+.1f}) | Threat: {sc:.2f}"
                    + (f" [{', '.join(s[:2])}]" if s else "")
                ),
            )

            if not self.require_trigger_var.get() or triggers:
                reason_str = ", ".join(triggers) if triggers else "unconditional mode"
                next_mac = generate_valid_mac()
                self.root.after(0, lambda m=next_mac: self.target_mac_var.set(m))
                self._perform_rotation(
                    iface,
                    next_mac,
                    is_wifi,
                    refresh_dhcp,
                    f"guard: {reason_str}",
                    active_features=pred["active_features"],
                )
            else:
                self.log(
                    f"[guard] Calm ({f_cnt}/{max_foreign} foreign, score={pred['score']:.2f}) — holding MAC."
                )

            self.save_state()

            for rem in range(interval, 0, -1):
                if self.stop_event.is_set():
                    return
                self.root.after(0, lambda r=rem: self.countdown_var.set(f"Guard: next check in {r}s"))
                time.sleep(1)

    def _get_byte_spike_threshold_default(self) -> float:
        try:
            mb = float(self.mb_spike_var.get().strip())
            return max(1.0, mb) * 1024 * 1024
        except Exception:
            return 50.0 * 1024 * 1024

    def start_anomaly_mode(self):
        try:
            poll_sec = int(self.poll_sec_var.get().strip())
            cooldown_sec = int(self.cooldown_var.get().strip())
            mb_spike = float(self.mb_spike_var.get().strip())
            max_foreign = self._parse_max_foreign()
            pred_cutoff = self._parse_pred_cutoff()
            min_streak = self._parse_min_streak()
            self._parse_baseline_params()
            if poll_sec < 2 or cooldown_sec < 10 or mb_spike <= 0:
                raise ValueError("Use poll >= 2s, cooldown >= 10s, and MB spike > 0.")
        except ValueError as exc:
            messagebox.showerror("Invalid Anomaly Settings", str(exc))
            return

        iface = self.iface_var.get().strip()
        if not iface:
            messagebox.showwarning("Missing Interface", "Please select a network interface.")
            return

        self.anomaly_running = True
        self.anomaly_stop_event.clear()
        self.anom_start_btn.configure(state=tk.DISABLED)
        self.anom_stop_btn.configure(state=tk.NORMAL)
        self.root.after(0, lambda: self.anom_status_var.set("Anomaly: Monitoring"))
        self.save_state(force=True)
        self.log(
            f"Anomaly mode enabled on {iface} (poll={poll_sec}s, max_foreign={max_foreign}, "
            f"spike={mb_spike}MB, streak={min_streak}, cooldown={cooldown_sec}s)."
        )

        threading.Thread(
            target=self._anomaly_loop,
            args=(iface, poll_sec, cooldown_sec, mb_spike * 1024 * 1024, max_foreign, pred_cutoff, min_streak),
            daemon=True,
        ).start()

    def stop_anomaly_mode(self):
        self.anomaly_running = False
        self.anomaly_stop_event.set()
        self.anom_start_btn.configure(state=tk.NORMAL)
        self.anom_stop_btn.configure(state=tk.DISABLED)
        self.root.after(0, lambda: self.anom_status_var.set("Anomaly: Off"))
        self.log("Anomaly mode disabled.")
        self.save_state(force=True)

    def _detect_anomaly_reasons(self, iface: str, byte_spike_threshold: float) -> list[str]:
        reasons: list[str] = []

        if self.detect_gw_var.get():
            gw_ip, gw_mac = get_gateway_and_mac(iface)
            if self.last_gw_ip and gw_ip and gw_ip != self.last_gw_ip:
                reasons.append(f"Gateway IP changed ({self.last_gw_ip} -> {gw_ip})")
            if (
                self.last_gw_ip
                and gw_ip == self.last_gw_ip
                and self.last_gw_mac
                and gw_mac
                and gw_mac != self.last_gw_mac
            ):
                reasons.append(f"Gateway {gw_ip} MAC flipped ({self.last_gw_mac} -> {gw_mac})")
            if gw_ip:
                self.last_gw_ip = gw_ip
            if gw_mac:
                self.last_gw_mac = gw_mac

        if self.detect_spike_var.get():
            cur_bytes, cur_conns = get_interface_bytes_and_conns(iface)
            if self.last_bytes is not None and cur_bytes >= self.last_bytes:
                delta_bytes = cur_bytes - self.last_bytes
                if delta_bytes >= byte_spike_threshold:
                    reasons.append(f"Traffic burst (+{delta_bytes / (1024 * 1024):.1f} MB)")
            if self.last_conns is not None and self.last_conns > 0:
                if cur_conns - self.last_conns >= 40 and cur_conns >= self.last_conns * 2:
                    reasons.append(f"Connection surge ({self.last_conns} -> {cur_conns})")
            self.last_bytes = cur_bytes
            self.last_conns = cur_conns

        return reasons

    def _anomaly_loop(
        self,
        iface: str,
        poll_sec: int,
        cooldown_sec: int,
        byte_spike_threshold: float,
        max_foreign: int,
        pred_cutoff: float,
        min_streak: int,
    ):
        while not self.anomaly_stop_event.is_set():
            anom_reasons = self._detect_anomaly_reasons(iface, byte_spike_threshold)
            self._process_ip_intelligence(iface, self.wifi_mode_var.get(), self.dhcp_refresh_var.get(), anom_reasons)

            f_cnt = self.current_foreign_count
            vel = self.current_velocity_10s
            accel = self.current_accel_10s
            f_samples = self.current_foreign_samples

            outcome_note = self.engine.evaluate_outcome(f_cnt, anom_reasons)
            if outcome_note:
                self.log(f"[learn] {outcome_note}")
                self._update_weights_label()

            pred = self.engine.predict(f_cnt, max_foreign, vel, anom_reasons, accel)
            self.last_prediction = pred

            reasons: list[str] = list(anom_reasons)
            if f_cnt > max_foreign:
                reasons.append(f"Foreign connections {f_cnt} > {max_foreign}")
            if pred["score"] >= pred_cutoff and not reasons:
                reasons.append(f"Predictive score {pred['score']:.3f} >= {pred_cutoff:.2f}")

            self.root.after(
                0,
                lambda c=f_cnt, v=vel, sc=pred["score"], s=f_samples: self.foreign_stat_var.set(
                    f"Foreign: {c} (d/10s:{v:+.1f}) | Threat: {sc:.2f}"
                    + (f" [{', '.join(s[:2])}]" if s else "")
                ),
            )

            now = time.time()
            rem_cd = max(0, int(cooldown_sec - (now - self.last_anomaly_rotation_ts)))

            if reasons:
                self.anomaly_streak += 1
                summary = "; ".join(reasons)
                self._set_cot_lines(
                    pred["cot_steps"]
                    + [f"5. Decision: SIGNAL streak={self.anomaly_streak}/{min_streak} ({summary}), cooldown_rem={rem_cd}s."]
                )
                if self.anomaly_streak < min_streak:
                    self.log(f"[streak {self.anomaly_streak}/{min_streak}] Observing signal: {summary}")
                elif rem_cd > 0:
                    self.log(f"Cooldown active ({rem_cd}s remaining) — skipping immediate rotation.")
                else:
                    self.last_anomaly_rotation_ts = now
                    next_mac = generate_valid_mac()
                    self.root.after(0, lambda m=next_mac: self.target_mac_var.set(m))
                    self._perform_rotation(
                        iface,
                        next_mac,
                        self.wifi_mode_var.get(),
                        self.dhcp_refresh_var.get(),
                        f"anomaly: {summary}",
                        active_features=pred["active_features"],
                    )
                    rem_cd = cooldown_sec
            else:
                self.anomaly_streak = 0
                self._set_cot_lines(pred["cot_steps"] + ["5. Decision: NORMAL (no anomaly or surge trigger)."])

            status_txt = f"Anomaly: Cooldown {rem_cd}s" if rem_cd > 0 else "Anomaly: Monitoring"
            self.root.after(0, lambda s=status_txt: self.anom_status_var.set(s))
            self.save_state()

            for _ in range(poll_sec):
                if self.anomaly_stop_event.is_set():
                    return
                time.sleep(1)

    def _context_snapshot(self) -> dict:
        pending_susp = sum(1 for v in self.ip_mgr.suspicious.values() if v.get("status") == "pending")
        iface = self.iface_var.get().strip()
        return {
            "os": platform.system(),
            "interface": iface,
            "is_wifi": self.wifi_mode_var.get(),
            "real_mac": self.real_mac_by_iface.get(iface, "Unknown"),
            "current_mac": self.current_mac_var.get(),
            "last_mac_changed": self.last_changed_by_iface.get(iface, self.last_mac_changed),
            "policy": self.policy_var.get(),
            "foreign_connections": self.current_foreign_count,
            "foreign_velocity_per_10s": round(self.current_velocity_10s, 2),
            "foreign_accel_per_10s": round(self.current_accel_10s, 2),
            "max_foreign_connections": self.max_foreign_var.get().strip(),
            "baseline_ip_count": len(self.ip_mgr.baseline),
            "pending_suspicious_ips": pending_susp,
            "blocked_ip_count": len(self.ip_mgr.blocked),
            "unreviewed_hours": self.unreviewed_hours_var.get().strip(),
            "predictive_score": self.last_prediction.get("score", 0.0),
            "projected_foreign_20s": self.last_prediction.get("projected_foreign_20s", 0),
            "hold_risk": self.last_prediction.get("hold_risk", 0.0),
            "rotate_gain": self.last_prediction.get("rotate_gain", 0.0),
            "learning_weights": self.engine.weights,
            "cot_trace": self.last_cot_summary,
            "last_gateway_ip": self.last_gw_ip,
            "last_gateway_mac": self.last_gw_mac,
            "guard_active": self.running,
            "anomaly_mode_active": self.anomaly_running,
            "state_file": STATE_FILE,
        }

    def ask_ai(self):
        prompt = self.ai_prompt_var.get().strip()
        if not prompt:
            return
        self.ai_prompt_var.set("")
        self.append_ai("You", prompt)
        assistant = AIAssistant(self.api_key_var.get(), self.base_url_var.get(), self.model_var.get())
        ctx = self._context_snapshot()

        def _run():
            try:
                reply = assistant.ask(prompt, ctx)
            except Exception as exc:
                reply = f"AI request error: {exc}"
            self.append_ai("AI", reply)

        threading.Thread(target=_run, daemon=True).start()

    def ai_reasoning_audit(self):
        self.ai_prompt_var.set(
            "Audit my saved memory, baseline IPs, suspicious IP queue, chain-of-thought trace, counterfactuals, predictive threat score, and learned weights."
        )
        self.ask_ai()


if __name__ == "__main__":
    ensure_admin()
    root = tk.Tk()
    app = MacRotatorApp(root)
    root.mainloop()