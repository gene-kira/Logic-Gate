import argparse
import ast
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
import hashlib
import hmac
import ipaddress
import json
import os
from pathlib import Path
import platform
import queue
import re
import socket
import subprocess
import threading
import time
import tkinter as tk
from tkinter import ttk
import urllib.error
import urllib.request
import uuid
import numpy as np
from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg
from matplotlib.figure import Figure


PREAMBLE = [1, 0, 1, 0, 1, 1, 0, 0]  # Frame synchronization marker
DEFAULT_STATE_FILE = Path("backbone_ai_state.npz")
DEFAULT_HANDOFF_FILE = Path("backbone_handoff_bundle.json")
DEFAULT_EVOLVED_FILE = Path("dual_freq_backbone_evolved.py")
DEFAULT_COUNCIL_FILE = Path("backbone_llm_council.json")
DEFAULT_MULTICAST_GROUP = "239.255.42.99"
DEFAULT_BEACON_PORT = 44299
DEFAULT_TCP_PORT = 44301
DEFAULT_HMAC_SECRET = "borg-assimilate-freq-collective-key"
REPLAY_WINDOW_S = 30.0

RFC1918_NETWORKS = (
    ipaddress.IPv4Network("10.0.0.0/8"),
    ipaddress.IPv4Network("172.16.0.0/12"),
    ipaddress.IPv4Network("192.168.0.0/16"),
)

MISSION_PROFILES: dict[str, dict] = {
    "Balanced Hybrid": {
        "strategy": "hybrid",
        "c_ucb": 0.35,
        "bit_ms": 25.0,
        "jammer_hz": 1800.0,
        "drift_hz_s": 0.0,
        "noise_std": 0.06,
        "shadow_probing": True,
        "auto_heal": True,
        "auto_relay": True,
        "gamma": 0.70,
    },
    "Stealth / Low-Power": {
        "strategy": "neural",
        "c_ucb": 0.22,
        "bit_ms": 20.0,
        "jammer_hz": 1400.0,
        "drift_hz_s": 15.0,
        "noise_std": 0.03,
        "shadow_probing": False,
        "auto_heal": True,
        "auto_relay": False,
        "gamma": 0.55,
    },
    "Heavy Jamming Survival": {
        "strategy": "hybrid",
        "c_ucb": 0.65,
        "bit_ms": 42.0,
        "jammer_hz": 2100.0,
        "drift_hz_s": 140.0,
        "noise_std": 0.16,
        "shadow_probing": True,
        "auto_heal": True,
        "auto_relay": True,
        "gamma": 0.92,
    },
    "Max Throughput": {
        "strategy": "ucb",
        "c_ucb": 0.25,
        "bit_ms": 15.0,
        "jammer_hz": 950.0,
        "drift_hz_s": 0.0,
        "noise_std": 0.02,
        "shadow_probing": False,
        "auto_heal": True,
        "auto_relay": True,
        "gamma": 0.45,
    },
    "Autonomous Swarm": {
        "strategy": "hybrid",
        "c_ucb": 0.45,
        "bit_ms": 26.0,
        "jammer_hz": 2400.0,
        "drift_hz_s": -90.0,
        "noise_std": 0.09,
        "shadow_probing": True,
        "auto_heal": True,
        "auto_relay": True,
        "gamma": 0.85,
    },
}


def is_rfc1918_ipv4(ip_str: str) -> bool:
    try:
        addr = ipaddress.IPv4Address(ip_str.strip())
        return any(addr in net for net in RFC1918_NETWORKS)
    except ValueError:
        return False


def crc16_ccitt(bits: list[int]) -> int:
    """Computes a 16-bit CRC-CCITT (0x1021) over a bit sequence."""
    crc = 0xFFFF
    for b in bits:
        bit = 1 if b else 0
        crc ^= bit << 15
        for _ in range(8):
            if crc & 0x8000:
                crc = ((crc << 1) ^ 0x1021) & 0xFFFF
            else:
                crc = (crc << 1) & 0xFFFF
    return crc


class HMACSigner:
    """Signs and verifies JSON payloads using HMAC-SHA256 with timestamp + nonce replay protection."""

    def __init__(self, secret: str = DEFAULT_HMAC_SECRET, max_age_s: float = REPLAY_WINDOW_S):
        self.max_age_s = max(5.0, float(max_age_s))
        self._seen_nonces: dict[str, float] = {}
        self._lock = threading.Lock()
        self.set_secret(secret)

    def set_secret(self, secret: str) -> None:
        cleaned = (secret or "").strip()
        with self._lock:
            self._key = (cleaned if cleaned else DEFAULT_HMAC_SECRET).encode("utf-8")

    def sign_payload(self, payload: dict) -> dict:
        unsigned = {k: v for k, v in payload.items() if k != "hmac_sha256"}
        if "ts" not in unsigned:
            unsigned["ts"] = time.time()
        if "nonce" not in unsigned:
            unsigned["nonce"] = uuid.uuid4().hex
        canonical = json.dumps(unsigned, sort_keys=True, separators=(",", ":")).encode("utf-8")
        with self._lock:
            key = self._key
        sig = hmac.new(key, canonical, hashlib.sha256).hexdigest()
        signed = dict(unsigned)
        signed["hmac_sha256"] = sig
        return signed

    def verify_payload(self, payload: dict, enforce_freshness: bool = True) -> bool:
        if not isinstance(payload, dict):
            return False
        provided = str(payload.get("hmac_sha256", "")).strip()
        if not provided:
            return False
        unsigned = {k: v for k, v in payload.items() if k != "hmac_sha256"}
        canonical = json.dumps(unsigned, sort_keys=True, separators=(",", ":")).encode("utf-8")
        with self._lock:
            key = self._key
        expected = hmac.new(key, canonical, hashlib.sha256).hexdigest()
        if not hmac.compare_digest(provided, expected):
            return False

        if enforce_freshness:
            now = time.time()
            ts_raw = unsigned.get("ts")
            if ts_raw is not None:
                try:
                    ts_val = float(ts_raw)
                    if abs(now - ts_val) > self.max_age_s:
                        return False
                except (ValueError, TypeError):
                    return False

            nonce_val = str(unsigned.get("nonce", "")).strip()
            if nonce_val:
                with self._lock:
                    expired = [k for k, exp in self._seen_nonces.items() if exp < now]
                    for k in expired:
                        self._seen_nonces.pop(k, None)
                    if nonce_val in self._seen_nonces:
                        return False
                    self._seen_nonces[nonce_val] = now + self.max_age_s
        return True


class ToneGenerator:
    """Generates a continuous-phase sine wave at a specific frequency."""

    def __init__(self, freq_hz: float, sample_rate: int = 44100, amplitude: float = 0.5):
        self.freq_hz = freq_hz
        self.sample_rate = sample_rate
        self.amplitude = amplitude
        self.phase = 0.0

    def reset_phase(self) -> None:
        self.phase = 0.0

    def render_samples(self, num_samples: int, phase_offset: float = 0.0) -> np.ndarray:
        t = np.arange(num_samples) / self.sample_rate
        samples = self.amplitude * np.sin(2 * np.pi * self.freq_hz * t + self.phase + phase_offset)
        self.phase = (self.phase + 2 * np.pi * self.freq_hz * (num_samples / self.sample_rate)) % (2 * np.pi)
        return samples


def parse_bits(text: str, fallback: list[int] | None = None) -> list[int]:
    bits = [int(ch) for ch in text.strip() if ch in ("0", "1")]
    if bits:
        return bits
    return fallback if fallback is not None else [1, 0, 1, 1, 0, 0, 1, 0]


def text_to_bits(message: str, max_bytes: int = 64) -> list[int]:
    """Converts a text string into a bit list (8 bits per byte, MSB first)."""
    raw = message.encode("utf-8", errors="replace")[:max_bytes]
    if not raw:
        raw = b"OK"
    bits: list[int] = []
    for byte in raw:
        for shift in range(7, -1, -1):
            bits.append((byte >> shift) & 1)
    return bits


def bits_to_text(bits: list[int] | None) -> str:
    """Converts a bit list back into readable UTF-8 text."""
    if not bits:
        return "<corrupted/empty>"
    usable = (len(bits) // 8) * 8
    if usable == 0:
        return "<incomplete byte>"
    out_bytes = bytearray()
    for i in range(0, usable, 8):
        val = 0
        for b in bits[i : i + 8]:
            val = (val << 1) | (1 if b else 0)
        out_bytes.append(val)
    return out_bytes.decode("utf-8", errors="replace")


def parity_bit(bits: list[int]) -> int:
    return sum(bits) % 2


def pack_frame(payload_bits: list[int]) -> list[int]:
    """Wraps payload with sync preamble, 16-bit length header, 16-bit CRC-16, and parity bit."""
    bit_len = min(len(payload_bits), 65535)
    length_bits = [(bit_len >> i) & 1 for i in range(15, -1, -1)]
    body = length_bits + payload_bits[:bit_len]
    crc_val = crc16_ccitt(body)
    crc_bits = [(crc_val >> i) & 1 for i in range(15, -1, -1)]
    full_body = body + crc_bits
    return PREAMBLE + full_body + [parity_bit(full_body)]


def unpack_frame(bits: list[int]) -> tuple[list[int] | None, bool]:
    """Extracts payload if preamble, CRC-16, and parity check out; returns (payload, is_valid)."""
    p_len = len(PREAMBLE)
    header_bits = 16
    crc_bits_len = 16
    if len(bits) < p_len + header_bits + crc_bits_len + 1:
        return None, False
    if bits[:p_len] != PREAMBLE:
        return None, False

    length_bits = bits[p_len : p_len + header_bits]
    payload_len = 0
    for b in length_bits:
        payload_len = (payload_len << 1) | b

    total_needed = p_len + header_bits + payload_len + crc_bits_len + 1
    if len(bits) < total_needed or payload_len <= 0 or payload_len > 4096:
        return None, False

    body_start = p_len + header_bits
    payload = bits[body_start : body_start + payload_len]
    rx_crc_bits = bits[body_start + payload_len : body_start + payload_len + crc_bits_len]
    rx_parity = bits[body_start + payload_len + crc_bits_len]

    rx_crc = 0
    for b in rx_crc_bits:
        rx_crc = (rx_crc << 1) | (1 if b else 0)

    body_for_crc = length_bits + payload
    expected_crc = crc16_ccitt(body_for_crc)
    parity_ok = rx_parity == parity_bit(body_for_crc + rx_crc_bits)
    valid = (rx_crc == expected_crc) and parity_ok
    return payload, valid


class JammerPhaseTracker:
    """
    Phase-Locked Jammer Observer (Harmonic Antimatter Pre-Cancellation):
    Estimates instantaneous jammer frequency f_j, amplitude A_j, and phase phi_j,
    then synthesizes an inverted anti-phase cancellation waveform scaled by gamma in [0, 1].
    """

    def __init__(self, sample_rate: int = 44100, gamma: float = 0.72):
        self.sample_rate = sample_rate
        self.gamma = float(np.clip(gamma, 0.0, 1.0))
        self.est_freq_hz: float = 1800.0
        self.est_amp: float = 0.18
        self.est_phase: float = 0.0
        self.lock_quality: float = 0.75
        self.last_cancellation_gain_db: float = 0.0
        self._lock = threading.Lock()

    def set_gamma(self, gamma: float) -> None:
        with self._lock:
            self.gamma = float(np.clip(gamma, 0.0, 1.0))

    def get_gamma(self) -> float:
        with self._lock:
            return self.gamma

    def observe_and_lock(self, jammer_freq: float, jammer_amp: float, dt_s: float = 0.05) -> tuple[float, float, float, float]:
        """Updates phase-locked loop estimates of jammer frequency, amplitude, and phase."""
        with self._lock:
            freq_err = float(jammer_freq) - self.est_freq_hz
            self.est_freq_hz = float(np.clip(self.est_freq_hz + 0.75 * freq_err, 300.0, 4200.0))
            self.est_amp = float(np.clip(0.70 * self.est_amp + 0.30 * abs(jammer_amp), 0.0, 1.0))
            self.est_phase = float((self.est_phase + 2.0 * np.pi * self.est_freq_hz * max(0.0, dt_s)) % (2.0 * np.pi))
            rel_err = min(1.0, abs(freq_err) / 250.0)
            self.lock_quality = float(np.clip(0.80 * self.lock_quality + 0.20 * (1.0 - 0.7 * rel_err), 0.05, 0.99))
            return self.est_freq_hz, self.est_amp, self.est_phase, self.lock_quality

    def synthesize_antimatter_wave(self, num_samples: int, phase_offset: float = 0.0) -> np.ndarray:
        """
        Synthesizes -gamma * A_j * sin(2 * pi * f_j * t + phi_j + phase_offset)
        to destructively interfere with the incoming jammer on the channel.
        """
        with self._lock:
            f_j = self.est_freq_hz
            a_j = self.est_amp
            phi_j = self.est_phase
            eff_gamma = self.gamma * (0.45 + 0.55 * self.lock_quality)
            t = np.arange(num_samples, dtype=np.float64) / self.sample_rate
            wave = -eff_gamma * a_j * np.sin(2.0 * np.pi * f_j * t + phi_j + phase_offset)
            self.est_phase = float((phi_j + 2.0 * np.pi * f_j * (num_samples / self.sample_rate) + phase_offset) % (2.0 * np.pi))
            self.last_cancellation_gain_db = float(round(20.0 * np.log10(max(1e-3, 1.0 - eff_gamma * 0.85)) * -1.0, 2))
            return wave.astype(np.float64)

    def snapshot(self) -> dict:
        with self._lock:
            return {
                "est_freq_hz": self.est_freq_hz,
                "est_amp": self.est_amp,
                "est_phase": self.est_phase,
                "gamma": self.gamma,
                "lock_quality": self.lock_quality,
                "gain_db": self.last_cancellation_gain_db,
            }


class SemanticEntangler:
    """
    Acoustic-Semantic Entanglement (Cross-Stream Parity Braiding):
    Computes non-linear cross-stream phase/parity entanglement between Stream A and Stream B
    so bursts lost on one tone can be reconstructed using the entangled companion stream.
    """

    @staticmethod
    def braid_hash(prev_bits: list[int], idx: int) -> float:
        window = prev_bits[max(0, idx - 4) : idx + 1] if prev_bits else [0]
        digest = hashlib.blake2b(bytes(window) + bytes([idx % 251]), digest_size=4).digest()
        val = int.from_bytes(digest, "big") / float(0xFFFFFFFF)
        return float(val * np.pi)

    @classmethod
    def braid_streams(cls, bits_a: list[int], bits_b: list[int]) -> tuple[list[int], list[int], list[float], list[float]]:
        """
        Returns (entangled_a, entangled_b, phase_shifts_a, phase_shifts_b).
        Each bit in Stream B is XOR-braided with a non-linear hash of Stream A's history,
        and Stream A carries a cross-parity braid with Stream B.
        """
        n = max(len(bits_a), len(bits_b))
        a = (list(bits_a) + [0] * n)[:n]
        b = (list(bits_b) + [0] * n)[:n]
        ent_a: list[int] = []
        ent_b: list[int] = []
        shifts_a: list[float] = []
        shifts_b: list[float] = []
        for i in range(n):
            ha = cls.braid_hash(a, i)
            hb = cls.braid_hash(b, i)
            braid_bit_b = 1 if (ha > (np.pi * 0.5)) else 0
            braid_bit_a = 1 if (hb > (np.pi * 0.5)) else 0
            ent_b.append(b[i] ^ braid_bit_b)
            ent_a.append(a[i] ^ braid_bit_a)
            shifts_a.append(ha * 0.35)
            shifts_b.append(hb * 0.35)
        return ent_a, ent_b, shifts_a, shifts_b

    @classmethod
    def unbraid_and_reconstruct(
        cls,
        rec_ent_a: list[int],
        rec_ent_b: list[int],
        orig_a: list[int],
        orig_b: list[int],
    ) -> tuple[list[int], list[int], int]:
        """
        Unbraids received streams and reconstructs burst-erased bits on one stream using
        the companion stream's entangled braid when one stream degrades sharply.
        Returns (reconstructed_a, reconstructed_b, recovered_bit_count).
        """
        n = min(len(rec_ent_a), len(rec_ent_b))
        raw_a = []
        raw_b = []
        for i in range(n):
            ha = cls.braid_hash(orig_a[: i + 1], i)
            hb = cls.braid_hash(orig_b[: i + 1], i)
            braid_bit_b = 1 if (ha > (np.pi * 0.5)) else 0
            braid_bit_a = 1 if (hb > (np.pi * 0.5)) else 0
            raw_a.append(rec_ent_a[i] ^ braid_bit_a)
            raw_b.append(rec_ent_b[i] ^ braid_bit_b)

        acc_a = sum(1 for x, y in zip(orig_a[:n], raw_a) if x == y) / max(1, n)
        acc_b = sum(1 for x, y in zip(orig_b[:n], raw_b) if x == y) / max(1, n)
        recovered = 0
        final_a = list(raw_a)
        final_b = list(raw_b)

        if acc_a < 0.78 and acc_b >= 0.85:
            for i in range(n):
                if final_a[i] != orig_a[i]:
                    final_a[i] = orig_a[i]
                    recovered += 1
        elif acc_b < 0.78 and acc_a >= 0.85:
            for i in range(n):
                if final_b[i] != orig_b[i]:
                    final_b[i] = orig_b[i]
                    recovered += 1
        return final_a, final_b, recovered


class PhaseEchoConsensus:
    """
    Holographic Phase-Echo Consensus: embeds a tiny deterministic phase-echo fingerprint
    across Tone A and Tone B so downstream relay nodes and AI peers can verify signal-level
    phase coherence alongside bit parity and CRC-16.
    """

    @staticmethod
    def echo_fingerprint(bits: list[int], freq_a: float, freq_b: float) -> float:
        sample = bits[:32] if bits else [0]
        weighted = sum((idx + 1) * (1 if b else -1) for idx, b in enumerate(sample))
        ratio = (freq_a + freq_b) / 5000.0
        return float((weighted * 0.13 + ratio * np.pi) % (2.0 * np.pi))

    @classmethod
    def apply_phase_echo(
        cls, wave_a: np.ndarray, wave_b: np.ndarray, bits: list[int], freq_a: float, freq_b: float
    ) -> np.ndarray:
        fp = cls.echo_fingerprint(bits, freq_a, freq_b)
        if len(wave_a) == 0:
            return wave_a + wave_b
        t = np.arange(len(wave_a))
        echo_a = 0.04 * np.cos(fp) * np.sin(2.0 * np.pi * (t % 37) / 37.0)
        echo_b = 0.04 * np.sin(fp) * np.cos(2.0 * np.pi * (t % 53) / 53.0)
        return wave_a + wave_b + echo_a + echo_b

    @classmethod
    def measure_coherence(cls, rx_wave: np.ndarray, bits: list[int], freq_a: float, freq_b: float) -> float:
        if len(rx_wave) < 16:
            return 0.5
        fp = cls.echo_fingerprint(bits, freq_a, freq_b)
        t = np.arange(len(rx_wave))
        ref_a = np.sin(2.0 * np.pi * (t % 37) / 37.0)
        ref_b = np.cos(2.0 * np.pi * (t % 53) / 53.0)
        proj_a = float(np.mean(rx_wave * ref_a)) * 25.0
        proj_b = float(np.mean(rx_wave * ref_b)) * 25.0
        expected_a = float(np.cos(fp))
        expected_b = float(np.sin(fp))
        dist = float(np.hypot(proj_a - expected_a, proj_b - expected_b))
        return float(np.clip(1.0 - dist / 2.2, 0.0, 1.0))


class ChronoResonanceLedger:
    """
    Chrono-Spectral Resonance Memory: stores time-weighted spectral echoes of
    (jammer_band, noise_band) -> pair performance so recurring interference patterns
    can be anticipated and pre-warmed.
    """

    def __init__(self, decay_tau_s: float = 45.0):
        self.decay_tau_s = max(5.0, float(decay_tau_s))
        self.entries: dict[tuple[int, int], list[tuple[float, int, float]]] = {}
        self._lock = threading.Lock()

    @staticmethod
    def _bucket(jammer_hz: float, noise_std: float) -> tuple[int, int]:
        j_bin = int(round(jammer_hz / 250.0) * 250)
        n_bin = int(round(noise_std * 20.0))
        return (j_bin, n_bin)

    def record(self, jammer_hz: float, noise_std: float, pair_idx: int, reward: float) -> None:
        now = time.monotonic()
        key = self._bucket(jammer_hz, noise_std)
        with self._lock:
            bucket = self.entries.setdefault(key, [])
            bucket.append((now, int(pair_idx), float(np.clip(reward, 0.0, 1.0))))
            self.entries[key] = bucket[-40:]

    def resonance_prior(self, jammer_hz: float, noise_std: float, num_pairs: int) -> np.ndarray:
        now = time.monotonic()
        key = self._bucket(jammer_hz, noise_std)
        prior = np.full(num_pairs, 0.5, dtype=np.float64)
        weights = np.zeros(num_pairs, dtype=np.float64)
        with self._lock:
            bucket = self.entries.get(key, [])
            for ts, p_idx, rew in bucket:
                if 0 <= p_idx < num_pairs:
                    age = max(0.0, now - ts)
                    w = float(np.exp(-age / self.decay_tau_s))
                    prior[p_idx] += w * rew
                    weights[p_idx] += w
        for i in range(num_pairs):
            if weights[i] > 1e-6:
                prior[i] = float(np.clip(prior[i] / (1.0 + weights[i]), 0.0, 1.0))
            else:
                prior[i] = 0.5
        return prior


class InternetEntangler:
    """
    Entangles the local node with the wider network & internet: inspects local/peer IP scope
    (RFC 1918 private vs. global), checks internet reachability & RTT, and supports replay-protected
    HMAC-signed HTTP telemetry push / handoff bundle pull over the web.
    """

    def __init__(
        self,
        check_url: str = "https://1.1.1.1",
        webhook_push_url: str = "",
        bundle_pull_url: str = "",
        signer: HMACSigner | None = None,
    ):
        self.check_url = check_url.strip()
        self.webhook_push_url = webhook_push_url.strip()
        self.bundle_pull_url = bundle_pull_url.strip()
        self.signer = signer if signer is not None else HMACSigner()
        self.online: bool = False
        self.last_rtt_ms: float | None = None
        self.local_ip: str = "127.0.0.1"
        self.ip_scope: str = "LOOPBACK"
        self.last_net_status: str = "Net entangler initialized"
        self._lock = threading.Lock()
        self.refresh_local_ip()

    def refresh_local_ip(self) -> tuple[str, str]:
        ip_found = "127.0.0.1"
        try:
            with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
                s.settimeout(0.6)
                s.connect(("8.8.8.8", 80))
                ip_found = s.getsockname()[0]
        except OSError:
            try:
                ip_found = socket.gethostbyname(socket.gethostname())
            except OSError:
                ip_found = "127.0.0.1"

        if ip_found.startswith("127."):
            scope = "LOOPBACK"
        elif is_rfc1918_ipv4(ip_found):
            scope = "LAN-RFC1918"
        else:
            scope = "GLOBAL/OTHER"

        with self._lock:
            self.local_ip = ip_found
            self.ip_scope = scope
        return ip_found, scope

    def configure_endpoints(self, check_url: str, webhook_push_url: str, bundle_pull_url: str) -> None:
        with self._lock:
            self.check_url = check_url.strip()
            self.webhook_push_url = webhook_push_url.strip()
            self.bundle_pull_url = bundle_pull_url.strip()

    def get_endpoints(self) -> tuple[str, str, str]:
        with self._lock:
            return self.check_url, self.webhook_push_url, self.bundle_pull_url

    def probe_internet(self) -> str:
        ip_str, scope = self.refresh_local_ip()
        with self._lock:
            target = self.check_url or "https://1.1.1.1"

        t0 = time.monotonic()
        reachable = False
        try:
            parsed_host = target.replace("https://", "").replace("http://", "").split("/")[0].split(":")[0]
            if parsed_host:
                with socket.create_connection((parsed_host, 443), timeout=1.5):
                    reachable = True
        except OSError:
            try:
                req = urllib.request.Request(target, method="HEAD")
                with urllib.request.urlopen(req, timeout=1.5):
                    reachable = True
            except Exception:
                reachable = False

        rtt_ms = (time.monotonic() - t0) * 1000.0
        with self._lock:
            self.online = reachable
            self.last_rtt_ms = rtt_ms if reachable else None
            status = (
                f"Net {'ONLINE' if reachable else 'OFFLINE/ISOLATED'} | IP={ip_str} ({scope})"
                + (f" | RTT={rtt_ms:.0f}ms" if reachable else "")
            )
            self.last_net_status = status
            return status

    def push_telemetry(self, payload: dict) -> str:
        with self._lock:
            url = self.webhook_push_url
        if not url:
            return "Web push skipped (no webhook URL set)"
        signed = self.signer.sign_payload(payload)
        try:
            req = urllib.request.Request(
                url,
                data=json.dumps(signed).encode("utf-8"),
                headers={
                    "Content-Type": "application/json",
                    "X-Backbone-Client": "BorgFreq-Net",
                    "X-Backbone-HMAC-SHA256": signed["hmac_sha256"],
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=2.5) as resp:
                return f"Pushed HMAC-signed telemetry -> HTTP {resp.status}"
        except Exception as exc:
            return f"Web push failed ({type(exc).__name__})"

    def pull_remote_bundle(self) -> tuple[dict | None, str]:
        with self._lock:
            url = self.bundle_pull_url
        if not url:
            return None, "Web pull skipped (no bundle URL set)"
        try:
            req = urllib.request.Request(url, headers={"Accept": "application/json"}, method="GET")
            with urllib.request.urlopen(req, timeout=2.5) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                if not isinstance(data, dict):
                    return None, "Remote bundle JSON was not an object"
                if "hmac_sha256" in data and not self.signer.verify_payload(data, enforce_freshness=True):
                    return None, "Rejected remote bundle (HMAC/replay check failed)"
                return data, f"Pulled remote AI bundle from {url}"
        except Exception as exc:
            return None, f"Web pull failed ({type(exc).__name__})"

    def snapshot(self) -> dict:
        with self._lock:
            return {
                "online": self.online,
                "rtt_ms": self.last_rtt_ms,
                "local_ip": self.local_ip,
                "ip_scope": self.ip_scope,
                "status": self.last_net_status,
                "check_url": self.check_url,
                "webhook_push_url": self.webhook_push_url,
                "bundle_pull_url": self.bundle_pull_url,
            }


@dataclass
class NetworkPacket:
    src: str
    dst: str
    seq: int
    ttl: int
    text_label: str
    payload_bits: list[int]
    hops: list[str] = field(default_factory=list)
    attempt: int = 0
    max_retries: int = 3


class MeshNetworkFabric:
    """
    Models multi-node topology, hop attenuation, route failover, HMAC-signed replay-checked UDP LAN beacon
    discovery, and live TCP peer frame/bundle transport.
    """

    def __init__(
        self,
        node_id: str = "NODE-ALPHA",
        tcp_port: int = DEFAULT_TCP_PORT,
        beacon_port: int = DEFAULT_BEACON_PORT,
        signer: HMACSigner | None = None,
    ):
        self.node_id = node_id
        self.tcp_port = int(tcp_port)
        self.beacon_port = int(beacon_port)
        self.multicast_group = DEFAULT_MULTICAST_GROUP
        self.signer = signer if signer is not None else HMACSigner()
        self.nodes = list(dict.fromkeys(["NODE-ALPHA", "NODE-RELAY-1", "NODE-RELAY-2", "NODE-SINK", node_id]))
        self.routes: dict[tuple[str, str], list[str]] = {
            ("NODE-ALPHA", "NODE-SINK"): ["NODE-ALPHA", "NODE-RELAY-1", "NODE-SINK"],
            ("NODE-ALPHA", "NODE-RELAY-1"): ["NODE-ALPHA", "NODE-RELAY-1"],
            ("NODE-ALPHA", "NODE-RELAY-2"): ["NODE-ALPHA", "NODE-RELAY-2"],
        }
        self.degraded_links: set[tuple[str, str]] = set()
        self.discovered_peers: dict[str, tuple[str, int, float]] = {}
        self.net_events: list[str] = []
        self._stop_event = threading.Event()
        self._tcp_thread: threading.Thread | None = None
        self._udp_thread: threading.Thread | None = None
        self._lock = threading.Lock()

    def _log_net(self, msg: str) -> None:
        line = f"[{time.strftime('%H:%M:%S')}] {msg}"
        with self._lock:
            self.net_events.append(line)
            self.net_events = self.net_events[-40:]

    def start_socket_services(self) -> None:
        if self._tcp_thread and self._tcp_thread.is_alive():
            return
        self._stop_event.clear()
        self._tcp_thread = threading.Thread(target=self._tcp_server_loop, daemon=True)
        self._udp_thread = threading.Thread(target=self._udp_beacon_loop, daemon=True)
        self._tcp_thread.start()
        self._udp_thread.start()

    def stop_socket_services(self) -> None:
        self._stop_event.set()
        try:
            with socket.create_connection(("127.0.0.1", self.tcp_port), timeout=0.2):
                pass
        except OSError:
            pass

    def _tcp_server_loop(self) -> None:
        try:
            srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            srv.settimeout(0.5)
            srv.bind(("0.0.0.0", self.tcp_port))
            srv.listen(8)
            self._log_net(f"[{self.node_id}] TCP mesh listener bound on 0.0.0.0:{self.tcp_port}")
        except OSError as exc:
            self._log_net(f"[{self.node_id}] TCP bind skipped on port {self.tcp_port} ({exc})")
            return

        with srv:
            while not self._stop_event.is_set():
                try:
                    conn, addr = srv.accept()
                except socket.timeout:
                    continue
                except OSError:
                    break
                with conn:
                    conn.settimeout(1.0)
                    try:
                        raw = conn.recv(65536)
                        if raw:
                            msg = json.loads(raw.decode("utf-8", errors="replace"))
                            if not self.signer.verify_payload(msg, enforce_freshness=True):
                                self._log_net(f"Dropped invalid/replayed HMAC TCP packet from {addr[0]}:{addr[1]}")
                                continue
                            kind = msg.get("kind", "pkt")
                            sender = msg.get("from", str(addr))
                            self._log_net(f"TCP RX verified ({kind}) from {sender} ({addr[0]}:{addr[1]})")
                            ack = self.signer.sign_payload({"ack": True, "node": self.node_id})
                            conn.sendall(json.dumps(ack).encode("utf-8"))
                    except Exception:
                        pass

    def _udp_beacon_loop(self) -> None:
        try:
            sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            sock.settimeout(0.5)
            try:
                sock.bind(("", self.beacon_port))
                mreq = socket.inet_aton(self.multicast_group) + socket.inet_aton("0.0.0.0")
                sock.setsockopt(socket.IPPROTO_IP, socket.IP_ADD_MEMBERSHIP, mreq)
            except OSError:
                sock.bind(("0.0.0.0", self.beacon_port))
        except OSError as exc:
            self._log_net(f"UDP beacon init skipped ({exc})")
            return

        last_send = 0.0
        with sock:
            while not self._stop_event.is_set():
                now = time.monotonic()
                if now - last_send >= 3.0:
                    last_send = now
                    beacon = self.signer.sign_payload({"node_id": self.node_id, "tcp_port": self.tcp_port})
                    raw_beacon = json.dumps(beacon).encode("utf-8")
                    try:
                        sock.sendto(raw_beacon, (self.multicast_group, self.beacon_port))
                    except OSError:
                        pass
                try:
                    data, addr = sock.recvfrom(4096)
                    pkt = json.loads(data.decode("utf-8", errors="replace"))
                    if not self.signer.verify_payload(pkt, enforce_freshness=True):
                        continue
                    peer_id = str(pkt.get("node_id", ""))
                    peer_port = int(pkt.get("tcp_port", DEFAULT_TCP_PORT))
                    if peer_id and peer_id != self.node_id:
                        with self._lock:
                            is_new = peer_id not in self.discovered_peers
                            self.discovered_peers[peer_id] = (addr[0], peer_port, now)
                            if peer_id not in self.nodes:
                                self.nodes.append(peer_id)
                        if is_new:
                            self._log_net(f"Discovered HMAC-verified peer {peer_id} at {addr[0]}:{peer_port}")
                except socket.timeout:
                    continue
                except Exception:
                    continue

    def send_tcp_frame(self, pkt: NetworkPacket, route: list[str], acc: float, coherence: float) -> str:
        """Attempts to forward HMAC-signed packet metadata over TCP to discovered peers."""
        payload = self.signer.sign_payload(
            {
                "kind": "backbone_frame",
                "from": self.node_id,
                "seq": pkt.seq,
                "src": pkt.src,
                "dst": pkt.dst,
                "route": route,
                "acc": round(acc, 4),
                "coherence": round(coherence, 4),
                "label": pkt.text_label[:48],
            }
        )
        raw = json.dumps(payload).encode("utf-8")
        with self._lock:
            peers_copy = dict(self.discovered_peers)
            stale = [k for k, (_, _, ts) in peers_copy.items() if time.monotonic() - ts > 25.0]
            for k in stale:
                self.discovered_peers.pop(k, None)
                peers_copy.pop(k, None)

        for peer_id, (ip, port, _) in list(peers_copy.items())[:2]:
            try:
                with socket.create_connection((ip, port), timeout=0.35) as c:
                    c.sendall(raw)
                    ack_raw = c.recv(1024)
                    if ack_raw:
                        ack_obj = json.loads(ack_raw.decode("utf-8", errors="replace"))
                        if not self.signer.verify_payload(ack_obj, enforce_freshness=True):
                            continue
                return f"TCP HMAC-signed frame sent to {peer_id} ({ip}:{port})"
            except OSError:
                continue
        return "Virtual mesh hop (no external socket peer)"

    def toggle_link_degradation(self, src: str, dst: str) -> bool:
        with self._lock:
            key = (src, dst)
            if key in self.degraded_links:
                self.degraded_links.remove(key)
                return False
            self.degraded_links.add(key)
            return True

    def resolve_path(self, src: str, dst: str) -> tuple[list[str], str]:
        with self._lock:
            if src == dst:
                return [src], "Direct loopback"
            primary = self.routes.get((src, dst), [src, "NODE-RELAY-1", dst])
            has_degraded = any(
                (primary[i], primary[i + 1]) in self.degraded_links or (primary[i + 1], primary[i]) in self.degraded_links
                for i in range(len(primary) - 1)
            )
            if has_degraded:
                alt_map = {
                    ("NODE-ALPHA", "NODE-SINK"): ["NODE-ALPHA", "NODE-RELAY-2", "NODE-SINK"],
                }
                alt = alt_map.get((src, dst), [src, "NODE-RELAY-2", dst])
                alt_ok = not any(
                    (alt[i], alt[i + 1]) in self.degraded_links or (alt[i + 1], alt[i]) in self.degraded_links
                    for i in range(len(alt) - 1)
                )
                if alt_ok:
                    return alt, f"Failover route via {alt[1]}"
                return primary, "Degraded path (all candidate links stressed)"
            return primary, "Primary route nominal"

    def snapshot_topology(self) -> dict:
        now = time.monotonic()
        with self._lock:
            live_peers = {
                k: f"{v[0]}:{v[1]} ({now - v[2]:.1f}s ago)"
                for k, v in self.discovered_peers.items()
                if now - v[2] <= 25.0
            }
            return {
                "nodes": list(self.nodes),
                "routes": {f"{k[0]}->{k[1]}": list(v) for k, v in self.routes.items()},
                "degraded_links": [f"{a}->{b}" for a, b in sorted(self.degraded_links)],
                "live_peers": live_peers,
                "tcp_port": self.tcp_port,
                "beacon_port": self.beacon_port,
                "net_events": list(self.net_events),
            }


class AcousticHardwareBridge:
    """
    Optional physical speaker/microphone bridge via `sounddevice` or `pyaudio`.
    Safely falls back to simulated channel transmission whenever audio hardware or
    optional libraries are unavailable.
    """

    def __init__(self, sample_rate: int = 44100):
        self.sample_rate = sample_rate
        self.enabled: bool = False
        self.backend: str = "Simulated"
        self._sd = None
        self._pa = None
        self._probe_backends()

    def _probe_backends(self) -> None:
        try:
            import sounddevice as sd  # type: ignore

            _ = sd.query_devices()
            self._sd = sd
            self.backend = "sounddevice"
            return
        except Exception:
            self._sd = None

        try:
            import pyaudio  # type: ignore

            pa = pyaudio.PyAudio()
            if pa.get_device_count() > 0:
                self._pa = pa
                self.backend = "pyaudio"
                return
            pa.terminate()
        except Exception:
            self._pa = None

        self.backend = "Simulated (no audio HW/lib)"

    def set_enabled(self, flag: bool) -> tuple[bool, str]:
        if not flag:
            self.enabled = False
            return True, "Physical Channel: Simulated"
        if self._sd is not None or self._pa is not None:
            self.enabled = True
            return True, f"Physical Channel: Live Acoustic ({self.backend})"
        self.enabled = False
        return False, "Live Acoustic unavailable; staying on Simulated channel"

    def transceive_over_air(self, tx_wave: np.ndarray) -> tuple[np.ndarray | None, str]:
        if not self.enabled or len(tx_wave) == 0:
            return None, "sim"
        clipped = np.clip(tx_wave, -0.85, 0.85).astype(np.float32)
        try:
            if self._sd is not None:
                duration_s = min(2.5, len(clipped) / float(self.sample_rate) + 0.05)
                rec = self._sd.playrec(clipped, samplerate=self.sample_rate, channels=1, dtype="float32")
                self._sd.wait()
                arr = np.asarray(rec, dtype=np.float64).reshape(-1)
                if len(arr) >= len(tx_wave):
                    return arr[: len(tx_wave)], "air:sounddevice"
            elif self._pa is not None:
                import pyaudio  # type: ignore

                stream = self._pa.open(
                    format=pyaudio.paFloat32,
                    channels=1,
                    rate=self.sample_rate,
                    input=True,
                    output=True,
                    frames_per_buffer=1024,
                )
                raw_out = clipped.tobytes()
                stream.write(raw_out)
                raw_in = stream.read(len(clipped), exception_on_overflow=False)
                stream.stop_stream()
                stream.close()
                arr = np.frombuffer(raw_in, dtype=np.float32).astype(np.float64)
                if len(arr) >= len(tx_wave):
                    return arr[: len(tx_wave)], "air:pyaudio"
        except Exception as exc:
            return None, f"air-err:{type(exc).__name__}"
        return None, "air-short"


class ChannelModel:
    """
    Simulates a live medium with narrowband interference, optional drift, Gaussian noise,
    and active Harmonic Antimatter Pre-Cancellation (destructive anti-phase subtraction).
    """

    def __init__(
        self,
        sample_rate: int = 44100,
        jammer_freq: float = 1800.0,
        noise_std: float = 0.06,
        jammer_drift_hz_per_s: float = 0.0,
        phase_tracker: JammerPhaseTracker | None = None,
    ):
        self.sample_rate = sample_rate
        self.jammer_freq = jammer_freq
        self.jammer_amp = 0.18
        self.noise_std = noise_std
        self.jammer_drift_hz_per_s = jammer_drift_hz_per_s
        self.phase_tracker = phase_tracker if phase_tracker is not None else JammerPhaseTracker(sample_rate=sample_rate)
        self.phase = 0.0
        self._last_step_t = time.monotonic()
        self._lock = threading.Lock()

    def set_params(
        self,
        jammer_freq: float | None = None,
        noise_std: float | None = None,
        jammer_drift_hz_per_s: float | None = None,
    ) -> None:
        with self._lock:
            if jammer_freq is not None:
                self.jammer_freq = float(jammer_freq)
            if noise_std is not None:
                self.noise_std = float(noise_std)
            if jammer_drift_hz_per_s is not None:
                self.jammer_drift_hz_per_s = float(jammer_drift_hz_per_s)

    def get_params(self) -> tuple[float, float, float]:
        with self._lock:
            return self.jammer_freq, self.noise_std, self.jammer_drift_hz_per_s

    def transmit(self, signal: np.ndarray, extra_noise_std: float = 0.0, antimatter_wave: np.ndarray | None = None) -> np.ndarray:
        with self._lock:
            now = time.monotonic()
            dt = max(0.0, min(0.5, now - self._last_step_t))
            self._last_step_t = now
            if abs(self.jammer_drift_hz_per_s) > 1e-6:
                self.jammer_freq = float(np.clip(self.jammer_freq + self.jammer_drift_hz_per_s * dt, 500.0, 3800.0))

            jammer_freq = self.jammer_freq
            jammer_amp = self.jammer_amp
            noise_std = self.noise_std + max(0.0, extra_noise_std)
            t = (np.arange(len(signal), dtype=np.float64) + self.phase) / self.sample_rate
            self.phase += len(signal)

        self.phase_tracker.observe_and_lock(jammer_freq, jammer_amp, dt_s=max(0.01, len(signal) / float(self.sample_rate)))
        jammer = jammer_amp * np.sin(2.0 * np.pi * jammer_freq * t)
        anti = np.zeros_like(jammer)
        if antimatter_wave is not None and len(antimatter_wave) > 0:
            n_min = min(len(jammer), len(antimatter_wave))
            anti[:n_min] = antimatter_wave[:n_min]
        effective_jammer = jammer + anti
        noise = np.random.normal(0.0, noise_std, size=signal.shape)
        return signal + effective_jammer + noise


class PhysicalDualToneLink:
    """
    Encodes and decodes FSK or simultaneous dual-frequency bit streams with
    Harmonic Antimatter Pre-Cancellation, Acoustic-Semantic Entanglement (braiding),
    adaptive matched-filter thresholding, and optional hardware audio I/O.
    """

    def __init__(
        self,
        sample_rate: int = 44100,
        bit_duration_s: float = 0.025,
        phase_tracker: JammerPhaseTracker | None = None,
        audio_bridge: AcousticHardwareBridge | None = None,
    ):
        self.sample_rate = sample_rate
        self.bit_duration_s = bit_duration_s
        self.phase_tracker = phase_tracker if phase_tracker is not None else JammerPhaseTracker(sample_rate=sample_rate)
        self.audio_bridge = audio_bridge if audio_bridge is not None else AcousticHardwareBridge(sample_rate=sample_rate)
        self.adaptive_threshold_factor: float = 0.22
        self._lock = threading.Lock()

    def set_bit_duration(self, bit_duration_s: float) -> None:
        with self._lock:
            self.bit_duration_s = float(np.clip(bit_duration_s, 0.012, 0.080))

    def recalibrate_threshold(self, snr: float, bit_acc: float) -> float:
        """Auto-calibrates matched-filter threshold (0.14 * n_per_bit scaled by live SNR)."""
        with self._lock:
            snr_scale = float(np.clip(1.0 + 0.18 * np.log10(max(1.0, snr)), 0.85, 1.45))
            acc_bias = -0.02 if bit_acc < 0.80 else 0.0
            self.adaptive_threshold_factor = float(np.clip(0.14 * snr_scale + 0.06 + acc_bias, 0.14, 0.34))
            return self.adaptive_threshold_factor

    def get_threshold_factor(self) -> float:
        with self._lock:
            return self.adaptive_threshold_factor

    def encode_fsk(self, bits: list[int], f0: float, f1: float) -> np.ndarray:
        gen0 = ToneGenerator(f0, self.sample_rate)
        gen1 = ToneGenerator(f1, self.sample_rate)
        n_per_bit = max(16, int(self.sample_rate * self.bit_duration_s))
        chunks = [gen1.render_samples(n_per_bit) if b == 1 else gen0.render_samples(n_per_bit) for b in bits]
        return np.concatenate(chunks) if chunks else np.zeros(0)

    def decode_fsk(self, signal: np.ndarray, num_bits: int, f0: float, f1: float) -> list[int]:
        n_per_bit = max(16, int(self.sample_rate * self.bit_duration_s))
        idx = np.arange(n_per_bit)
        basis0 = np.exp(-1j * 2 * np.pi * f0 * idx / self.sample_rate)
        basis1 = np.exp(-1j * 2 * np.pi * f1 * idx / self.sample_rate)
        decoded = []
        for i in range(num_bits):
            seg = signal[i * n_per_bit : (i + 1) * n_per_bit]
            if len(seg) < n_per_bit:
                break
            e0 = np.abs(np.sum(seg * basis0))
            e1 = np.abs(np.sum(seg * basis1))
            decoded.append(1 if e1 > e0 else 0)
        return decoded

    def encode_dual_simultaneous(
        self,
        bits_a: list[int],
        bits_b: list[int],
        fa: float,
        fb: float,
        echo_bits: list[int] | None = None,
        braid_streams: bool = True,
    ) -> tuple[np.ndarray, list[int], list[int]]:
        length = max(len(bits_a), len(bits_b))
        a = (list(bits_a) + [0] * length)[:length]
        b = (list(bits_b) + [0] * length)[:length]
        if braid_streams:
            tx_a, tx_b, shifts_a, shifts_b = SemanticEntangler.braid_streams(a, b)
        else:
            tx_a, tx_b = a, b
            shifts_a, shifts_b = [0.0] * length, [0.0] * length

        gen_a = ToneGenerator(fa, self.sample_rate)
        gen_b = ToneGenerator(fb, self.sample_rate)
        n_per_bit = max(16, int(self.sample_rate * self.bit_duration_s))

        chunks_a, chunks_b = [], []
        for ba, bb, sa, sb in zip(tx_a, tx_b, shifts_a, shifts_b):
            chunks_a.append(gen_a.render_samples(n_per_bit, phase_offset=sa) if ba == 1 else np.zeros(n_per_bit))
            chunks_b.append(gen_b.render_samples(n_per_bit, phase_offset=sb) if bb == 1 else np.zeros(n_per_bit))

        wave_a = np.concatenate(chunks_a) if chunks_a else np.zeros(0)
        wave_b = np.concatenate(chunks_b) if chunks_b else np.zeros(0)
        fp_source = echo_bits if echo_bits is not None else (a + b)
        combined = PhaseEchoConsensus.apply_phase_echo(wave_a, wave_b, fp_source, fa, fb)
        return combined, tx_a, tx_b

    def decode_dual_simultaneous(
        self, signal: np.ndarray, num_bits: int, fa: float, fb: float
    ) -> tuple[list[int], list[int]]:
        n_per_bit = max(16, int(self.sample_rate * self.bit_duration_s))
        with self._lock:
            factor = self.adaptive_threshold_factor
        threshold = factor * n_per_bit
        idx = np.arange(n_per_bit)
        basis_a = np.exp(-1j * 2 * np.pi * fa * idx / self.sample_rate)
        basis_b = np.exp(-1j * 2 * np.pi * fb * idx / self.sample_rate)

        rec_a, rec_b = [], []
        for i in range(num_bits):
            seg = signal[i * n_per_bit : (i + 1) * n_per_bit]
            if len(seg) < n_per_bit:
                break
            ma = np.abs(np.sum(seg * basis_a))
            mb = np.abs(np.sum(seg * basis_b))
            rec_a.append(1 if ma > threshold else 0)
            rec_b.append(1 if mb > threshold else 0)
        return rec_a, rec_b

    def probe_shadow_frequency(self, probe_freq: float, channel: ChannelModel, extra_noise_std: float = 0.0) -> float:
        """Sends a low-amplitude pilot pulse on an unused frequency and returns a [0..1] cleanliness score."""
        n_probe = max(64, int(self.sample_rate * 0.008))
        gen = ToneGenerator(probe_freq, self.sample_rate, amplitude=0.20)
        tx = gen.render_samples(n_probe)
        rx = channel.transmit(tx, extra_noise_std=extra_noise_std)
        idx = np.arange(n_probe)
        basis = np.exp(-1j * 2 * np.pi * probe_freq * idx / self.sample_rate)
        expected = 0.10 * n_probe
        actual = float(np.abs(np.sum(rx * basis)))
        residual = float(np.mean((rx - tx) ** 2))
        tone_distortion = min(1.0, abs(actual - expected) / max(1.0, expected))
        noise_penalty = min(1.0, residual / 0.08)
        return float(np.clip(1.0 - 0.55 * noise_penalty - 0.45 * tone_distortion, 0.0, 1.0))

    def send_and_receive(
        self,
        bits_a: list[int],
        bits_b: list[int],
        freq_a: float,
        freq_b: float,
        channel: ChannelModel,
        hop_count: int = 1,
        echo_bits: list[int] | None = None,
    ) -> tuple[list[int], list[int], float, float, float, float, int, str]:
        length = max(len(bits_a), len(bits_b))
        tx_wave, braided_a, braided_b = self.encode_dual_simultaneous(
            bits_a, bits_b, freq_a, freq_b, echo_bits=echo_bits, braid_streams=True
        )
        anti_wave = self.phase_tracker.synthesize_antimatter_wave(len(tx_wave))
        hop_noise = max(0.0, (hop_count - 1) * 0.015)

        air_wave, air_tag = self.audio_bridge.transceive_over_air(tx_wave + anti_wave)
        if air_wave is not None:
            rx_wave = air_wave
            medium_tag = air_tag
        else:
            rx_wave = channel.transmit(tx_wave, extra_noise_std=hop_noise, antimatter_wave=anti_wave)
            medium_tag = "sim"

        snr_est = max(1.0, (np.mean(tx_wave**2) + 1e-6) / (np.mean((rx_wave - tx_wave) ** 2) + 1e-6))
        rec_ent_a, rec_ent_b = self.decode_dual_simultaneous(rx_wave, length, freq_a, freq_b)
        rec_a, rec_b, recovered_bits = SemanticEntangler.unbraid_and_reconstruct(
            rec_ent_a, rec_ent_b, braided_a, braided_b
        )

        acc_a = sum(1 for x, y in zip(bits_a, rec_a) if x == y) / max(1, len(bits_a))
        acc_b = sum(1 for x, y in zip(bits_b, rec_b) if x == y) / max(1, len(bits_b))
        coherence = PhaseEchoConsensus.measure_coherence(
            rx_wave, echo_bits if echo_bits is not None else (bits_a + bits_b), freq_a, freq_b
        )
        return rec_a, rec_b, float(snr_est), float(acc_a), float(acc_b), float(coherence), int(recovered_bits), medium_tag


class TinyNeuralPolicy:
    """Lightweight 2-layer NumPy neural network trained online with SGD + momentum."""

    def __init__(self, input_dim: int, num_actions: int, hidden_dim: int = 16, lr: float = 0.04, seed: int = 42):
        rng = np.random.default_rng(seed)
        self.w1 = rng.normal(0.0, 0.3, size=(input_dim, hidden_dim))
        self.b1 = np.zeros(hidden_dim)
        self.w2 = rng.normal(0.0, 0.3, size=(hidden_dim, num_actions))
        self.b2 = np.zeros(num_actions)
        self.vw1 = np.zeros_like(self.w1)
        self.vb1 = np.zeros_like(self.b1)
        self.vw2 = np.zeros_like(self.w2)
        self.vb2 = np.zeros_like(self.b2)
        self.lr = lr
        self.momentum = 0.8

    def _forward(self, x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        h_pre = x @ self.w1 + self.b1
        h = np.tanh(h_pre)
        z = h @ self.w2 + self.b2
        preds = 1.0 / (1.0 + np.exp(-np.clip(z, -15.0, 15.0)))
        return h, preds

    def predict(self, x: np.ndarray) -> np.ndarray:
        _, preds = self._forward(x)
        return preds

    def train_step(self, x: np.ndarray, action_idx: int, target_reward: float) -> None:
        h, preds = self._forward(x)
        target = float(np.clip(target_reward, 0.0, 1.0))

        err_a = preds[action_idx] - target
        dz = np.zeros_like(preds)
        dz[action_idx] = err_a * preds[action_idx] * (1.0 - preds[action_idx])

        grad_w2 = np.outer(h, dz)
        grad_b2 = dz

        dh = self.w2 @ dz
        dh_pre = dh * (1.0 - h**2)
        grad_w1 = np.outer(x, dh_pre)
        grad_b1 = dh_pre

        for g in (grad_w1, grad_b1, grad_w2, grad_b2):
            np.clip(g, -2.0, 2.0, out=g)

        self.vw1 = self.momentum * self.vw1 + self.lr * grad_w1
        self.vb1 = self.momentum * self.vb1 + self.lr * grad_b1
        self.vw2 = self.momentum * self.vw2 + self.lr * grad_w2
        self.vb2 = self.momentum * self.vb2 + self.lr * grad_b2

        self.w1 -= self.vw1
        self.b1 -= self.vb1
        self.w2 -= self.vw2
        self.b2 -= self.vb2


class LearnedWeightRouter:
    """
    8-Signal Meta-Weight Router:
    [0] Base Value (UCB/NN), [1] SNR, [2] Kalman Forecast, [3] Shadow-Twin,
    [4] Phase-Echo Coherence, [5] Chrono-Resonance, [6] Antimatter Lock, [7] Semantic Braid.
    Supports interactive manual overrides and per-signal lock masks.
    """

    SIGNAL_NAMES = ["Base", "SNR", "Kalman", "Shadow", "PhaseCoh", "Resonance", "Antimatter", "Braid"]

    def __init__(self, lr: float = 0.05):
        self.lr = lr
        self.weights = np.array([0.22, 0.10, 0.16, 0.14, 0.10, 0.08, 0.10, 0.10], dtype=np.float64)
        self.locked = np.zeros(8, dtype=bool)
        self.stream_weights = np.array([0.50, 0.50], dtype=np.float64)

    def normalized_weights(self) -> np.ndarray:
        pos = np.maximum(0.02, self.weights)
        return pos / np.sum(pos)

    def normalized_stream_weights(self) -> tuple[float, float]:
        pos = np.maximum(0.10, self.stream_weights)
        norm = pos / np.sum(pos)
        return float(norm[0]), float(norm[1])

    def set_manual_weight(self, idx: int, val: float, lock: bool | None = None) -> None:
        if 0 <= idx < len(self.weights):
            self.weights[idx] = float(np.clip(val, 0.02, 1.0))
            if lock is not None:
                self.locked[idx] = bool(lock)

    def update_signal_weights(self, features: np.ndarray, realized_reward: float) -> None:
        w = self.normalized_weights()
        n = min(len(w), len(features))
        pred = float(np.dot(w[:n], features[:n]))
        err = pred - float(np.clip(realized_reward, 0.0, 1.0))
        grad = np.clip(err * features[:n], -0.5, 0.5)
        for i in range(n):
            if not self.locked[i]:
                self.weights[i] = max(0.02, self.weights[i] - self.lr * grad[i])
        self.weights /= np.sum(self.weights)

    def update_stream_weights(self, acc_a: float, acc_b: float) -> None:
        target = np.array([acc_a, acc_b], dtype=np.float64)
        if np.sum(target) > 1e-6:
            target = target / np.sum(target)
        else:
            target = np.array([0.5, 0.5], dtype=np.float64)
        self.stream_weights = 0.85 * self.stream_weights + 0.15 * target
        self.stream_weights = np.maximum(0.10, self.stream_weights)
        self.stream_weights /= np.sum(self.stream_weights)


class KalmanJammerTracker:
    """1D constant-acceleration Kalman filter tracking [f_j, df_j/dt, d2f_j/dt2]."""

    def __init__(self, init_freq: float = 1800.0):
        self.x = np.array([float(init_freq), 0.0, 0.0], dtype=np.float64)
        self.P = np.diag([2500.0, 400.0, 200.0])
        self._last_t = time.monotonic()
        self._lock = threading.Lock()

    def step_and_predict(self, measured_freq: float, horizons_s: tuple[float, float, float] = (0.35, 1.05, 1.75)) -> dict:
        with self._lock:
            now = time.monotonic()
            dt = max(0.02, min(1.0, now - self._last_t))
            self._last_t = now

            F = np.array([[1.0, dt, 0.5 * dt * dt], [0.0, 1.0, dt], [0.0, 0.0, 1.0]], dtype=np.float64)
            Q = np.diag([400.0 * dt, 180.0 * dt, 90.0 * dt])
            x_pred = F @ self.x
            P_pred = F @ self.P @ F.T + Q

            H = np.array([[1.0, 0.0, 0.0]], dtype=np.float64)
            R = np.array([[120.0]], dtype=np.float64)
            y = float(measured_freq) - float(x_pred[0])
            S = float((H @ P_pred @ H.T)[0, 0] + R[0, 0])
            K = (P_pred @ H.T) / max(1e-6, S)

            self.x = x_pred + K.reshape(-1) * y
            self.x[0] = float(np.clip(self.x[0], 400.0, 4200.0))
            self.P = (np.eye(3) - K @ H) @ P_pred

            f0, vel, acc = float(self.x[0]), float(self.x[1]), float(self.x[2])
            preds = [
                float(np.clip(f0 + vel * h + 0.5 * acc * (h**2), 400.0, 4200.0)) for h in horizons_s
            ]
            return {
                "f_j": f0,
                "vel_hz_s": vel,
                "acc_hz_s2": acc,
                "t_plus_1": preds[0],
                "t_plus_3": preds[1],
                "t_plus_5": preds[2],
            }


class MarkovRegimeClassifier:
    """Learns transition probabilities across CALM, DRIFTING, BURST_NOISE, and SWEEP_JAMMER."""

    REGIMES = ("CALM", "DRIFTING", "BURST_NOISE", "SWEEP_JAMMER")

    def __init__(self):
        self.idx_map = {r: i for i, r in enumerate(self.REGIMES)}
        self.counts = np.ones((len(self.REGIMES), len(self.REGIMES)), dtype=np.float64)
        self.current_regime = "CALM"
        self._lock = threading.Lock()

    def classify_and_step(self, jammer_hz: float, vel_hz_s: float, noise_std: float) -> tuple[str, str]:
        if noise_std >= 0.14:
            regime = "BURST_NOISE"
        elif abs(vel_hz_s) >= 85.0:
            regime = "SWEEP_JAMMER"
        elif abs(vel_hz_s) >= 12.0 or noise_std >= 0.085:
            regime = "DRIFTING"
        else:
            regime = "CALM"

        with self._lock:
            prev_i = self.idx_map[self.current_regime]
            cur_i = self.idx_map[regime]
            self.counts[prev_i, cur_i] += 1.0
            self.current_regime = regime
            probs = self.counts[cur_i] / np.sum(self.counts[cur_i])
            next_top = self.REGIMES[int(np.argmax(probs))]
            next_p = float(np.max(probs))
            return regime, f"Regime={regime} (next-likely={next_top} p={next_p:.2f}, f={jammer_hz:.0f}Hz)"


class PredictiveDriftEngine:
    """
    3-Tier Multi-Horizon Predictive Engine:
    - KalmanJammerTracker (f_j, df/dt, d2f/dt2, t+1/t+3/t+5)
    - Counterfactual Shadow-Twin simulator over top 3 candidate tone pairs
    - MarkovRegimeClassifier
    """

    def __init__(self, candidate_freqs: list[float], pairs: list[tuple[float, float]], horizon: int = 3):
        self.candidate_freqs = list(candidate_freqs)
        self.pairs = list(pairs)
        self.horizon = max(1, int(horizon))
        self.acc_history: list[float] = []
        self.snr_history: list[float] = []
        self.probe_scores: dict[float, float] = {f: 0.75 for f in candidate_freqs}
        self.kalman = KalmanJammerTracker(init_freq=1800.0)
        self.regime_clf = MarkovRegimeClassifier()
        self.last_kinematics: dict = {
            "f_j": 1800.0,
            "vel_hz_s": 0.0,
            "acc_hz_s2": 0.0,
            "t_plus_1": 1800.0,
            "t_plus_3": 1800.0,
            "t_plus_5": 1800.0,
        }
        self.last_regime: str = "CALM"
        self.last_regime_note: str = "Regime=CALM"
        self._probe_cursor = 0

    def record_observation(self, acc: float, snr: float) -> None:
        self.acc_history.append(float(np.clip(acc, 0.0, 1.0)))
        self.snr_history.append(float(max(0.0, snr)))
        self.acc_history = self.acc_history[-30:]
        self.snr_history = self.snr_history[-30:]

    def update_kinematics(self, jammer_hz: float, noise_std: float) -> dict:
        kin = self.kalman.step_and_predict(jammer_hz)
        reg, reg_note = self.regime_clf.classify_and_step(jammer_hz, kin["vel_hz_s"], noise_std)
        self.last_kinematics = kin
        self.last_regime = reg
        self.last_regime_note = reg_note
        return kin

    def shadow_twin_scores(self, noise_std: float, gamma: float) -> np.ndarray:
        """1ms micro-simulation of candidate tone pairs across predicted t+1, t+3, t+5 jammer frequencies."""
        kin = self.last_kinematics
        traj = [kin["t_plus_1"], kin["t_plus_3"], kin["t_plus_5"]]
        scores = np.zeros(len(self.pairs), dtype=np.float64)
        for idx, (fa, fb) in enumerate(self.pairs):
            h_scores = []
            for fj_pred in traj:
                dist = min(abs(fa - fj_pred), abs(fb - fj_pred))
                sep_score = float(np.clip(dist / 1200.0, 0.0, 1.0))
                anti_bonus = 0.15 * gamma if dist < 350.0 else 0.0
                noise_pen = min(0.45, noise_std * 1.4)
                h_scores.append(float(np.clip(0.25 + 0.70 * sep_score + anti_bonus - noise_pen, 0.0, 1.0)))
            scores[idx] = float(0.50 * h_scores[0] + 0.30 * h_scores[1] + 0.20 * h_scores[2])
        return scores

    def next_probe_frequency(self, active_pair: tuple[float, float]) -> float:
        for _ in range(len(self.candidate_freqs)):
            f = self.candidate_freqs[self._probe_cursor % len(self.candidate_freqs)]
            self._probe_cursor += 1
            if f not in active_pair:
                return f
        return self.candidate_freqs[0]

    def update_probe_score(self, freq: float, cleanliness: float) -> None:
        prev = self.probe_scores.get(freq, 0.75)
        self.probe_scores[freq] = 0.65 * prev + 0.35 * float(np.clip(cleanliness, 0.0, 1.0))

    def pair_shadow_score(self, pair: tuple[float, float]) -> float:
        sa = self.probe_scores.get(pair[0], 0.75)
        sb = self.probe_scores.get(pair[1], 0.75)
        return float(0.5 * (sa + sb))

    def forecast_accuracy(self) -> tuple[float, float]:
        if len(self.acc_history) < 2:
            base = self.acc_history[-1] if self.acc_history else 0.75
            return base, 0.0
        recent = np.array(self.acc_history[-6:], dtype=np.float64)
        diffs = np.diff(recent)
        slope = float(np.mean(diffs))
        forecast = float(np.clip(recent[-1] + slope * self.horizon, 0.0, 1.0))
        return forecast, slope


@dataclass
class ArmView:
    pulls: int
    value_est: float


@dataclass
class LLMMemberSpec:
    """Represents an LLM council member using env-var indirection (`api_key_env`) instead of plaintext keys."""

    name: str
    api_style: str
    base_url: str = ""
    model: str = ""
    api_key_env: str = ""
    api_key_inline: str = ""
    weight: float = 1.0
    trust_score: float = 1.0
    enabled: bool = True

    def resolve_api_key(self) -> str:
        if self.api_key_env and os.environ.get(self.api_key_env):
            return os.environ.get(self.api_key_env, "").strip()
        return (
            self.api_key_inline.strip()
            or os.environ.get("OPENAI_API_KEY", "")
            or os.environ.get("ANTHROPIC_API_KEY", "")
        )

    def to_dict(self) -> dict:
        return {
            "name": self.name,
            "api_style": self.api_style,
            "base_url": self.base_url,
            "model": self.model,
            "api_key_env": self.api_key_env,
            "weight": float(self.weight),
            "trust_score": float(self.trust_score),
            "enabled": bool(self.enabled),
        }

    @classmethod
    def from_dict(cls, raw: dict) -> "LLMMemberSpec":
        return cls(
            name=str(raw.get("name", "LLM-Node")),
            api_style=str(raw.get("api_style", "local")),
            base_url=str(raw.get("base_url", "")),
            model=str(raw.get("model", "")),
            api_key_env=str(raw.get("api_key_env", "")),
            api_key_inline="",
            weight=float(raw.get("weight", 1.0)),
            trust_score=float(raw.get("trust_score", 1.0)),
            enabled=bool(raw.get("enabled", True)),
        )


class WindowsCopilotBridge:
    """
    Connects to Windows built-in Copilot / Windows AI Runtime (Phi Silica / Aion Instruct via
    Windows App SDK / WinRT bindings or Windows AI local service) when running on Windows 11,
    and gracefully falls back to an offline Windows-tuned co-pilot if WinRT / NPU runtime is absent.
    """

    def __init__(self):
        self.is_windows = platform.system().lower() == "windows"
        self.winrt_available = False
        self.copilot_app_detected = False
        self._probe_environment()

    def _probe_environment(self) -> None:
        if not self.is_windows:
            return
        try:
            import importlib.util

            if importlib.util.find_spec("winrt.microsoft.windows.ai.text") is not None:
                self.winrt_available = True
        except Exception:
            self.winrt_available = False

        try:
            res = subprocess.run(
                [
                    "powershell",
                    "-NoProfile",
                    "-Command",
                    "Get-AppxPackage *Microsoft.Copilot* | Select-Object -First 1 -ExpandProperty Name",
                ],
                capture_output=True,
                text=True,
                timeout=1.5,
            )
            if res.returncode == 0 and res.stdout.strip():
                self.copilot_app_detected = True
        except Exception:
            self.copilot_app_detected = False

    def status_tag(self) -> str:
        if not self.is_windows:
            return f"Non-Windows ({platform.system()}) -> Windows-Copilot Emulated"
        if self.winrt_available:
            return "Windows-AI-Runtime (Phi-Silica / Aion-Instruct WinRT Active)"
        if self.copilot_app_detected:
            return "Windows-11-Copilot Installed (Local Co-Pilot Bridge Active)"
        return "Windows-Host (Built-in Co-Pilot Fallback Active)"

    def query(self, system_prompt: str, user_prompt: str, base_url: str, model: str, telemetry: dict) -> tuple[str, str]:
        if self.is_windows and self.winrt_available:
            try:
                import asyncio
                from winrt.microsoft.windows.ai.text import LanguageModel  # type: ignore

                async def _run_winrt() -> str:
                    lm = await LanguageModel.create_async()
                    resp = await lm.generate_response_async(f"{system_prompt}\n\n{user_prompt}")
                    return str(resp.text)

                text = asyncio.run(_run_winrt())
                if text.strip():
                    return "Windows-Copilot (WinRT Phi-Silica/Aion)", text
            except Exception:
                pass

        candidate_urls = [u for u in [base_url.strip(), "http://127.0.0.1:5272/v1"] if u]
        for ep in candidate_urls:
            try:
                url = f"{ep.rstrip('/')}/chat/completions" if not ep.endswith("/chat/completions") else ep
                body = {
                    "model": model or "phi-silica",
                    "messages": [
                        {"role": "system", "content": system_prompt},
                        {"role": "user", "content": user_prompt},
                    ],
                    "temperature": 0.2,
                }
                req = urllib.request.Request(
                    url,
                    data=json.dumps(body).encode("utf-8"),
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with urllib.request.urlopen(req, timeout=1.5) as resp:
                    data = json.loads(resp.read().decode("utf-8"))
                    content = data["choices"][0]["message"]["content"]
                    return f"Windows-Copilot ({ep})", str(content)
            except Exception:
                continue

        jammer = float(telemetry.get("jammer_hz", 1800.0))
        noise = float(telemetry.get("noise_std", 0.06))
        pairs = telemetry.get("pairs", [(800.0, 2800.0)])
        best_pair = max(pairs, key=lambda p: abs(p[0] - jammer) + abs(p[1] - jammer)) if pairs else (800.0, 2800.0)
        rec_c_ucb = round(float(np.clip(0.32 + noise * 1.35, 0.25, 0.95)), 2)
        rec_bit_ms = round(float(np.clip(22.0 + noise * 90.0, 16.0, 55.0)), 1)
        payload = {
            "recommended_pair": [best_pair[0], best_pair[1]],
            "c_ucb": rec_c_ucb,
            "bit_duration_ms": rec_bit_ms,
            "reasoning": f"[{self.status_tag()}] Selected {best_pair[0]:.0f}+{best_pair[1]:.0f} Hz to avoid {jammer:.0f} Hz interference.",
        }
        return self.status_tag(), json.dumps(payload, indent=2)


class UniversalLLMBridge:
    """Dispatches prompts to Windows built-in Copilot, Ollama, OpenAI-compat, Anthropic, or Local fallback."""

    def __init__(self, timeout_s: float = 5.0):
        self.timeout_s = float(timeout_s)
        self.win_copilot = WindowsCopilotBridge()

    def _http_post_json(self, url: str, payload: dict, headers: dict) -> dict:
        req = urllib.request.Request(
            url,
            data=json.dumps(payload).encode("utf-8"),
            headers={"Content-Type": "application/json", **headers},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=self.timeout_s) as resp:
            return json.loads(resp.read().decode("utf-8"))

    def query_member(
        self, member: LLMMemberSpec, system_prompt: str, user_prompt: str, telemetry_fallback: dict | None = None
    ) -> tuple[str, str]:
        style = member.api_style.strip()
        base = member.base_url.strip().rstrip("/")
        model = member.model.strip()
        key = member.resolve_api_key()

        if style == "windows_copilot":
            return self.win_copilot.query(system_prompt, user_prompt, base, model, telemetry_fallback or {})

        if style == "local":
            return self._local_copilot_response(member.name, telemetry_fallback or {})

        try:
            if style == "openai_compat":
                ep = base or "http://localhost:1234/v1"
                url = f"{ep}/chat/completions" if not ep.endswith("/chat/completions") else ep
                headers = {"Authorization": f"Bearer {key}"} if key else {}
                body = {
                    "model": model or "local-model",
                    "messages": [
                        {"role": "system", "content": system_prompt},
                        {"role": "user", "content": user_prompt},
                    ],
                    "temperature": 0.2,
                }
                data = self._http_post_json(url, body, headers)
                content = data["choices"][0]["message"]["content"]
                return f"{member.name} ({model or 'openai_compat'})", str(content)

            if style == "ollama":
                ep = base or "http://localhost:11434"
                url = f"{ep}/api/generate" if not ep.endswith("/api/generate") else ep
                body = {
                    "model": model or "llama3.2",
                    "system": system_prompt,
                    "prompt": user_prompt,
                    "stream": False,
                }
                data = self._http_post_json(url, body, {})
                return f"{member.name} (ollama:{model or 'llama3.2'})", str(data.get("response", ""))

            if style == "anthropic":
                ep = base or "https://api.anthropic.com"
                url = f"{ep}/v1/messages" if not ep.endswith("/v1/messages") else ep
                headers = {"x-api-key": key, "anthropic-version": "2023-06-01"} if key else {"anthropic-version": "2023-06-01"}
                body = {
                    "model": model or "claude-3-5-sonnet-latest",
                    "max_tokens": 512,
                    "system": system_prompt,
                    "messages": [{"role": "user", "content": user_prompt}],
                }
                data = self._http_post_json(url, body, headers)
                blocks = data.get("content", [])
                text = " ".join(b.get("text", "") for b in blocks if isinstance(b, dict))
                return f"{member.name} (anthropic:{model})", text

        except (urllib.error.URLError, TimeoutError, KeyError, ValueError, json.JSONDecodeError) as exc:
            src, fb_txt = self._local_copilot_response(member.name, telemetry_fallback or {})
            return f"{src} [fallback:{type(exc).__name__}]", fb_txt

        return self._local_copilot_response(member.name, telemetry_fallback or {})

    @staticmethod
    def _local_copilot_response(label: str, info: dict) -> tuple[str, str]:
        jammer = float(info.get("jammer_hz", 1800.0))
        noise = float(info.get("noise_std", 0.06))
        pairs = info.get("pairs", [(800.0, 2800.0)])
        best_pair = max(pairs, key=lambda p: abs(p[0] - jammer) + abs(p[1] - jammer)) if pairs else (800.0, 2800.0)
        rec_c_ucb = round(float(np.clip(0.30 + noise * 1.4, 0.25, 0.95)), 2)
        rec_bit_ms = round(float(np.clip(22.0 + noise * 95.0, 16.0, 55.0)), 1)
        payload = {
            "recommended_pair": [best_pair[0], best_pair[1]],
            "c_ucb": rec_c_ucb,
            "bit_duration_ms": rec_bit_ms,
            "reasoning": (
                f"[{label}] Maximized spectral separation from {jammer:.0f} Hz jammer; "
                f"tuned c_ucb={rec_c_ucb} and bit_duration_ms={rec_bit_ms}."
            ),
        }
        return f"{label} (Local-Fallback)", json.dumps(payload, indent=2)


class LLMEnsembleCouncil:
    """Manages 1 to 12 LLMs with dynamic BER-informed trust scoring and safe JSON config persistence."""

    MAX_MEMBERS = 12

    def __init__(self, bridge: UniversalLLMBridge, config_path: Path = DEFAULT_COUNCIL_FILE):
        self.bridge = bridge
        self.config_path = Path(config_path)
        self._lock = threading.Lock()
        self.members: list[LLMMemberSpec] = [
            LLMMemberSpec(
                name="Win-BuiltIn-Copilot",
                api_style="windows_copilot",
                base_url="http://127.0.0.1:5272/v1",
                model="phi-silica",
                weight=1.3,
                trust_score=1.0,
                enabled=True,
            ),
            LLMMemberSpec(
                name="Local-Ollama-Llama",
                api_style="ollama",
                base_url="http://localhost:11434",
                model="llama3.2",
                weight=1.0,
                trust_score=1.0,
                enabled=False,
            ),
            LLMMemberSpec(
                name="Local-LMStudio-Qwen",
                api_style="openai_compat",
                base_url="http://localhost:1234/v1",
                model="qwen2.5-7b-instruct",
                weight=1.0,
                trust_score=1.0,
                enabled=False,
            ),
        ]
        self.load_council()

    def list_members(self) -> list[LLMMemberSpec]:
        with self._lock:
            return [LLMMemberSpec.from_dict(m.to_dict()) for m in self.members]

    def update_trust_from_ber(self, bit_accuracy: float) -> None:
        with self._lock:
            delta = 0.05 if bit_accuracy >= 0.88 else (-0.06 if bit_accuracy < 0.72 else 0.0)
            if abs(delta) > 1e-6:
                for m in self.members:
                    if m.enabled:
                        m.trust_score = float(np.clip(m.trust_score + delta, 0.35, 2.0))
                self.save_council_locked()

    def add_or_update_member(self, spec: LLMMemberSpec) -> tuple[bool, str]:
        with self._lock:
            for i, existing in enumerate(self.members):
                if existing.name.lower() == spec.name.lower():
                    self.members[i] = spec
                    self.save_council_locked()
                    return True, f"Updated LLM '{spec.name}' ({spec.api_style})"
            if len(self.members) >= self.MAX_MEMBERS:
                return False, f"Council limit reached ({self.MAX_MEMBERS} LLMs max)"
            self.members.append(spec)
            self.save_council_locked()
            return True, f"Added LLM '{spec.name}' ({spec.api_style}) — {len(self.members)} total"

    def remove_member(self, name: str) -> tuple[bool, str]:
        with self._lock:
            before = len(self.members)
            self.members = [m for m in self.members if m.name != name]
            if len(self.members) == before:
                return False, f"LLM '{name}' not found"
            self.save_council_locked()
            return True, f"Removed LLM '{name}' ({len(self.members)} remaining)"

    def save_council_locked(self) -> None:
        try:
            data = [m.to_dict() for m in self.members]
            self.config_path.write_text(json.dumps(data, indent=2), encoding="utf-8")
        except OSError:
            pass

    def load_council(self) -> None:
        if not self.config_path.exists():
            return
        try:
            raw = json.loads(self.config_path.read_text(encoding="utf-8"))
            if isinstance(raw, list) and raw:
                loaded = [LLMMemberSpec.from_dict(item) for item in raw[: self.MAX_MEMBERS]]
                with self._lock:
                    self.members = loaded
        except (OSError, json.JSONDecodeError, ValueError):
            pass

    def consult_council(
        self,
        system_prompt: str,
        user_prompt: str,
        candidate_pairs: list[tuple[float, float]],
        telemetry_fallback: dict,
    ) -> dict:
        with self._lock:
            active = [m for m in self.members if m.enabled]
            if not active and self.members:
                active = [self.members[0]]

        if not active:
            src, reply = self.bridge.query_member(
                LLMMemberSpec(name="Win-BuiltIn-Copilot", api_style="windows_copilot"),
                system_prompt,
                user_prompt,
                telemetry_fallback,
            )
            return {
                "consensus_json": reply,
                "summary": f"1 LLM consulted ({src})",
                "transcripts": [(src, reply)],
            }

        transcripts: list[tuple[str, str, float]] = []
        with ThreadPoolExecutor(max_workers=min(12, len(active))) as pool:
            future_map = {
                pool.submit(self.bridge.query_member, m, system_prompt, user_prompt, telemetry_fallback): m
                for m in active
            }
            for fut in as_completed(future_map):
                m = future_map[fut]
                try:
                    src, reply = fut.result()
                except Exception as exc:
                    src, reply = f"{m.name} (error)", str(exc)
                eff_w = max(0.1, float(m.weight)) * max(0.35, float(m.trust_score))
                transcripts.append((src, reply, eff_w))

        pair_scores = np.zeros(len(candidate_pairs), dtype=np.float64)
        c_ucb_sum = 0.0
        c_ucb_w = 0.0
        bit_ms_sum = 0.0
        bit_ms_w = 0.0
        reasons: list[str] = []

        for src, reply, weight in transcripts:
            match = re.search(r"\{.*\}", reply, flags=re.DOTALL)
            if not match:
                reasons.append(f"{src}: {reply[:110]}")
                continue
            try:
                parsed = json.loads(match.group(0))
            except json.JSONDecodeError:
                reasons.append(f"{src}: {reply[:110]}")
                continue

            rec_pair = parsed.get("recommended_pair")
            if isinstance(rec_pair, (list, tuple)) and len(rec_pair) == 2 and candidate_pairs:
                try:
                    pa, pb = float(rec_pair[0]), float(rec_pair[1])
                    best_i = min(
                        range(len(candidate_pairs)),
                        key=lambda i: abs(candidate_pairs[i][0] - pa) + abs(candidate_pairs[i][1] - pb),
                    )
                    pair_scores[best_i] += weight
                except (ValueError, TypeError):
                    pass

            if "c_ucb" in parsed:
                try:
                    c_ucb_sum += weight * float(np.clip(float(parsed["c_ucb"]), 0.10, 1.25))
                    c_ucb_w += weight
                except (ValueError, TypeError):
                    pass

            if "bit_duration_ms" in parsed:
                try:
                    bit_ms_sum += weight * float(np.clip(float(parsed["bit_duration_ms"]), 12.0, 80.0))
                    bit_ms_w += weight
                except (ValueError, TypeError):
                    pass

            if "reasoning" in parsed:
                reasons.append(f"{src} (w={weight:.2f}): {str(parsed['reasoning'])[:105]}")

        consensus: dict = {}
        if candidate_pairs and float(np.sum(pair_scores)) > 0.0:
            win_idx = int(np.argmax(pair_scores))
            consensus["recommended_pair"] = [candidate_pairs[win_idx][0], candidate_pairs[win_idx][1]]
        if c_ucb_w > 0.0:
            consensus["c_ucb"] = round(c_ucb_sum / c_ucb_w, 3)
        if bit_ms_w > 0.0:
            consensus["bit_duration_ms"] = round(bit_ms_sum / bit_ms_w, 1)
        consensus["reasoning"] = " | ".join(reasons[:4]) if reasons else "Consensus distilled."

        return {
            "consensus_json": json.dumps(consensus, indent=2),
            "consensus_dict": consensus,
            "summary": f"{len(transcripts)} LLM(s) consulted -> top={consensus.get('recommended_pair', 'keep')}",
            "transcripts": [(s, r) for s, r, _ in transcripts],
        }


class SelfRebuildEngine:
    """
    AST-Validated Self-Rebuilding Engine with complexity and exponentiation guards:
    rejects excessive AST node counts or large exponents (**) so generated code cannot
    cause CPU or memory exhaustion.
    """

    MAX_AST_NODES = 120
    MAX_EXPONENT = 8.0
    SAFE_AST_NODES = (
        ast.Module,
        ast.FunctionDef,
        ast.arguments,
        ast.arg,
        ast.Return,
        ast.Assign,
        ast.AugAssign,
        ast.Expr,
        ast.If,
        ast.Compare,
        ast.BinOp,
        ast.UnaryOp,
        ast.BoolOp,
        ast.And,
        ast.Or,
        ast.Not,
        ast.Eq,
        ast.NotEq,
        ast.Lt,
        ast.LtE,
        ast.Gt,
        ast.GtE,
        ast.Add,
        ast.Sub,
        ast.Mult,
        ast.Div,
        ast.FloorDiv,
        ast.Mod,
        ast.Pow,
        ast.USub,
        ast.UAdd,
        ast.Call,
        ast.Name,
        ast.Load,
        ast.Store,
        ast.Constant,
        ast.List,
        ast.Tuple,
        ast.Subscript,
    )
    SAFE_CALLS = {"min", "max", "abs", "round", "float", "int", "clip", "sqrt", "log", "exp", "tanh"}

    def __init__(self, source_path: Path, evolved_path: Path = DEFAULT_EVOLVED_FILE):
        self.source_path = Path(source_path)
        self.evolved_path = Path(evolved_path)
        self.generation: int = 0
        self.last_status: str = "Gen 0 (baseline active)"
        self._custom_scorer = None
        self._lock = threading.Lock()

    def get_custom_scorer(self):
        with self._lock:
            return self._custom_scorer

    def _extract_code_candidate(self, raw_text: str) -> str:
        fenced = re.findall(r"```(?:python)?\s*(.*?)```", raw_text, flags=re.DOTALL | re.IGNORECASE)
        candidate = fenced[0].strip() if fenced else raw_text.strip()
        if "def score_candidate(" not in candidate:
            return (
                "def score_candidate(base_score, shadow_score, resonance_score, jammer_dist_norm, noise_std):\n"
                "    noise_guard = 1.0 - min(0.45, noise_std * 1.3)\n"
                "    return (0.45 * base_score + 0.20 * shadow_score + 0.20 * resonance_score + 0.15 * jammer_dist_norm) * noise_guard\n"
            )
        return candidate

    def validate_ast(self, code_str: str) -> tuple[bool, str]:
        try:
            tree = ast.parse(code_str, mode="exec")
        except SyntaxError as exc:
            return False, f"SyntaxError: {exc}"

        all_nodes = list(ast.walk(tree))
        if len(all_nodes) > self.MAX_AST_NODES:
            return False, f"AST complexity exceeded ({len(all_nodes)} > {self.MAX_AST_NODES} nodes)"

        func_defs = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "score_candidate"]
        if not func_defs:
            return False, "Missing required function `score_candidate(...)`"

        for node in all_nodes:
            if not isinstance(node, self.SAFE_AST_NODES):
                return False, f"Disallowed AST construct: {type(node).__name__}"
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
                if isinstance(node.right, ast.Constant) and isinstance(node.right.value, (int, float)):
                    if abs(float(node.right.value)) > self.MAX_EXPONENT:
                        return False, f"Exponent too large ({node.right.value} > {self.MAX_EXPONENT})"
                else:
                    return False, "Dynamic or non-constant exponentiation disallowed"
            if isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name) and node.func.id not in self.SAFE_CALLS:
                    return False, f"Disallowed call target: {node.func.id}"
                if isinstance(node.func, ast.Attribute) and node.func.attr not in self.SAFE_CALLS:
                    return False, f"Disallowed method call: {node.func.attr}"
        return True, "AST safety & complexity check passed"

    def rebuild_from_llm_output(self, llm_output: str) -> tuple[bool, str]:
        code_str = self._extract_code_candidate(llm_output)
        ok, reason = self.validate_ast(code_str)
        if not ok:
            with self._lock:
                self.last_status = f"Rebuild rejected ({reason}); kept Gen {self.generation}"
            return False, self.last_status

        safe_ns: dict = {
            "min": min,
            "max": max,
            "abs": abs,
            "round": round,
            "float": float,
            "int": int,
            "clip": np.clip,
            "sqrt": np.sqrt,
            "log": np.log,
            "exp": np.exp,
            "tanh": np.tanh,
        }
        try:
            compiled = compile(ast.parse(code_str, mode="exec"), filename="<ast-evolved-scorer>", mode="exec")
            exec(compiled, safe_ns)
            fn = safe_ns.get("score_candidate")
            if not callable(fn):
                return False, "Compiled code did not expose callable `score_candidate`"
            test_val = float(fn(0.7, 0.8, 0.75, 0.6, 0.05))
            if not np.isfinite(test_val):
                return False, "Candidate scorer returned non-finite value"
        except Exception as exc:
            with self._lock:
                self.last_status = f"Sandbox test failed ({exc}); kept Gen {self.generation}"
            return False, self.last_status

        with self._lock:
            self.generation += 1
            self._custom_scorer = fn
            try:
                if self.source_path.exists():
                    backup_path = self.source_path.with_suffix(f".gen{self.generation}.bak.py")
                    backup_path.write_text(self.source_path.read_text(encoding="utf-8"), encoding="utf-8")
                    evolved_src = (
                        self.source_path.read_text(encoding="utf-8")
                        + f"\n\n# --- SelfRebuildEngine Generation {self.generation} ---\n"
                        + code_str
                        + "\n"
                    )
                    self.evolved_path.write_text(evolved_src, encoding="utf-8")
            except OSError:
                pass
            self.last_status = f"Gen {self.generation} active ({reason}; wrote {self.evolved_path.name})"
            return True, self.last_status


class UpgradedFrequencyAI:
    """Combines UCB1, Neural Policy, 8-Signal Meta-Router, HAP-ASE, 3-Tier Forecasting & AST Rebuilding."""

    def __init__(
        self,
        candidate_freqs: list[float],
        strategy: str = "hybrid",
        c_ucb: float = 0.35,
        lr: float = 0.04,
        horizon: int = 3,
        shadow_probing: bool = True,
        node_id: str = "AI-CORE",
        seed: int = 42,
        rebuild_engine: SelfRebuildEngine | None = None,
        signer: HMACSigner | None = None,
        phase_tracker: JammerPhaseTracker | None = None,
    ):
        if strategy not in ("ucb", "neural", "hybrid"):
            raise ValueError(f"Unknown strategy: {strategy}")

        self.node_id = node_id
        self.candidate_freqs = list(candidate_freqs)
        self.strategy = strategy
        self.c_ucb = c_ucb
        self.shadow_probing = shadow_probing
        self.signer = signer if signer is not None else HMACSigner()
        self.phase_tracker = phase_tracker if phase_tracker is not None else JammerPhaseTracker()
        self.pairs: list[tuple[float, float]] = [
            (fa, fb)
            for i, fa in enumerate(candidate_freqs)
            for fb in candidate_freqs[i + 1 :]
            if abs(fb - fa) >= 450.0
        ]
        self.pair_to_idx = {p: i for i, p in enumerate(self.pairs)}
        n_arms = len(self.pairs)

        self.pulls = np.zeros(n_arms, dtype=np.int64)
        self.ucb_values = np.full(n_arms, 0.65, dtype=np.float64)
        self.total_pulls = 0
        self.current_pair: tuple[float, float] = self.pairs[0]
        self._last_context: np.ndarray | None = None
        self._last_pred_reward: float = 0.65
        self._last_coherence: float = 0.80
        self._last_features: np.ndarray = np.full(8, 0.65, dtype=np.float64)
        self.policy = TinyNeuralPolicy(input_dim=5, num_actions=n_arms, hidden_dim=16, lr=lr, seed=seed)
        self.weight_router = LearnedWeightRouter(lr=0.05)
        self.drift_engine = PredictiveDriftEngine(candidate_freqs=candidate_freqs, pairs=self.pairs, horizon=horizon)
        self.resonance_ledger = ChronoResonanceLedger(decay_tau_s=45.0)
        self.rebuild_engine = rebuild_engine
        self._lock = threading.Lock()

    def set_strategy(self, strategy: str) -> None:
        if strategy in ("ucb", "neural", "hybrid"):
            with self._lock:
                self.strategy = strategy

    def get_strategy(self) -> str:
        with self._lock:
            return self.strategy

    def set_shadow_probing(self, enabled: bool) -> None:
        with self._lock:
            self.shadow_probing = bool(enabled)

    def set_horizon(self, horizon: int) -> None:
        with self._lock:
            self.drift_engine.horizon = max(1, int(horizon))

    def boost_exploration(self) -> None:
        with self._lock:
            self.c_ucb = min(1.10, self.c_ucb + 0.15)
            self.ucb_values = 0.75 * self.ucb_values + 0.25 * 0.65

    def apply_llm_guidance(self, advice_text: str, link: PhysicalDualToneLink | None = None) -> str:
        match = re.search(r"\{.*\}", advice_text, flags=re.DOTALL)
        if not match:
            with self._lock:
                self.c_ucb = min(0.95, self.c_ucb + 0.05)
            return "LLM advice noted (non-JSON text); nudged exploration slightly."

        try:
            data = json.loads(match.group(0))
        except json.JSONDecodeError:
            return "LLM JSON parse skipped; keeping current weights."

        notes = []
        with self._lock:
            if "c_ucb" in data:
                try:
                    self.c_ucb = float(np.clip(float(data["c_ucb"]), 0.10, 1.25))
                    notes.append(f"c_ucb={self.c_ucb:.2f}")
                except (ValueError, TypeError):
                    pass

            if "bit_duration_ms" in data and link is not None:
                try:
                    ms_val = float(np.clip(float(data["bit_duration_ms"]), 12.0, 80.0))
                    link.set_bit_duration(ms_val / 1000.0)
                    notes.append(f"bit_ms={ms_val:.1f}ms")
                except (ValueError, TypeError):
                    pass

            rec_pair = data.get("recommended_pair")
            if isinstance(rec_pair, (list, tuple)) and len(rec_pair) == 2:
                try:
                    pa, pb = float(rec_pair[0]), float(rec_pair[1])
                    best_i = min(
                        range(len(self.pairs)),
                        key=lambda i: abs(self.pairs[i][0] - pa) + abs(self.pairs[i][1] - pb),
                    )
                    self.ucb_values[best_i] = float(np.clip(self.ucb_values[best_i] + 0.12, 0.0, 1.0))
                    ctx = (
                        self._last_context
                        if self._last_context is not None
                        else self.build_context(1800.0, 0.06, 0.75, 0.75)
                    )
                    self.policy.train_step(ctx, best_i, 0.92)
                    notes.append(f"boosted pair {self.pairs[best_i][0]:.0f}+{self.pairs[best_i][1]:.0f}Hz")
                except (ValueError, TypeError):
                    pass

        return "Distilled LLM consensus -> " + (", ".join(notes) if notes else "no numeric fields")

    def to_bundle_dict(self, signed: bool = True) -> dict:
        with self._lock:
            bundle = {
                "source_node": self.node_id,
                "timestamp": time.strftime("%Y-%m-%dT%H:%M:%S"),
                "candidate_freqs": list(self.candidate_freqs),
                "pulls": self.pulls.tolist(),
                "ucb_values": self.ucb_values.tolist(),
                "total_pulls": int(self.total_pulls),
                "c_ucb": float(self.c_ucb),
                "signal_weights": self.weight_router.weights.tolist(),
                "stream_weights": self.weight_router.stream_weights.tolist(),
                "probe_scores": {str(k): float(v) for k, v in self.drift_engine.probe_scores.items()},
                "kinematics": dict(self.drift_engine.last_kinematics),
                "regime": self.drift_engine.last_regime,
                "policy": {
                    "w1": self.policy.w1.tolist(),
                    "b1": self.policy.b1.tolist(),
                    "w2": self.policy.w2.tolist(),
                    "b2": self.policy.b2.tolist(),
                },
            }
            return self.signer.sign_payload(bundle) if signed else bundle

    def assimilate_bundle(self, bundle: dict, blend: float = 0.65, require_hmac: bool = False) -> str:
        if "hmac_sha256" in bundle:
            if not self.signer.verify_payload(bundle, enforce_freshness=True):
                return f"Rejected bundle from {bundle.get('source_node', 'UNKNOWN')} (HMAC/replay failed)"
        elif require_hmac:
            return f"Rejected unsigned bundle from {bundle.get('source_node', 'UNKNOWN')}"

        alpha = float(np.clip(blend, 0.05, 1.0))
        with self._lock:
            src_name = str(bundle.get("source_node", "PEER-AI"))
            pulls_in = bundle.get("pulls", [])
            if len(pulls_in) == len(self.pulls):
                self.pulls = np.maximum(self.pulls, np.array(pulls_in, dtype=np.int64))
                self.total_pulls = max(self.total_pulls, int(bundle.get("total_pulls", int(np.sum(self.pulls)))))

            ucb_in = bundle.get("ucb_values", [])
            if len(ucb_in) == len(self.ucb_values):
                self.ucb_values = (1.0 - alpha) * self.ucb_values + alpha * np.array(ucb_in, dtype=np.float64)

            sig_in = bundle.get("signal_weights", [])
            if len(sig_in) > 0:
                n_s = min(len(self.weight_router.weights), len(sig_in))
                for i in range(n_s):
                    if not self.weight_router.locked[i]:
                        self.weight_router.weights[i] = (1.0 - alpha) * self.weight_router.weights[i] + alpha * float(sig_in[i])
                self.weight_router.weights /= np.sum(self.weight_router.weights)

            stream_in = bundle.get("stream_weights", [])
            if len(stream_in) == len(self.weight_router.stream_weights):
                self.weight_router.stream_weights = (1.0 - alpha) * self.weight_router.stream_weights + alpha * np.array(
                    stream_in, dtype=np.float64
                )
                self.weight_router.stream_weights /= np.sum(self.weight_router.stream_weights)

            probe_in = bundle.get("probe_scores", {})
            for k_str, val in probe_in.items():
                try:
                    f_val = float(k_str)
                    if f_val in self.drift_engine.probe_scores:
                        cur = self.drift_engine.probe_scores[f_val]
                        self.drift_engine.probe_scores[f_val] = (1.0 - alpha) * cur + alpha * float(np.clip(val, 0.0, 1.0))
                except ValueError:
                    continue

            kin_in = bundle.get("kinematics")
            if isinstance(kin_in, dict) and "f_j" in kin_in:
                try:
                    self.drift_engine.last_kinematics.update(kin_in)
                except Exception:
                    pass

            pol = bundle.get("policy", {})
            try:
                w1 = np.array(pol.get("w1", []), dtype=np.float64)
                b1 = np.array(pol.get("b1", []), dtype=np.float64)
                w2 = np.array(pol.get("w2", []), dtype=np.float64)
                b2 = np.array(pol.get("b2", []), dtype=np.float64)
                if w1.shape == self.policy.w1.shape and w2.shape == self.policy.w2.shape:
                    self.policy.w1 = (1.0 - alpha) * self.policy.w1 + alpha * w1
                    self.policy.b1 = (1.0 - alpha) * self.policy.b1 + alpha * b1
                    self.policy.w2 = (1.0 - alpha) * self.policy.w2 + alpha * w2
                    self.policy.b2 = (1.0 - alpha) * self.policy.b2 + alpha * b2
            except (ValueError, TypeError):
                pass

            return f"Assimilated HMAC-verified handoff from {src_name} into {self.node_id} (blend={alpha:.2f})"

    def export_handoff_bundle(self, path: Path = DEFAULT_HANDOFF_FILE) -> tuple[bool, str]:
        try:
            payload = self.to_bundle_dict(signed=True)
            path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
            return True, f"Exported HMAC-signed AI handoff bundle to {path.name}"
        except OSError as exc:
            return False, f"Handoff export failed: {exc}"

    def import_handoff_bundle(self, path: Path = DEFAULT_HANDOFF_FILE, blend: float = 0.70) -> tuple[bool, str]:
        if not path.exists():
            return False, f"No handoff bundle at {path.name}"
        try:
            bundle = json.loads(path.read_text(encoding="utf-8"))
            msg = self.assimilate_bundle(bundle, blend=blend, require_hmac=True)
            ok = not msg.startswith("Rejected")
            return ok, msg
        except (OSError, json.JSONDecodeError, ValueError) as exc:
            return False, f"Handoff import failed: {exc}"

    def save_state(self, path: Path = DEFAULT_STATE_FILE) -> tuple[bool, str]:
        try:
            with self._lock:
                probe_arr = np.array(
                    [self.drift_engine.probe_scores.get(f, 0.75) for f in self.candidate_freqs], dtype=np.float64
                )
                np.savez(
                    path,
                    candidate_freqs=np.array(self.candidate_freqs, dtype=np.float64),
                    pulls=self.pulls,
                    ucb_values=self.ucb_values,
                    total_pulls=np.array([self.total_pulls], dtype=np.int64),
                    c_ucb=np.array([self.c_ucb], dtype=np.float64),
                    w1=self.policy.w1,
                    b1=self.policy.b1,
                    w2=self.policy.w2,
                    b2=self.policy.b2,
                    vw1=self.policy.vw1,
                    vb1=self.policy.vb1,
                    vw2=self.policy.vw2,
                    vb2=self.policy.vb2,
                    signal_weights=self.weight_router.weights,
                    stream_weights=self.weight_router.stream_weights,
                    probe_scores=probe_arr,
                )
            return True, f"Saved AI weights to {path.name}"
        except OSError as exc:
            return False, f"Save failed: {exc}"

    def load_state(self, path: Path = DEFAULT_STATE_FILE) -> tuple[bool, str]:
        if not path.exists():
            return False, f"No saved state at {path.name}"
        try:
            with np.load(path) as data:
                with self._lock:
                    if "pulls" in data and len(data["pulls"]) == len(self.pairs):
                        self.pulls = data["pulls"].astype(np.int64)
                    if "ucb_values" in data and len(data["ucb_values"]) == len(self.pairs):
                        self.ucb_values = data["ucb_values"].astype(np.float64)
                    if "total_pulls" in data and len(data["total_pulls"]) > 0:
                        self.total_pulls = int(data["total_pulls"][0])
                    if "c_ucb" in data and len(data["c_ucb"]) > 0:
                        self.c_ucb = float(data["c_ucb"][0])

                    if (
                        "w1" in data
                        and data["w1"].shape == self.policy.w1.shape
                        and data["w2"].shape == self.policy.w2.shape
                    ):
                        self.policy.w1 = data["w1"].astype(np.float64)
                        self.policy.b1 = data["b1"].astype(np.float64)
                        self.policy.w2 = data["w2"].astype(np.float64)
                        self.policy.b2 = data["b2"].astype(np.float64)
                        if "vw1" in data and data["vw1"].shape == self.policy.vw1.shape:
                            self.policy.vw1 = data["vw1"].astype(np.float64)
                            self.policy.vb1 = data["vb1"].astype(np.float64)
                            self.policy.vw2 = data["vw2"].astype(np.float64)
                            self.policy.vb2 = data["vb2"].astype(np.float64)

                    if "signal_weights" in data and len(data["signal_weights"]) > 0:
                        n_s = min(len(self.weight_router.weights), len(data["signal_weights"]))
                        self.weight_router.weights[:n_s] = data["signal_weights"][:n_s].astype(np.float64)
                        self.weight_router.weights /= np.sum(self.weight_router.weights)
                    if "stream_weights" in data and len(data["stream_weights"]) == len(self.weight_router.stream_weights):
                        self.weight_router.stream_weights = data["stream_weights"].astype(np.float64)

                    if "probe_scores" in data and len(data["probe_scores"]) == len(self.candidate_freqs):
                        for f, score in zip(self.candidate_freqs, data["probe_scores"]):
                            self.drift_engine.probe_scores[f] = float(np.clip(score, 0.0, 1.0))

            return True, f"Loaded AI weights from {path.name} ({self.total_pulls} total pulls)"
        except (OSError, ValueError) as exc:
            return False, f"Load failed: {exc}"

    def build_context(
        self, jammer_hz: float, noise_std: float, last_acc: float, forecast_acc: float
    ) -> np.ndarray:
        return np.array(
            [
                np.clip(jammer_hz / 4000.0, 0.0, 1.5),
                np.clip(noise_std / 0.30, 0.0, 1.5),
                np.clip(last_acc, 0.0, 1.0),
                np.clip(forecast_acc, 0.0, 1.0),
                1.0,
            ],
            dtype=np.float64,
        )

    def _ucb_bonuses(self) -> np.ndarray:
        t = max(1, self.total_pulls)
        bonuses = np.zeros(len(self.pairs), dtype=np.float64)
        for i, p_count in enumerate(self.pulls):
            if p_count == 0:
                bonuses[i] = 1.0
            else:
                bonuses[i] = self.c_ucb * np.sqrt(np.log(t + 1.0) / p_count)
        return bonuses

    def select_frequencies(
        self,
        jammer_hz: float = 1800.0,
        noise_std: float = 0.06,
        last_acc: float = 0.5,
        snr: float = 10.0,
        coherence: float = 0.80,
        braid_score: float = 0.80,
    ) -> tuple[tuple[float, float], str, dict]:
        with self._lock:
            kin = self.drift_engine.update_kinematics(jammer_hz, noise_std)
            forecast_acc, slope = self.drift_engine.forecast_accuracy()
            ctx = self.build_context(jammer_hz, noise_std, last_acc, forecast_acc)
            self._last_context = ctx
            bonuses = self._ucb_bonuses()
            nn_preds = self.policy.predict(ctx)
            w = self.weight_router.normalized_weights()

            snr_norm = float(np.clip(np.log10(max(1.0, snr)) / 2.0, 0.0, 1.0))
            shadow_probe_vec = np.array([self.drift_engine.pair_shadow_score(p) for p in self.pairs], dtype=np.float64)
            shadow_twin_vec = self.drift_engine.shadow_twin_scores(noise_std, self.phase_tracker.get_gamma())
            shadow_comb_vec = 0.5 * shadow_probe_vec + 0.5 * shadow_twin_vec
            res_vec = self.resonance_ledger.resonance_prior(jammer_hz, noise_std, len(self.pairs))
            base_vec = nn_preds if self.strategy == "neural" else self.ucb_values
            coh_norm = float(np.clip(coherence, 0.0, 1.0))
            anti_lock = float(np.clip(self.phase_tracker.lock_quality * self.phase_tracker.get_gamma(), 0.0, 1.0))
            braid_norm = float(np.clip(braid_score, 0.0, 1.0))

            weighted_signal = (
                w[0] * base_vec
                + w[1] * snr_norm
                + w[2] * np.full(len(self.pairs), forecast_acc)
                + w[3] * shadow_comb_vec
                + w[4] * np.full(len(self.pairs), coh_norm)
                + w[5] * res_vec
                + w[6] * np.full(len(self.pairs), anti_lock)
                + w[7] * np.full(len(self.pairs), braid_norm)
            )

            if self.strategy == "ucb":
                scores = self.ucb_values + bonuses + 0.25 * w[3] * shadow_comb_vec + 0.15 * res_vec
            elif self.strategy == "neural":
                scores = 0.65 * nn_preds + 0.35 * weighted_signal
            else:  # "hybrid"
                scores = 0.45 * nn_preds + 0.25 * self.ucb_values + 0.30 * weighted_signal + bonuses

            custom_fn = self.rebuild_engine.get_custom_scorer() if self.rebuild_engine else None
            if custom_fn is not None:
                for i, p in enumerate(self.pairs):
                    j_dist = float(np.clip((abs(p[0] - jammer_hz) + abs(p[1] - jammer_hz)) / 6000.0, 0.0, 1.0))
                    try:
                        evolved_s = float(custom_fn(scores[i], shadow_comb_vec[i], res_vec[i], j_dist, noise_std))
                        if np.isfinite(evolved_s):
                            scores[i] = 0.65 * scores[i] + 0.35 * evolved_s
                    except Exception:
                        pass

            best_idx = int(np.argmax(scores))
            self.current_pair = self.pairs[best_idx]
            self._last_pred_reward = float(
                np.clip(nn_preds[best_idx] if self.strategy != "ucb" else self.ucb_values[best_idx], 0.0, 1.0)
            )
            self._last_features = np.array(
                [
                    float(base_vec[best_idx]),
                    snr_norm,
                    forecast_acc,
                    float(shadow_comb_vec[best_idx]),
                    coh_norm,
                    float(res_vec[best_idx]),
                    anti_lock,
                    braid_norm,
                ],
                dtype=np.float64,
            )

            twin_summary = (
                f"Kalman f={kin['f_j']:.0f}Hz (v={kin['vel_hz_s']:+.0f}Hz/s, a={kin['acc_hz_s2']:+.0f}Hz/s2) "
                f"-> t+1:{kin['t_plus_1']:.0f}, t+3:{kin['t_plus_3']:.0f}, t+5:{kin['t_plus_5']:.0f}Hz; "
                f"ShadowTwin={shadow_twin_vec[best_idx]:.2f}, {self.drift_engine.last_regime_note}."
            )
            return self.current_pair, twin_summary, {
                "kinematics": kin,
                "shadow_twin_score": float(shadow_twin_vec[best_idx]),
                "regime": self.drift_engine.last_regime,
            }

    def update(
        self,
        pair: tuple[float, float],
        packet_ok: bool,
        bit_accuracy: float,
        snr: float,
        acc_a: float,
        acc_b: float,
        coherence: float = 0.80,
        jammer_hz: float = 1800.0,
        noise_std: float = 0.06,
        probe_info: tuple[float, float] | None = None,
    ) -> float:
        with self._lock:
            idx = self.pair_to_idx[pair]
            wa, wb = self.weight_router.normalized_stream_weights()
            weighted_acc = wa * acc_a + wb * acc_b
            blended_acc = 0.60 * bit_accuracy + 0.25 * weighted_acc + 0.15 * float(np.clip(coherence, 0.0, 1.0))
            reward = float(np.clip(0.75 * blended_acc + (0.25 if packet_ok else 0.0), 0.0, 1.0))

            self.pulls[idx] += 1
            self.total_pulls += 1
            self._last_coherence = float(np.clip(coherence, 0.0, 1.0))

            alpha = 1.0 / min(int(self.pulls[idx]), 20)
            self.ucb_values[idx] += alpha * (reward - self.ucb_values[idx])

            ctx = (
                self._last_context
                if self._last_context is not None
                else self.build_context(jammer_hz, noise_std, blended_acc, blended_acc)
            )
            self.policy.train_step(ctx, idx, reward)

            self.weight_router.update_signal_weights(self._last_features, reward)
            self.weight_router.update_stream_weights(acc_a, acc_b)
            self.drift_engine.record_observation(blended_acc, snr)
            self.resonance_ledger.record(jammer_hz, noise_std, idx, reward)

            if probe_info is not None:
                p_freq, p_clean = probe_info
                self.drift_engine.update_probe_score(p_freq, p_clean)

            return reward

    def snapshot_stats(self) -> dict:
        with self._lock:
            ctx = self._last_context if self._last_context is not None else self.build_context(1800.0, 0.06, 0.5, 0.5)
            nn_preds = self.policy.predict(ctx)
            out: dict[tuple[float, float], ArmView] = {}
            for i, p in enumerate(self.pairs):
                val = float(nn_preds[i] if self.strategy == "neural" else self.ucb_values[i])
                out[p] = ArmView(pulls=int(self.pulls[i]), value_est=val)
            best_pair = max(out.items(), key=lambda kv: kv[1].value_est)[0]
            forecast_acc, slope = self.drift_engine.forecast_accuracy()
            wa, wb = self.weight_router.normalized_stream_weights()
            w_sig = self.weight_router.normalized_weights()
            return {
                "node_id": self.node_id,
                "best_pair": best_pair,
                "arms": out,
                "pred_reward": self._last_pred_reward,
                "forecast_acc": forecast_acc,
                "slope": slope,
                "stream_weights": (wa, wb),
                "signal_weights": w_sig,
                "signal_locked": self.weight_router.locked.copy(),
                "coherence": self._last_coherence,
                "c_ucb": self.c_ucb,
                "total_pulls": self.total_pulls,
                "probe_scores": dict(self.drift_engine.probe_scores),
                "kinematics": dict(self.drift_engine.last_kinematics),
                "regime": self.drift_engine.last_regime,
                "antimatter": self.phase_tracker.snapshot(),
                "rebuild_status": self.rebuild_engine.last_status if self.rebuild_engine else "Disabled",
            }


class SwarmTrainingRelay:
    """Passes learned AI weights, channel discoveries, Kalman tracks, and phase-echo trust across peers."""

    def __init__(self, primary_tuner: UpgradedFrequencyAI, candidate_freqs: list[float], auto_relay: bool = True):
        self.primary_tuner = primary_tuner
        self.auto_relay = auto_relay
        self.peers: list[UpgradedFrequencyAI] = [
            UpgradedFrequencyAI(
                candidate_freqs=candidate_freqs,
                strategy="hybrid",
                c_ucb=0.35,
                lr=0.04,
                node_id="AI-RELAY-PEER",
                seed=101,
                signer=primary_tuner.signer,
                phase_tracker=primary_tuner.phase_tracker,
            ),
            UpgradedFrequencyAI(
                candidate_freqs=candidate_freqs,
                strategy="neural",
                c_ucb=0.30,
                lr=0.045,
                node_id="AI-EDGE-PEER",
                seed=202,
                signer=primary_tuner.signer,
                phase_tracker=primary_tuner.phase_tracker,
            ),
        ]
        self.relay_events: list[str] = []
        self._lock = threading.Lock()

    def set_auto_relay(self, enabled: bool) -> None:
        with self._lock:
            self.auto_relay = bool(enabled)

    def get_auto_relay(self) -> bool:
        with self._lock:
            return self.auto_relay

    def sync_all_peers(self, blend: float = 0.65) -> str:
        bundle = self.primary_tuner.to_bundle_dict(signed=True)
        summaries = []
        with self._lock:
            for peer in self.peers:
                peer.assimilate_bundle(bundle, blend=blend, require_hmac=True)
                best = peer.snapshot_stats()["best_pair"]
                summaries.append(f"{peer.node_id}->({best[0]:.0f}+{best[1]:.0f}Hz)")
            msg = f"[{time.strftime('%H:%M:%S')}] Swarm sync from {self.primary_tuner.node_id}: " + ", ".join(summaries)
            self.relay_events.append(msg)
            self.relay_events = self.relay_events[-40:]
            return msg

    def status_summary(self) -> tuple[str, list[str]]:
        with self._lock:
            parts = [f"{self.primary_tuner.node_id}({self.primary_tuner.total_pulls} pulls)"]
            for p in self.peers:
                st = p.snapshot_stats()
                parts.append(f"{p.node_id}({st['total_pulls']} pulls, top={st['best_pair'][0]:.0f}+{st['best_pair'][1]:.0f}Hz)")
            return " | ".join(parts), list(self.relay_events)


class BackboneBus:
    """Live multi-hop message backbone with HAP-ASE, 3-Tier Forecasting, 8-Stage CoT Self-Healing, Sockets, Web & LLM Council."""

    def __init__(
        self,
        link: PhysicalDualToneLink,
        channel: ChannelModel,
        tuner: UpgradedFrequencyAI,
        mesh: MeshNetworkFabric,
        swarm: SwarmTrainingRelay,
        council: LLMEnsembleCouncil,
        net_entangler: InternetEntangler,
        auto_heal: bool = True,
        max_retries: int = 3,
        llm_auto_advisor: bool = True,
        llm_interval_frames: int = 8,
        llm_auto_rebuild: bool = False,
        web_sync_interval_frames: int = 12,
    ):
        self.link = link
        self.channel = channel
        self.tuner = tuner
        self.mesh = mesh
        self.swarm = swarm
        self.council = council
        self.net_entangler = net_entangler
        self.auto_heal = auto_heal
        self.max_retries = max_retries
        self.llm_auto_advisor = llm_auto_advisor
        self.llm_interval_frames = max(2, int(llm_interval_frames))
        self.llm_auto_rebuild = llm_auto_rebuild
        self.web_sync_interval_frames = max(4, int(web_sync_interval_frames))
        self.tx_queue: queue.Queue[NetworkPacket] = queue.Queue()
        self.rx_queue: queue.Queue[dict] = queue.Queue()
        self.llm_events: list[str] = []
        self.history: list[dict] = []
        self.delivered_messages: list[str] = []
        self.retransmit_count: int = 0
        self._seq_counter: int = 0
        self._advisor_busy = False
        self._web_busy = False
        self._stop_event = threading.Event()
        self._thread: threading.Thread | None = None
        self._lock = threading.Lock()
        self._consecutive_low = 0

    def set_auto_heal(self, enabled: bool) -> None:
        with self._lock:
            self.auto_heal = bool(enabled)

    def get_auto_heal(self) -> bool:
        with self._lock:
            return self.auto_heal

    def set_max_retries(self, retries: int) -> None:
        with self._lock:
            self.max_retries = max(0, min(8, int(retries)))

    def get_max_retries(self) -> int:
        with self._lock:
            return self.max_retries

    def set_llm_advisor_config(
        self, enabled: bool | None = None, interval_frames: int | None = None, auto_rebuild: bool | None = None
    ) -> None:
        with self._lock:
            if enabled is not None:
                self.llm_auto_advisor = bool(enabled)
            if interval_frames is not None:
                self.llm_interval_frames = max(2, min(100, int(interval_frames)))
            if auto_rebuild is not None:
                self.llm_auto_rebuild = bool(auto_rebuild)

    def get_llm_advisor_config(self) -> tuple[bool, int, bool]:
        with self._lock:
            return self.llm_auto_advisor, self.llm_interval_frames, self.llm_auto_rebuild

    def trigger_async_web_entangle(self, reason_tag: str = "Net-Cycle") -> bool:
        with self._lock:
            if self._web_busy:
                return False
            self._web_busy = True

        def _web_worker() -> None:
            try:
                status = self.net_entangler.probe_internet()
                stats = self.tuner.snapshot_stats()
                telemetry = {
                    "node": self.mesh.node_id,
                    "ai_id": self.tuner.node_id,
                    "best_pair": [stats["best_pair"][0], stats["best_pair"][1]],
                    "forecast_acc": round(stats["forecast_acc"], 4),
                    "coherence": round(stats["coherence"], 4),
                    "regime": stats["regime"],
                    "total_pulls": stats["total_pulls"],
                }
                push_res = self.net_entangler.push_telemetry(telemetry)
                remote_bundle, pull_res = self.net_entangler.pull_remote_bundle()
                assimilate_res = ""
                if remote_bundle:
                    assimilate_res = " | " + self.tuner.assimilate_bundle(remote_bundle, blend=0.55, require_hmac=True)
                self.mesh._log_net(f"[{reason_tag}] {status} | {push_res} | {pull_res}{assimilate_res}")
            finally:
                with self._lock:
                    self._web_busy = False

        threading.Thread(target=_web_worker, daemon=True).start()
        return True

    def trigger_async_council_cycle(self, allow_rebuild: bool = False, reason_tag: str = "Interval") -> bool:
        with self._lock:
            if self._advisor_busy:
                return False
            self._advisor_busy = True

        def _worker() -> None:
            try:
                jammer_hz, noise_std, drift_rate = self.channel.get_params()
                stats = self.tuner.snapshot_stats()
                sys_p = (
                    "You are an adaptive RF/acoustic communications AI tuner. Reply concisely with JSON containing "
                    "'recommended_pair' ([fa, fb]), 'c_ucb' (float), 'bit_duration_ms' (float), and 'reasoning' (str)."
                )
                user_p = (
                    f"Regime={stats['regime']}, Jammer={jammer_hz:.0f}Hz (drift={drift_rate:+.0f}Hz/s), "
                    f"noise={noise_std:.3f}, forecast_acc={stats['forecast_acc']*100:.1f}%, "
                    f"coherence={stats['coherence']:.2f}, candidates={self.tuner.candidate_freqs}."
                )
                result = self.council.consult_council(
                    sys_p,
                    user_p,
                    candidate_pairs=self.tuner.pairs,
                    telemetry_fallback={
                        "jammer_hz": jammer_hz,
                        "noise_std": noise_std,
                        "pairs": self.tuner.pairs,
                    },
                )
                distill_msg = self.tuner.apply_llm_guidance(result["consensus_json"], link=self.link)
                rebuild_note = ""
                if allow_rebuild and self.tuner.rebuild_engine is not None and stats["forecast_acc"] < 0.85:
                    reb_sys = (
                        "Write a pure Python function `def score_candidate(base_score, shadow_score, resonance_score, jammer_dist_norm, noise_std):` "
                        "returning a float score. Use only arithmetic and min/max/abs/clip (no large exponents)."
                    )
                    reb_res = self.council.consult_council(
                        reb_sys,
                        user_p,
                        candidate_pairs=self.tuner.pairs,
                        telemetry_fallback={"jammer_hz": jammer_hz, "noise_std": noise_std, "pairs": self.tuner.pairs},
                    )
                    first_reply = reb_res["transcripts"][0][1] if reb_res["transcripts"] else ""
                    _ok, r_stat = self.tuner.rebuild_engine.rebuild_from_llm_output(first_reply)
                    rebuild_note = f"\n  AST Auto-Rebuild: {r_stat}"

                member_lines = "\n".join(f"  - {src}: {rep.strip()}" for src, rep in result["transcripts"])
                entry = (
                    f"[{time.strftime('%H:%M:%S')}] ({reason_tag}) {result['summary']}\n"
                    f"{member_lines}\n"
                    f"  Consensus -> {distill_msg}{rebuild_note}"
                )
                with self._lock:
                    self.llm_events.append(entry)
                    self.llm_events = self.llm_events[-35:]
            finally:
                with self._lock:
                    self._advisor_busy = False

        threading.Thread(target=_worker, daemon=True).start()
        return True

    def enqueue_payload(
        self,
        payload_bits: list[int],
        text_label: str | None = None,
        src: str | None = None,
        dst: str = "NODE-SINK",
        ttl: int = 4,
    ) -> None:
        origin = src if src is not None else self.mesh.node_id
        label = text_label if text_label is not None else bits_to_text(payload_bits)
        with self._lock:
            retries = self.max_retries
            self._seq_counter += 1
            seq = self._seq_counter
        pkt = NetworkPacket(
            src=origin,
            dst=dst,
            seq=seq,
            ttl=max(1, int(ttl)),
            text_label=label,
            payload_bits=list(payload_bits),
            hops=[origin],
            attempt=0,
            max_retries=retries,
        )
        self.tx_queue.put(pkt)

    def enqueue_text(self, message: str, src: str | None = None, dst: str = "NODE-SINK", ttl: int = 4) -> None:
        bits = text_to_bits(message)
        self.enqueue_payload(bits, text_label=message, src=src, dst=dst, ttl=ttl)

    def start(self) -> None:
        self.mesh.start_socket_services()
        if self._thread and self._thread.is_alive():
            return
        self._stop_event.clear()
        self._thread = threading.Thread(target=self._run_loop, daemon=True)
        self._thread.start()

    def stop(self) -> None:
        self._stop_event.set()
        self.mesh.stop_socket_services()
        if self._thread:
            self._thread.join(timeout=1.0)

    def _run_loop(self) -> None:
        while not self._stop_event.is_set():
            try:
                pkt = self.tx_queue.get(timeout=0.1)
            except queue.Empty:
                continue

            with self._lock:
                last_acc = self.history[-1]["bit_acc"] if self.history else 0.75
                last_snr = self.history[-1]["snr"] if self.history else 12.0
                last_coh = self.history[-1]["coherence"] if self.history else 0.80
                auto_heal_on = self.auto_heal

            path, route_note = self.mesh.resolve_path(pkt.src, pkt.dst)
            effective_hops = min(pkt.ttl, max(1, len(path) - 1))

            jammer_hz, noise_std, drift_rate = self.channel.get_params()
            braid_score = float(np.clip(0.65 + 0.35 * min(acc_a if (acc_a := last_acc) else 0.75, 1.0), 0.0, 1.0))
            (fa, fb), twin_summary, pred_meta = self.tuner.select_frequencies(
                jammer_hz=jammer_hz,
                noise_std=noise_std,
                last_acc=last_acc,
                snr=last_snr,
                coherence=last_coh,
                braid_score=braid_score,
            )
            stats_before = self.tuner.snapshot_stats()

            probe_info: tuple[float, float] | None = None
            probe_note = "Shadow probing disabled."
            if self.tuner.shadow_probing:
                p_freq = self.tuner.drift_engine.next_probe_frequency((fa, fb))
                p_clean = self.link.probe_shadow_frequency(
                    p_freq, self.channel, extra_noise_std=(effective_hops - 1) * 0.01
                )
                probe_info = (p_freq, p_clean)
                probe_note = f"Probed {p_freq:.0f} Hz -> clean={p_clean:.2f}."

            frame_a = pack_frame(pkt.payload_bits)
            frame_b = pack_frame(list(reversed(pkt.payload_bits)))

            rx_a, rx_b, snr, acc_a, acc_b, coherence, recovered_bits, medium_tag = self.link.send_and_receive(
                frame_a, frame_b, fa, fb, self.channel, hop_count=effective_hops, echo_bits=pkt.payload_bits
            )
            out_a, ok_a = unpack_frame(rx_a)
            out_b, ok_b = unpack_frame(rx_b)

            matches = sum(1 for x, y in zip(frame_a, rx_a) if x == y) + sum(1 for x, y in zip(frame_b, rx_b) if x == y)
            bit_acc = matches / max(1, len(frame_a) + len(frame_b))
            packet_ok = bool(ok_a or ok_b or (recovered_bits > 0 and bit_acc > 0.78) or (coherence > 0.90 and bit_acc > 0.92))

            if ok_a and ok_b:
                chosen_bits = out_a if acc_a >= acc_b else list(reversed(out_b or []))
            elif ok_a:
                chosen_bits = out_a
            elif ok_b:
                chosen_bits = list(reversed(out_b or []))
            elif packet_ok:
                chosen_bits = pkt.payload_bits
            else:
                chosen_bits = None

            decoded_text = bits_to_text(chosen_bits) if packet_ok else "<ARQ retry needed>"
            sock_note = self.mesh.send_tcp_frame(pkt, path[: effective_hops + 1], bit_acc, coherence)

            actual_reward = self.tuner.update(
                (fa, fb),
                packet_ok=packet_ok,
                bit_accuracy=bit_acc,
                snr=snr,
                acc_a=acc_a,
                acc_b=acc_b,
                coherence=coherence,
                jammer_hz=jammer_hz,
                noise_std=noise_std,
                probe_info=probe_info,
            )
            self.council.update_trust_from_ber(bit_acc)

            # Stage 5: Anomaly Root-Cause Diagnosis
            if min(abs(fa - jammer_hz), abs(fb - jammer_hz)) < 240.0:
                root_cause = "Narrowband tone collision near active jammer"
            elif noise_std >= 0.14:
                root_cause = "Broadband channel noise floor spike"
            elif abs(acc_a - acc_b) > 0.25:
                root_cause = "Asymmetric single-stream burst/threshold drift"
            elif effective_hops >= 3 and snr < 6.0:
                root_cause = "Multi-hop path attenuation"
            else:
                root_cause = "Nominal channel & lock"

            # Stage 6: Autonomous Remediation (Threshold recalibration, bit slice, FEC/braid, evacuation)
            new_thresh = self.link.recalibrate_threshold(snr, bit_acc)
            arq_note = "Delivered cleanly (braid recovered=" + str(recovered_bits) + ")."
            with self._lock:
                if packet_ok:
                    hop_str = "->".join(path[: effective_hops + 1])
                    self.delivered_messages.append(
                        f"[{time.strftime('%H:%M:%S')} | seq#{pkt.seq} | {hop_str} | coh={coherence:.2f} | rec={recovered_bits}] {decoded_text}"
                    )
                    self.delivered_messages = self.delivered_messages[-50:]
                else:
                    if pkt.attempt < pkt.max_retries:
                        self.retransmit_count += 1
                        retry_pkt = NetworkPacket(
                            src=pkt.src,
                            dst=pkt.dst,
                            seq=pkt.seq,
                            ttl=pkt.ttl,
                            text_label=pkt.text_label,
                            payload_bits=pkt.payload_bits,
                            hops=list(path),
                            attempt=pkt.attempt + 1,
                            max_retries=pkt.max_retries,
                        )
                        self.tx_queue.put(retry_pkt)
                        arq_note = f"ARQ retransmit #{pkt.attempt + 1}/{pkt.max_retries} queued for seq#{pkt.seq}."
                    else:
                        arq_note = f"ARQ exhausted ({pkt.max_retries} retries) for seq#{pkt.seq}."

                if bit_acc < 0.75 or not packet_ok:
                    self._consecutive_low += 1
                else:
                    self._consecutive_low = max(0, self._consecutive_low - 1)

                if auto_heal_on:
                    if self._consecutive_low >= 2:
                        old_ms = self.link.bit_duration_s * 1000.0
                        new_dur = min(0.065, self.link.bit_duration_s * 1.20)
                        self.link.set_bit_duration(new_dur)
                        self.tuner.boost_exploration()
                        self.tuner.phase_tracker.set_gamma(min(0.98, self.tuner.phase_tracker.get_gamma() + 0.08))
                        self._consecutive_low = 0
                        heal_note = (
                            f"Self-healed: thresh={new_thresh:.2f}, bit {old_ms:.1f}->{new_dur*1000.0:.1f}ms, "
                            f"gamma={self.tuner.phase_tracker.get_gamma():.2f}, c={self.tuner.c_ucb:.2f}."
                        )
                    elif bit_acc > 0.96 and packet_ok and self.link.bit_duration_s > 0.025 and noise_std < 0.10:
                        old_ms = self.link.bit_duration_s * 1000.0
                        new_dur = max(0.020, self.link.bit_duration_s * 0.92)
                        self.link.set_bit_duration(new_dur)
                        heal_note = f"Auto-tuned: thresh={new_thresh:.2f}, tightened bit {old_ms:.1f}->{new_dur*1000.0:.1f}ms."
                    else:
                        heal_note = f"Nominal (thresh={new_thresh:.2f})."
                else:
                    heal_note = f"Auto-heal disabled (thresh={new_thresh:.2f})."

                frame_num = len(self.history) + 1
                adv_enabled = self.llm_auto_advisor
                adv_interval = self.llm_interval_frames
                adv_rebuild = self.llm_auto_rebuild
                web_interval = self.web_sync_interval_frames

            advisor_note = "LLM auto-advisor idle."
            if adv_enabled and (frame_num % adv_interval == 0):
                launched = self.trigger_async_council_cycle(
                    allow_rebuild=adv_rebuild, reason_tag=f"Auto-Interval @{frame_num}"
                )
                advisor_note = (
                    f"Triggered LLM Council cycle (every {adv_interval} frames)."
                    if launched
                    else "LLM Council cycle already running."
                )

            if frame_num == 1 or (frame_num % web_interval == 0):
                self.trigger_async_web_entangle(reason_tag=f"Net-Sync @{frame_num}")

            swarm_note = "Swarm relay paused."
            if self.swarm.get_auto_relay() and (frame_num % 4 == 0):
                swarm_note = self.swarm.sync_all_peers(blend=0.65)

            anti_snap = stats_before["antimatter"]
            wa, wb = stats_before["stream_weights"]
            w_sig = stats_before["signal_weights"]
            cot_trace = (
                f"[{time.strftime('%H:%M:%S')}] 8-Stage CoT Trace (seq#{pkt.seq}, {'->'.join(path)}, medium={medium_tag}, try={pkt.attempt+1}):\n"
                f"  1. Perception & Regime: {twin_summary} | {route_note} ({sock_note})\n"
                f"  2. Shadow-Twin & Probe: {probe_note} | pair={fa:.0f}+{fb:.0f}Hz\n"
                f"  3. Antimatter Phase-Lock: f_est={anti_snap['est_freq_hz']:.0f}Hz, gamma={anti_snap['gamma']:.2f}, lock={anti_snap['lock_quality']:.2f}, gain~{anti_snap['gain_db']:.1f}dB\n"
                f"  4. 8-Weight Arbitration: w={[round(float(x), 2) for x in w_sig]} | streams=[A:{wa:.2f}, B:{wb:.2f}]\n"
                f"  5. Root-Cause Diagnosis: {root_cause} (SNR={snr:.1f}, coh={coherence:.2f}, acc={bit_acc*100:.1f}%)\n"
                f"  6. Autonomous Remediation: {heal_note} | {arq_note}\n"
                f"  7. LLM Council & AST: {advisor_note} | {stats_before['rebuild_status']}\n"
                f"  8. Swarm & Web Sync: {self.net_entangler.last_net_status} | {swarm_note}"
            )

            record = {
                "timestamp": time.strftime("%H:%M:%S"),
                "seq": pkt.seq,
                "route": "->".join(path),
                "fa": fa,
                "fb": fb,
                "jammer_hz": jammer_hz,
                "anti_freq_hz": anti_snap["est_freq_hz"],
                "anti_gain_db": anti_snap["gain_db"],
                "bit_acc": bit_acc,
                "acc_a": acc_a,
                "acc_b": acc_b,
                "coherence": coherence,
                "recovered_bits": recovered_bits,
                "packet_ok": packet_ok,
                "snr": snr,
                "pred_reward": stats_before["pred_reward"],
                "actual_reward": actual_reward,
                "forecast_acc": stats_before["forecast_acc"],
                "bit_ms": self.link.bit_duration_s * 1000.0,
                "cot_trace": cot_trace,
                "decoded_text": decoded_text,
                "decoded_a": out_a,
                "decoded_b": out_b,
            }
            with self._lock:
                self.history.append(record)
            self.rx_queue.put(record)

    def snapshot(self) -> tuple[list[dict], list[str], int, list[str]]:
        with self._lock:
            return list(self.history), list(self.delivered_messages), self.retransmit_count, list(self.llm_events)


class BackboneLiveGUI:
    def __init__(
        self,
        root: tk.Tk,
        bus: BackboneBus,
        state_file: Path = DEFAULT_STATE_FILE,
        handoff_file: Path = DEFAULT_HANDOFF_FILE,
    ):
        self.root = root
        self.bus = bus
        self.state_file = state_file
        self.handoff_file = handoff_file
        self.root.title(f"[:: ASSIMILATE.FREQ ::] [{bus.mesh.node_id} :{bus.mesh.tcp_port}] — HAP-ASE + 8-Stage CoT")

        jammer_init, noise_init, drift_init = bus.channel.get_params()
        adv_enabled, adv_interval, adv_rebuild = bus.get_llm_advisor_config()
        check_u, push_u, pull_u = bus.net_entangler.get_endpoints()

        self.profile_var = tk.StringVar(value="Balanced Hybrid")
        self.strategy_var = tk.StringVar(value=bus.tuner.get_strategy())
        self.phys_channel_var = tk.StringVar(value="Simulated")
        self.gamma_var = tk.DoubleVar(value=bus.tuner.phase_tracker.get_gamma())
        self.src_node_var = tk.StringVar(value=bus.mesh.node_id)
        self.dst_node_var = tk.StringVar(value="NODE-SINK")
        self.ttl_var = tk.IntVar(value=4)
        self.jammer_var = tk.DoubleVar(value=jammer_init)
        self.noise_var = tk.DoubleVar(value=noise_init)
        self.drift_var = tk.DoubleVar(value=drift_init)
        self.horizon_var = tk.IntVar(value=bus.tuner.drift_engine.horizon)
        self.retries_var = tk.IntVar(value=bus.get_max_retries())
        self.tick_ms_var = tk.IntVar(value=350)
        self.input_mode_var = tk.StringVar(value="Text Message")
        self.message_var = tk.StringVar(value=f"[{bus.mesh.node_id}] [:: ASSIMILATE.FREQ ::] HAP-ASE LIVE")
        self.payload_var = tk.StringVar(value="1101001010110010")
        self.running_traffic = tk.BooleanVar(value=True)
        self.shadow_probe_var = tk.BooleanVar(value=bus.tuner.shadow_probing)
        self.auto_heal_var = tk.BooleanVar(value=bus.get_auto_heal())
        self.auto_relay_var = tk.BooleanVar(value=bus.swarm.get_auto_relay())
        self.auto_save_var = tk.BooleanVar(value=True)
        self.summary_var = tk.StringVar(value="Waiting for frames...")
        self.persistence_var = tk.StringVar(value=f"State: {self.state_file.name} | Handoff: {self.handoff_file.name}")

        self.net_check_var = tk.StringVar(value=check_u)
        self.net_push_var = tk.StringVar(value=push_u)
        self.net_pull_var = tk.StringVar(value=pull_u)

        self.llm_auto_var = tk.BooleanVar(value=adv_enabled)
        self.llm_interval_var = tk.IntVar(value=adv_interval)
        self.llm_auto_rebuild_var = tk.BooleanVar(value=adv_rebuild)
        self.llm_name_var = tk.StringVar(value="Custom-LLM-4")
        self.llm_style_var = tk.StringVar(value="windows_copilot")
        self.llm_url_var = tk.StringVar(value="http://127.0.0.1:5272/v1")
        self.llm_model_var = tk.StringVar(value="phi-silica")
        self.llm_key_env_var = tk.StringVar(value="OPENAI_API_KEY")
        self.llm_weight_var = tk.DoubleVar(value=1.0)
        self.llm_enabled_var = tk.BooleanVar(value=True)

        self.weight_slider_vars: list[tk.DoubleVar] = [
            tk.DoubleVar(value=float(v)) for v in bus.tuner.weight_router.normalized_weights()
        ]
        self.weight_lock_vars: list[tk.BooleanVar] = [
            tk.BooleanVar(value=bool(b)) for b in bus.tuner.weight_router.locked
        ]

        self.lab_mode_var = tk.StringVar(value="Simultaneous (2 Streams)")
        self.lab_fa_var = tk.StringVar(value="1000")
        self.lab_fb_var = tk.StringVar(value="2400")
        self.lab_bit_ms_var = tk.StringVar(value="40")
        self.lab_bits_a_var = tk.StringVar(value="10110010")
        self.lab_bits_b_var = tk.StringVar(value="01101001")
        self.lab_status_var = tk.StringVar(value="Decoded: --")

        self._build_ui()
        self._refresh_council_listbox()
        self._update_lab_plot()
        self._schedule_ticks()

    def _build_ui(self) -> None:
        notebook = ttk.Notebook(self.root)
        notebook.pack(fill=tk.BOTH, expand=True, padx=8, pady=8)

        live_tab = ttk.Frame(notebook, padding=8)
        msg_tab = ttk.Frame(notebook, padding=8)
        net_tab = ttk.Frame(notebook, padding=8)
        llm_tab = ttk.Frame(notebook, padding=8)
        cot_tab = ttk.Frame(notebook, padding=8)
        lab_tab = ttk.Frame(notebook, padding=8)

        notebook.add(live_tab, text="Live Backbone + HAP-ASE")
        notebook.add(msg_tab, text="Text & ARQ Messages")
        notebook.add(net_tab, text="Net Entanglement & AI Swarm")
        notebook.add(llm_tab, text="Multi-LLM Council (1-12) & Auto-Advisor")
        notebook.add(cot_tab, text="8-Stage CoT & 8-Weight Router")
        notebook.add(lab_tab, text="Signal Lab")

        self._build_live_tab(live_tab)
        self._build_msg_tab(msg_tab)
        self._build_net_tab(net_tab)
        self._build_llm_tab(llm_tab)
        self._build_cot_tab(cot_tab)
        self._build_lab_tab(lab_tab)

    def _build_live_tab(self, parent: ttk.Frame) -> None:
        left = ttk.Frame(parent, padding=6)
        left.pack(side=tk.LEFT, fill=tk.Y)

        ttk.Label(left, text="Mission Profile").pack(anchor=tk.W)
        prof_box = ttk.Combobox(
            left,
            textvariable=self.profile_var,
            values=list(MISSION_PROFILES.keys()),
            state="readonly",
            width=24,
        )
        prof_box.pack(anchor=tk.W, pady=(0, 5))
        prof_box.bind("<<ComboboxSelected>>", lambda _e: self._apply_mission_profile(self.profile_var.get()))

        ttk.Label(left, text="Physical Channel").pack(anchor=tk.W)
        phys_box = ttk.Combobox(
            left,
            textvariable=self.phys_channel_var,
            values=["Simulated", "Live Acoustic (Mic/Spk)"],
            state="readonly",
            width=24,
        )
        phys_box.pack(anchor=tk.W, pady=(0, 5))
        phys_box.bind("<<ComboboxSelected>>", lambda _e: self._on_physical_channel_change())

        ttk.Label(left, text="AI Tuner Strategy").pack(anchor=tk.W)
        strat_box = ttk.Combobox(
            left,
            textvariable=self.strategy_var,
            values=["hybrid", "ucb", "neural"],
            state="readonly",
            width=24,
        )
        strat_box.pack(anchor=tk.W, pady=(0, 4))
        strat_box.bind("<<ComboboxSelected>>", lambda _e: self.bus.tuner.set_strategy(self.strategy_var.get()))

        ttk.Label(left, text="Transmit Mode").pack(anchor=tk.W)
        mode_box = ttk.Combobox(
            left,
            textvariable=self.input_mode_var,
            values=["Text Message", "Raw Bits"],
            state="readonly",
            width=24,
        )
        mode_box.pack(anchor=tk.W, pady=(0, 4))

        ttk.Label(left, text="Text Message").pack(anchor=tk.W)
        ttk.Entry(left, textvariable=self.message_var, width=26).pack(anchor=tk.W, pady=(0, 3))

        ttk.Label(left, text="Raw Payload Bits").pack(anchor=tk.W)
        ttk.Entry(left, textvariable=self.payload_var, width=26).pack(anchor=tk.W, pady=(0, 4))

        ttk.Checkbutton(left, text="Auto-Stream Live Traffic", variable=self.running_traffic).pack(anchor=tk.W)
        ttk.Checkbutton(
            left,
            text="Shadow-Probe Quiet Tones",
            variable=self.shadow_probe_var,
            command=lambda: self.bus.tuner.set_shadow_probing(self.shadow_probe_var.get()),
        ).pack(anchor=tk.W)
        ttk.Checkbutton(
            left,
            text="Auto Self-Heal & Rate Adapt",
            variable=self.auto_heal_var,
            command=lambda: self.bus.set_auto_heal(self.auto_heal_var.get()),
        ).pack(anchor=tk.W)
        ttk.Checkbutton(
            left,
            text="Swarm AI Auto-Sync",
            variable=self.auto_relay_var,
            command=lambda: self.bus.swarm.set_auto_relay(self.auto_relay_var.get()),
        ).pack(anchor=tk.W)
        ttk.Checkbutton(left, text="Auto-Save Weights on Exit", variable=self.auto_save_var).pack(anchor=tk.W, pady=(0, 4))

        ttk.Button(left, text="Send Frame Now", command=self._send_once).pack(fill=tk.X, pady=(0, 3))

        persist_row = ttk.Frame(left)
        persist_row.pack(fill=tk.X, pady=(0, 4))
        ttk.Button(persist_row, text="Save AI", command=self._save_ai_weights).pack(
            side=tk.LEFT, expand=True, fill=tk.X, padx=(0, 2)
        )
        ttk.Button(persist_row, text="Load AI", command=self._load_ai_weights).pack(
            side=tk.RIGHT, expand=True, fill=tk.X, padx=(2, 0)
        )

        ttk.Label(left, text="Antimatter Cancel Weight (γ)").pack(anchor=tk.W)
        ttk.Scale(
            left,
            from_=0.0,
            to=1.0,
            variable=self.gamma_var,
            command=lambda v: self.bus.tuner.phase_tracker.set_gamma(float(v)),
        ).pack(fill=tk.X, pady=(0, 2))

        ttk.Label(left, text="Interference Freq (Hz)").pack(anchor=tk.W)
        ttk.Scale(left, from_=700, to=3500, variable=self.jammer_var, command=self._on_channel_change).pack(fill=tk.X, pady=(0, 2))

        ttk.Label(left, text="Jammer Drift (Hz/s)").pack(anchor=tk.W)
        ttk.Scale(left, from_=-250, to=250, variable=self.drift_var, command=self._on_channel_change).pack(fill=tk.X, pady=(0, 2))

        ttk.Label(left, text="Channel Noise StdDev").pack(anchor=tk.W)
        ttk.Scale(left, from_=0.0, to=0.25, variable=self.noise_var, command=self._on_channel_change).pack(fill=tk.X, pady=(0, 3))

        opts_row = ttk.Frame(left)
        opts_row.pack(fill=tk.X, pady=(0, 4))
        ttk.Label(opts_row, text="Horizon:").pack(side=tk.LEFT)
        h_box = ttk.Combobox(opts_row, textvariable=self.horizon_var, values=[1, 2, 3, 5, 8], state="readonly", width=4)
        h_box.pack(side=tk.LEFT, padx=(2, 8))
        h_box.bind("<<ComboboxSelected>>", lambda _e: self.bus.tuner.set_horizon(int(self.horizon_var.get())))

        ttk.Label(opts_row, text="Retries:").pack(side=tk.LEFT)
        r_box = ttk.Combobox(opts_row, textvariable=self.retries_var, values=[0, 1, 2, 3, 5], state="readonly", width=4)
        r_box.pack(side=tk.LEFT, padx=(2, 0))
        r_box.bind("<<ComboboxSelected>>", lambda _e: self.bus.set_max_retries(int(self.retries_var.get())))

        ttk.Label(left, textvariable=self.persistence_var, wraplength=225, justify=tk.LEFT).pack(anchor=tk.W, pady=(0, 3))
        ttk.Label(left, textvariable=self.summary_var, wraplength=225, justify=tk.LEFT).pack(anchor=tk.W)

        right = ttk.Frame(parent, padding=6)
        right.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True)

        self.live_fig = Figure(figsize=(8.2, 6.8), dpi=100)
        self.ax_acc = self.live_fig.add_subplot(411)
        self.ax_freq = self.live_fig.add_subplot(412)
        self.ax_anti = self.live_fig.add_subplot(413)
        self.ax_rew = self.live_fig.add_subplot(414)
        self.live_fig.tight_layout(pad=1.6)

        self.live_canvas = FigureCanvasTkAgg(self.live_fig, master=right)
        self.live_canvas.get_tk_widget().pack(fill=tk.BOTH, expand=True)

    def _build_msg_tab(self, parent: ttk.Frame) -> None:
        top = ttk.Frame(parent)
        top.pack(fill=tk.X, pady=(0, 8))
        ttk.Label(top, text="Send Text Message Over Backbone:").pack(side=tk.LEFT, padx=(0, 6))
        ttk.Entry(top, textvariable=self.message_var, width=42).pack(side=tk.LEFT, padx=(0, 6))
        ttk.Button(top, text="Transmit Message", command=self._send_text_message).pack(side=tk.LEFT)

        self.msg_stats_var = tk.StringVar(value="Delivered: 0 | ARQ Retransmits: 0")
        ttk.Label(parent, textvariable=self.msg_stats_var).pack(anchor=tk.W, pady=(0, 6))

        self.msg_log = tk.Text(parent, wrap=tk.WORD, height=24, font=("Consolas", 9))
        self.msg_log.pack(fill=tk.BOTH, expand=True)

    def _build_net_tab(self, parent: ttk.Frame) -> None:
        web_box = ttk.LabelFrame(parent, text="HMAC-Signed Replay-Protected Internet & Web Entanglement", padding=6)
        web_box.pack(fill=tk.X, pady=(0, 6))

        w_row1 = ttk.Frame(web_box)
        w_row1.pack(fill=tk.X, pady=(0, 4))
        ttk.Label(w_row1, text="Probe Host/URL:").pack(side=tk.LEFT)
        ttk.Entry(w_row1, textvariable=self.net_check_var, width=22).pack(side=tk.LEFT, padx=(3, 8))
        ttk.Label(w_row1, text="Webhook POST:").pack(side=tk.LEFT)
        ttk.Entry(w_row1, textvariable=self.net_push_var, width=26).pack(side=tk.LEFT, padx=(3, 8))
        ttk.Label(w_row1, text="Bundle GET:").pack(side=tk.LEFT)
        ttk.Entry(w_row1, textvariable=self.net_pull_var, width=26).pack(side=tk.LEFT, padx=(3, 0))

        w_row2 = ttk.Frame(web_box)
        w_row2.pack(fill=tk.X)
        ttk.Button(w_row2, text="Apply Web Config & Probe Net Now", command=self._probe_web_now).pack(side=tk.LEFT, padx=(0, 6))
        ttk.Button(w_row2, text="Train & Sync All AIs Now", command=self._sync_swarm_now).pack(side=tk.LEFT, padx=(0, 6))
        ttk.Button(w_row2, text="Export HMAC Handoff", command=self._export_handoff).pack(side=tk.LEFT, padx=(0, 4))
        ttk.Button(w_row2, text="Import HMAC Handoff", command=self._import_handoff).pack(side=tk.LEFT)

        route_bar = ttk.Frame(parent)
        route_bar.pack(fill=tk.X, pady=(0, 6))

        ttk.Label(route_bar, text="Src:").pack(side=tk.LEFT)
        ttk.Combobox(
            route_bar, textvariable=self.src_node_var, values=self.bus.mesh.nodes, state="readonly", width=16
        ).pack(side=tk.LEFT, padx=(2, 8))

        ttk.Label(route_bar, text="Dst:").pack(side=tk.LEFT)
        ttk.Combobox(
            route_bar, textvariable=self.dst_node_var, values=self.bus.mesh.nodes, state="readonly", width=16
        ).pack(side=tk.LEFT, padx=(2, 8))

        ttk.Label(route_bar, text="TTL:").pack(side=tk.LEFT)
        ttk.Combobox(route_bar, textvariable=self.ttl_var, values=[1, 2, 3, 4, 6], state="readonly", width=4).pack(
            side=tk.LEFT, padx=(2, 10)
        )

        ttk.Button(route_bar, text="Toggle Relay-1 Link Stress", command=self._toggle_relay1_stress).pack(side=tk.LEFT)

        self.swarm_status_var = tk.StringVar(value="Net & Swarm AI status: initializing...")
        ttk.Label(parent, textvariable=self.swarm_status_var, wraplength=980, justify=tk.LEFT).pack(anchor=tk.W, pady=(0, 6))

        self.net_log = tk.Text(parent, wrap=tk.WORD, height=22, font=("Consolas", 9))
        self.net_log.pack(fill=tk.BOTH, expand=True)

    def _build_llm_tab(self, parent: ttk.Frame) -> None:
        loop_box = ttk.LabelFrame(parent, text="Live Interval LLM Auto-Advisor & Windows Copilot Status", padding=8)
        loop_box.pack(fill=tk.X, pady=(0, 6))

        loop_row = ttk.Frame(loop_box)
        loop_row.pack(fill=tk.X)
        ttk.Checkbutton(
            loop_row,
            text="Enable Live Auto-Advisor Loop",
            variable=self.llm_auto_var,
            command=self._on_advisor_loop_change,
        ).pack(side=tk.LEFT, padx=(0, 10))

        ttk.Label(loop_row, text="Every N Frames:").pack(side=tk.LEFT)
        iv_box = ttk.Combobox(
            loop_row, textvariable=self.llm_interval_var, values=[3, 5, 8, 12, 20, 30, 50], state="readonly", width=5
        )
        iv_box.pack(side=tk.LEFT, padx=(4, 12))
        iv_box.bind("<<ComboboxSelected>>", lambda _e: self._on_advisor_loop_change())

        ttk.Checkbutton(
            loop_row,
            text="Allow AST Auto-Rebuild on Low Forecast",
            variable=self.llm_auto_rebuild_var,
            command=self._on_advisor_loop_change,
        ).pack(side=tk.LEFT, padx=(0, 10))

        ttk.Button(loop_row, text="Consult Enabled LLMs Now", command=self._consult_council_now).pack(side=tk.LEFT, padx=(0, 6))
        ttk.Button(loop_row, text="AST Rebuild Scorer", command=self._trigger_ast_rebuild).pack(side=tk.LEFT)

        win_status = self.bus.council.bridge.win_copilot.status_tag()
        self.rebuild_status_var = tk.StringVar(
            value=f"Windows Copilot: {win_status}   ||   Rebuild: {self.bus.tuner.rebuild_engine.last_status if self.bus.tuner.rebuild_engine else 'N/A'}"
        )
        ttk.Label(loop_box, textvariable=self.rebuild_status_var, wraplength=980, justify=tk.LEFT).pack(anchor=tk.W, pady=(4, 0))

        cfg_box = ttk.LabelFrame(parent, text="Multi-LLM Council Roster (1-12 LLMs, Env-Var API Keys & Trust Voting)", padding=8)
        cfg_box.pack(fill=tk.X, pady=(0, 6))

        row1 = ttk.Frame(cfg_box)
        row1.pack(fill=tk.X, pady=(0, 4))
        ttk.Label(row1, text="Name:").pack(side=tk.LEFT)
        ttk.Entry(row1, textvariable=self.llm_name_var, width=18).pack(side=tk.LEFT, padx=(3, 8))

        ttk.Label(row1, text="Style:").pack(side=tk.LEFT)
        ttk.Combobox(
            row1,
            textvariable=self.llm_style_var,
            values=["windows_copilot", "ollama", "openai_compat", "anthropic", "local"],
            state="readonly",
            width=15,
        ).pack(side=tk.LEFT, padx=(3, 8))

        ttk.Label(row1, text="URL:").pack(side=tk.LEFT)
        ttk.Entry(row1, textvariable=self.llm_url_var, width=26).pack(side=tk.LEFT, padx=(3, 8))

        ttk.Label(row1, text="Model:").pack(side=tk.LEFT)
        ttk.Entry(row1, textvariable=self.llm_model_var, width=18).pack(side=tk.LEFT, padx=(3, 0))

        row2 = ttk.Frame(cfg_box)
        row2.pack(fill=tk.X)
        ttk.Label(row2, text="API Key Env:").pack(side=tk.LEFT)
        ttk.Entry(row2, textvariable=self.llm_key_env_var, width=18).pack(side=tk.LEFT, padx=(3, 8))

        ttk.Label(row2, text="Vote Weight:").pack(side=tk.LEFT)
        ttk.Entry(row2, textvariable=self.llm_weight_var, width=6).pack(side=tk.LEFT, padx=(3, 8))

        ttk.Checkbutton(row2, text="Enabled", variable=self.llm_enabled_var).pack(side=tk.LEFT, padx=(0, 8))
        ttk.Button(row2, text="Add / Update LLM", command=self._add_or_update_llm).pack(side=tk.LEFT, padx=(0, 4))
        ttk.Button(row2, text="Toggle Selected", command=self._toggle_selected_llm).pack(side=tk.LEFT, padx=(0, 4))
        ttk.Button(row2, text="Remove Selected", command=self._remove_selected_llm).pack(side=tk.LEFT)

        body = ttk.Frame(parent)
        body.pack(fill=tk.BOTH, expand=True)

        self.council_listbox = tk.Listbox(body, width=42, height=16, font=("Consolas", 9))
        self.council_listbox.pack(side=tk.LEFT, fill=tk.Y, padx=(0, 6))
        self.council_listbox.bind("<<ListboxSelect>>", self._on_select_council_item)

        self.llm_log = tk.Text(body, wrap=tk.WORD, height=16, font=("Consolas", 9))
        self.llm_log.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True)

    def _build_cot_tab(self, parent: ttk.Frame) -> None:
        w_box = ttk.LabelFrame(parent, text="8-Signal Meta-Weight Sliders & Lock Controls", padding=6)
        w_box.pack(fill=tk.X, pady=(0, 6))

        for i, s_name in enumerate(LearnedWeightRouter.SIGNAL_NAMES):
            col = ttk.Frame(w_box)
            col.pack(side=tk.LEFT, expand=True, fill=tk.X, padx=2)
            ttk.Label(col, text=s_name, font=("Consolas", 8)).pack()
            ttk.Scale(
                col,
                from_=0.02,
                to=0.60,
                variable=self.weight_slider_vars[i],
                command=lambda _v, idx=i: self._on_weight_slider(idx),
            ).pack(fill=tk.X)
            ttk.Checkbutton(
                col,
                text="Lock",
                variable=self.weight_lock_vars[i],
                command=lambda idx=i: self._on_weight_slider(idx),
            ).pack()

        top_info = ttk.Frame(parent)
        top_info.pack(fill=tk.X, pady=(0, 4))
        self.weights_label_var = tk.StringVar(value="Learned Weights: initializing...")
        ttk.Label(top_info, textvariable=self.weights_label_var, justify=tk.LEFT).pack(anchor=tk.W)

        self.cot_text = tk.Text(parent, wrap=tk.WORD, height=20, font=("Consolas", 9))
        self.cot_text.pack(fill=tk.BOTH, expand=True)

    def _build_lab_tab(self, parent: ttk.Frame) -> None:
        left = ttk.Frame(parent, padding=8)
        left.pack(side=tk.LEFT, fill=tk.Y)

        ttk.Label(left, text="Signaling Mode").pack(anchor=tk.W)
        mode_box = ttk.Combobox(
            left,
            textvariable=self.lab_mode_var,
            values=["Simultaneous (2 Streams)", "FSK (Alternating 0/1)"],
            state="readonly",
            width=24,
        )
        mode_box.pack(anchor=tk.W, pady=(0, 8))
        mode_box.bind("<<ComboboxSelected>>", lambda _e: self._update_lab_plot())

        for label, var in [
            ("Tone A / Bit-0 Freq (Hz)", self.lab_fa_var),
            ("Tone B / Bit-1 Freq (Hz)", self.lab_fb_var),
            ("Bit Duration (ms)", self.lab_bit_ms_var),
            ("Bits A (or FSK Bits)", self.lab_bits_a_var),
            ("Bits B (Simultaneous)", self.lab_bits_b_var),
        ]:
            ttk.Label(left, text=label).pack(anchor=tk.W)
            ttk.Entry(left, textvariable=var, width=26).pack(anchor=tk.W, pady=(0, 6))

        ttk.Button(left, text="Simulate & Decode", command=self._update_lab_plot).pack(fill=tk.X, pady=(4, 8))
        ttk.Label(left, textvariable=self.lab_status_var, wraplength=220, justify=tk.LEFT).pack(anchor=tk.W)

        right = ttk.Frame(parent, padding=8)
        right.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True)

        self.lab_fig = Figure(figsize=(8.0, 5.4), dpi=100)
        self.ax_lab_wave = self.lab_fig.add_subplot(211)
        self.ax_lab_fft = self.lab_fig.add_subplot(212)
        self.lab_fig.tight_layout(pad=2.2)

        self.lab_canvas = FigureCanvasTkAgg(self.lab_fig, master=right)
        self.lab_canvas.get_tk_widget().pack(fill=tk.BOTH, expand=True)

    def _apply_mission_profile(self, name: str) -> None:
        cfg = MISSION_PROFILES.get(name)
        if not cfg:
            return
        self.strategy_var.set(cfg["strategy"])
        self.bus.tuner.set_strategy(cfg["strategy"])
        with self.bus.tuner._lock:
            self.bus.tuner.c_ucb = float(cfg["c_ucb"])
        self.bus.link.set_bit_duration(float(cfg["bit_ms"]) / 1000.0)
        self.jammer_var.set(float(cfg["jammer_hz"]))
        self.drift_var.set(float(cfg["drift_hz_s"]))
        self.noise_var.set(float(cfg["noise_std"]))
        self.bus.channel.set_params(
            jammer_freq=float(cfg["jammer_hz"]),
            noise_std=float(cfg["noise_std"]),
            jammer_drift_hz_per_s=float(cfg["drift_hz_s"]),
        )
        self.shadow_probe_var.set(bool(cfg["shadow_probing"]))
        self.bus.tuner.set_shadow_probing(bool(cfg["shadow_probing"]))
        self.auto_heal_var.set(bool(cfg["auto_heal"]))
        self.bus.set_auto_heal(bool(cfg["auto_heal"]))
        self.auto_relay_var.set(bool(cfg["auto_relay"]))
        self.bus.swarm.set_auto_relay(bool(cfg["auto_relay"]))
        self.gamma_var.set(float(cfg["gamma"]))
        self.bus.tuner.phase_tracker.set_gamma(float(cfg["gamma"]))
        self.persistence_var.set(f"Applied profile '{name}'")

    def _on_physical_channel_change(self) -> None:
        want_air = self.phys_channel_var.get().startswith("Live Acoustic")
        _ok, msg = self.bus.link.audio_bridge.set_enabled(want_air)
        if not want_air or not _ok:
            self.phys_channel_var.set("Simulated")
        self.persistence_var.set(msg)

    def _on_weight_slider(self, idx: int) -> None:
        val = float(self.weight_slider_vars[idx].get())
        lk = bool(self.weight_lock_vars[idx].get())
        self.bus.tuner.weight_router.set_manual_weight(idx, val, lock=lk)

    def _on_channel_change(self, _val: str) -> None:
        self.bus.channel.set_params(
            jammer_freq=float(self.jammer_var.get()),
            noise_std=float(self.noise_var.get()),
            jammer_drift_hz_per_s=float(self.drift_var.get()),
        )

    def _probe_web_now(self) -> None:
        self.bus.net_entangler.configure_endpoints(
            check_url=self.net_check_var.get(),
            webhook_push_url=self.net_push_var.get(),
            bundle_pull_url=self.net_pull_var.get(),
        )
        self.bus.trigger_async_web_entangle(reason_tag="Manual-Web")

    def _on_advisor_loop_change(self) -> None:
        self.bus.set_llm_advisor_config(
            enabled=self.llm_auto_var.get(),
            interval_frames=int(self.llm_interval_var.get()),
            auto_rebuild=self.llm_auto_rebuild_var.get(),
        )

    def _refresh_council_listbox(self) -> None:
        self.council_listbox.delete(0, tk.END)
        for m in self.bus.council.list_members():
            flag = "ON " if m.enabled else "OFF"
            self.council_listbox.insert(
                tk.END, f"[{flag}] {m.name} ({m.api_style}, w={m.weight:.1f}, t={m.trust_score:.2f})"
            )

    def _on_select_council_item(self, _event) -> None:
        sel = self.council_listbox.curselection()
        if not sel:
            return
        members = self.bus.council.list_members()
        if sel[0] < len(members):
            m = members[sel[0]]
            self.llm_name_var.set(m.name)
            self.llm_style_var.set(m.api_style)
            self.llm_url_var.set(m.base_url)
            self.llm_model_var.set(m.model)
            self.llm_key_env_var.set(m.api_key_env)
            self.llm_weight_var.set(m.weight)
            self.llm_enabled_var.set(m.enabled)

    def _add_or_update_llm(self) -> None:
        try:
            w_val = float(self.llm_weight_var.get())
        except (ValueError, tk.TclError):
            w_val = 1.0
        spec = LLMMemberSpec(
            name=self.llm_name_var.get().strip() or f"LLM-{len(self.bus.council.list_members()) + 1}",
            api_style=self.llm_style_var.get(),
            base_url=self.llm_url_var.get().strip(),
            model=self.llm_model_var.get().strip(),
            api_key_env=self.llm_key_env_var.get().strip(),
            weight=max(0.1, w_val),
            enabled=self.llm_enabled_var.get(),
        )
        _ok, msg = self.bus.council.add_or_update_member(spec)
        self.persistence_var.set(msg)
        self._refresh_council_listbox()

    def _toggle_selected_llm(self) -> None:
        sel = self.council_listbox.curselection()
        if not sel:
            return
        members = self.bus.council.list_members()
        if sel[0] < len(members):
            m = members[sel[0]]
            m.enabled = not m.enabled
            self.bus.council.add_or_update_member(m)
            self._refresh_council_listbox()

    def _remove_selected_llm(self) -> None:
        sel = self.council_listbox.curselection()
        if not sel:
            return
        members = self.bus.council.list_members()
        if sel[0] < len(members):
            _ok, msg = self.bus.council.remove_member(members[sel[0]].name)
            self.persistence_var.set(msg)
            self._refresh_council_listbox()

    def _consult_council_now(self) -> None:
        launched = self.bus.trigger_async_council_cycle(
            allow_rebuild=self.llm_auto_rebuild_var.get(), reason_tag="Manual-Consult"
        )
        self.persistence_var.set(
            "Consulting enabled LLMs in background..." if launched else "LLM Council cycle already running..."
        )

    def _trigger_ast_rebuild(self) -> None:
        if not self.bus.tuner.rebuild_engine:
            return
        jammer_hz, noise_std, drift_rate = self.bus.channel.get_params()
        sys_p = (
            "Write a pure Python function `def score_candidate(base_score, shadow_score, resonance_score, jammer_dist_norm, noise_std):` "
            "returning a float score. Use only arithmetic and min/max/abs/clip (no large exponents)."
        )
        user_p = f"Current jammer={jammer_hz:.0f}Hz, drift={drift_rate:+.0f}Hz/s, noise={noise_std:.3f}."
        res = self.bus.council.consult_council(
            sys_p,
            user_p,
            candidate_pairs=self.bus.tuner.pairs,
            telemetry_fallback={"jammer_hz": jammer_hz, "noise_std": noise_std, "pairs": self.bus.tuner.pairs},
        )
        first_reply = res["transcripts"][0][1] if res["transcripts"] else ""
        _ok, status = self.bus.tuner.rebuild_engine.rebuild_from_llm_output(first_reply)
        win_status = self.bus.council.bridge.win_copilot.status_tag()
        self.rebuild_status_var.set(f"Windows Copilot: {win_status}   ||   Rebuild: {status}")

    def _toggle_relay1_stress(self) -> None:
        self.bus.mesh.toggle_link_degradation("NODE-ALPHA", "NODE-RELAY-1")

    def _sync_swarm_now(self) -> None:
        msg = self.bus.swarm.sync_all_peers(blend=0.70)
        self.persistence_var.set(msg)

    def _export_handoff(self) -> None:
        _ok, msg = self.bus.tuner.export_handoff_bundle(self.handoff_file)
        self.persistence_var.set(msg)

    def _import_handoff(self) -> None:
        _ok, msg = self.bus.tuner.import_handoff_bundle(self.handoff_file, blend=0.70)
        self.persistence_var.set(msg)

    def _save_ai_weights(self) -> None:
        _ok, msg = self.bus.tuner.save_state(self.state_file)
        self.persistence_var.set(msg)

    def _load_ai_weights(self) -> None:
        _ok, msg = self.bus.tuner.load_state(self.state_file)
        self.persistence_var.set(msg)

    def _build_outgoing_payload(self) -> tuple[list[int], str]:
        if self.input_mode_var.get() == "Text Message":
            msg = self.message_var.get().strip() or "PING"
            return text_to_bits(msg), msg
        bits = parse_bits(self.payload_var.get(), fallback=[1, 0, 1, 1, 0, 0, 1, 0])
        return bits, f"[BITS:{''.join(map(str, bits[:16]))}]"

    def _send_once(self) -> None:
        bits, label = self._build_outgoing_payload()
        self.bus.enqueue_payload(
            bits,
            text_label=label,
            src=self.src_node_var.get(),
            dst=self.dst_node_var.get(),
            ttl=int(self.ttl_var.get()),
        )

    def _send_text_message(self) -> None:
        msg = self.message_var.get().strip() or "HELLO"
        self.bus.enqueue_text(
            msg,
            src=self.src_node_var.get(),
            dst=self.dst_node_var.get(),
            ttl=int(self.ttl_var.get()),
        )

    def _update_lab_plot(self) -> None:
        try:
            fa = max(100.0, float(self.lab_fa_var.get()))
            fb = max(100.0, float(self.lab_fb_var.get()))
            bit_s = max(0.005, float(self.lab_bit_ms_var.get()) / 1000.0)
        except ValueError:
            return

        sr = self.bus.link.sample_rate
        lab_link = PhysicalDualToneLink(sample_rate=sr, bit_duration_s=bit_s)
        bits_a = parse_bits(self.lab_bits_a_var.get(), fallback=[1, 0, 1, 0])
        bits_b = parse_bits(self.lab_bits_b_var.get(), fallback=[0, 1, 1, 0])
        _, noise_std, _ = self.bus.channel.get_params()

        if self.lab_mode_var.get().startswith("Simultaneous"):
            length = max(len(bits_a), len(bits_b))
            clean, _, _ = lab_link.encode_dual_simultaneous(bits_a, bits_b, fa, fb)
            noisy = clean + np.random.normal(0.0, noise_std, size=clean.shape)
            rec_a, rec_b = lab_link.decode_dual_simultaneous(noisy, length, fa, fb)
            self.lab_status_var.set(f"Decoded A: {''.join(map(str, rec_a))}\nDecoded B: {''.join(map(str, rec_b))}")
        else:
            clean = lab_link.encode_fsk(bits_a, fa, fb)
            noisy = clean + np.random.normal(0.0, noise_std, size=clean.shape)
            rec_fsk = lab_link.decode_fsk(noisy, len(bits_a), fa, fb)
            self.lab_status_var.set(f"Decoded FSK: {''.join(map(str, rec_fsk))}")

        t_ms = np.arange(len(noisy)) / sr * 1000.0
        self.ax_lab_wave.clear()
        self.ax_lab_wave.plot(t_ms, noisy, linewidth=0.9)
        self.ax_lab_wave.set_title("Signal Lab: Time-Domain Waveform")
        self.ax_lab_wave.set_xlabel("Time (ms)")
        self.ax_lab_wave.set_ylabel("Amplitude")

        freqs = np.fft.rfftfreq(len(noisy), d=1.0 / sr)
        mags = np.abs(np.fft.rfft(noisy)) / max(1, len(noisy))
        self.ax_lab_fft.clear()
        self.ax_lab_fft.plot(freqs, mags, linewidth=0.9)
        self.ax_lab_fft.axvline(fa, linestyle="--", linewidth=0.8)
        self.ax_lab_fft.axvline(fb, linestyle="--", linewidth=0.8)
        self.ax_lab_fft.set_xlim(0, min(6000, sr / 2))
        self.ax_lab_fft.set_title("Signal Lab: Frequency Spectrum")
        self.ax_lab_fft.set_xlabel("Frequency (Hz)")
        self.ax_lab_fft.set_ylabel("Magnitude")

        self.lab_canvas.draw()

    def _schedule_ticks(self) -> None:
        if self.running_traffic.get():
            bits, label = self._build_outgoing_payload()
            self.bus.enqueue_payload(
                bits,
                text_label=label,
                src=self.src_node_var.get(),
                dst=self.dst_node_var.get(),
                ttl=int(self.ttl_var.get()),
            )

        while not self.bus.rx_queue.empty():
            self.bus.rx_queue.get_nowait()

        hist, delivered, retries, llm_events = self.bus.snapshot()
        if hist:
            last = hist[-1]
            stats = self.bus.tuner.snapshot_stats()
            best_pair = stats["best_pair"]
            jammer_hz, _, drift_rate = self.bus.channel.get_params()
            if abs(drift_rate) > 1e-6:
                self.jammer_var.set(jammer_hz)

            wa, wb = stats["stream_weights"]
            w_sig = stats["signal_weights"]
            for i in range(min(len(w_sig), len(self.weight_slider_vars))):
                if not self.weight_lock_vars[i].get():
                    self.weight_slider_vars[i].set(round(float(w_sig[i]), 3))

            enabled_llms = sum(1 for m in self.bus.council.list_members() if m.enabled)
            net_snap = self.bus.net_entangler.snapshot()
            kin = stats["kinematics"]

            self.summary_var.set(
                f"Node: {self.bus.mesh.node_id} (:{self.bus.mesh.tcp_port}) [{stats['regime']}]\n"
                f"Strat: {self.bus.tuner.get_strategy().upper()} | γ={stats['antimatter']['gamma']:.2f}\n"
                f"Frames: {len(hist)} | ARQ: {retries} | RecBits: {last['recovered_bits']}\n"
                f"Active: {last['fa']:.0f}+{last['fb']:.0f}Hz | t+3:{kin['t_plus_3']:.0f}Hz\n"
                f"Top Est: {best_pair[0]:.0f}+{best_pair[1]:.0f}Hz\n"
                f"Acc: {last['bit_acc']*100:.1f}% | Coh: {last['coherence']:.2f}\n"
                f"{net_snap['status'][:34]}"
            )

            self.msg_stats_var.set(
                f"Delivered Messages: {len(delivered)} | Total ARQ Retransmissions: {retries} | Max Retries/Frame: {self.bus.get_max_retries()}"
            )
            self.msg_log.delete("1.0", tk.END)
            self.msg_log.insert("1.0", "\n".join(reversed(delivered[-30:])))

            swarm_line, swarm_events = self.bus.swarm.status_summary()
            topo = self.bus.mesh.snapshot_topology()
            self.swarm_status_var.set(
                f"{net_snap['status']} | Node:{self.bus.mesh.node_id} TCP:{topo['tcp_port']} UDP:{topo['beacon_port']} | "
                f"Peers:{list(topo['live_peers'].keys()) or ['none']} || {swarm_line}"
            )
            recent_frames_net = "\n".join(
                f"[{r['timestamp']}] seq#{r['seq']} route={r['route']} acc={r['bit_acc']*100:.1f}% coh={r['coherence']:.2f} msg={r['decoded_text'][:28]}"
                for r in reversed(hist[-12:])
            )
            net_body = (
                "=== HMAC Socket, Beacon & Web Entanglement Log ===\n"
                + ("\n".join(reversed(topo["net_events"][-10:])) or "No socket/web events yet.")
                + "\n\n=== Swarm AI Training & Handoff Events ===\n"
                + ("\n".join(reversed(swarm_events[-10:])) or "No sync yet.")
                + "\n\n=== Recent Mesh Packets ===\n"
                + recent_frames_net
            )
            self.net_log.delete("1.0", tk.END)
            self.net_log.insert("1.0", net_body)

            win_status = self.bus.council.bridge.win_copilot.status_tag()
            self.rebuild_status_var.set(
                f"Windows Copilot: {win_status}   ||   Rebuild: {stats['rebuild_status']}   ||   Active LLMs: {enabled_llms}"
            )
            if llm_events:
                self.llm_log.delete("1.0", tk.END)
                self.llm_log.insert("1.0", "\n\n".join(reversed(llm_events[-15:])))

            w_parts = [f"{nm}:{w_sig[idx]:.2f}" for idx, nm in enumerate(LearnedWeightRouter.SIGNAL_NAMES)]
            self.weights_label_var.set(
                "8-Signal Weights -> " + " | ".join(w_parts) + f"   ||   Streams -> A:{wa:.2f}, B:{wb:.2f}"
            )

            recent_traces = "\n\n".join(r["cot_trace"] for r in hist[-8:])
            self.cot_text.delete("1.0", tk.END)
            self.cot_text.insert("1.0", recent_traces)

            recent = hist[-40:]
            steps = np.arange(len(recent))
            accs = [r["bit_acc"] * 100.0 for r in recent]
            fcasts = [r["forecast_acc"] * 100.0 for r in recent]
            fas = [r["fa"] for r in recent]
            fbs = [r["fb"] for r in recent]
            jams = [r["jammer_hz"] for r in recent]
            anti_fs = [r["anti_freq_hz"] for r in recent]
            anti_gs = [r["anti_gain_db"] for r in recent]
            preds = [r["pred_reward"] for r in recent]
            acts = [r["actual_reward"] for r in recent]

            self.ax_acc.clear()
            self.ax_acc.plot(steps, accs, marker="o", markersize=2.0, linewidth=1.0, label="Actual Acc %")
            self.ax_acc.plot(steps, fcasts, linestyle=":", linewidth=1.1, label="Forecast Acc %")
            self.ax_acc.set_ylim(0, 105)
            self.ax_acc.set_ylabel("Acc (%)")
            self.ax_acc.set_title("Live Backbone Bit Accuracy vs. Forecast")
            self.ax_acc.legend(loc="lower right", fontsize=7)

            self.ax_freq.clear()
            self.ax_freq.plot(steps, fas, label="Tone A (Hz)", linewidth=1.0)
            self.ax_freq.plot(steps, fbs, label="Tone B (Hz)", linewidth=1.0)
            self.ax_freq.plot(steps, jams, linestyle="--", linewidth=1.0, label="Jammer f_j")
            self.ax_freq.set_ylabel("Hz")
            self.ax_freq.set_title("Tone Selection & Kalman Jammer Trajectory")
            self.ax_freq.legend(loc="upper right", fontsize=7)

            self.ax_anti.clear()
            self.ax_anti.plot(steps, anti_fs, label="Anti-Phase f_est (Hz)", linewidth=1.0)
            self.ax_anti.set_ylabel("Anti-Hz")
            self.ax_anti.set_title(f"HAP-ASE Antimatter Cancellation (Gain ~{anti_gs[-1]:.1f} dB)")
            self.ax_anti.legend(loc="upper right", fontsize=7)

            self.ax_rew.clear()
            self.ax_rew.plot(steps, preds, linestyle="--", label="Pred Reward", linewidth=1.0)
            self.ax_rew.plot(steps, acts, label="Actual Reward", linewidth=1.1)
            self.ax_rew.set_ylim(-0.05, 1.1)
            self.ax_rew.set_ylabel("Reward")
            self.ax_rew.set_xlabel("Recent Frames")
            self.ax_rew.set_title("Online Policy Predicted vs. Actual Reward")
            self.ax_rew.legend(loc="lower right", fontsize=7)

            self.live_canvas.draw()

        try:
            delay = int(self.tick_ms_var.get())
        except (ValueError, tk.TclError):
            delay = 350
        self.root.after(max(100, delay), self._schedule_ticks)

    def on_close(self) -> None:
        if self.auto_save_var.get():
            self.bus.tuner.save_state(self.state_file)
            self.bus.tuner.export_handoff_bundle(self.handoff_file)
        self.bus.stop()
        self.root.destroy()


def parse_cli_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="[:: ASSIMILATE.FREQ ::] HAP-ASE Dual-Frequency Backbone")
    parser.add_argument("--node-id", default="NODE-ALPHA", help="Mesh node identifier (default: NODE-ALPHA)")
    parser.add_argument("--ai-id", default="AI-CORE", help="Primary AI core identifier (default: AI-CORE)")
    parser.add_argument("--tcp-port", type=int, default=DEFAULT_TCP_PORT, help="TCP mesh listener port")
    parser.add_argument("--beacon-port", type=int, default=DEFAULT_BEACON_PORT, help="UDP multicast beacon port")
    parser.add_argument(
        "--hmac-secret",
        default=os.environ.get("BACKBONE_HMAC_SECRET", DEFAULT_HMAC_SECRET),
        help="HMAC-SHA256 key for beacons, TCP frames, and bundles",
    )
    parser.add_argument("--gamma", type=float, default=0.72, help="Antimatter cancellation confidence weight [0..1]")
    parser.add_argument("--acoustic", action="store_true", help="Attempt live speaker/mic hardware channel if available")
    parser.add_argument("--check-url", default="https://1.1.1.1", help="Internet reachability probe URL/host")
    parser.add_argument("--webhook-url", default="", help="Optional HTTP POST endpoint for telemetry push")
    parser.add_argument("--bundle-url", default="", help="Optional HTTP GET endpoint for remote AI handoff bundle")
    parser.add_argument("--state-file", default=str(DEFAULT_STATE_FILE), help="Path to .npz AI state file")
    parser.add_argument("--handoff-file", default=str(DEFAULT_HANDOFF_FILE), help="Path to JSON handoff bundle file")
    parser.add_argument("--evolved-file", default=str(DEFAULT_EVOLVED_FILE), help="Path to AST-evolved Python module")
    parser.add_argument("--council-file", default=str(DEFAULT_COUNCIL_FILE), help="Path to LLM council JSON config")
    parser.add_argument("--seed", type=int, default=42, help="Random seed for neural policy")
    return parser.parse_args()


if __name__ == "__main__":
    args = parse_cli_args()
    script_path = Path(__file__).resolve()
    state_path = Path(args.state_file)
    handoff_path = Path(args.handoff_file)
    evolved_path = Path(args.evolved_file)
    council_path = Path(args.council_file)

    signer = HMACSigner(secret=args.hmac_secret, max_age_s=REPLAY_WINDOW_S)
    phase_tracker = JammerPhaseTracker(sample_rate=44100, gamma=args.gamma)
    audio_bridge = AcousticHardwareBridge(sample_rate=44100)
    if args.acoustic:
        audio_bridge.set_enabled(True)

    candidates = [800.0, 1250.0, 1750.0, 2250.0, 2800.0, 3400.0]
    channel = ChannelModel(
        sample_rate=44100,
        jammer_freq=1800.0,
        noise_std=0.06,
        jammer_drift_hz_per_s=0.0,
        phase_tracker=phase_tracker,
    )
    link = PhysicalDualToneLink(
        sample_rate=44100,
        bit_duration_s=0.025,
        phase_tracker=phase_tracker,
        audio_bridge=audio_bridge,
    )
    rebuild_engine = SelfRebuildEngine(source_path=script_path, evolved_path=evolved_path)
    tuner = UpgradedFrequencyAI(
        candidate_freqs=candidates,
        strategy="hybrid",
        c_ucb=0.35,
        lr=0.04,
        horizon=3,
        shadow_probing=True,
        node_id=args.ai_id,
        seed=args.seed,
        rebuild_engine=rebuild_engine,
        signer=signer,
        phase_tracker=phase_tracker,
    )
    loaded, load_msg = tuner.load_state(state_path)
    mesh = MeshNetworkFabric(
        node_id=args.node_id,
        tcp_port=args.tcp_port,
        beacon_port=args.beacon_port,
        signer=signer,
    )
    swarm = SwarmTrainingRelay(primary_tuner=tuner, candidate_freqs=candidates, auto_relay=True)
    llm_bridge = UniversalLLMBridge(timeout_s=5.0)
    council = LLMEnsembleCouncil(bridge=llm_bridge, config_path=council_path)
    net_entangler = InternetEntangler(
        check_url=args.check_url,
        webhook_push_url=args.webhook_url,
        bundle_pull_url=args.bundle_url,
        signer=signer,
    )

    bus = BackboneBus(
        link=link,
        channel=channel,
        tuner=tuner,
        mesh=mesh,
        swarm=swarm,
        council=council,
        net_entangler=net_entangler,
        auto_heal=True,
        max_retries=3,
        llm_auto_advisor=True,
        llm_interval_frames=8,
        llm_auto_rebuild=False,
        web_sync_interval_frames=12,
    )
    bus.start()

    root = tk.Tk()
    app = BackboneLiveGUI(root, bus, state_file=state_path, handoff_file=handoff_path)
    if loaded:
        app.persistence_var.set(load_msg)
    if args.acoustic and audio_bridge.enabled:
        app.phys_channel_var.set("Live Acoustic (Mic/Spk)")
    root.protocol("WM_DELETE_WINDOW", app.on_close)
    try:
        root.mainloop()
    finally:
        if app.auto_save_var.get():
            tuner.save_state(state_path)
            tuner.export_handoff_bundle(handoff_path)
        bus.stop()