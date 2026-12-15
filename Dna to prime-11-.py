import importlib
import subprocess
import sys
import tkinter as tk
from tkinter import filedialog, messagebox, ttk


# ==============================================================================
# 0. DEPENDENCY AUTOLOADER (CHECKS & INSTALLS OPTIONAL HARDWARE/TELEMETRY LIBS)
# ==============================================================================


def autoload_dependencies() -> dict:
    """Checks core modules and auto-installs optional packages (pyserial, psutil)."""
    status = {"pyserial": False, "psutil": False}
    optional_packages = {
        "serial": ("pyserial", "pyserial"),
        "psutil": ("psutil", "psutil"),
    }

    missing = []
    for import_name, (pip_name, key) in optional_packages.items():
        try:
            importlib.import_module(import_name)
            status[key] = True
        except ImportError:
            missing.append((import_name, pip_name, key))

    if not missing:
        return status

    splash = tk.Tk()
    splash.title("DNA-Prime Autoloader")
    splash.geometry("420x130")
    splash.configure(bg="#0f172a")
    splash.resizable(False, False)

    lbl = tk.Label(
        splash,
        text="Checking & installing workbench libraries...",
        bg="#0f172a",
        fg="#38bdf8",
        font=("Segoe UI", 10, "bold"),
    )
    lbl.pack(pady=(22, 8))

    sub_lbl = tk.Label(
        splash,
        text="",
        bg="#0f172a",
        fg="#94a3b8",
        font=("Consolas", 9),
    )
    sub_lbl.pack()
    splash.update()

    for import_name, pip_name, key in missing:
        sub_lbl.config(text=f"Installing {pip_name} via pip...")
        splash.update()
        try:
            subprocess.check_call(
                [sys.executable, "-m", "pip", "install", "--quiet", pip_name],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                timeout=30,
            )
            importlib.invalidate_caches()
            importlib.import_module(import_name)
            status[key] = True
        except Exception:
            status[key] = False

    splash.destroy()
    return status


LIB_STATUS = autoload_dependencies()

from collections import Counter, deque
import csv
from datetime import datetime
import json
import math
import os
import queue
import random
import socket
import struct
import threading
import time
from typing import Any, Deque, Dict, List, Optional, Tuple

try:
    import psutil  # type: ignore
except ImportError:
    psutil = None

try:
    import serial  # type: ignore
except ImportError:
    serial = None


# ==============================================================================
# 1. DNA-PRIME CODON ENGINE + FAST STRAND CACHE & SMALL-PRIME PRE-FILTER
# ==============================================================================

BASES = ("A", "C", "G", "T")
CODONS = tuple(a + b + c for a in BASES for b in BASES for c in BASES)
COMPLEMENT_MAP = {"A": "T", "T": "A", "C": "G", "G": "C"}
DIBIT_TO_BASE = {"00": "A", "01": "C", "10": "G", "11": "T"}
MODULUS = 1_000_000_007
SMALL_PRIME_WHEEL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def _generate_first_n_primes(n: int) -> Tuple[int, ...]:
    primes: List[int] = list()
    candidate = 2
    while len(primes) < n:
        if all(candidate % p != 0 for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1
    return tuple(primes)


PRIMES_64 = _generate_first_n_primes(64)
CODON_TO_PRIME: Dict[str, int] = dict(zip(CODONS, PRIMES_64))
PRIME_TO_CODON: Dict[int, str] = dict(zip(PRIMES_64, CODONS))
COMPLEMENT_PAIR_SUMS = {PRIMES_64[i] + PRIMES_64[63 - i] for i in range(64)}


class StrandPrimeShortcutCache:
    """Memoizes codon/strand prime tuples, modular signatures & wheel checks."""

    def __init__(self, max_entries: int = 4096):
        self.max_entries = max_entries
        self._cache: Dict[str, Tuple[List[int], int, int]] = {}
        self._wheel_cache: Dict[int, Tuple[bool, Optional[int]]] = {}
        self.hits: int = 0
        self.misses: int = 0

    def get_strand_primes_and_sig(
        self, seq: str, codons_fn, mod: int = MODULUS
    ) -> Tuple[List[int], int, bool]:
        cached = self._cache.get(seq)
        if cached is not None:
            self.hits += 1
            primes, mod_sig, _ = cached
            return list(primes), mod_sig, True

        self.misses += 1
        primes = [CODON_TO_PRIME[c] for c in codons_fn()]
        acc = 1
        for p in primes:
            try:
                acc = (acc * p) % mod
            except Exception:
                acc = 0
                break
        if len(self._cache) >= self.max_entries:
            # Evict oldest 25% entries cleanly
            for k in list(self._cache.keys())[: self.max_entries // 4]:
                del self._cache[k]
        self._cache[seq] = (tuple(primes), acc, len(primes))
        return primes, acc, False

    def wheel_check(self, n: int) -> Tuple[bool, Optional[int]]:
        """Fast small-prime pre-filter: returns (passes_filter, small_factor_if_composite)."""
        val = abs(int(n))
        if val in self._wheel_cache:
            return self._wheel_cache[val]
        if val < 2:
            res = (False, None)
        else:
            for sp in SMALL_PRIME_WHEEL:
                if val == sp:
                    res = (True, None)
                    break
                if val % sp == 0:
                    res = (False, sp)
                    break
            else:
                res = (True, None)
        if len(self._wheel_cache) >= self.max_entries:
            for k in list(self._wheel_cache.keys())[: self.max_entries // 4]:
                del self._wheel_cache[k]
        self._wheel_cache[val] = res
        return res

    @property
    def hit_rate(self) -> float:
        total = self.hits + self.misses
        return (self.hits / total) if total > 0 else 0.0

    def clear(self):
        self._cache.clear()
        self._wheel_cache.clear()
        self.hits = 0
        self.misses = 0


STRAND_SHORTCUT_CACHE = StrandPrimeShortcutCache(max_entries=4096)


class DNAPrimeStrand:
    """Models live data as a bounded-length DNA sequence mapped to prime factors."""

    MAX_CODONS = 12

    def __init__(self, dna_seq: str):
        cleaned = "".join(c for c in dna_seq.upper() if c in BASES)
        if not cleaned:
            cleaned = "AAA"
        cleaned = cleaned[: self.MAX_CODONS * 3]
        pad = (3 - len(cleaned) % 3) % 3
        self.seq: str = cleaned + ("A" * pad)

    @classmethod
    def from_int(cls, value: int) -> "DNAPrimeStrand":
        val = abs(int(value))
        bits = bin(val)[2:]
        if len(bits) % 2 != 0:
            bits = "0" + bits
        dna = "".join(
            DIBIT_TO_BASE[bits[i : i + 2]] for i in range(0, len(bits), 2)
        )
        return cls(dna)

    @classmethod
    def from_bytes(cls, raw: bytes) -> "DNAPrimeStrand":
        if not raw:
            return cls("AAA")
        bounded_raw = raw[:9]
        chars: List[str] = list()
        for byte in bounded_raw:
            chars.append(DIBIT_TO_BASE[f"{(byte >> 6) & 0b11:02b}"])
            chars.append(DIBIT_TO_BASE[f"{(byte >> 4) & 0b11:02b}"])
            chars.append(DIBIT_TO_BASE[f"{(byte >> 2) & 0b11:02b}"])
            chars.append(DIBIT_TO_BASE[f"{byte & 0b11:02b}"])
        return cls("".join(chars))

    def codons(self) -> List[str]:
        return [self.seq[i : i + 3] for i in range(0, len(self.seq), 3)]

    def to_primes(self) -> List[int]:
        primes, _, _ = STRAND_SHORTCUT_CACHE.get_strand_primes_and_sig(
            self.seq, self.codons, MODULUS
        )
        return primes

    def modular_signature(self, mod: int = MODULUS) -> int:
        if mod == MODULUS:
            _, sig, _ = STRAND_SHORTCUT_CACHE.get_strand_primes_and_sig(
                self.seq, self.codons, mod
            )
            return sig
        acc = 1
        for p in self.to_primes():
            try:
                acc = (acc * p) % mod
            except Exception:
                return 0
        return acc

    def modular_inverse_signature(self, mod: int = MODULUS) -> int:
        sig = self.modular_signature(mod)
        if sig == 0:
            return 0
        return pow(sig, mod - 2, mod)

    def complement(self) -> "DNAPrimeStrand":
        return DNAPrimeStrand("".join(COMPLEMENT_MAP[b] for b in self.seq))

    def reverse_complement(self) -> "DNAPrimeStrand":
        return DNAPrimeStrand(
            "".join(COMPLEMENT_MAP[b] for b in reversed(self.seq))
        )

    def verify_dual_strand(
        self, comp_strand: "DNAPrimeStrand"
    ) -> Tuple[bool, str, List[int]]:
        if len(self.seq) != len(comp_strand.seq):
            return False, "Length Mismatch", list()
        p_primary = self.to_primes()
        p_comp = comp_strand.to_primes()
        bad_indices: List[int] = list()
        for idx, (p1, p2) in enumerate(zip(p_primary, p_comp)):
            c1 = self.seq[idx * 3 : idx * 3 + 3]
            c2 = comp_strand.seq[idx * 3 : idx * 3 + 3]
            expected_c2 = "".join(COMPLEMENT_MAP[b] for b in c1)
            if c2 != expected_c2 or (p1 + p2) not in COMPLEMENT_PAIR_SUMS:
                bad_indices.append(idx)
        if bad_indices:
            return False, f"Corrupt @{bad_indices}", bad_indices
        return True, "VERIFIED", list()

    def mutate(self, rate: float = 0.20) -> "DNAPrimeStrand":
        chars = list(self.seq)
        for i in range(len(chars)):
            if random.random() < rate:
                choices = [b for b in BASES if b != chars[i]]
                chars[i] = random.choice(choices)
        return DNAPrimeStrand("".join(chars))

    def crossover(self, other: "DNAPrimeStrand") -> "DNAPrimeStrand":
        cut = min(len(self.seq), len(other.seq)) // 2
        return DNAPrimeStrand(self.seq[:cut] + other.seq[cut:])

    def hamming_drift(self, other: "DNAPrimeStrand") -> float:
        limit = min(len(self.seq), len(other.seq))
        if limit == 0:
            return 0.0
        diffs = sum(
            1 for a, b in zip(self.seq[:limit], other.seq[:limit]) if a != b
        )
        return diffs / limit


# ==============================================================================
# 1B. PID/PORT PRIME DECODER + SHORTCUT FILTER & COGNITIVE SUBSYSTEMS
# ==============================================================================


class PrimeSequenceDecoder:
    """Decodes real PID + Port streams through DNA codons, exact prime GCDs, CRT residues & CoT."""

    CRT_MODULI = (3, 5, 7, 11, 13)

    def __init__(
        self,
        primes_64: Tuple[int, ...] = PRIMES_64,
        codon_to_prime: Dict[str, int] = CODON_TO_PRIME,
        dibit_map: Dict[str, str] = DIBIT_TO_BASE,
    ):
        self.primes_64 = primes_64
        self.codon_to_prime = codon_to_prime
        self.dibit_map = dibit_map
        self.prev_product: int = 1
        self.prev_primes: List[int] = []
        self.prev_energy: float = 0.0
        self.prev_residues: Tuple[int, ...] = tuple(
            0 for _ in self.CRT_MODULI
        )

    def _idx_to_codon(self, idx6: int) -> str:
        val = idx6 & 0x3F
        bits = f"{val:06b}"
        return "".join(
            self.dibit_map[bits[i : i + 2]] for i in range(0, 6, 2)
        )

    def decode_event(
        self,
        pid: int,
        direction: str,
        lport: int,
        rport: int,
        nbytes: int,
        dt_ms: float,
    ) -> Dict[str, Any]:
        dir_bit = 1 if direction.upper() == "OUT" else 0
        dt_clamped = max(0, min(63, int(dt_ms)))

        c_pid = self._idx_to_codon((pid ^ (dir_bit << 5)) & 0x3F)
        c_port = self._idx_to_codon(((lport ^ rport) + dir_bit) & 0x3F)
        c_flow = self._idx_to_codon(((nbytes >> 2) ^ dt_clamped) & 0x3F)
        dna_seq = c_pid + c_port + c_flow
        codons = [c_pid, c_port, c_flow]
        strand_primes = [self.codon_to_prime[c] for c in codons]

        exact_prod = math.prod(strand_primes)
        shared_gcd = (
            math.gcd(self.prev_product, exact_prod)
            if self.prev_product > 1
            else 1
        )
        retained_primes = [p for p in strand_primes if shared_gcd % p == 0]
        emergent_primes = [p for p in strand_primes if shared_gcd % p != 0]

        # Small-prime wheel shortcut check on composite port/byte signal
        composite_val = (
            (max(1, pid) << 16)
            ^ ((lport & 0xFFFF) << 8)
            ^ (rport & 0xFF)
            ^ max(0, nbytes)
        )
        wheel_pass, wheel_factor = STRAND_SHORTCUT_CACHE.wheel_check(
            composite_val
        )
        shortcut_tag = (
            "WHEEL_PASS"
            if wheel_pass
            else f"DIV_BY_{wheel_factor}"
        )

        energy = round(sum(math.log(p) for p in strand_primes), 4)
        delta_energy = (
            round(energy - self.prev_energy, 4) if self.prev_primes else 0.0
        )

        residues = tuple(composite_val % m for m in self.CRT_MODULI)
        changed_moduli = [
            m
            for m, r_now, r_prev in zip(
                self.CRT_MODULI, residues, self.prev_residues
            )
            if r_now != r_prev
        ]

        cot_steps = [
            f"S1[Stream]: PID={pid} {direction} :{lport}->:{rport} ({nbytes}B, dt={dt_clamped}ms) => DNA={dna_seq} primes={strand_primes}",
            f"S2[GCD-Decode]: gcd(prev_prod, {exact_prod})={shared_gcd} | retained={retained_primes} | new_primes={emergent_primes}",
            f"S3[Shortcut/CRT]: {shortcut_tag} | E={energy} (dE={delta_energy:+.4f}) | shifted_mods={changed_moduli or 'NONE'}",
            f"S4[Infer]: {'Port/payload shift dominated' if len(changed_moduli) >= 3 else 'Subtle/cadence-aligned prime shift'}",
            f"S5[Verdict]: Decoded {len(emergent_primes)} fresh prime factor(s) {emergent_primes} with product={exact_prod}",
        ]

        self.prev_product = exact_prod
        self.prev_primes = strand_primes
        self.prev_energy = energy
        self.prev_residues = residues

        return {
            "dna": dna_seq,
            "codons": codons,
            "primes": strand_primes,
            "exact_product": exact_prod,
            "shared_gcd": shared_gcd,
            "retained_primes": retained_primes,
            "emergent_primes": emergent_primes,
            "shortcut_tag": shortcut_tag,
            "log_prime_energy": energy,
            "delta_energy": delta_energy,
            "crt_residues": residues,
            "changed_moduli": changed_moduli,
            "cot_chain": " || ".join(cot_steps),
        }

    def clear(self):
        self.prev_product = 1
        self.prev_primes = []
        self.prev_energy = 0.0
        self.prev_residues = tuple(0 for _ in self.CRT_MODULI)


class TemporalResonanceEngine:
    """Tracks signature recurrence lags, periodic cycles, and resonance storms."""

    def __init__(self, history_len: int = 300, storm_window: int = 24):
        self.last_seen_gen: Dict[int, int] = {}
        self.sig_counts: Counter = Counter()
        self.lag_counts: Counter = Counter()
        self.recent_hits: Deque[int] = deque(maxlen=storm_window)
        self.total_hits: int = 0
        self.dominant_period: int = 0
        self.storm_active: bool = False
        self.storm_density: float = 0.0

    def observe(
        self, gen: int, mod_sig: int
    ) -> Tuple[bool, Optional[int], float]:
        is_hit = mod_sig in self.last_seen_gen
        lag: Optional[int] = None

        if is_hit:
            self.total_hits += 1
            lag = gen - self.last_seen_gen[mod_sig]
            if lag > 0:
                self.lag_counts[lag] += 1
                self.dominant_period = self.lag_counts.most_common(1)[0][0]
            self.recent_hits.append(1)
        else:
            self.recent_hits.append(0)

        self.last_seen_gen[mod_sig] = gen
        self.sig_counts[mod_sig] += 1

        if len(self.recent_hits) >= 8:
            self.storm_density = sum(self.recent_hits) / len(self.recent_hits)
            self.storm_active = self.storm_density >= 0.35
        else:
            self.storm_density = 0.0
            self.storm_active = False

        return is_hit, lag, self.storm_density

    def clear(self):
        self.last_seen_gen.clear()
        self.sig_counts.clear()
        self.lag_counts.clear()
        self.recent_hits.clear()
        self.total_hits = 0
        self.dominant_period = 0
        self.storm_active = False
        self.storm_density = 0.0


class WeightedLearningMemory:
    """Stores high-value strands with exponential decay & reinforcement weights."""

    def __init__(self, capacity: int = 1000, decay: float = 0.992):
        self.capacity = capacity
        self.decay = decay
        self.records: Deque[Dict] = deque(maxlen=capacity)
        self.strand_weights: Dict[str, float] = {}
        self.codon_weights: Dict[str, float] = {c: 1.0 for c in CODONS}
        self.transition_priors: Dict[str, Counter] = {}

    def add(
        self,
        record: Dict,
        strand: DNAPrimeStrand,
        reward: float,
        prev_strand: Optional[DNAPrimeStrand] = None,
    ):
        for seq in list(self.strand_weights.keys()):
            self.strand_weights[seq] *= self.decay
            if self.strand_weights[seq] < 0.05:
                del self.strand_weights[seq]

        prev_w = self.strand_weights.get(strand.seq, 0.0)
        new_w = round(prev_w + max(0.05, reward), 4)
        self.strand_weights[strand.seq] = min(10.0, new_w)

        for codon in strand.codons():
            cw = self.codon_weights.get(codon, 1.0)
            self.codon_weights[codon] = min(
                5.0, max(0.1, cw * 0.98 + reward * 0.15)
            )

        if prev_strand is not None:
            for c_prev, c_curr in zip(prev_strand.codons(), strand.codons()):
                if c_prev not in self.transition_priors:
                    self.transition_priors[c_prev] = Counter()
                self.transition_priors[c_prev][c_curr] += max(0.1, reward)

        record["memory_weight"] = self.strand_weights[strand.seq]
        self.records.append(record)

    def predict_next_strand(
        self, current: DNAPrimeStrand
    ) -> Tuple[DNAPrimeStrand, float]:
        predicted_codons: List[str] = []
        confidences: List[float] = []
        for c in current.codons():
            counts = self.transition_priors.get(c)
            if counts:
                total = sum(counts.values()) or 1.0
                best_next, best_w = counts.most_common(1)[0]
                predicted_codons.append(best_next)
                confidences.append(min(1.0, best_w / total))
            else:
                predicted_codons.append(c)
                confidences.append(0.15)
        avg_conf = round(sum(confidences) / max(1, len(confidences)), 3)
        return DNAPrimeStrand("".join(predicted_codons)), avg_conf

    def clear(self):
        self.records.clear()
        self.strand_weights.clear()
        self.codon_weights = {c: 1.0 for c in CODONS}
        self.transition_priors.clear()


class MultiStepHorizonForecaster:
    """Predicts 5-step drift trajectory (t+1..t+5), acceleration, confidence band & TTA."""

    def __init__(self, window: int = 24, anomaly_threshold: float = 0.72):
        self.history: Deque[float] = deque(maxlen=window)
        self.anomaly_threshold = anomaly_threshold
        self.ema: float = 0.0
        self.forecast_1: float = 0.0
        self.trajectory: List[float] = [0.0] * 5
        self.confidence_band: float = 0.05
        self.acceleration: float = 0.0
        self.trend: str = "STABLE"
        self.tta_gens: Optional[int] = None
        self.last_prediction_error: float = 0.0

    def update(self, drift: float) -> Tuple[float, str, List[float], Optional[int]]:
        if self.history:
            self.last_prediction_error = round(abs(drift - self.forecast_1), 3)

        if not self.history:
            self.ema = drift
        else:
            self.ema = 0.35 * drift + 0.65 * self.ema
        self.history.append(drift)

        n = len(self.history)
        if n >= 5:
            xs = list(range(n))
            ys = list(self.history)
            mean_x = sum(xs) / n
            mean_y = sum(ys) / n
            num = sum((x - mean_x) * (y - mean_y) for x, y in zip(xs, ys))
            den = sum((x - mean_x) ** 2 for x in xs) or 1.0
            slope = num / den

            half = n // 2
            s1 = (ys[half] - ys[0]) / max(1, half)
            s2 = (ys[-1] - ys[half]) / max(1, n - 1 - half)
            self.acceleration = round(s2 - s1, 4)

            residuals = [
                y - (mean_y + slope * (x - mean_x)) for x, y in zip(xs, ys)
            ]
            variance = sum(r * r for r in residuals) / max(1, n - 2)
            std_dev = math.sqrt(max(0.0, variance))
            self.confidence_band = round(min(0.45, 1.96 * std_dev), 3)

            traj: List[float] = []
            for h_step in range(1, 6):
                pred = (
                    self.ema
                    + slope * h_step
                    + 0.35 * self.acceleration * (h_step**1.5)
                )
                traj.append(round(max(0.0, min(1.0, pred)), 3))
            self.trajectory = traj
            self.forecast_1 = traj[0]

            if slope > 0.008 and self.ema < self.anomaly_threshold:
                steps_needed = (self.anomaly_threshold - self.ema) / slope
                self.tta_gens = max(1, min(99, int(round(steps_needed))))
            elif self.ema >= self.anomaly_threshold:
                self.tta_gens = 0
            else:
                self.tta_gens = None

            if slope > 0.012:
                self.trend = (
                    "SURGING" if self.acceleration > 0.005 else "RISING"
                )
            elif slope < -0.012:
                self.trend = "FALLING"
            else:
                self.trend = "STABLE"
        else:
            self.forecast_1 = round(self.ema, 3)
            self.trajectory = [self.forecast_1] * 5
            self.trend = "WARMING"
            self.tta_gens = None

        return self.forecast_1, self.trend, self.trajectory, self.tta_gens

    def clear(self):
        self.history.clear()
        self.ema = 0.0
        self.forecast_1 = 0.0
        self.trajectory = [0.0] * 5
        self.confidence_band = 0.05
        self.acceleration = 0.0
        self.trend = "STABLE"
        self.tta_gens = None
        self.last_prediction_error = 0.0


class CounterfactualPrimeTwin:
    """Evolves a parallel shadow strand via modular-inverse Galois prime mappings."""

    def __init__(self):
        self.shadow_strand: DNAPrimeStrand = DNAPrimeStrand.from_int(7919)
        self.coherence: float = 1.0
        self.bifurcation_alert: bool = False
        self.bifurcation_count: int = 0
        self.shadow_sig: int = 0

    def step(
        self, observed: DNAPrimeStrand, mutation_rate: float
    ) -> Tuple[DNAPrimeStrand, float, bool]:
        twin_codons: List[str] = []
        for p in observed.to_primes():
            inv_p = pow(p, MODULUS - 2, MODULUS)
            mapped_idx = inv_p % 64
            twin_codons.append(CODONS[mapped_idx])

        projected_twin = DNAPrimeStrand("".join(twin_codons))
        self.shadow_strand = self.shadow_strand.crossover(projected_twin).mutate(
            rate=max(0.02, mutation_rate * 0.5)
        )
        self.shadow_sig = self.shadow_strand.modular_signature()

        drift_vs_shadow = observed.hamming_drift(self.shadow_strand)
        self.coherence = round(max(0.0, 1.0 - drift_vs_shadow), 3)

        self.bifurcation_alert = self.coherence < 0.24
        if self.bifurcation_alert:
            self.bifurcation_count += 1

        return self.shadow_strand, self.coherence, self.bifurcation_alert

    def clear(self):
        self.shadow_strand = DNAPrimeStrand.from_int(7919)
        self.coherence = 1.0
        self.bifurcation_alert = False
        self.bifurcation_count = 0
        self.shadow_sig = 0


class AutonomousStrandHealer:
    """Reconstructs corrupted codons using Watson-Crick prime-complement parity."""

    def __init__(self):
        self.healed_strands: int = 0
        self.healed_codons: int = 0
        self.last_repair_summary: str = "INTACT"

    def inspect_and_heal(
        self,
        primary: DNAPrimeStrand,
        comp: DNAPrimeStrand,
        auto_heal_enabled: bool,
        codon_weights: Dict[str, float],
    ) -> Tuple[DNAPrimeStrand, bool, str, List[int], bool]:
        ok, verify_msg, bad_indices = primary.verify_dual_strand(comp)
        if ok or not auto_heal_enabled:
            self.last_repair_summary = (
                "INTACT" if ok else f"UNHEALED({len(bad_indices)})"
            )
            return comp, ok, verify_msg, bad_indices, False

        repaired_codons = comp.codons()
        p_codons = primary.codons()
        for idx in bad_indices:
            if idx < len(p_codons) and idx < len(repaired_codons):
                expected_comp = "".join(
                    COMPLEMENT_MAP[b] for b in p_codons[idx]
                )
                repaired_codons[idx] = expected_comp
                self.healed_codons += 1

        healed_comp = DNAPrimeStrand("".join(repaired_codons))
        post_ok, _, post_bad = primary.verify_dual_strand(healed_comp)
        if post_ok:
            self.healed_strands += 1
            self.last_repair_summary = f"HEALED @{bad_indices}"
            return (
                healed_comp,
                True,
                f"AUTO-HEALED @{bad_indices}",
                bad_indices,
                True,
            )
        return comp, post_ok, verify_msg, post_bad, False

    def clear(self):
        self.healed_strands = 0
        self.healed_codons = 0
        self.last_repair_summary = "INTACT"


class PolicyWeightLearner:
    """Online reinforcement adapter tuning fitness/policy weights."""

    DEFAULT_WEIGHTS = {
        "integrity": 0.30,
        "diversity": 0.22,
        "memory": 0.18,
        "alignment": 0.12,
        "shadow": 0.10,
        "novelty": 0.08,
    }

    def __init__(self, lr: float = 0.015):
        self.lr = lr
        self.weights: Dict[str, float] = dict(self.DEFAULT_WEIGHTS)
        self.updates: int = 0

    def update(
        self,
        pred_error: float,
        was_healed: bool,
        storm_active: bool,
        is_novel: bool,
        shadow_bifurcation: bool,
    ):
        self.updates += 1
        if was_healed:
            self.weights["integrity"] += self.lr * 1.4
            self.weights["memory"] += self.lr * 0.8
        if pred_error > 0.25:
            self.weights["alignment"] += self.lr * 1.1
        else:
            self.weights["diversity"] += self.lr * 0.5
        if storm_active:
            self.weights["memory"] += self.lr * 1.2
        if is_novel:
            self.weights["novelty"] += self.lr * 1.0
        if shadow_bifurcation:
            self.weights["shadow"] += self.lr * 1.5

        for k in self.weights:
            self.weights[k] = max(0.04, self.weights[k])
        total = sum(self.weights.values()) or 1.0
        for k in self.weights:
            self.weights[k] = round(self.weights[k] / total, 4)

    def summary_str(self) -> str:
        w = self.weights
        return (
            f"Int:{w['integrity']:.2f} Div:{w['diversity']:.2f} "
            f"Mem:{w['memory']:.2f} Aln:{w['alignment']:.2f} "
            f"Shd:{w['shadow']:.2f} Nov:{w['novelty']:.2f}"
        )

    def clear(self):
        self.weights = dict(self.DEFAULT_WEIGHTS)
        self.updates = 0


class ChainOfThoughtReasoner:
    """Produces a structured 5-stage causal Chain-of-Thought trace per generation."""

    @staticmethod
    def synthesize(
        gen: int,
        src: str,
        drift: float,
        forecast_1: float,
        trend: str,
        tta: Optional[int],
        shadow_coh: float,
        bifurcation: bool,
        heal_status: str,
        mut_regime: str,
        eff_mut: float,
        next_strand_conf: float,
        prime_cot: str = "",
    ) -> str:
        tta_txt = f"TTA={tta}g" if tta is not None else "TTA=SAFE"
        shd_txt = (
            f"BIFURCATION(coh={shadow_coh:.2f})"
            if bifurcation
            else f"COHERENT({shadow_coh:.2f})"
        )
        base_cot = (
            f"[1.OBS] G{gen}({src}) drift={drift:.2f} -> "
            f"[2.PRED] {trend} fc={forecast_1:.2f} ({tta_txt}, seqConf={next_strand_conf:.2f}) -> "
            f"[3.TWIN] {shd_txt} -> "
            f"[4.HEAL] {heal_status} -> "
            f"[5.ACT] {mut_regime}@{eff_mut:.2f}"
        )
        return f"{base_cot} || {prime_cot}" if prime_cot else base_cot


class NoveltyDetector:
    """Computes k-nearest-neighbor Hamming novelty against an archive of strands."""

    def __init__(self, archive_size: int = 120, k: int = 5):
        self.archive: Deque[DNAPrimeStrand] = deque(maxlen=archive_size)
        self.k = k
        self.last_novelty: float = 1.0
        self.novelty_events: int = 0

    def evaluate(self, strand: DNAPrimeStrand) -> Tuple[float, bool]:
        if not self.archive:
            self.archive.append(strand)
            self.last_novelty = 1.0
            return 1.0, True

        dists = sorted(strand.hamming_drift(past) for past in self.archive)
        k_nearest = dists[: min(self.k, len(dists))]
        novelty = sum(k_nearest) / len(k_nearest)
        self.last_novelty = round(novelty, 3)

        is_novel = novelty >= 0.58
        if is_novel:
            self.novelty_events += 1

        if novelty >= 0.25 or len(self.archive) < self.archive.maxlen:
            self.archive.append(strand)

        return self.last_novelty, is_novel

    def clear(self):
        self.archive.clear()
        self.last_novelty = 1.0
        self.novelty_events = 0


class AdaptiveMutationEngine:
    """Dynamically modulates mutation rate based on fitness, drift, novelty, storms & shadow twin."""

    def __init__(self, base_rate: float = 0.20):
        self.base_rate = base_rate
        self.effective_rate = base_rate
        self.regime = "BALANCED"

    def compute_rate(
        self,
        user_base: float,
        fitness: float,
        forecast_drift: float,
        novelty: float,
        storm_active: bool,
        shadow_bifurcation: bool = False,
        preset: str = "Balanced",
    ) -> Tuple[float, str]:
        self.base_rate = user_base
        rate = user_base

        if preset == "Hyper-Predictive":
            rate *= 0.70
        elif preset == "Self-Healing Fortress":
            rate *= 0.50
        elif preset == "Deep Exploration":
            rate = min(0.85, rate * 1.45 + 0.05)

        if shadow_bifurcation:
            rate = min(0.85, rate * 1.40 + 0.06)
            self.regime = "TWIN-COUNTER"
        elif storm_active:
            rate *= 0.45
            self.regime = "STORM-DAMPED"
        elif novelty < 0.25 and fitness > 0.70:
            rate = min(0.85, rate * 1.65 + 0.08)
            self.regime = "EXPLORE-BOOST"
        elif forecast_drift > 0.65 or fitness < 0.45:
            rate = max(0.02, rate * 0.55)
            self.regime = "STABILIZE"
        else:
            self.regime = "ADAPTIVE-NOMINAL"

        self.effective_rate = round(max(0.01, min(0.90, rate)), 3)
        return self.effective_rate, self.regime


class EvolutionaryPopulation:
    """Maintains an evolving population of candidate DNA strands with learned-weight fitness."""

    def __init__(self, size: int = 12):
        self.size = size
        self.individuals: List[DNAPrimeStrand] = [
            DNAPrimeStrand.from_int(2026 + i * 37) for i in range(size)
        ]
        self.elite: DNAPrimeStrand = self.individuals[0]
        self.best_fitness: float = 0.0
        self.mean_fitness: float = 0.0

    def step(
        self,
        observed: DNAPrimeStrand,
        shadow_twin: DNAPrimeStrand,
        mutation_rate: float,
        codon_weights: Dict[str, float],
        novelty_detector: NoveltyDetector,
        policy_weights: Dict[str, float],
    ) -> Tuple[DNAPrimeStrand, float, float, str]:
        self.individuals[0] = observed

        scored: List[Tuple[float, DNAPrimeStrand, str]] = []
        for ind in self.individuals:
            fit, explanation = self.explain_fitness(
                ind,
                observed,
                shadow_twin,
                codon_weights,
                novelty_detector,
                policy_weights,
            )
            scored.append((fit, ind, explanation))

        scored.sort(key=lambda item: item[0], reverse=True)
        self.best_fitness = scored[0][0]
        self.elite = scored[0][1]
        best_explanation = scored[0][2]
        self.mean_fitness = round(
            sum(s[0] for s in scored) / max(1, len(scored)), 3
        )

        next_gen: List[DNAPrimeStrand] = [scored[0][1], scored[1][1]]
        top_half = [s[1] for s in scored[: max(3, self.size // 2)]]
        while len(next_gen) < self.size:
            p1 = random.choice(top_half)
            p2 = random.choice(top_half)
            child = p1.crossover(p2).mutate(rate=mutation_rate)
            next_gen.append(child)

        self.individuals = next_gen
        return self.elite, self.best_fitness, self.mean_fitness, best_explanation

    @staticmethod
    def explain_fitness(
        candidate: DNAPrimeStrand,
        target: DNAPrimeStrand,
        shadow_twin: DNAPrimeStrand,
        codon_weights: Dict[str, float],
        novelty_detector: NoveltyDetector,
        policy_weights: Dict[str, float],
    ) -> Tuple[float, str]:
        comp = candidate.complement()
        ok, _, _ = candidate.verify_dual_strand(comp)
        primes = candidate.to_primes()
        codons = candidate.codons()

        w = policy_weights
        integrity_term = w["integrity"] * (1.0 if ok else 0.0)
        diversity_ratio = len(set(primes)) / max(1, len(primes))
        diversity_term = w["diversity"] * diversity_ratio

        avg_weight = sum(codon_weights.get(c, 1.0) for c in codons) / max(
            1, len(codons)
        )
        affinity_norm = min(1.0, avg_weight / 2.5)
        affinity_term = w["memory"] * affinity_norm

        alignment = 1.0 - candidate.hamming_drift(target)
        alignment_term = w["alignment"] * alignment

        shadow_coh = 1.0 - candidate.hamming_drift(shadow_twin)
        shadow_term = w["shadow"] * shadow_coh

        novelty_term = w["novelty"] * min(1.0, novelty_detector.last_novelty)

        total = round(
            min(
                1.0,
                integrity_term
                + diversity_term
                + affinity_term
                + alignment_term
                + shadow_term
                + novelty_term,
            ),
            3,
        )
        explanation = (
            f"Fit={total:.2f} [Int:{integrity_term:.2f} | Div:{diversity_term:.2f} | "
            f"Mem:{affinity_term:.2f} | Aln:{alignment_term:.2f} | "
            f"Shd:{shadow_term:.2f} | Nov:{novelty_term:.2f}]"
        )
        return total, explanation

    def clear(self):
        self.individuals = [
            DNAPrimeStrand.from_int(2026 + i * 37) for i in range(self.size)
        ]
        self.elite = self.individuals[0]
        self.best_fitness = 0.0
        self.mean_fitness = 0.0


# ==============================================================================
# 2. LIVE SYSTEM TELEMETRY, PID/PORT MONITOR & MULTI-TRANSPORT INGESTION
# ==============================================================================


def sample_system_telemetry() -> Tuple[bytes, int, Dict[str, Any]]:
    t_ns = time.perf_counter_ns()
    p_ns = time.process_time_ns()
    pid = os.getpid()
    if psutil is not None:
        cpu_scaled = int(psutil.cpu_percent(interval=None) * 1000)
        mem_used = int(psutil.virtual_memory().used) & 0xFFFFFFFF
        composite = (
            t_ns ^ (p_ns << 7) ^ (cpu_scaled << 16) ^ mem_used
        ) & 0xFFFFFFFFFFFFFFFF
    else:
        composite = (t_ns ^ (p_ns << 7) ^ (pid << 16)) & 0xFFFFFFFFFFFFFFFF
    raw_bytes = struct.pack(">Q", composite)
    meta = {
        "pid": pid,
        "direction": "OUT",
        "lport": 0,
        "rport": 0,
        "nbytes": len(raw_bytes),
    }
    return raw_bytes, composite, meta


def sample_pid_port_event(
    target_pid_filter: int = 0,
) -> Tuple[bytes, int, Dict[str, Any]]:
    """Samples real active socket connections & PIDs (with fallback to process/host state)."""
    pid = os.getpid()
    direction = "IN"
    lport = 0
    rport = 0
    nbytes = 0

    if psutil is not None:
        try:
            conns = psutil.net_connections(kind="inet")
            if target_pid_filter > 0:
                filtered = [c for c in conns if c.pid == target_pid_filter]
                if filtered:
                    conns = filtered
            if conns:
                conn = random.choice(conns)
                pid = int(conn.pid or os.getpid())
                if conn.laddr:
                    lport = int(conn.laddr.port)
                if conn.raddr:
                    rport = int(conn.raddr.port)
                    direction = "OUT"
                else:
                    direction = "IN"
                nbytes = ((lport ^ rport ^ pid) & 0x3FF) + 1
        except Exception:
            pass

    if lport == 0 and rport == 0:
        lport = 9955
        rport = (pid * 131) & 0xFFFF
        direction = "OUT" if (pid % 2 == 0) else "IN"
        nbytes = ((pid * 37) & 0x1FF) + 8

    packed = struct.pack(
        ">IHHI", pid & 0xFFFFFFFF, lport & 0xFFFF, rport & 0xFFFF, nbytes
    )
    hint = int.from_bytes(packed[:8], "big", signed=False)
    meta = {
        "pid": pid,
        "direction": direction,
        "lport": lport,
        "rport": rport,
        "nbytes": nbytes,
    }
    return packed, hint, meta


class IngestionWorker(threading.Thread):
    def __init__(
        self,
        mode: str,
        host: str,
        port: int,
        interval_ms: int,
        out_queue: queue.Queue,
        stop_event: threading.Event,
        replay_path: str = "",
    ):
        super().__init__(daemon=True)
        self.mode = mode
        self.host = host
        self.port = port
        self.interval_s = max(0.05, interval_ms / 1000.0)
        self.out_queue = out_queue
        self.stop_event = stop_event
        self.replay_path = replay_path

    def _emit(
        self,
        source_label: str,
        raw_bytes: bytes,
        numeric_hint: int,
        meta: Optional[Dict[str, Any]] = None,
    ):
        try:
            self.out_queue.put_nowait(
                (source_label, raw_bytes, numeric_hint, meta or {})
            )
        except queue.Full:
            pass

    def run(self):
        if self.mode == "System Telemetry":
            self._run_telemetry()
        elif self.mode == "PID / Port Stream":
            self._run_pid_port()
        elif self.mode == "Simulated Wave":
            self._run_simulated()
        elif self.mode == "Chaos / Bifurcation Wave":
            self._run_chaos_wave()
        elif self.mode == "File Replay":
            self._run_file_replay()
        elif self.mode == "UDP Listener":
            self._run_udp()
        elif self.mode == "TCP Client":
            self._run_tcp()
        elif self.mode == "Serial / COM":
            self._run_serial()

    def _run_telemetry(self):
        tag = "SYS+" if psutil is not None else "SYS"
        while not self.stop_event.is_set():
            raw, val, meta = sample_system_telemetry()
            self._emit(tag, raw, val, meta)
            self.stop_event.wait(self.interval_s)

    def _run_pid_port(self):
        while not self.stop_event.is_set():
            raw, val, meta = sample_pid_port_event(target_pid_filter=0)
            tag = f"P{meta['pid']}:{meta['direction']}"
            self._emit(tag, raw, val, meta)
            self.stop_event.wait(self.interval_s)

    def _run_simulated(self):
        tick = 0
        while not self.stop_event.is_set():
            tick += 1
            val = max(
                1,
                int(
                    50000
                    + 40000 * math.sin(tick * 0.25)
                    + random.randint(-2500, 2500)
                ),
            )
            meta = {
                "pid": os.getpid(),
                "direction": "OUT" if tick % 2 == 0 else "IN",
                "lport": self.port,
                "rport": 443,
                "nbytes": (val & 0x3FF) + 1,
            }
            self._emit("SIM", struct.pack(">I", val), val, meta)
            self.stop_event.wait(self.interval_s)

    def _run_chaos_wave(self):
        x = 0.3719
        tick = 0
        while not self.stop_event.is_set():
            tick += 1
            r = 3.55 + 0.44 * (0.5 + 0.5 * math.sin(tick * 0.08))
            x = r * x * (1.0 - x)
            val = int(x * 0xFFFFFFFFFFFF) & 0xFFFFFFFFFFFFFFFF
            meta = {
                "pid": os.getpid(),
                "direction": "IN" if x < 0.5 else "OUT",
                "lport": self.port,
                "rport": int(x * 65535) & 0xFFFF,
                "nbytes": int(x * 1500) + 1,
            }
            self._emit("CHAOS", struct.pack(">Q", val), val, meta)
            self.stop_event.wait(self.interval_s)

    def _run_file_replay(self):
        if not self.replay_path or not os.path.isfile(self.replay_path):
            self._emit("ERR", b"No valid replay file selected", 0)
            return
        try:
            with open(self.replay_path, "rb") as f:
                blob = f.read()
            if not blob:
                self._emit("ERR", b"Replay file is empty", 0)
                return
            idx = 0
            while not self.stop_event.is_set():
                chunk = blob[idx : idx + 8]
                if len(chunk) < 8:
                    chunk = chunk.ljust(8, b"\x00")
                hint = int.from_bytes(chunk, "big", signed=False)
                meta = {
                    "pid": os.getpid(),
                    "direction": "IN",
                    "lport": self.port,
                    "rport": hint & 0xFFFF,
                    "nbytes": len(chunk),
                }
                self._emit("FILE", chunk, hint, meta)
                idx += 8
                if idx >= len(blob):
                    idx = 0
                self.stop_event.wait(self.interval_s)
        except Exception as exc:
            self._emit("ERR", str(exc).encode("utf-8", errors="ignore"), 0)

    def _run_udp(self):
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        sock.settimeout(0.25)
        bound = False
        try:
            for offset in range(50):
                candidate = self.port + offset
                try:
                    sock.bind((self.host, candidate))
                    bound = True
                    self._emit(
                        "PORT_BOUND", str(candidate).encode("utf-8"), candidate
                    )
                    break
                except OSError:
                    continue
            if not bound:
                self._emit("ERR", b"No free UDP ports available", 0)
                return
            while not self.stop_event.is_set():
                try:
                    data, addr = sock.recvfrom(1024)
                    if data:
                        hint = int.from_bytes(data[:8], "big", signed=False)
                        meta = {
                            "pid": os.getpid(),
                            "direction": "IN",
                            "lport": self.port,
                            "rport": int(addr[1]),
                            "nbytes": len(data),
                        }
                        self._emit(f"UDP:{addr[1]}", data, hint, meta)
                except socket.timeout:
                    continue
                except Exception as exc:
                    self._emit(
                        "ERR", str(exc).encode("utf-8", errors="ignore"), 0
                    )
        finally:
            sock.close()

    def _run_tcp(self):
        while not self.stop_event.is_set():
            sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            sock.settimeout(1.0)
            try:
                sock.connect((self.host, self.port))
                sock.settimeout(0.25)
                while not self.stop_event.is_set():
                    try:
                        data = sock.recv(1024)
                        if not data:
                            break
                        hint = int.from_bytes(data[:8], "big", signed=False)
                        meta = {
                            "pid": os.getpid(),
                            "direction": "IN",
                            "lport": 0,
                            "rport": self.port,
                            "nbytes": len(data),
                        }
                        self._emit("TCP", data, hint, meta)
                    except socket.timeout:
                        continue
            except Exception as exc:
                self._emit("ERR", str(exc).encode("utf-8", errors="ignore"), 0)
                self.stop_event.wait(1.0)
            finally:
                sock.close()

    def _run_serial(self):
        if serial is None:
            self._emit("ERR", b"pyserial unavailable (offline install failed)", 0)
            return
        ser = None
        try:
            ser = serial.Serial(self.host, self.port, timeout=0.25)
            while not self.stop_event.is_set():
                data = ser.read(24)
                if data:
                    hint = int.from_bytes(data[:8], "big", signed=False)
                    meta = {
                        "pid": os.getpid(),
                        "direction": "IN",
                        "lport": self.port,
                        "rport": 0,
                        "nbytes": len(data),
                    }
                    self._emit(self.host, data, hint, meta)
        except Exception as exc:
            self._emit("ERR", str(exc).encode("utf-8", errors="ignore"), 0)
        finally:
            if ser and ser.is_open:
                ser.close()


# ==============================================================================
# 3. LIVE WORKBENCH GUI v8 (SHORTCUT CACHE + PID/PORT DECODER + CoT + HEAL)
# ==============================================================================


class DNAPrimeWorkbenchV8(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title(
            "DNA-Prime Live Workbench v8 - DNA Prime Shortcut Cache, PID/Port Decoder, CoT & Shadow Twin"
        )
        self.geometry("1420x940")
        self.configure(bg="#0f172a")

        self.in_queue: queue.Queue = queue.Queue(maxsize=500)
        self.stop_event = threading.Event()
        self.worker: Optional[IngestionWorker] = None
        self.paused: bool = False
        self.replay_file_path: str = ""
        self.last_sample_ns: int = time.perf_counter_ns()

        # Core State
        self.generation = 0
        self.verified_count = 0
        self.fault_count = 0
        self.fitness_score = 1.0
        self.codon_drift = 0.0
        self.prev_strand = DNAPrimeStrand.from_int(2026)

        # Engines
        self.prime_decoder = PrimeSequenceDecoder()
        self.resonance_engine = TemporalResonanceEngine(
            history_len=300, storm_window=24
        )
        self.learning_memory = WeightedLearningMemory(
            capacity=1000, decay=0.992
        )
        self.drift_forecaster = MultiStepHorizonForecaster(
            window=24, anomaly_threshold=0.72
        )
        self.shadow_twin = CounterfactualPrimeTwin()
        self.strand_healer = AutonomousStrandHealer()
        self.policy_learner = PolicyWeightLearner(lr=0.015)
        self.novelty_detector = NoveltyDetector(archive_size=120, k=5)
        self.adaptive_mutator = AdaptiveMutationEngine(base_rate=0.20)
        self.population = EvolutionaryPopulation(size=12)

        self.codon_counts: Counter = Counter()
        self.fault_locations: Counter = Counter()
        self.history_raw: List[float] = list()
        self.history_mut: List[float] = list()
        self.history_shadow: List[float] = list()
        self.history_drift: List[float] = list()
        self.history_forecast: List[float] = list()

        self._setup_styles()
        self._build_layout()
        self.protocol("WM_DELETE_WINDOW", self._on_close)
        self.after(60, self._poll_queue)

    def _setup_styles(self):
        style = ttk.Style(self)
        style.theme_use("clam")
        style.configure("TFrame", background="#0f172a")
        style.configure("Card.TFrame", background="#1e293b")
        style.configure(
            "Header.TLabel",
            background="#0f172a",
            foreground="#38bdf8",
            font=("Segoe UI", 14, "bold"),
        )
        style.configure(
            "CardTitle.TLabel",
            background="#1e293b",
            foreground="#94a3b8",
            font=("Segoe UI", 8, "bold"),
        )
        style.configure(
            "CardVal.TLabel",
            background="#1e293b",
            foreground="#f8fafc",
            font=("Consolas", 10, "bold"),
        )
        style.configure(
            "Treeview",
            background="#1e293b",
            foreground="#e2e8f0",
            fieldbackground="#1e293b",
            font=("Consolas", 8),
        )
        style.configure(
            "Treeview.Heading",
            background="#334155",
            foreground="#f8fafc",
            font=("Segoe UI", 8, "bold"),
        )

    def _build_layout(self):
        header = ttk.Frame(self, padding=(14, 7))
        header.pack(fill="x")
        ttk.Label(
            header,
            text="DNA-PRIME LIVE WORKBENCH v8",
            style="Header.TLabel",
        ).pack(side="left")

        libs_text = (
            f"LIBS [psutil:{'OK' if LIB_STATUS['psutil'] else 'STD'} | "
            f"pyserial:{'OK' if LIB_STATUS['pyserial'] else 'OFF'}]"
        )
        ttk.Label(
            header,
            text=libs_text,
            background="#0f172a",
            foreground="#34d399",
            font=("Consolas", 9, "bold"),
        ).pack(side="left", padx=12)

        self.cache_banner = ttk.Label(
            header,
            text="DNA CACHE: 0.0%",
            background="#0f172a",
            foreground="#2dd4bf",
            font=("Consolas", 9, "bold"),
        )
        self.cache_banner.pack(side="left", padx=12)

        self.storm_banner = ttk.Label(
            header,
            text="RESONANCE FIELD: CALM",
            background="#0f172a",
            foreground="#38bdf8",
            font=("Consolas", 9, "bold"),
        )
        self.storm_banner.pack(side="left", padx=12)

        self.shadow_banner = ttk.Label(
            header,
            text="SHADOW TWIN: COHERENT",
            background="#0f172a",
            foreground="#c084fc",
            font=("Consolas", 9, "bold"),
        )
        self.shadow_banner.pack(side="left", padx=12)

        self.status_lbl = ttk.Label(
            header,
            text="STATUS: READY",
            background="#0f172a",
            foreground="#fbbf24",
            font=("Consolas", 10, "bold"),
        )
        self.status_lbl.pack(side="right")

        controls = ttk.Frame(self, style="Card.TFrame", padding=7)
        controls.pack(fill="x", padx=14, pady=(0, 6))

        ttk.Label(controls, text="Source:", style="CardTitle.TLabel").pack(
            side="left", padx=(0, 4)
        )
        self.mode_var = tk.StringVar(value="PID / Port Stream")
        mode_cb = ttk.Combobox(
            controls,
            textvariable=self.mode_var,
            values=[
                "PID / Port Stream",
                "System Telemetry",
                "Simulated Wave",
                "Chaos / Bifurcation Wave",
                "File Replay",
                "UDP Listener",
                "TCP Client",
                "Serial / COM",
            ],
            state="readonly",
            width=21,
        )
        mode_cb.pack(side="left", padx=(0, 6))
        mode_cb.bind("<<ComboboxSelected>>", self._on_mode_selected)

        ttk.Label(controls, text="Preset:", style="CardTitle.TLabel").pack(
            side="left", padx=(0, 4)
        )
        self.preset_var = tk.StringVar(value="Balanced")
        ttk.Combobox(
            controls,
            textvariable=self.preset_var,
            values=[
                "Balanced",
                "Hyper-Predictive",
                "Self-Healing Fortress",
                "Deep Exploration",
            ],
            state="readonly",
            width=18,
        ).pack(side="left", padx=(0, 6))

        ttk.Label(controls, text="Host/COM:", style="CardTitle.TLabel").pack(
            side="left", padx=(0, 3)
        )
        self.host_var = tk.StringVar(value="127.0.0.1")
        ttk.Entry(controls, textvariable=self.host_var, width=10).pack(
            side="left", padx=(0, 6)
        )

        ttk.Label(controls, text="Port/Baud:", style="CardTitle.TLabel").pack(
            side="left", padx=(0, 3)
        )
        self.port_var = tk.StringVar(value="9955")
        ttk.Entry(controls, textvariable=self.port_var, width=6).pack(
            side="left", padx=(0, 6)
        )

        ttk.Label(controls, text="Mut:", style="CardTitle.TLabel").pack(
            side="left", padx=(0, 2)
        )
        self.mut_var = tk.DoubleVar(value=0.20)
        ttk.Scale(
            controls, from_=0.0, to=0.8, variable=self.mut_var, length=65
        ).pack(side="left", padx=(0, 6))

        self.fault_var = tk.BooleanVar(value=False)
        tk.Checkbutton(
            controls,
            text="Inject Noise",
            variable=self.fault_var,
            bg="#1e293b",
            fg="#fca5a5",
            selectcolor="#0f172a",
            activebackground="#1e293b",
            activeforeground="#fca5a5",
            font=("Segoe UI", 8, "bold"),
        ).pack(side="left", padx=(0, 4))

        self.auto_heal_var = tk.BooleanVar(value=True)
        tk.Checkbutton(
            controls,
            text="Auto-Heal",
            variable=self.auto_heal_var,
            bg="#1e293b",
            fg="#34d399",
            selectcolor="#0f172a",
            activebackground="#1e293b",
            activeforeground="#34d399",
            font=("Segoe UI", 8, "bold"),
        ).pack(side="left", padx=(0, 6))

        self.start_btn = tk.Button(
            controls,
            text="START",
            bg="#10b981",
            fg="#0f172a",
            font=("Segoe UI", 8, "bold"),
            relief="flat",
            padx=8,
            pady=2,
            command=self.start_stream,
        )
        self.start_btn.pack(side="left", padx=2)

        self.pause_btn = tk.Button(
            controls,
            text="PAUSE",
            bg="#0ea5e9",
            fg="#0f172a",
            font=("Segoe UI", 8, "bold"),
            relief="flat",
            padx=8,
            pady=2,
            command=self.toggle_pause,
        )
        self.pause_btn.pack(side="left", padx=2)

        self.stop_btn = tk.Button(
            controls,
            text="STOP",
            bg="#ef4444",
            fg="#ffffff",
            font=("Segoe UI", 8, "bold"),
            relief="flat",
            padx=8,
            pady=2,
            state="disabled",
            command=self.stop_stream,
        )
        self.stop_btn.pack(side="left", padx=2)

        tk.Button(
            controls,
            text="UDP TEST",
            bg="#8b5cf6",
            fg="#ffffff",
            font=("Segoe UI", 8, "bold"),
            relief="flat",
            padx=7,
            pady=2,
            command=self.send_udp_test_burst,
        ).pack(side="left", padx=2)

        tk.Button(
            controls,
            text="STORM",
            bg="#f59e0b",
            fg="#0f172a",
            font=("Segoe UI", 8, "bold"),
            relief="flat",
            padx=7,
            pady=2,
            command=self.trigger_resonance_storm_test,
        ).pack(side="left", padx=2)

        tk.Button(
            controls,
            text="EXPORT",
            bg="#3b82f6",
            fg="#ffffff",
            font=("Segoe UI", 8, "bold"),
            relief="flat",
            padx=7,
            pady=2,
            command=self.export_memory,
        ).pack(side="left", padx=2)

        tk.Button(
            controls,
            text="CLEAR",
            bg="#475569",
            fg="#ffffff",
            font=("Segoe UI", 8, "bold"),
            relief="flat",
            padx=7,
            pady=2,
            command=self.clear_all,
        ).pack(side="left", padx=2)

        kpi_row = ttk.Frame(self)
        kpi_row.pack(fill="x", padx=14, pady=(0, 7))
        self.kpi_gen = self._create_card(kpi_row, "GEN / MEM BANK", "0 / 1000")
        self.kpi_res = self._create_card(
            kpi_row, "TEMPORAL RESONANCE", "0 (T=0)"
        )
        self.kpi_storm = self._create_card(kpi_row, "STORM DETECTOR", "CALM 0%")
        self.kpi_drift = self._create_card(
            kpi_row, "DRIFT -> T+1 (TTA)", "0.00->0.00 (SAFE)"
        )
        self.kpi_twin = self._create_card(
            kpi_row, "SHADOW TWIN COH", "1.00 (0 BIF)"
        )
        self.kpi_heal = self._create_card(
            kpi_row, "SELF-HEALED", "0 str / 0 cod"
        )
        self.kpi_nov = self._create_card(kpi_row, "NOVELTY INDEX", "1.00 (0)")
        self.kpi_pop = self._create_card(
            kpi_row, "POP BEST / MEAN", "1.00 / 1.00"
        )

        inspector = ttk.Frame(self, style="Card.TFrame", padding=8)
        inspector.pack(fill="x", padx=14, pady=(0, 7))

        self.primary_lbl = ttk.Label(
            inspector,
            text="5' PRIMARY      : ---",
            background="#1e293b",
            foreground="#38bdf8",
            font=("Consolas", 9, "bold"),
        )
        self.primary_lbl.pack(anchor="w")

        self.comp_lbl = ttk.Label(
            inspector,
            text="3' COMPLEMENT   : ---",
            background="#1e293b",
            foreground="#a78bfa",
            font=("Consolas", 9, "bold"),
        )
        self.comp_lbl.pack(anchor="w", pady=(1, 0))

        self.shadow_lbl = ttk.Label(
            inspector,
            text="SHADOW TWIN     : ---",
            background="#1e293b",
            foreground="#e879f9",
            font=("Consolas", 9, "bold"),
        )
        self.shadow_lbl.pack(anchor="w", pady=(1, 0))

        self.elite_lbl = ttk.Label(
            inspector,
            text="POPULATION ELITE: ---",
            background="#1e293b",
            foreground="#fbbf24",
            font=("Consolas", 9, "bold"),
        )
        self.elite_lbl.pack(anchor="w", pady=(1, 0))

        self.explain_lbl = ttk.Label(
            inspector,
            text="SELF-EXPLAINING : ---",
            background="#1e293b",
            foreground="#34d399",
            font=("Consolas", 9, "bold"),
        )
        self.explain_lbl.pack(anchor="w", pady=(1, 0))

        self.weights_lbl = ttk.Label(
            inspector,
            text="LEARNED WEIGHTS : Int:0.30 Div:0.22 Mem:0.18 Aln:0.12 Shd:0.10 Nov:0.08",
            background="#1e293b",
            foreground="#94a3b8",
            font=("Consolas", 8, "bold"),
        )
        self.weights_lbl.pack(anchor="w", pady=(1, 0))

        self.cot_lbl = ttk.Label(
            inspector,
            text="CHAIN-OF-THOUGHT: Awaiting live PID/port or telemetry stream...",
            background="#0f172a",
            foreground="#7dd3fc",
            font=("Consolas", 8, "bold"),
            padding=(6, 4),
        )
        self.cot_lbl.pack(fill="x", pady=(4, 0))

        vis_row = ttk.Frame(self)
        vis_row.pack(fill="x", padx=14, pady=(0, 7))

        wave_card = ttk.Frame(vis_row, style="Card.TFrame", padding=8)
        wave_card.pack(side="left", fill="both", expand=True, padx=(0, 6))
        ttk.Label(
            wave_card,
            text="PRIME WAVEFORM, SHADOW TWIN & 5-STEP DRIFT HORIZON CONE (Cyan=Sig | Purple=Twin | Amber=5-Step Forecast)",
            style="CardTitle.TLabel",
        ).pack(anchor="w", pady=(0, 4))
        self.canvas = tk.Canvas(
            wave_card, height=155, bg="#0b1120", highlightthickness=0
        )
        self.canvas.pack(fill="both", expand=True)
        self.canvas.bind("<Configure>", lambda e: self._draw_waveform())

        heat_card = ttk.Frame(vis_row, style="Card.TFrame", padding=8)
        heat_card.pack(side="right", fill="y", padx=(6, 0))
        ttk.Label(
            heat_card,
            text="WEIGHTED CODON MEMORY & HEALING MAP",
            style="CardTitle.TLabel",
        ).pack(anchor="w", pady=(0, 4))
        self.heatmap_canvas = tk.Canvas(
            heat_card, width=340, height=155, bg="#0b1120", highlightthickness=0
        )
        self.heatmap_canvas.pack(fill="both", expand=True)

        table_frame = ttk.Frame(self, style="Card.TFrame", padding=8)
        table_frame.pack(fill="both", expand=True, padx=14, pady=(0, 12))
        cols = (
            "gen",
            "src",
            "primary_dna",
            "shadow_coh",
            "resonance",
            "horizon_fc",
            "heal_status",
            "cot_trace",
        )
        self.tree = ttk.Treeview(
            table_frame, columns=cols, show="headings", height=7
        )
        headers = {
            "gen": ("Gen", 48),
            "src": ("Src", 78),
            "primary_dna": ("5' Primary Strand", 165),
            "shadow_coh": ("Twin Coh", 78),
            "resonance": ("Resonance / Storm", 130),
            "horizon_fc": ("5-Step Horizon", 125),
            "heal_status": ("Verify / Auto-Heal", 140),
            "cot_trace": ("Chain-of-Thought & Prime Decoder Trace", 500),
        }
        for col, (title, width) in headers.items():
            self.tree.heading(col, text=title)
            self.tree.column(col, width=width, anchor="w")

        scrollbar = ttk.Scrollbar(
            table_frame, orient="vertical", command=self.tree.yview
        )
        self.tree.configure(yscrollcommand=scrollbar.set)
        self.tree.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")

    def _create_card(self, parent, title, initial_val):
        card = ttk.Frame(parent, style="Card.TFrame", padding=6)
        card.pack(side="left", fill="x", expand=True, padx=3)
        ttk.Label(card, text=title, style="CardTitle.TLabel").pack(anchor="w")
        lbl = ttk.Label(card, text=initial_val, style="CardVal.TLabel")
        lbl.pack(anchor="w", pady=(2, 0))
        return lbl

    def _on_mode_selected(self, _event=None):
        if self.mode_var.get() == "File Replay":
            path = filedialog.askopenfilename(
                title="Select Binary/Text File for DNA-Prime Stream Replay"
            )
            if path:
                self.replay_file_path = path
                self.status_lbl.config(
                    text=f"REPLAY FILE: {os.path.basename(path)}",
                    foreground="#38bdf8",
                )

    def toggle_pause(self):
        self.paused = not self.paused
        if self.paused:
            self.pause_btn.config(text="RESUME", bg="#fbbf24")
            self.status_lbl.config(
                text="STATUS: PAUSED (INSPECTING)", foreground="#fbbf24"
            )
        else:
            self.pause_btn.config(text="PAUSE", bg="#0ea5e9")
            self.status_lbl.config(
                text=f"STATUS: RUNNING ({self.mode_var.get()})",
                foreground="#34d399",
            )

    def start_stream(self):
        if self.worker and self.worker.is_alive():
            self.stop_event.set()
            self.worker.join(timeout=0.5)
        self.stop_event.clear()
        self.paused = False
        self.pause_btn.config(text="PAUSE", bg="#0ea5e9")

        mode = self.mode_var.get()
        if mode == "File Replay" and not self.replay_file_path:
            self._on_mode_selected()

        host = self.host_var.get().strip() or "127.0.0.1"
        try:
            port = int(self.port_var.get().strip())
        except ValueError:
            port = 9955
            self.port_var.set("9955")

        self.worker = IngestionWorker(
            mode=mode,
            host=host,
            port=port,
            interval_ms=220,
            out_queue=self.in_queue,
            stop_event=self.stop_event,
            replay_path=self.replay_file_path,
        )
        self.worker.start()
        self.start_btn.config(state="disabled")
        self.stop_btn.config(state="normal")
        self.status_lbl.config(
            text=f"STATUS: RUNNING ({mode})", foreground="#34d399"
        )

    def stop_stream(self):
        self.stop_event.set()
        if self.worker and self.worker.is_alive():
            self.worker.join(timeout=0.5)
        self.paused = False
        self.pause_btn.config(text="PAUSE", bg="#0ea5e9")
        self.start_btn.config(state="normal")
        self.stop_btn.config(state="disabled")
        self.status_lbl.config(text="STATUS: STOPPED", foreground="#f87171")

    def send_udp_test_burst(self):
        if self.mode_var.get() != "UDP Listener" or not (
            self.worker and self.worker.is_alive()
        ):
            self.mode_var.set("UDP Listener")
            self.start_stream()
            time.sleep(0.15)

        host = self.host_var.get().strip() or "127.0.0.1"
        try:
            port = int(self.port_var.get().strip())
        except ValueError:
            port = 9955

        def _burst():
            sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            try:
                for i in range(12):
                    payload = struct.pack(
                        ">Q", random.randint(10_000, 9_999_999) + i
                    )
                    sock.sendto(payload, (host, port))
                    time.sleep(0.06)
            finally:
                sock.close()

        threading.Thread(target=_burst, daemon=True).start()

    def trigger_resonance_storm_test(self):
        periodic_vals = [104729, 224737, 350377, 104729, 224737, 350377]
        for idx in range(18):
            val = periodic_vals[idx % len(periodic_vals)]
            raw = struct.pack(">Q", val)
            meta = {
                "pid": os.getpid(),
                "direction": "IN",
                "lport": 9955,
                "rport": val & 0xFFFF,
                "nbytes": 64,
            }
            try:
                self.in_queue.put_nowait(("STORM_INJ", raw, val, meta))
            except queue.Full:
                break

    def clear_all(self):
        for item in self.tree.get_children():
            self.tree.delete(item)
        self.generation = 0
        self.verified_count = 0
        self.fault_count = 0

        STRAND_SHORTCUT_CACHE.clear()
        self.prime_decoder.clear()
        self.resonance_engine.clear()
        self.learning_memory.clear()
        self.drift_forecaster.clear()
        self.shadow_twin.clear()
        self.strand_healer.clear()
        self.policy_learner.clear()
        self.novelty_detector.clear()
        self.population.clear()

        self.codon_counts.clear()
        self.fault_locations.clear()
        self.history_raw.clear()
        self.history_mut.clear()
        self.history_shadow.clear()
        self.history_drift.clear()
        self.history_forecast.clear()
        self.canvas.delete("all")
        self.heatmap_canvas.delete("all")

        self.cache_banner.config(text="DNA CACHE: 0.0%")
        self.kpi_gen.config(text="0 / 1000")
        self.kpi_res.config(text="0 (T=0)")
        self.kpi_storm.config(text="CALM 0%", foreground="#f8fafc")
        self.kpi_drift.config(text="0.00->0.00 (SAFE)")
        self.kpi_twin.config(text="1.00 (0 BIF)", foreground="#f8fafc")
        self.kpi_heal.config(text="0 str / 0 cod")
        self.kpi_nov.config(text="1.00 (0)")
        self.kpi_pop.config(text="1.00 / 1.00")
        self.storm_banner.config(
            text="RESONANCE FIELD: CALM", foreground="#38bdf8"
        )
        self.shadow_banner.config(
            text="SHADOW TWIN: COHERENT", foreground="#c084fc"
        )
        self.weights_lbl.config(
            text=f"LEARNED WEIGHTS : {self.policy_learner.summary_str()}"
        )
        self.cot_lbl.config(
            text="CHAIN-OF-THOUGHT: Memory, shortcut cache & policy weights cleared."
        )

    def _poll_queue(self):
        if not self.paused:
            processed = 0
            while not self.in_queue.empty() and processed < 25:
                item = self.in_queue.get_nowait()
                src, raw_bytes, numeric_hint = item[0], item[1], item[2]
                meta = item[3] if len(item) > 3 else {}
                processed += 1
                if src == "PORT_BOUND":
                    self.port_var.set(str(numeric_hint))
                    self.status_lbl.config(
                        text=f"STATUS: UDP LISTENING ON {self.host_var.get()}:{numeric_hint}",
                        foreground="#34d399",
                    )
                    continue
                if src == "ERR":
                    msg = raw_bytes.decode("utf-8", errors="ignore")
                    self.status_lbl.config(
                        text=f"ERROR: {msg}", foreground="#f87171"
                    )
                    continue
                self._process_sample(src, raw_bytes, numeric_hint, meta)

            if processed > 0:
                self._draw_waveform()
                self._draw_heatmap()
        self.after(60, self._poll_queue)

    def _process_sample(
        self,
        src: str,
        raw_bytes: bytes,
        numeric_hint: int,
        meta: Dict[str, Any],
    ):
        self.generation += 1
        now_ns = time.perf_counter_ns()
        dt_ms = (now_ns - self.last_sample_ns) / 1_000_000.0
        self.last_sample_ns = now_ns

        pid = int(meta.get("pid", os.getpid()))
        direction = str(meta.get("direction", "IN"))
        lport = int(meta.get("lport", numeric_hint & 0xFFFF))
        rport = int(meta.get("rport", (numeric_hint >> 16) & 0xFFFF))
        nbytes = int(meta.get("nbytes", len(raw_bytes)))

        decoded_prime = self.prime_decoder.decode_event(
            pid=pid,
            direction=direction,
            lport=lport,
            rport=rport,
            nbytes=nbytes,
            dt_ms=dt_ms,
        )

        primary = DNAPrimeStrand.from_bytes(raw_bytes)
        comp = primary.complement()
        rev_comp = primary.reverse_complement()

        if self.fault_var.get() and random.random() < 0.35:
            comp = comp.mutate(rate=0.25)

        comp, ok, verify_msg, bad_indices, was_healed = (
            self.strand_healer.inspect_and_heal(
                primary=primary,
                comp=comp,
                auto_heal_enabled=self.auto_heal_var.get(),
                codon_weights=self.learning_memory.codon_weights,
            )
        )
        if ok:
            self.verified_count += 1
        if bad_indices:
            self.fault_count += 1
            for idx in bad_indices:
                self.fault_locations[idx] += 1

        self.codon_drift = primary.hamming_drift(self.prev_strand)
        forecast_1, drift_trend, traj_5, tta_gens = (
            self.drift_forecaster.update(self.codon_drift)
        )
        prior_strand = self.prev_strand
        self.prev_strand = primary

        primes = primary.to_primes()
        mod_sig = primary.modular_signature()
        is_res_hit, res_lag, storm_density = self.resonance_engine.observe(
            self.generation, mod_sig
        )

        novelty_score, is_novel = self.novelty_detector.evaluate(primary)

        shadow_strand, shadow_coh, shadow_bifurcation = self.shadow_twin.step(
            observed=primary, mutation_rate=self.mut_var.get()
        )

        self.policy_learner.update(
            pred_error=self.drift_forecaster.last_prediction_error,
            was_healed=was_healed,
            storm_active=self.resonance_engine.storm_active,
            is_novel=is_novel,
            shadow_bifurcation=shadow_bifurcation,
        )

        self.fitness_score, fit_explanation = (
            EvolutionaryPopulation.explain_fitness(
                primary,
                primary,
                shadow_strand,
                self.learning_memory.codon_weights,
                self.novelty_detector,
                self.policy_learner.weights,
            )
        )

        eff_mut_rate, mut_regime = self.adaptive_mutator.compute_rate(
            user_base=self.mut_var.get(),
            fitness=self.fitness_score,
            forecast_drift=forecast_1,
            novelty=novelty_score,
            storm_active=self.resonance_engine.storm_active,
            shadow_bifurcation=shadow_bifurcation,
            preset=self.preset_var.get(),
        )

        elite_strand, pop_best, pop_mean, elite_exp = self.population.step(
            observed=primary,
            shadow_twin=shadow_strand,
            mutation_rate=eff_mut_rate,
            codon_weights=self.learning_memory.codon_weights,
            novelty_detector=self.novelty_detector,
            policy_weights=self.policy_learner.weights,
        )
        mut_sig = elite_strand.modular_signature()

        reward = (
            self.fitness_score
            * (1.25 if is_res_hit else 1.0)
            * (1.15 if is_novel else 1.0)
            * (1.10 if was_healed else 1.0)
        )
        self.codon_counts.update(primary.codons())
        _, next_seq_conf = self.learning_memory.predict_next_strand(primary)

        cot_trace = ChainOfThoughtReasoner.synthesize(
            gen=self.generation,
            src=src,
            drift=self.codon_drift,
            forecast_1=forecast_1,
            trend=drift_trend,
            tta=tta_gens,
            shadow_coh=shadow_coh,
            bifurcation=shadow_bifurcation,
            heal_status=verify_msg,
            mut_regime=mut_regime,
            eff_mut=eff_mut_rate,
            next_strand_conf=next_seq_conf,
            prime_cot=str(decoded_prime["cot_chain"]),
        )

        res_label = (
            f"HIT(lag={res_lag})"
            if is_res_hit
            else f"T={self.resonance_engine.dominant_period}"
        )
        if self.resonance_engine.storm_active:
            res_label = f"STORM {storm_density*100:.0f}%!"

        record = {
            "generation": self.generation,
            "timestamp": datetime.now().isoformat(),
            "source": src,
            "pid": pid,
            "direction": direction,
            "lport": lport,
            "rport": rport,
            "nbytes": nbytes,
            "dt_ms": round(dt_ms, 2),
            "pid_port_dna": decoded_prime["dna"],
            "pid_port_primes": decoded_prime["primes"],
            "exact_prime_product": decoded_prime["exact_product"],
            "shared_gcd": decoded_prime["shared_gcd"],
            "emergent_primes": decoded_prime["emergent_primes"],
            "shortcut_tag": decoded_prime["shortcut_tag"],
            "cache_hit_rate": round(STRAND_SHORTCUT_CACHE.hit_rate, 4),
            "log_prime_energy": decoded_prime["log_prime_energy"],
            "delta_energy": decoded_prime["delta_energy"],
            "crt_residues": decoded_prime["crt_residues"],
            "changed_moduli": decoded_prime["changed_moduli"],
            "primary_dna": primary.seq,
            "elite_dna": elite_strand.seq,
            "shadow_twin_dna": shadow_strand.seq,
            "complement_dna": comp.seq,
            "reverse_complement": rev_comp.seq,
            "prime_factors": primes,
            "modular_signature": mod_sig,
            "elite_signature": mut_sig,
            "shadow_signature": self.shadow_twin.shadow_sig,
            "shadow_coherence": shadow_coh,
            "shadow_bifurcation": shadow_bifurcation,
            "fitness": self.fitness_score,
            "fitness_explanation": fit_explanation,
            "learned_policy_weights": dict(self.policy_learner.weights),
            "pop_best_fitness": pop_best,
            "pop_mean_fitness": pop_mean,
            "codon_drift": round(self.codon_drift, 3),
            "forecast_5_step": traj_5,
            "drift_acceleration": self.drift_forecaster.acceleration,
            "tta_generations": tta_gens,
            "drift_trend": drift_trend,
            "novelty": novelty_score,
            "is_novel": is_novel,
            "adaptive_mut_rate": eff_mut_rate,
            "mut_regime": mut_regime,
            "resonance_hit": is_res_hit,
            "resonance_lag": res_lag,
            "dominant_period": self.resonance_engine.dominant_period,
            "storm_active": self.resonance_engine.storm_active,
            "storm_density": round(storm_density, 3),
            "verified": ok,
            "was_healed": was_healed,
            "status": verify_msg,
            "chain_of_thought": cot_trace,
        }
        self.learning_memory.add(
            record, primary, reward, prev_strand=prior_strand
        )

        self.history_raw.append(mod_sig / MODULUS)
        self.history_mut.append(mut_sig / MODULUS)
        self.history_shadow.append(self.shadow_twin.shadow_sig / MODULUS)
        self.history_drift.append(self.codon_drift)
        self.history_forecast.append(forecast_1)
        for hist in (
            self.history_raw,
            self.history_mut,
            self.history_shadow,
            self.history_drift,
            self.history_forecast,
        ):
            if len(hist) > 100:
                hist.pop(0)

        self.cache_banner.config(
            text=f"DNA CACHE: {STRAND_SHORTCUT_CACHE.hit_rate*100:.1f}%"
        )
        self.kpi_gen.config(
            text=f"{self.generation} / {len(self.learning_memory.records)}"
        )
        self.kpi_res.config(
            text=f"{self.resonance_engine.total_hits} (T={self.resonance_engine.dominant_period})"
        )
        if self.resonance_engine.storm_active:
            self.kpi_storm.config(
                text=f"STORM {storm_density*100:.0f}%", foreground="#f59e0b"
            )
            self.storm_banner.config(
                text=f"STORM ACTIVE ({storm_density*100:.0f}% | T={self.resonance_engine.dominant_period})",
                foreground="#f59e0b",
            )
        else:
            self.kpi_storm.config(
                text=f"CALM {storm_density*100:.0f}%", foreground="#34d399"
            )
            self.storm_banner.config(
                text="RESONANCE FIELD: CALM", foreground="#38bdf8"
            )

        tta_display = f"TTA:{tta_gens}g" if tta_gens is not None else "SAFE"
        self.kpi_drift.config(
            text=f"{self.codon_drift:.2f}->{forecast_1:.2f} ({tta_display})",
            foreground="#f59e0b"
            if (tta_gens is not None and tta_gens <= 5)
            else "#f8fafc",
        )

        self.kpi_twin.config(
            text=f"{shadow_coh:.2f} ({self.shadow_twin.bifurcation_count} BIF)",
            foreground="#f87171" if shadow_bifurcation else "#e879f9",
        )
        if shadow_bifurcation:
            self.shadow_banner.config(
                text=f"SHADOW BIFURCATION (COH={shadow_coh:.2f})",
                foreground="#f87171",
            )
        else:
            self.shadow_banner.config(
                text=f"SHADOW TWIN: COHERENT ({shadow_coh:.2f})",
                foreground="#c084fc",
            )

        self.kpi_heal.config(
            text=f"{self.strand_healer.healed_strands} str / {self.strand_healer.healed_codons} cod",
            foreground="#34d399" if was_healed else "#f8fafc",
        )
        self.kpi_nov.config(
            text=f"{novelty_score:.2f} ({self.novelty_detector.novelty_events})"
        )
        self.kpi_pop.config(text=f"{pop_best:.2f} / {pop_mean:.2f}")

        g5 = " ".join(primary.codons())
        g3 = " ".join(comp.codons())
        gs = " ".join(shadow_strand.codons())
        ge = " ".join(elite_strand.codons())
        self.primary_lbl.config(
            text=f"5' PRIMARY      : {g5}  | PID/PORT DNA: {decoded_prime['dna']} primes={decoded_prime['primes']} [{decoded_prime['shortcut_tag']}]"
        )
        self.comp_lbl.config(
            text=f"3' COMPLEMENT   : {g3}  [{verify_msg}]  | GCD={decoded_prime['shared_gcd']} new={decoded_prime['emergent_primes']}"
        )
        self.shadow_lbl.config(
            text=f"SHADOW TWIN     : {gs}  |  COHERENCE: {shadow_coh:.2f}  | E={decoded_prime['log_prime_energy']} (dE={decoded_prime['delta_energy']:+.3f})"
        )
        self.elite_lbl.config(
            text=f"POPULATION ELITE: {ge}  |  ELITE {elite_exp}"
        )
        self.explain_lbl.config(
            text=f"SELF-EXPLAINING : {fit_explanation}  |  REGIME: {mut_regime}@{eff_mut_rate:.2f}"
        )
        self.weights_lbl.config(
            text=f"LEARNED WEIGHTS : {self.policy_learner.summary_str()}  (Updates: {self.policy_learner.updates})"
        )
        self.cot_lbl.config(text=f"CHAIN-OF-THOUGHT: {cot_trace}")

        try:
            self.tree.insert(
                "",
                0,
                values=(
                    self.generation,
                    src,
                    g5,
                    f"{shadow_coh:.2f}{'!BIF' if shadow_bifurcation else ''}",
                    res_label,
                    f"{traj_5[0]:.2f}->{traj_5[-1]:.2f}",
                    verify_msg,
                    cot_trace,
                ),
            )
            children = self.tree.get_children()
            if len(children) > 120:
                self.tree.delete(children[-1])
        except tk.TclError:
            pass

    def _draw_waveform(self):
        self.canvas.delete("all")
        w = self.canvas.winfo_width()
        h = self.canvas.winfo_height()
        if w < 20 or h < 20 or len(self.history_raw) < 2:
            return

        for frac in (0.25, 0.5, 0.75):
            y = h * frac
            self.canvas.create_line(0, y, w, y, fill="#1e293b", dash=(3, 3))

        hist_w = w * 0.86
        n = len(self.history_raw)
        step_x = hist_w / max(1, n - 1)
        raw_pts: List[float] = list()
        shd_pts: List[float] = list()
        fc_pts: List[float] = list()

        for i in range(n):
            x = i * step_x
            y_raw = h - (self.history_raw[i] * (h - 20) + 10)
            y_shd = h - (self.history_shadow[i] * (h - 20) + 10)
            y_fc = h - (self.history_forecast[i] * (h - 20) + 10)
            raw_pts.extend((x, y_raw))
            shd_pts.extend((x, y_shd))
            fc_pts.extend((x, y_fc))

        self.canvas.create_line(
            hist_w, 0, hist_w, h, fill="#334155", dash=(2, 2)
        )
        self.canvas.create_text(
            hist_w + 6,
            10,
            anchor="w",
            text="t+1..t+5",
            fill="#f59e0b",
            font=("Consolas", 7, "bold"),
        )

        if len(raw_pts) > 3:
            self.canvas.create_line(
                *raw_pts, fill="#38bdf8", width=4, stipple="gray50", smooth=True
            )
            self.canvas.create_line(
                *raw_pts, fill="#38bdf8", width=2, smooth=True
            )
        if len(shd_pts) > 3:
            self.canvas.create_line(
                *shd_pts, fill="#c084fc", width=2, smooth=True
            )
        if len(fc_pts) > 3:
            self.canvas.create_line(
                *fc_pts, fill="#f59e0b", width=2, dash=(4, 2), smooth=True
            )

        traj = self.drift_forecaster.trajectory
        band = self.drift_forecaster.confidence_band
        if traj:
            fut_step_x = (w - hist_w - 8) / 5.0
            fut_pts: List[float] = [hist_w, fc_pts[-1]]
            upper_pts: List[float] = [hist_w, fc_pts[-1]]
            lower_pts: List[float] = [hist_w, fc_pts[-1]]
            for idx, val in enumerate(traj):
                fx = hist_w + (idx + 1) * fut_step_x
                fy = h - (val * (h - 20) + 10)
                fy_up = h - (min(1.0, val + band) * (h - 20) + 10)
                fy_lo = h - (max(0.0, val - band) * (h - 20) + 10)
                fut_pts.extend((fx, fy))
                upper_pts.extend((fx, fy_up))
                lower_pts.extend((fx, fy_lo))
                self.canvas.create_oval(
                    fx - 2, fy - 2, fx + 2, fy + 2, fill="#fbbf24", outline=""
                )
            self.canvas.create_line(
                *fut_pts, fill="#fbbf24", width=2, dash=(2, 2)
            )
            self.canvas.create_line(
                *upper_pts, fill="#78350f", width=1, dash=(2, 2)
            )
            self.canvas.create_line(
                *lower_pts, fill="#78350f", width=1, dash=(2, 2)
            )

    def _draw_heatmap(self):
        self.heatmap_canvas.delete("all")
        top_codons = sorted(
            self.learning_memory.codon_weights.items(),
            key=lambda x: x[1],
            reverse=True,
        )[:5]
        if not top_codons:
            return

        max_w = max(1.0, top_codons[0][1])
        y = 8
        for codon, weight in top_codons:
            prime_val = CODON_TO_PRIME[codon]
            bar_w = int((weight / max_w) * 160)
            self.heatmap_canvas.create_text(
                8,
                y + 6,
                anchor="w",
                text=f"{codon} (p={prime_val:<3})",
                fill="#e2e8f0",
                font=("Consolas", 8, "bold"),
            )
            self.heatmap_canvas.create_rectangle(
                108, y, 108 + bar_w, y + 11, fill="#34d399", outline=""
            )
            self.heatmap_canvas.create_text(
                276,
                y + 6,
                anchor="w",
                text=f"w={weight:.2f}",
                fill="#94a3b8",
                font=("Consolas", 8),
            )
            y += 18

        fault_summary = (
            ", ".join(
                f"@{k}:{v}" for k, v in sorted(self.fault_locations.items())[:4]
            )
            if self.fault_locations
            else "None"
        )
        self.heatmap_canvas.create_line(
            8, 104, 332, 104, fill="#334155", dash=(2, 2)
        )
        self.heatmap_canvas.create_text(
            8,
            118,
            anchor="w",
            text=f"FAULTS ({self.fault_count}): {fault_summary}",
            fill="#fca5a5" if self.fault_count else "#34d399",
            font=("Consolas", 8, "bold"),
        )
        self.heatmap_canvas.create_text(
            8,
            136,
            anchor="w",
            text=f"AUTO-HEALED: {self.strand_healer.healed_strands} strands ({self.strand_healer.healed_codons} codons)",
            fill="#38bdf8",
            font=("Consolas", 8, "bold"),
        )

    def export_memory(self):
        if not self.learning_memory.records:
            messagebox.showinfo(
                "Export", "No DNA strands in weighted memory bank yet."
            )
            return
        records = list(self.learning_memory.records)
        path = filedialog.asksaveasfilename(
            defaultextension=".json",
            filetypes=[("JSON File", "*.json"), ("CSV File", "*.csv")],
            initialfile=f"dna_prime_v8_{datetime.now().strftime('%Y%m%d_%H%M%S')}",
        )
        if not path:
            return
        if path.lower().endswith(".csv"):
            with open(path, "w", newline="", encoding="utf-8") as f:
                writer = csv.DictWriter(f, fieldnames=list(records[0].keys()))
                writer.writeheader()
                writer.writerows(records)
        else:
            with open(path, "w", encoding="utf-8") as f:
                json.dump(records, f, indent=2)
        messagebox.showinfo(
            "Export Complete",
            f"Exported {len(records)} cognitive DNA-Prime records to:\n{path}",
        )

    def _on_close(self):
        self.stop_event.set()
        if self.worker and self.worker.is_alive():
            self.worker.join(timeout=0.5)
        self.destroy()


def main():
    app = DNAPrimeWorkbenchV8()
    app.mainloop()


if __name__ == "__main__":
    main()
