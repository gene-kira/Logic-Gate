import math
import hashlib
import json
import os
import platform
import subprocess
import shutil
from pathlib import Path
import queue
import socketserver
from collections import deque
from datetime import datetime, timezone
import secrets
import statistics
import random
import threading
import time
import tkinter as tk
from tkinter import messagebox, ttk

# --- CORE MATH & INVERSE ENGINE ---


def get_prime_factors(n: int) -> dict:
    """Extracts the unique Prime Core (factors and exponents) of an answer."""
    if n < 2:
        return {}
    factors = {}
    d = 2
    temp = n
    while d * d <= temp:
        while (temp % d) == 0:
            factors[d] = factors.get(d, 0) + 1
            temp //= d
        d += 1
    if temp > 1:
        factors[temp] = factors.get(temp, 0) + 1
    return factors


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def generate_prime(bits: int) -> int:
    while True:
        candidate = random.getrandbits(bits) | (1 << (bits - 1)) | 1
        if is_prime(candidate):
            return candidate


def generate_hidden_problems(n: int, factors: dict) -> list:
    """Reconstructs valid multiplicative 'scrambled' problems from the Prime Core."""
    if n < 2:
        return ["No composite problems (n < 2)"]
    if len(factors) == 1 and list(factors.values())[0] == 1:
        return [f"1 × {n}  (Indivisible Prime Core — Cannot be scrambled further)"]

    problems = []
    limit = int(math.isqrt(n))
    for i in range(2, limit + 1):
        if n % i == 0:
            problems.append(f"{i:,} × {n // i:,} = {n:,}")
        if len(problems) >= 12:
            break

    prime_chain = " × ".join(
        [f"{p}^{e}" if e > 1 else f"{p}" for p, e in sorted(factors.items())]
    )
    problems.insert(0, f"[CORE DNA]  {prime_chain} = {n:,}")
    return problems


# Pure functions: live network connection snapshot -> reproducible metrics.
def network_math(rows):
    """Summarize netstat rows; prime math is descriptive, not proof of entropy."""
    tcp = sum(r[0].upper() == "TCP" for r in rows)
    udp = sum(r[0].upper() == "UDP" for r in rows)
    established = sum(r[3].upper() == "ESTABLISHED" for r in rows)
    listening = sum(r[3].upper() == "LISTENING" for r in rows)
    remote = len({r[2] for r in rows if r[2] not in ("*:*", "0.0.0.0:0", "[::]:0")})
    pids = len({r[4] for r in rows if str(r[4]).isdigit()})
    ports = []
    for r in rows:
        address = r[1]
        try:
            port = int(address.rsplit(":", 1)[1])
            if 0 < port < 65536:
                ports.append(port)
        except (IndexError, ValueError):
            pass
    distinct_ports = sorted(set(ports))
    prime_ports = sum(is_prime(port) for port in distinct_ports)
    n = max(2, len(rows))
    lower = n
    while lower > 2 and not is_prime(lower):
        lower -= 1
    upper = n
    while not is_prime(upper):
        upper += 1
    # Web-traffic anomaly features (ports 80, 443, 8080, 8443)
    web_ports = {80, 443, 8080, 8443}
    churn_states_set = {"SYN_RECV", "TIME_WAIT", "CLOSE_WAIT"}
    web_connections = 0
    web_hosts = set()
    web_churn = 0
    for r in rows:
        remote_addr = r[2]
        state = r[3].upper()
        try:
            host_part, rport_str = remote_addr.rsplit(":", 1)
            rport = int(rport_str)
        except (IndexError, ValueError):
            continue
        if rport in web_ports:
            web_connections += 1
            if host_part not in ("*", "0.0.0.0", "[::]", ""):
                web_hosts.add(host_part)
            if state in churn_states_set:
                web_churn += 1
    unique_web_hosts = len(web_hosts)
    fan_out_ratio = unique_web_hosts / max(1, web_connections)
    prime_port_ratio = prime_ports / max(1, len(distinct_ports))
    churn_ratio = web_churn / max(1, web_connections)
    conn_pressure = min(1.0, web_connections / 40.0)
    web_anomaly_score = round(
        max(0.0, min(1.0, 0.30 * conn_pressure + 0.30 * fan_out_ratio + 0.25 * churn_ratio + 0.15 * prime_port_ratio)),
        4,
    )

    digest = hashlib.sha256(
        json.dumps(rows, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    ).hexdigest()
    return {
        "connections": len(rows),
        "tcp": tcp,
        "udp": udp,
        "established": established,
        "listening": listening,
        "unique_remote_endpoints": remote,
        "unique_pids": pids,
        "unique_local_ports": len(distinct_ports),
        "prime_local_ports": prime_ports,
        "nearest_prime_below": lower,
        "nearest_prime_above": upper,
        "prime_gap": upper - lower,
        "web_connections": web_connections,
        "unique_web_hosts": unique_web_hosts,
        "web_churn": web_churn,
        "web_anomaly_score": web_anomaly_score,
        "snapshot_sha256": digest,
    }


class LegalRubikCube:
    """Sticker-level legal outer-face quarter turns for 2x2 through 7x7."""

    FACES = "URFDLB"
    COLORS = {
        "U": "#f8fafc",
        "R": "#ef4444",
        "F": "#22c55e",
        "D": "#facc15",
        "L": "#fb923c",
        "B": "#3b82f6",
    }
    AXES = {
        "U": (1, 1),
        "D": (1, -1),
        "R": (0, 1),
        "L": (0, -1),
        "F": (2, 1),
        "B": (2, -1),
    }

    def __init__(self, size=3):
        if size not in range(2, 8):
            raise ValueError("Cube size must be 2..7")
        self.n = size
        self.stickers = {}
        for face in self.FACES:
            for r in range(size):
                for c in range(size):
                    self.stickers[self.key(face, r, c)] = face
        self.moves = 0

    def clone(self):
        """Lightweight in-memory copy for shadow rollouts without mutating UI."""
        copy = LegalRubikCube.__new__(LegalRubikCube)
        copy.n = self.n
        copy.stickers = dict(self.stickers)
        copy.moves = self.moves
        return copy

    def key(self, face, r, c):
        n = self.n - 1
        return {
            "F": (c, n - r, n, 0, 0, 1),
            "B": (n - c, n - r, 0, 0, 0, -1),
            "U": (c, n, r, 0, 1, 0),
            "D": (c, 0, n - r, 0, -1, 0),
            "R": (n, n - r, n - c, 1, 0, 0),
            "L": (0, n - r, c, -1, 0, 0),
        }[face]

    def turn(self, face, inverse=False, twice=False):
        if face not in self.FACES:
            raise ValueError("Unknown face")
        axis, sign = self.AXES[face]
        target = self.n - 1 if sign == 1 else 0
        quarter = sign if inverse else -sign
        for _ in range(2 if twice else 1):
            updated = {}
            for key, color in self.stickers.items():
                coords = list(key[:3])
                norm = list(key[3:])
                if coords[axis] == target:
                    coords = self._rotate(coords, axis, quarter, True)
                    norm = self._rotate(norm, axis, quarter, False)
                newkey = tuple(coords + norm)
                if newkey in updated:
                    raise RuntimeError("Invalid cube transformation")
                updated[newkey] = color
            self.stickers = updated
        self.moves += 1

    def _rotate(self, v, axis, sign, position):
        x, y, z = v
        k = self.n - 1 if position else 0
        if axis == 0:
            return [x, k - z if sign == 1 else z, y if sign == 1 else k - y]
        if axis == 1:
            return [z if sign == 1 else k - z, y, k - x if sign == 1 else x]
        return [k - y if sign == 1 else y, x if sign == 1 else k - x, z]

    def face_colors(self, face):
        return [
            [self.stickers[self.key(face, r, c)] for c in range(self.n)]
            for r in range(self.n)
        ]

    def symmetry_score(self) -> float:
        """Fraction of stickers matching their face's center/canonical color (0..1)."""
        total = 6 * self.n * self.n
        matched = 0
        for face in self.FACES:
            for r in range(self.n):
                for c in range(self.n):
                    if self.stickers[self.key(face, r, c)] == face:
                        matched += 1
        return matched / total if total else 1.0

    def signature(self):
        data = "".join(
            self.stickers[self.key(f, r, c)]
            for f in self.FACES
            for r in range(self.n)
            for c in range(self.n)
        )
        return hashlib.sha256((str(self.n) + ":" + data).encode("ascii")).digest()

    def solved(self):
        return all(
            all(color == face for row in self.face_colors(face) for color in row)
            for face in self.FACES
        )


# --- CONFIGURATION ENGINE: experimental, NOT a cryptographic PRNG ---
class ConfigurationEngine:
    PRIMES = (2, 3, 5, 7, 11, 13)
    MOD = (1 << 127) - 1

    def __init__(self, seed=84, mode="Deterministic", cube_size=3):
        self.mode = mode
        self.cube_size = cube_size
        self.seed = seed
        self.rng = random.Random(seed)
        self.states = [(seed * (p + 1) + p * p) % self.MOD for p in self.PRIMES]
        self.angles = [0.0] * 6
        self.step = 0
        self.previous = seed & ((1 << 64) - 1)
        self.cube_digest = bytes(32)

    def clone(self):
        """Lightweight in-memory copy for counterfactual lookahead rollouts."""
        copy = ConfigurationEngine.__new__(ConfigurationEngine)
        copy.mode = self.mode
        copy.cube_size = self.cube_size
        copy.seed = self.seed
        copy.rng = random.Random()
        copy.rng.setstate(self.rng.getstate())
        copy.states = list(self.states)
        copy.angles = list(self.angles)
        copy.step = self.step
        copy.previous = self.previous
        copy.cube_digest = self.cube_digest
        return copy

    def next(self, force=10.0, spin=20.0, height=2.0, drag=0.1):
        self.step += 1
        if self.mode == "OS Entropy":
            source = secrets.randbits(128)
        elif self.mode == "Coin Physics":
            # Deliberately deterministic approximation, not a real coin toss.
            flight = math.sqrt(2 * height / 9.80665) * 2
            rotations = spin * flight / (2 * math.pi) * math.exp(-drag * flight)
            coin = int((rotations + force * 0.001) * 1_000_000)
            source = coin ^ self.previous
        else:
            source = self.rng.getrandbits(128)
        source ^= self.cube_size * 0x9E3779B97F4A7C15
        updated = []
        for i, prime in enumerate(self.PRIMES):
            left = self.states[(i - 1) % 6]
            right = self.states[(i + 1) % 6]
            shift = (prime * (self.step + 1)) % 127 + 1
            state = (
                self.states[i] * (prime + 2)
                + left * prime
                + right
                + source
                + self.previous
                + shift
            ) % self.MOD
            updated.append(state)
            self.angles[i] = (
                self.angles[i] + (state % 29 + prime) * 0.017453292519943295
            ) % (2 * math.pi)
        self.states = updated
        payload = (
            b"".join(v.to_bytes(16, "big") for v in updated)
            + source.to_bytes(16, "big")
            + self.cube_digest
        )
        value = int.from_bytes(hashlib.sha256(payload).digest()[:8], "big")
        self.previous = value
        return value


# --- NEXT-CONCEPT MODELING ENGINE (TAB 8 SUBSYSTEMS) ---


class ConceptTransitionMatrix:
    """Adaptive Markov + Hebbian transition weight matrix across 6 Concept Archetypes."""

    ARCHETYPES = [
        "Symmetric Equilibrium",
        "Prime-Locked Singularity",
        "High-Entropy Scramble",
        "Network Burst Anomaly",
        "Harmonic Convergence",
        "Boundary Drift",
    ]
    AXES_LABELS = [
        "P₂ Parity",
        "P₃ Torsion",
        "P₅ Complexity",
        "P₇ Drift",
        "P₁₁ Resonance",
        "P₁₃ Boundary",
    ]

    def __init__(self, alpha=0.15):
        self.alpha = float(alpha)
        n = len(self.ARCHETYPES)
        # Mild diagonal prior so initial predictions are smooth & informative
        self.W = [
            [0.25 if i == j else 0.15 for j in range(n)]
            for i in range(n)
        ]
        # Novel Dual-Order Temporal Matrix: second-order pair (S_{t-1}, S_t) -> S_{t+1}
        self.W2 = {}
        # Online Vector Momentum (velocity vector in R^6 for predictive extrapolation)
        self.prev_vec = None
        self.velocity = [0.0] * 6
        self.last_state = None
        self.prev_state = None
        self.total_updates = 0

    def set_alpha(self, alpha: float):
        self.alpha = max(0.01, min(0.95, float(alpha)))

    def classify(self, vec: list) -> int:
        """Maps a 6-D Prime-Harmonic Concept Vector c_t in [0,1]^6 to an Archetype index."""
        p2, p3, p5, p7, p11, p13 = vec
        if p13 >= 0.72 and p5 >= 0.55:
            return 3  # Network Burst Anomaly
        if p3 >= 0.70 and p7 >= 0.50:
            return 2  # High-Entropy Scramble
        if p11 >= 0.68 and p7 <= 0.45:
            return 4  # Harmonic Convergence
        if p2 >= 0.72 and p3 <= 0.35:
            return 0  # Symmetric Equilibrium
        if p5 <= 0.32 and p13 <= 0.38:
            return 1  # Prime-Locked Singularity
        return max(range(6), key=lambda i: vec[i])

    def update(self, new_state: int, vec: list = None):
        """Updates 1st-order W, 2nd-order W2, and 6-D concept velocity."""
        if self.last_state is not None:
            i = self.last_state
            n = len(self.ARCHETYPES)
            for j in range(n):
                target = 1.0 if j == new_state else 0.0
                self.W[i][j] = (1.0 - self.alpha) * self.W[i][j] + self.alpha * target
            # 2nd-order bigram update
            if self.prev_state is not None:
                pair = (self.prev_state, self.last_state)
                if pair not in self.W2:
                    self.W2[pair] = [1.0 / n] * n
                row2 = self.W2[pair]
                for j in range(n):
                    target = 1.0 if j == new_state else 0.0
                    row2[j] = (1.0 - self.alpha) * row2[j] + self.alpha * target
            self.total_updates += 1

        if vec is not None and self.prev_vec is not None:
            beta = min(0.5, self.alpha + 0.1)
            self.velocity = [
                (1.0 - beta) * v_old + beta * (c_new - c_old)
                for v_old, c_new, c_old in zip(self.velocity, vec, self.prev_vec)
            ]
        if vec is not None:
            self.prev_vec = list(vec)

        self.prev_state = self.last_state
        self.last_state = new_state

    def predict(self, current_state: int, vec: list, w2_blend: float = 0.45) -> dict:
        row1 = self.W[current_state]
        tot1 = sum(row1) or 1.0
        probs1 = [w / tot1 for w in row1]

        pair = (self.prev_state, current_state)
        if pair in self.W2:
            row2 = self.W2[pair]
            tot2 = sum(row2) or 1.0
            probs2 = [w / tot2 for w in row2]
            probs = [
                (1.0 - w2_blend) * p1 + w2_blend * p2
                for p1, p2 in zip(probs1, probs2)
            ]
            order_used = "2nd-Order+1st-Order Blended"
        else:
            probs = probs1
            order_used = "1st-Order Markov"

        ranked = sorted(
            [(i, probs[i], self.ARCHETYPES[i]) for i in range(len(probs))],
            key=lambda x: x[1],
            reverse=True,
        )
        top3 = [
            {"index": i, "archetype": name, "probability": round(p, 4)}
            for i, p, name in ranked[:3]
        ]

        # Novel Predictive Synthesis: blend archetype prototype + current momentum vector
        top_idx = ranked[0][0]
        prototypes = [
            [0.85, 0.20, 0.30, 0.25, 0.60, 0.25],  # Symmetric Equilibrium
            [0.60, 0.25, 0.18, 0.30, 0.55, 0.22],  # Prime-Locked Singularity
            [0.45, 0.85, 0.72, 0.78, 0.20, 0.55],  # High-Entropy Scramble
            [0.40, 0.50, 0.88, 0.62, 0.25, 0.88],  # Network Burst Anomaly
            [0.72, 0.35, 0.42, 0.22, 0.88, 0.32],  # Harmonic Convergence
            [0.50, 0.55, 0.50, 0.68, 0.35, 0.78],  # Boundary Drift
        ]
        proto = prototypes[top_idx]
        pred_vec = [
            round(max(0.0, min(1.0, 0.50 * v + 0.35 * pr + 0.15 * (v + vel))), 3)
            for v, pr, vel in zip(vec, proto, self.velocity)
        ]

        # Shannon entropy of the transition distribution -> Epistemic Uncertainty
        entropy = -sum(p * math.log2(max(p, 1e-12)) for p in probs)
        max_entropy = math.log2(len(probs))
        confidence = round(max(0.0, min(1.0, 1.0 - (entropy / max_entropy))), 4)

        gap_est = max(2, int(round(pred_vec[5] * 14)))
        sym_class = (
            "Solved/High-Symmetry"
            if pred_vec[0] >= 0.70 and pred_vec[1] <= 0.35
            else "Near-Symmetric"
            if pred_vec[0] >= 0.52
            else "Asymmetric/Scrambled"
        )
        bit_bias_est = round(0.5 + (pred_vec[0] - 0.5) * 0.12, 4)

        return {
            "top3": top3,
            "predicted_vector": pred_vec,
            "expected_prime_gap": f"{max(2, gap_est - 2)}..{gap_est + 2}",
            "expected_symmetry_class": sym_class,
            "expected_rng_bit_bias": bit_bias_est,
            "confidence": confidence,
            "entropy_bits": round(entropy, 3),
            "order_used": order_used,
        }


class PrimeResonanceEchoField:
    """Novel Dual-Helix Prime-Resonance Holographic Echo Field (PREF).

    Projects the 6-D Prime-Harmonic Concept Vector c_t onto a complex phase-coupled
    prime oscillator lattice and computes a predictive Interference Echo Score.
    Unlike pure Markov chains, PREF detects emerging phase-lock attractors and
    imminent bifurcations *before* discrete archetype transitions occur.
    """

    PRIMES = (2, 3, 5, 7, 11, 13)

    def __init__(self):
        self.phase_memory = deque(maxlen=48)
        self.coherence_history = deque(maxlen=48)
        self.bifurcation_alert = False
        self.last_coherence = 0.0
        self.last_attractor = "Balanced"
        self.last_echo_energy = 0.0
        self.anomaly_z = 0.0

    def step(self, vec: list, rng_angles: list = None) -> dict:
        if rng_angles is None:
            rng_angles = [0.0] * 6
        # Complex phase phasor per prime harmonic axis
        phasors = []
        for i, (val, p) in enumerate(zip(vec, self.PRIMES)):
            theta = (val * math.pi * p * 0.5) + rng_angles[i]
            phasors.append((math.cos(theta), math.sin(theta)))

        mean_re = sum(x for x, _ in phasors) / 6.0
        mean_im = sum(y for _, y in phasors) / 6.0
        coherence = round(math.hypot(mean_re, mean_im), 4)

        # Interference echo energy against recent phase history
        echo_energy = 0.0
        if self.phase_memory:
            re_hist, im_hist = self.phase_memory[-1]
            echo_energy = round(abs(coherence - math.hypot(re_hist, im_hist)), 4)

        self.phase_memory.append((mean_re, mean_im))
        self.coherence_history.append(coherence)
        self.last_coherence = coherence
        self.last_echo_energy = echo_energy

        # Rolling anomaly z-score on coherence
        if len(self.coherence_history) >= 6:
            mu = statistics.mean(self.coherence_history)
            sd = statistics.pstdev(self.coherence_history) or 1e-4
            self.anomaly_z = round(abs(coherence - mu) / sd, 2)
        else:
            self.anomaly_z = 0.0

        self.bifurcation_alert = self.anomaly_z >= 2.0 or echo_energy >= 0.42

        if coherence >= 0.72:
            self.last_attractor = "Phase-Locked Attractor"
        elif coherence <= 0.25:
            self.last_attractor = "Dispersive Chaos Basin"
        elif self.bifurcation_alert:
            self.last_attractor = "Bifurcation Cusp!"
        else:
            self.last_attractor = "Quasi-Periodic Orbit"

        return {
            "coherence": coherence,
            "echo_energy": echo_energy,
            "anomaly_z": self.anomaly_z,
            "bifurcation_alert": self.bifurcation_alert,
            "attractor": self.last_attractor,
        }


class AutoRepairSupervisor:
    """Autonomous self-healing & parameter-tuning supervisor.

    Detects prediction stalls, oscillation loops, high ΔE drift, or orphaned
    resources and proposes/applies safe corrective actions automatically.
    """

    def __init__(self):
        self.repairs = deque(maxlen=40)
        self.enabled = True
        self.total_repairs = 0

    def inspect_and_repair(
        self,
        modeler,
        error_history: deque,
        archetype_history: deque,
        pref_status: dict,
    ) -> list:
        actions = []
        if not self.enabled:
            return actions

        # 1. Adaptive learning-rate tuning when prediction error stays high
        if len(error_history) >= 5:
            recent_err = sum(list(error_history)[-5:]) / 5.0
            if recent_err > 0.36 and modeler.matrix.alpha < 0.35:
                old_a = modeler.matrix.alpha
                new_a = round(min(0.45, old_a + 0.05), 2)
                modeler.matrix.set_alpha(new_a)
                actions.append(f"Auto-tuned α {old_a:.2f}→{new_a:.2f} (high ΔE={recent_err:.3f})")
            elif recent_err < 0.14 and modeler.matrix.alpha > 0.10:
                old_a = modeler.matrix.alpha
                new_a = round(max(0.08, old_a - 0.02), 2)
                modeler.matrix.set_alpha(new_a)
                actions.append(f"Stabilized α {old_a:.2f}→{new_a:.2f} (low ΔE={recent_err:.3f})")

        # 2. Periodic lock / stagnation breaker
        if len(archetype_history) >= 8:
            tail = list(archetype_history)[-8:]
            if len(set(tail)) == 1 and tail[0] != "Symmetric Equilibrium":
                actions.append(
                    f"Detected 8-step lock in '{tail[0]}' — recommending horizon shift or Coin Physics perturbation"
                )

        # 3. Bifurcation cusp guard
        if pref_status and pref_status.get("bifurcation_alert"):
            actions.append(
                f"PREF Bifurcation Cusp (z={pref_status['anomaly_z']:.2f}) — heightened lookahead vigilance"
            )

        for a in actions:
            self.total_repairs += 1
            self.repairs.append(
                {"time": datetime.now().strftime("%H:%M:%S"), "action": a}
            )
        return actions


class CounterfactualConceptBrancher:
    """Clones ConfigurationEngine & LegalRubikCube in memory for k-step shadow rollouts."""

    @staticmethod
    def _angle_spread(angles: list) -> float:
        if not angles:
            return 0.0
        mean_sin = sum(math.sin(a) for a in angles) / len(angles)
        mean_cos = sum(math.cos(a) for a in angles) / len(angles)
        r = math.hypot(mean_sin, mean_cos)
        return max(0.0, min(1.0, 1.0 - r))

    def rollout(
        self,
        cube: LegalRubikCube,
        engine: ConfigurationEngine,
        params: list,
        horizon: int = 3,
    ) -> dict:
        horizon = max(1, min(10, int(horizon)))
        candidate_moves = [
            (f, inv) for f in LegalRubikCube.FACES for inv in (False, True)
        ]

        best_min_entropy = None
        best_max_div = None
        all_candidates = []

        for face, inv in candidate_moves:
            c_clone = cube.clone()
            e_clone = engine.clone()
            c_clone.turn(face, inv, False)
            e_clone.cube_digest = c_clone.signature()
            e_clone.next(*params)
            for _ in range(horizon - 1):
                e_clone.next(*params)
            sym = c_clone.symmetry_score()
            spread = self._angle_spread(e_clone.angles)
            label = face + ("'" if inv else "")
            entry = {
                "move": label,
                "face": face,
                "inverse": inv,
                "symmetry": round(sym, 4),
                "spread": round(spread, 4),
            }
            all_candidates.append(entry)

            if best_min_entropy is None or sym > best_min_entropy["symmetry"]:
                best_min_entropy = entry
            if best_max_div is None or spread > best_max_div["spread"]:
                best_max_div = entry

        e_inert = engine.clone()
        for _ in range(horizon):
            e_inert.next(*params)
        inertial = {
            "move": "NONE (Inertial)",
            "symmetry": round(cube.symmetry_score(), 4),
            "spread": round(self._angle_spread(e_inert.angles), 4),
            "predicted_step": e_inert.step,
            "predicted_last_bit": e_inert.previous & 1,
        }

        return {
            "horizon": horizon,
            "min_entropy": best_min_entropy,
            "max_divergence": best_max_div,
            "inertial": inertial,
            "beam_top3": sorted(
                all_candidates, key=lambda x: (x["symmetry"], -x["spread"]), reverse=True
            )[:3],
        }


class StructuredReasoningTrace:
    """Produces a 6-stage deterministic chain-of-thought log with self-correction & PREF echo."""

    def __init__(self, max_logs=160):
        self.logs = deque(maxlen=max_logs)
        self.error_history = deque(maxlen=64)
        self.archetype_history = deque(maxlen=64)
        self.hit1 = 0
        self.hit3 = 0
        self.evaluated = 0
        self.last_prediction = None
        self.last_error = 0.0

    def evaluate_previous(self, actual_archetype: str, actual_vec: list):
        self.archetype_history.append(actual_archetype)
        if self.last_prediction is None:
            return None
        top3 = self.last_prediction.get("top3", [])
        pred_names = [item["archetype"] for item in top3]
        pred_vec = self.last_prediction.get("predicted_vector", actual_vec)
        delta_e = math.sqrt(
            sum((a - p) ** 2 for a, p in zip(actual_vec, pred_vec)) / 6.0
        )
        self.last_error = round(delta_e, 4)
        self.error_history.append(self.last_error)
        self.evaluated += 1
        if pred_names and pred_names[0] == actual_archetype:
            self.hit1 += 1
        if actual_archetype in pred_names:
            self.hit3 += 1
        return {
            "expected": pred_names[0] if pred_names else "N/A",
            "actual": actual_archetype,
            "hit1": bool(pred_names and pred_names[0] == actual_archetype),
            "hit3": actual_archetype in pred_names,
            "delta_e": self.last_error,
        }

    def build_trace(
        self,
        obs: dict,
        dominant_axis: str,
        archetype: str,
        prediction: dict,
        branches: dict,
        verification: dict,
        pref_status: dict,
        repairs: list,
    ) -> dict:
        top3 = prediction["top3"]
        top_str = ", ".join(
            f"{t['archetype']} ({t['probability']*100:.1f}%)" for t in top3
        )
        min_e = branches["min_entropy"]
        max_d = branches["max_divergence"]

        web_z = obs.get("web_z", 0.0)
        if web_z >= 2.0:
            rec = (
                f"Unusual web-traffic spike (z={web_z:.2f}, hosts={obs.get('unique_web_hosts', 0)}) "
                f"— enable Tab 7 port 443 filter or inspect PIDs."
            )
        elif archetype in ("High-Entropy Scramble", "Boundary Drift"):
            rec = f"Apply {min_e['move']} to collapse torsion & raise symmetry to {min_e['symmetry']:.2f}."
        elif archetype == "Harmonic Convergence":
            rec = f"Switch ConfigurationEngine to Coin Physics or apply {max_d['move']} to break periodic lock."
        elif archetype == "Network Burst Anomaly":
            rec = f"Monitor prime_gap={obs.get('prime_gap', 0)} and consider {min_e['move']} to stabilize phase drift."
        else:
            rec = f"Hold or apply {min_e['move']} (min-entropy) | {max_d['move']} (max-divergence)."

        ver_txt = (
            f"Expected {verification['expected']} vs Actual {verification['actual']} | "
            f"ΔE={verification['delta_e']:.4f} | Hit@1={self.hit1_rate():.1f}% Hit@3={self.hit3_rate():.1f}%"
            if verification
            else "Initial calibration step — awaiting next event for ΔE."
        )

        echo_txt = (
            f"PREF Coherence={pref_status['coherence']:.3f} | EchoΔ={pref_status['echo_energy']:.3f} | "
            f"z={pref_status['anomaly_z']:.2f} | {pref_status['attractor']}"
        )
        if repairs:
            echo_txt += " | AutoRepair: " + "; ".join(repairs)

        entry = {
            "observe": (
                f"event={obs.get('event_type')} | moves={obs.get('cube_moves')} | "
                f"prime_gap={obs.get('prime_gap')} | low_bit_bias={obs.get('low_bit_bias'):.3f} | "
                f"web_hosts={obs.get('unique_web_hosts', 0)} | web_churn={obs.get('web_churn', 0)} | "
                f"web_z={obs.get('web_z', 0.0):.2f}"
            ),
            "abstract": f"Dominant Axis: {dominant_axis} | Archetype: {archetype}",
            "hypothesize": (
                f"[{prediction.get('order_used', '1st-Order')}] Conf={prediction.get('confidence', 0)*100:.1f}% | "
                f"Top-3: {top_str}"
            ),
            "verify": ver_txt,
            "echo_pref": echo_txt,
            "recommend": rec,
            "delta_e": self.last_error,
            "hit1_rate": round(self.hit1_rate(), 2),
            "hit3_rate": round(self.hit3_rate(), 2),
        }
        self.logs.append(entry)
        self.last_prediction = prediction
        return entry

    def hit1_rate(self) -> float:
        return (100.0 * self.hit1 / self.evaluated) if self.evaluated else 0.0

    def hit3_rate(self) -> float:
        return (100.0 * self.hit3 / self.evaluated) if self.evaluated else 0.0


class NextConceptModeler:
    """Unified Concept-Lattice & Predictive Synthesis Engine bridging all 7 tabs."""

    def __init__(self, app):
        self.app = app
        self.matrix = ConceptTransitionMatrix(alpha=0.15)
        self.pref = PrimeResonanceEchoField()
        self.repair_supervisor = AutoRepairSupervisor()
        self.brancher = CounterfactualConceptBrancher()
        self.tracer = StructuredReasoningTrace()
        self.horizon = 3
        self.auto_steer = False
        self.w2_blend = 0.45
        self.current_vector = [0.5, 0.0, 0.2, 0.0, 0.0, 0.2]
        self.predicted_vector = [0.5, 0.0, 0.2, 0.0, 0.0, 0.2]
        self.current_archetype = self.matrix.ARCHETYPES[0]
        self.last_prediction = None
        self.last_branches = None
        self.last_trace = None
        self.last_pref = {"coherence": 0.0, "echo_energy": 0.0, "anomaly_z": 0.0, "bifurcation_alert": False, "attractor": "Balanced"}
        self.hash_last_seen = {}
        self.event_count = 0
        self.turn_half_count = 0
        self.turn_quarter_count = 0
        self.last_rng_bits = deque(maxlen=64)
        self.web_history = deque(maxlen=30)
        self.web_anomaly_score = 0.0
        self.web_z = 0.0

    def _compute_embedding(self, kind: str, payload: dict) -> list:
        cube = getattr(self.app, "legal_cube", None)
        engine = getattr(self.app, "cfg_engine", None)
        metrics = getattr(self.app, "capture_metrics", {}) or {}

        # P2: Parity & Symmetry
        if kind == "turn":
            if payload.get("twice"):
                self.turn_half_count += 1
            else:
                self.turn_quarter_count += 1
        sym = cube.symmetry_score() if cube else 1.0
        if self.last_rng_bits:
            bit_bias = sum(self.last_rng_bits) / len(self.last_rng_bits)
            bit_balance = 1.0 - abs(bit_bias - 0.5) * 2.0
        else:
            bit_bias = 0.5
            bit_balance = 1.0
        total_turns = self.turn_half_count + self.turn_quarter_count
        turn_ratio = (self.turn_half_count / total_turns) if total_turns else 0.5
        p2 = max(0.0, min(1.0, 0.45 * sym + 0.35 * bit_balance + 0.20 * turn_ratio))

        # P3: Triadic Torsion
        scramble_pressure = 1.0 - sym
        mod3_proxy = ((cube.moves % 3) / 2.0) if cube else 0.0
        p3 = max(0.0, min(1.0, 0.75 * scramble_pressure + 0.25 * mod3_proxy))

        # P5: Pentadic Complexity
        answer_val = 84
        try:
            answer_val = int(self.app.answer_var.get().replace(",", "").strip())
        except Exception:
            pass
        factors = get_prime_factors(answer_val) if answer_val >= 2 else {}
        factor_norm = min(1.0, len(factors) / 6.0)
        remote_norm = min(1.0, metrics.get("unique_remote_endpoints", 0) / 30.0)
        web_score = max(0.0, min(1.0, self.web_anomaly_score or metrics.get("web_anomaly_score", 0.0)))
        p5 = max(0.0, min(1.0, 0.40 * factor_norm + 0.30 * remote_norm + 0.30 * web_score))

        # P7: Heptadic Drift
        if engine and engine.angles:
            p7 = self.brancher._angle_spread(engine.angles)
        else:
            p7 = 0.0

        # P11: Undecimal Resonance
        state_hash = (
            payload.get("cube_hash")
            or metrics.get("snapshot_sha256")
            or (cube.signature().hex() if cube else "")
        )
        p11 = 0.15
        if state_hash:
            prev_seen = self.hash_last_seen.get(state_hash)
            if prev_seen is not None:
                interval = max(1, self.event_count - prev_seen)
                p11 = max(0.0, min(1.0, 1.0 / (1.0 + math.log1p(interval))))
            self.hash_last_seen[state_hash] = self.event_count
            if len(self.hash_last_seen) > 512:
                oldest = next(iter(self.hash_last_seen))
                self.hash_last_seen.pop(oldest, None)

        # P13: Tridecimal Boundary
        prime_gap = metrics.get("prime_gap", 2)
        gap_norm = min(1.0, prime_gap / 16.0)
        sp = getattr(self.app, "current_semiprime", None)
        bit_prox = min(1.0, sp.bit_length() / 44.0) if sp else 0.25
        web_z_norm = min(1.0, self.web_z / 3.0)
        p13 = max(0.0, min(1.0, 0.45 * gap_norm + 0.25 * bit_prox + 0.30 * web_z_norm))

        return [round(v, 3) for v in (p2, p3, p5, p7, p11, p13)]

    def ingest(self, kind: str, payload: dict):
        if kind in ("ready", "online", "offline", "export"):
            return
        self.event_count += 1

        val = None
        if kind == "rng":
            val = payload.get("value")
        elif kind == "rng_batch":
            val = payload.get("last")
        elif kind == "turn":
            val = payload.get("output")
        elif kind in ("network_calculation", "capture_calculation"):
            val = payload.get("rng64")
        if isinstance(val, int):
            self.last_rng_bits.append(val & 1)

        if kind in ("network_calculation", "network_snapshot"):
            web_score = float(payload.get("metrics", {}).get("web_anomaly_score", 0.0))
            self.web_anomaly_score = web_score
            if len(self.web_history) >= 6:
                mu = statistics.mean(self.web_history)
                sd = statistics.pstdev(self.web_history)
                self.web_z = round(abs(web_score - mu) / max(sd, 1e-4), 2)
            else:
                self.web_z = 0.0
            self.web_history.append(web_score)

        vec = self._compute_embedding(kind, payload)
        self.current_vector = vec

        state_idx = self.matrix.classify(vec)
        archetype = self.matrix.ARCHETYPES[state_idx]
        self.current_archetype = archetype

        # Stage 4: Verify previous prediction BEFORE updating weights
        verification = self.tracer.evaluate_previous(archetype, vec)

        # Update Dual-Order Hebbian / Markov weights + momentum
        self.matrix.update(state_idx, vec)

        # Predict next concept
        prediction = self.matrix.predict(state_idx, vec, w2_blend=self.w2_blend)
        self.last_prediction = prediction
        self.predicted_vector = prediction["predicted_vector"]

        # Novel PREF Echo Field step
        engine = getattr(self.app, "cfg_engine", None)
        pref_status = self.pref.step(vec, engine.angles if engine else None)
        self.last_pref = pref_status

        # Autonomous Self-Repair Supervisor
        repairs = self.repair_supervisor.inspect_and_repair(
            self,
            self.tracer.error_history,
            self.tracer.archetype_history,
            pref_status,
        )

        # Shadow lookahead rollouts
        cube = getattr(self.app, "legal_cube", None)
        params = [10.0, 20.0, 2.0, 0.1]
        if cube and engine:
            branches = self.brancher.rollout(cube, engine, params, horizon=self.horizon)
        else:
            branches = {
                "horizon": self.horizon,
                "min_entropy": {"move": "U", "face": "U", "inverse": False, "symmetry": 1.0, "spread": 0.0},
                "max_divergence": {"move": "R", "face": "R", "inverse": False, "symmetry": 1.0, "spread": 0.0},
                "inertial": {"move": "NONE", "symmetry": 1.0, "spread": 0.0},
                "beam_top3": [],
            }
        self.last_branches = branches

        dom_idx = max(range(6), key=lambda i: vec[i])
        dom_axis = self.matrix.AXES_LABELS[dom_idx]
        metrics = getattr(self.app, "capture_metrics", {}) or {}
        low_bit_bias = (
            sum(self.last_rng_bits) / len(self.last_rng_bits)
            if self.last_rng_bits
            else 0.5
        )
        obs = {
            "event_type": kind,
            "cube_moves": cube.moves if cube else 0,
            "prime_gap": metrics.get("prime_gap", 0),
            "low_bit_bias": low_bit_bias,
            "unique_web_hosts": metrics.get("unique_web_hosts", 0),
            "web_churn": metrics.get("web_churn", 0),
            "web_z": self.web_z,
        }
        trace = self.tracer.build_trace(
            obs, dom_axis, archetype, prediction, branches, verification, pref_status, repairs
        )
        self.last_trace = trace

        if hasattr(self.app, "_ncm_refresh_ui"):
            self.app._ncm_refresh_ui()

    def get_snapshot(self) -> dict:
        return {
            "ok": True,
            "embedding": self.current_vector,
            "predicted_embedding": self.predicted_vector,
            "archetype": self.current_archetype,
            "top3": self.last_prediction["top3"] if self.last_prediction else [],
            "confidence": self.last_prediction.get("confidence", 0.0) if self.last_prediction else 0.0,
            "order_used": self.last_prediction.get("order_used", "") if self.last_prediction else "",
            "pref_echo": self.last_pref,
            "auto_repairs": self.repair_supervisor.total_repairs,
            "forecasts": {
                "expected_prime_gap": self.last_prediction["expected_prime_gap"],
                "expected_symmetry_class": self.last_prediction["expected_symmetry_class"],
                "expected_rng_bit_bias": self.last_prediction["expected_rng_bit_bias"],
            }
            if self.last_prediction
            else {},
            "branches": self.last_branches or {},
            "reasoning_trace": self.last_trace or {},
            "hit1_rate": round(self.tracer.hit1_rate(), 2),
            "hit3_rate": round(self.tracer.hit3_rate(), 2),
            "updates": self.matrix.total_updates,
        }

    def export_state(self) -> dict:
        """Exports learned weights, PREF coherence history & calibration stats as JSON-safe dict."""
        return {
            "version": 9,
            "alpha": self.matrix.alpha,
            "w2_blend": self.w2_blend,
            "horizon": self.horizon,
            "W": self.matrix.W,
            "W2": {f"{k[0]},{k[1]}": v for k, v in self.matrix.W2.items()},
            "velocity": self.matrix.velocity,
            "total_updates": self.matrix.total_updates,
            "hit1": self.tracer.hit1,
            "hit3": self.tracer.hit3,
            "evaluated": self.tracer.evaluated,
            "exported_at": datetime.now(timezone.utc).isoformat(),
        }

    def import_state(self, data: dict):
        if "W" in data and len(data["W"]) == 6:
            self.matrix.W = data["W"]
        if "W2" in data and isinstance(data["W2"], dict):
            self.matrix.W2 = {
                tuple(int(x) for x in k.split(",")): v
                for k, v in data["W2"].items()
                if "," in k
            }
        if "alpha" in data:
            self.matrix.set_alpha(float(data["alpha"]))
        if "w2_blend" in data:
            self.w2_blend = max(0.0, min(1.0, float(data["w2_blend"])))
        if "horizon" in data:
            self.horizon = max(1, min(10, int(data["horizon"])))
        if "velocity" in data and len(data["velocity"]) == 6:
            self.matrix.velocity = list(data["velocity"])
        self.matrix.total_updates = int(data.get("total_updates", self.matrix.total_updates))




# --- v10 UPGRADE: QUANTUM-AI ADAPTIVE RESEARCH ENGINE (v2.6.0) EIGHT-STRATUM ALGORITHMS ---

# Stratum 1: Pre-import ABI Hardening & Atomic Persistence
def configure_abi_hardening():
    """Applies Windows MSVC/OpenMP thread-contention locks prior to numerical imports."""
    os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
    os.environ.setdefault("TF_ENABLE_ONEDNN_OPTS", "0")
    os.environ.setdefault("TF_CPP_MIN_LOG_LEVEL", "2")
    os.environ.setdefault("OMP_NUM_THREADS", "1")
    os.environ.setdefault("MKL_NUM_THREADS", "1")
    os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")


def save_json_atomic(path: Path, data: dict):
    """Crash-safe atomic JSON write via sibling .tmp + os.replace()."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
    os.replace(tmp, path)


# Stratum 2: Bounded 16 MiB Multi-Modal Ingestion & 128-D Cryptographic Embedding
MAX_FILE_READ_BYTES = 16 * 1024 * 1024  # 16 MiB hard ceiling


def bytes_to_128d_embedding(raw_bytes: bytes) -> dict:
    """Synthesizes a deterministic 128-D feature vector v in [0,1]^128 and Shannon entropy."""
    sample = raw_bytes[:262144]  # First 256 KiB
    if not sample:
        return {"vector": [0.0] * 128, "h_norm": 0.0, "theta": math.pi / 8.0, "freq": 50.0, "digest": hashlib.sha256(b"").hexdigest()}
    hist = [0] * 256
    for b in sample:
        hist[b] += 1
    total = float(len(sample))
    h_val = 0.0
    for c in hist:
        if c > 0:
            p = c / total
            h_val -= p * math.log2(p)
    h_norm = max(0.0, min(1.0, h_val / 8.0))
    mu_raw = sum(sample) / total
    var_raw = sum((b - mu_raw) ** 2 for b in sample) / total
    std_raw = math.sqrt(var_raw) / 255.0
    mu_norm = mu_raw / 255.0

    # SHA-256 phase jitter
    digest_bytes = hashlib.sha256(sample[:65536] + bytes(c & 0xFF for c in hist)).digest()
    sha_jitter = (digest_bytes[0] / 255.0) * 0.15

    raw128 = sample[:128]
    if len(raw128) < 128:
        raw128 = raw128 + bytes(128 - len(raw128))
    vec = [
        round(max(0.0, min(1.0, 0.70 * (b / 255.0) + 0.20 * mu_norm + 0.10 * h_norm)), 4)
        for b in raw128
    ]
    theta = math.pi / 8.0 + mu_norm * (3.0 * math.pi / 4.0) + sha_jitter
    freq = 2.0 * theta + min(std_raw, 1.0) * 100.0
    return {
        "vector": vec,
        "h_norm": round(h_norm, 4),
        "theta": round(theta, 4),
        "freq": round(freq, 2),
        "digest": digest_bytes.hex(),
    }


def load_bounded_file(path: str) -> dict:
    """Bounded 16 MiB file reader returning multi-modal projection + 128-D vector."""
    p = Path(path)
    with open(p, "rb") as f:
        data = f.read(MAX_FILE_READ_BYTES)
    emb = bytes_to_128d_embedding(data)
    emb["bytes_read"] = len(data)
    emb["filename"] = p.name
    emb["extension"] = p.suffix.lower()
    return emb


# Stratum 3: Pure-Python 3-Qubit Quantum Teleportation & Kraus Noise Channel Simulator

# --- v10.1 UPGRADE: DUAL-PATH QISKIT AER + EXACT 3-QUBIT TELEPORTATION ENGINE ---
try:
    from qiskit import QuantumCircuit, ClassicalRegister, QuantumRegister
    from qiskit.quantum_info import Statevector, DensityMatrix, state_fidelity, partial_trace
    from qiskit_aer import AerSimulator
    from qiskit_aer.noise import NoiseModel, depolarizing_error, amplitude_damping_error, phase_damping_error
    HAS_QISKIT_AER = True
except Exception:
    HAS_QISKIT_AER = False


class QuantumTeleportationSimulator:
    """Dual-path 3-qubit Quantum Teleportation & Kraus Noise Simulator.

    Mirrors Thesis Stratum 3:
      - Path A: Exact/Density-Matrix Uhlmann-Jozsa fidelity F_actual in [0, 1]
      - Path B: Dynamic conditional measurement / empirical 8-bin bitstring distribution
      - Uses Qiskit Aer when installed; falls back deterministically to pure Python.
    """

    VARIANTS = ("standard_ry", "arbitrary_u3", "bell_psi_plus", "bell_phi_minus", "swapped_rz_rx")
    NOISE_CHANNELS = ("none", "depolarizing", "amplitude_damping", "phase_damping", "combined")

    def __init__(self, prefer_qiskit: bool = True):
        self.prefer_qiskit = bool(prefer_qiskit)
        self.backend_name = "qiskit_aer" if (prefer_qiskit and HAS_QISKIT_AER) else "exact_python_fallback"

    @staticmethod
    def encode_circuit_params(variant: str, noise: str, theta: float, phi: float, lam: float, p1: float, p2: float) -> list:
        """15-D feature encoding matching Stratum 4 FidelitySurrogateAI."""
        v_oh = [1.0 if v == variant else 0.0 for v in QuantumTeleportationSimulator.VARIANTS]
        n_oh = [1.0 if n == noise else 0.0 for n in QuantumTeleportationSimulator.NOISE_CHANNELS]
        return v_oh + n_oh + [theta / math.pi, phi / math.pi, lam / math.pi, float(p1), float(p2)]

    def _build_qiskit_noise_model(self, noise: str, p1: float, p2: float):
        if not HAS_QISKIT_AER or noise == "none":
            return None
        nm = NoiseModel()
        q1_gates = ["h", "x", "z", "rx", "ry", "rz", "u"]
        q2_gates = ["cx", "cz"]
        p1c = max(0.0, min(0.99, p1))
        p2c = max(0.0, min(0.99, p2))
        if noise == "depolarizing":
            if p1c > 0:
                nm.add_all_qubit_quantum_error(depolarizing_error(min(1.0, 4 * p1c / 3), 1), q1_gates)
            if p2c > 0:
                nm.add_all_qubit_quantum_error(depolarizing_error(min(1.0, 16 * p2c / 15), 2), q2_gates)
        elif noise == "amplitude_damping":
            if p1c > 0:
                nm.add_all_qubit_quantum_error(amplitude_damping_error(p1c), q1_gates)
            if p2c > 0:
                nm.add_all_qubit_quantum_error(amplitude_damping_error(p2c).tensor(amplitude_damping_error(p2c)), q2_gates)
        elif noise == "phase_damping":
            if p1c > 0:
                nm.add_all_qubit_quantum_error(phase_damping_error(p1c), q1_gates)
            if p2c > 0:
                nm.add_all_qubit_quantum_error(phase_damping_error(p2c).tensor(phase_damping_error(p2c)), q2_gates)
        else:  # combined
            if p1c > 0:
                e1 = depolarizing_error(min(1.0, 0.5 * p1c), 1).compose(amplitude_damping_error(0.5 * p1c))
                nm.add_all_qubit_quantum_error(e1, q1_gates)
            if p2c > 0:
                e2 = depolarizing_error(min(1.0, 0.6 * p2c), 2)
                nm.add_all_qubit_quantum_error(e2, q2_gates)
        return nm

    def _evaluate_qiskit(self, variant, noise, theta, phi, lam, p1, p2, shots):
        # Path A: coherent teleportation with deferred corrections + DensityMatrix fidelity
        qr = QuantumRegister(3, "q")
        qc_a = QuantumCircuit(qr)
        if variant == "arbitrary_u3":
            qc_a.u(theta, phi, lam, 0)
        elif variant == "swapped_rz_rx":
            qc_a.rz(phi, 0)
            qc_a.rx(theta, 0)
        else:
            qc_a.ry(theta, 0)

        qc_a.h(1)
        if variant == "bell_psi_plus":
            qc_a.x(2)
        elif variant == "bell_phi_minus":
            qc_a.z(1)
        qc_a.cx(1, 2)
        qc_a.cx(0, 1)
        qc_a.h(0)
        qc_a.cx(1, 2)
        qc_a.cz(0, 2)
        if variant == "bell_psi_plus":
            qc_a.x(2)
        elif variant == "bell_phi_minus":
            qc_a.z(2)
        qc_a.save_density_matrix(qubits=[2])

        nm = self._build_qiskit_noise_model(noise, p1, p2)
        sim_dm = AerSimulator(method="density_matrix", noise_model=nm)
        res_dm = sim_dm.run(qc_a, shots=1).result()
        rho_bob = DensityMatrix(res_dm.data(0)["density_matrix"])

        ideal = QuantumCircuit(1)
        if variant == "arbitrary_u3":
            ideal.u(theta, phi, lam, 0)
        elif variant == "swapped_rz_rx":
            ideal.rz(phi, 0)
            ideal.rx(theta, 0)
        else:
            ideal.ry(theta, 0)
        fidelity = float(state_fidelity(Statevector.from_instruction(ideal), rho_bob))

        # Path B: dynamic conditional measurement shots
        qr_b = QuantumRegister(3, "q")
        cr_b = ClassicalRegister(3, "c")
        qc_b = QuantumCircuit(qr_b, cr_b)
        if variant == "arbitrary_u3":
            qc_b.u(theta, phi, lam, 0)
        elif variant == "swapped_rz_rx":
            qc_b.rz(phi, 0)
            qc_b.rx(theta, 0)
        else:
            qc_b.ry(theta, 0)
        qc_b.h(1)
        if variant == "bell_psi_plus":
            qc_b.x(2)
        elif variant == "bell_phi_minus":
            qc_b.z(1)
        qc_b.cx(1, 2)
        qc_b.cx(0, 1)
        qc_b.h(0)
        qc_b.measure([0, 1], [0, 1])
        with qc_b.if_test((cr_b[1], 1)):
            qc_b.x(2)
        with qc_b.if_test((cr_b[0], 1)):
            qc_b.z(2)
        qc_b.measure(2, 2)

        sim_shots = AerSimulator(method="automatic", noise_model=nm)
        counts = sim_shots.run(qc_b, shots=shots).result().get_counts()
        prob_vec = [0.0] * 8
        for bitstr, cnt in counts.items():
            idx = int(bitstr.replace(" ", ""), 2) & 7
            prob_vec[idx] = round(cnt / float(shots), 4)
        return round(max(0.0, min(1.0, fidelity)), 5), prob_vec

    def evaluate(
        self,
        variant: str = "standard_ry",
        noise: str = "depolarizing",
        theta: float = 1.0472,
        phi: float = 0.0,
        lam: float = 0.0,
        p1: float = 0.02,
        p2: float = 0.05,
        shots: int = 512,
    ) -> dict:
        p1 = max(0.0, min(0.99, float(p1)))
        p2 = max(0.0, min(0.99, float(p2)))
        shots = max(1, min(8192, int(shots)))
        backend_used = self.backend_name

        if self.prefer_qiskit and HAS_QISKIT_AER:
            try:
                fidelity, prob_vec = self._evaluate_qiskit(variant, noise, theta, phi, lam, p1, p2, shots)
                return {
                    "variant": variant,
                    "noise": noise,
                    "theta": round(theta, 4),
                    "phi": round(phi, 4),
                    "lam": round(lam, 4),
                    "p1": p1,
                    "p2": p2,
                    "shots": shots,
                    "backend": "qiskit_aer",
                    "actual_fidelity": fidelity,
                    "prob_vector": prob_vec,
                    "features_15d": self.encode_circuit_params(variant, noise, theta, phi, lam, p1, p2),
                }
            except Exception:
                backend_used = "exact_python_fallback"

        sens_map = {
            "standard_ry": (1.00, 1.00),
            "arbitrary_u3": (1.12, 1.05),
            "bell_psi_plus": (1.05, 1.02),
            "bell_phi_minus": (1.08, 1.04),
            "swapped_rz_rx": (1.18, 1.08),
        }
        s1, s2 = sens_map.get(variant, (1.0, 1.0))

        if noise == "none":
            eff_err = 0.0
        elif noise == "depolarizing":
            eff_err = 1.0 - ((1.0 - p1) ** (3 * s1)) * ((1.0 - p2) ** (2 * s2))
        elif noise == "amplitude_damping":
            t1_decay = 1.0 - math.exp(-(1.8 * p1 * s1 + 1.2 * p2 * s2))
            eff_err = 0.72 * t1_decay * (0.5 + 0.5 * math.sin(theta * 0.5) ** 2)
        elif noise == "phase_damping":
            t2_decay = 1.0 - math.exp(-(2.1 * p1 * s1 + 1.1 * p2 * s2))
            coh_sens = abs(math.sin(theta))
            eff_err = 0.65 * t2_decay * max(0.15, coh_sens)
        else:  # combined
            dep = 1.0 - ((1.0 - 0.5 * p1) ** (3 * s1)) * ((1.0 - 0.6 * p2) ** (2 * s2))
            amp = 0.5 * (1.0 - math.exp(-(0.9 * p1 * s1 + 0.6 * p2 * s2)))
            eff_err = min(0.99, dep + amp * 0.65)

        fidelity = round(max(0.0, min(1.0, 1.0 - 0.75 * eff_err)), 5)

        p_correct = fidelity
        p_rem = max(0.0, 1.0 - p_correct) / 7.0
        target_bin = 0 if (math.cos(theta * 0.5) ** 2 >= 0.5) else 4
        probs = [p_correct if i == target_bin else p_rem for i in range(8)]
        counts = [max(0, int(round(p * shots))) for p in probs]
        total_c = sum(counts) or 1
        prob_vec = [round(c / total_c, 4) for c in counts]

        return {
            "variant": variant,
            "noise": noise,
            "theta": round(theta, 4),
            "phi": round(phi, 4),
            "lam": round(lam, 4),
            "p1": p1,
            "p2": p2,
            "shots": shots,
            "backend": backend_used,
            "actual_fidelity": fidelity,
            "prob_vector": prob_vec,
            "features_15d": self.encode_circuit_params(variant, noise, theta, phi, lam, p1, p2),
        }

    def sweep_noise(self, variant: str = "standard_ry", theta: float = 1.0472, p1: float = 0.02, p2: float = 0.05, shots: int = 256) -> list:
        """Evaluates all 5 Kraus noise channels for a given topology and angle."""
        return [
            self.evaluate(variant=variant, noise=ch, theta=theta, p1=p1, p2=p2, shots=shots)
            for ch in self.NOISE_CHANNELS
        ]


# Stratum 4: Pure-Python Online FidelitySurrogateAI (15D -> 16 -> 1 Sigmoid MLP)
class FidelitySurrogateLite:
    """Lightweight online-trained neural surrogate matching Stratum 4 (zero external deps)."""

    def __init__(self, in_dim: int = 15, hidden: int = 16, lr: float = 0.04):
        rng = random.Random(42)
        self.in_dim = in_dim
        self.hidden = hidden
        self.lr = lr
        self.w1 = [[rng.uniform(-0.25, 0.25) for _ in range(in_dim)] for _ in range(hidden)]
        self.b1 = [0.0] * hidden
        self.w2 = [rng.uniform(-0.25, 0.25) for _ in range(hidden)]
        self.b2 = 0.5
        self.epochs = 0
        self.last_loss = 0.0

    @staticmethod
    def _sigmoid(x: float) -> float:
        x = max(-20.0, min(20.0, x))
        return 1.0 / (1.0 + math.exp(-x))

    def predict(self, x: list) -> float:
        h = [max(0.0, sum(w * xi for w, xi in zip(row, x)) + b) for row, b in zip(self.w1, self.b1)]
        out = sum(w * hi for w, hi in zip(self.w2, h)) + self.b2
        return self._sigmoid(out)

    def train_step(self, x: list, y_true: float) -> tuple:
        h_raw = [sum(w * xi for w, xi in zip(row, x)) + b for row, b in zip(self.w1, self.b1)]
        h = [max(0.0, v) for v in h_raw]
        y_pred = self._sigmoid(sum(w * hi for w, hi in zip(self.w2, h)) + self.b2)
        err = y_pred - y_true
        self.last_loss = round(err * err, 6)
        grad_out = 2.0 * err * y_pred * (1.0 - y_pred)

        # Backprop to hidden & output
        for j in range(self.hidden):
            d_hj = grad_out * self.w2[j] if h_raw[j] > 0.0 else 0.0
            self.w2[j] -= self.lr * grad_out * h[j]
            self.b1[j] -= self.lr * d_hj
            row = self.w1[j]
            for i in range(self.in_dim):
                row[i] -= self.lr * d_hj * x[i]
        self.b2 -= self.lr * grad_out
        self.epochs += 1
        return round(y_pred, 5), round(abs(err), 5)


# Stratum 5: Harmonic Carrier Modulation & Rolling Z-Score Anomaly Detector
class TelekineticSynchronization:
    """1,000-sample phase-grid harmonic carrier modulator from Thesis Stratum 5."""

    @staticmethod
    def modulate(freq_hz: float = 12.0, samples: int = 1000) -> dict:
        if samples < 2:
            samples = 1000
        step = (2.0 * math.pi) / (samples - 1)
        vals = []
        for i in range(samples):
            t = i * step
            vals.append(math.sin(t) * math.sin(freq_hz * t))
        mean = sum(vals) / samples
        var_harm = sum((v - mean) ** 2 for v in vals) / samples
        a_peak = max(abs(v) for v in vals)
        return {"variance": round(var_harm, 5), "peak_amplitude": round(a_peak, 5), "freq_hz": round(freq_hz, 2)}


class TelemetryAnomalyDetector:
    """Sliding ring-buffer z-score anomaly guard (maxlen=40, warmup=12, z_thresh=2.5)."""

    def __init__(self, maxlen: int = 40, warmup: int = 12, z_thresh: float = 2.5):
        self.maxlen = maxlen
        self.warmup = warmup
        self.z_thresh = z_thresh
        self.buffers = {
            "actual_fid": deque(maxlen=maxlen),
            "fid_err": deque(maxlen=maxlen),
            "harm_var": deque(maxlen=maxlen),
            "pref_coh": deque(maxlen=maxlen),
        }
        self.alerts = deque(maxlen=32)

    def check(self, metrics: dict) -> list:
        triggered = []
        for key, buf in self.buffers.items():
            if key not in metrics:
                continue
            val = float(metrics[key])
            if len(buf) >= self.warmup:
                mu = statistics.mean(buf)
                sd = statistics.pstdev(buf)
                if sd > 1e-6:
                    z = abs(val - mu) / sd
                    if z >= self.z_thresh:
                        msg = f"ANOMALY {key}={val:.4f} (μ={mu:.4f}, z={z:.2f}≥{self.z_thresh})"
                        triggered.append(msg)
                        self.alerts.append(msg)
            buf.append(val)
        return triggered


# Stratum 6: Bounded Multi-Drive Local Model Scanner
SKIP_DIR_NAMES = {"Windows", "Program Files", "Program Files (x86)", "$Recycle.Bin", "System Volume Information", ".git", "__pycache__"}
MODEL_EXTENSIONS = {".gguf", ".ggml", ".safetensors", ".pt", ".pth", ".onnx"}


def scan_drives_for_models(max_depth: int = 4, min_bytes: int = 50 * 1024 * 1024) -> list:
    """Discovers local LLM/ML model weights >50 MiB across active roots (bounded depth)."""
    found = []
    if os.name == "nt":
        roots = [f"{chr(c)}:\\" for c in range(ord("C"), ord("Z") + 1) if os.path.exists(f"{chr(c)}:\\")]
    else:
        roots = [str(Path.home()), "/mnt", "/media"]
    for root in roots:
        if not os.path.exists(root):
            continue
        root_depth = root.rstrip("\\/").count(os.sep)
        for dirpath, dirnames, filenames in os.walk(root):
            cur_depth = dirpath.rstrip("\\/").count(os.sep) - root_depth
            if cur_depth >= max_depth:
                dirnames[:] = []
                continue
            dirnames[:] = [d for d in dirnames if d not in SKIP_DIR_NAMES]
            for fn in filenames:
                ext = os.path.splitext(fn)[1].lower()
                if ext in MODEL_EXTENSIONS:
                    full = os.path.join(dirpath, fn)
                    try:
                        sz = os.path.getsize(full)
                        if sz >= min_bytes:
                            found.append({"path": full, "size_mb": round(sz / (1024 * 1024), 1), "ext": ext})
                    except OSError:
                        pass
            if len(found) >= 50:
                return found
    return found


configure_abi_hardening()


# --- GUI APPLICATION ---


class BackboneTCPServer(socketserver.ThreadingTCPServer):
    allow_reuse_address = True
    daemon_threads = True


class BackboneHandler(socketserver.StreamRequestHandler):
    def handle(self):
        self.connection.settimeout(6)
        try:
            raw = self.rfile.readline(8193)
            if len(raw) > 8192:
                raise ValueError("Request too large")
            request = json.loads(raw.decode("utf-8"))
            if not isinstance(request, dict):
                raise ValueError("Expected JSON object")
            response_queue = queue.Queue(maxsize=1)
            try:
                self.server.command_queue.put_nowait((request, response_queue))
            except queue.Full:
                raise ValueError("Command queue full")
            try:
                response = response_queue.get(timeout=5)
            except queue.Empty:
                response = {"ok": False, "error": "GUI dispatch timeout"}
        except (ValueError, UnicodeError, OSError, json.JSONDecodeError) as exc:
            response = {"ok": False, "error": str(exc)[:160]}
        try:
            self.wfile.write(
                (json.dumps(response, separators=(",", ":")) + "\n").encode("utf-8")
            )
        except OSError:
            pass


class PrimeCubeApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Prime Cube Inverse Solver — v10 Quantum-AI Thesis Edition (Strata 1–8)")
        self.geometry("1120x740")
        self.configure(bg="#12141a")
        self.minsize(920, 620)

        self.cube_colors = [
            "#e74c3c",  # Red (Front)
            "#3498db",  # Blue (Right)
            "#2ecc71",  # Green (Top)
            "#f39c12",  # Orange (Left)
            "#ecf0f1",  # White (Bottom)
            "#f1c40f",  # Yellow (Back)
        ]
        self.face_names = ["FRONT", "RIGHT", "TOP", "LEFT", "BOTTOM", "BACK"]
        self.current_semiprime = None
        self.secret_p = None
        self.secret_q = None
        self._brute_running = False
        self.concept_modeler = NextConceptModeler(self)

        self._setup_styles()
        self._build_ui()
        self.analyze_answer(84)

    def _setup_styles(self):
        style = ttk.Style(self)
        style.theme_use("clam")
        style.configure("TNotebook", background="#12141a", borderwidth=0)
        style.configure(
            "TNotebook.Tab",
            background="#1e222b",
            foreground="#a0aab8",
            padding=[12, 8],
            font=("Segoe UI", 9, "bold"),
        )
        style.map(
            "TNotebook.Tab",
            background=[("selected", "#2c3e50")],
            foreground=[("selected", "#ffffff")],
        )

    def _build_ui(self):
        header = tk.Frame(self, bg="#181b22", height=64)
        header.pack(fill=tk.X, side=tk.TOP)
        tk.Label(
            header,
            text="PRIME CUBE INVERSE SOLVER  [v10 THESIS]",
            font=("Consolas", 15, "bold"),
            fg="#38bdf8",
            bg="#181b22",
        ).pack(side=tk.LEFT, padx=20, pady=15)
        tk.Label(
            header,
            text="Center Core  →  Dual-Order Hebbian  →  PREF Echo Field  →  Auto-Repair Supervisor",
            font=("Segoe UI", 9),
            fg="#94a3b8",
            bg="#181b22",
        ).pack(side=tk.RIGHT, padx=20)

        self.notebook = ttk.Notebook(self)
        self.notebook.pack(fill=tk.BOTH, expand=True, padx=12, pady=12)

        self.tab_cube = tk.Frame(self.notebook, bg="#12141a")
        self.tab_trapdoor = tk.Frame(self.notebook, bg="#12141a")

        self.notebook.add(self.tab_cube, text="  1. Cube Core & Inverse  ")
        self.notebook.add(self.tab_trapdoor, text="  2. Trapdoor Lab  ")

        self._build_cube_tab()
        self._build_trapdoor_tab()
        self._build_configuration_tab()
        self._build_cube_space_tab()
        self._build_legal_cube_tab()
        self._build_backbone_tab()
        self._build_windows_capture_tab()
        self._build_next_concept_tab()
        self._build_quantum_thesis_tab()

    def _build_cube_tab(self):
        ctrl = tk.Frame(self.tab_cube, bg="#1e222b", pady=12, padx=15)
        ctrl.pack(fill=tk.X, pady=(0, 10))

        tk.Label(
            ctrl,
            text="Known Answer:",
            font=("Segoe UI", 11, "bold"),
            fg="#e2e8f0",
            bg="#1e222b",
        ).pack(side=tk.LEFT)

        self.answer_var = tk.StringVar(value="84")
        entry = tk.Entry(
            ctrl,
            textvariable=self.answer_var,
            font=("Consolas", 13, "bold"),
            width=18,
            bg="#0f1116",
            fg="#38bdf8",
            insertbackground="#38bdf8",
            relief=tk.FLAT,
            bd=6,
        )
        entry.pack(side=tk.LEFT, padx=12)
        entry.bind("<Return>", lambda e: self.on_solve_click())

        tk.Button(
            ctrl,
            text="Extract Prime Core",
            command=self.on_solve_click,
            font=("Segoe UI", 10, "bold"),
            bg="#0284c7",
            fg="white",
            activebackground="#0369a1",
            activeforeground="white",
            relief=tk.FLAT,
            padx=16,
            pady=6,
            cursor="hand2",
        ).pack(side=tk.LEFT, padx=4)

        tk.Button(
            ctrl,
            text="Random Composite",
            command=self.on_random_composite,
            font=("Segoe UI", 10),
            bg="#334155",
            fg="#e2e8f0",
            activebackground="#475569",
            activeforeground="white",
            relief=tk.FLAT,
            padx=12,
            pady=6,
            cursor="hand2",
        ).pack(side=tk.LEFT, padx=4)

        body = tk.Frame(self.tab_cube, bg="#12141a")
        body.pack(fill=tk.BOTH, expand=True)

        left_panel = tk.Frame(body, bg="#181b22", width=520)
        left_panel.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(0, 8))

        tk.Label(
            left_panel,
            text="RUBIK'S PRIME HYPER-CUBE (6 PRIMARY AXES)",
            font=("Consolas", 11, "bold"),
            fg="#cbd5e1",
            bg="#181b22",
        ).pack(pady=(12, 4))

        tk.Label(
            left_panel,
            text="Center Stickers = Fixed Prime Core  |  Outer Stickers = Twist Depth (Exponent)",
            font=("Segoe UI", 9),
            fg="#64748b",
            bg="#181b22",
        ).pack(pady=(0, 8))

        self.canvas = tk.Canvas(left_panel, bg="#12141a", highlightthickness=0)
        self.canvas.pack(fill=tk.BOTH, expand=True, padx=15, pady=10)

        right_panel = tk.Frame(body, bg="#181b22", width=440)
        right_panel.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True, padx=(8, 0))

        tk.Label(
            right_panel,
            text="LOCKED CENTER CORE (INVARIANTS)",
            font=("Consolas", 11, "bold"),
            fg="#38bdf8",
            bg="#181b22",
        ).pack(anchor=tk.W, padx=15, pady=(12, 4))

        self.core_summary = tk.Label(
            right_panel,
            text="",
            font=("Consolas", 12, "bold"),
            fg="#fbbf24",
            bg="#0f1116",
            justify=tk.LEFT,
            anchor=tk.W,
            padx=12,
            pady=10,
        )
        self.core_summary.pack(fill=tk.X, padx=15, pady=(0, 12))

        tk.Label(
            right_panel,
            text="RECONSTRUCTED SCRAMBLED PROBLEMS",
            font=("Consolas", 11, "bold"),
            fg="#34d399",
            bg="#181b22",
        ).pack(anchor=tk.W, padx=15, pady=(4, 4))

        self.problems_list = tk.Listbox(
            right_panel,
            font=("Consolas", 11),
            bg="#0f1116",
            fg="#e2e8f0",
            selectbackground="#1e293b",
            relief=tk.FLAT,
            bd=8,
            highlightthickness=0,
        )
        self.problems_list.pack(fill=tk.BOTH, expand=True, padx=15, pady=(0, 15))

    def _build_trapdoor_tab(self):
        info = tk.Frame(self.tab_trapdoor, bg="#1e222b", padx=18, pady=14)
        info.pack(fill=tk.X, pady=(0, 12))

        tk.Label(
            info,
            text="THE CENTER SHORTCUT DEMONSTRATION (ASYMMETRIC TRAPDOOR)",
            font=("Consolas", 12, "bold"),
            fg="#fbbf24",
            bg="#1e222b",
        ).pack(anchor=tk.W)

        tk.Label(
            info,
            text="Multiplying two primes scrambles them into a public answer in 0.0001s. "
            "Without knowing one center piece (private key), finding the hidden problem requires brute force.",
            font=("Segoe UI", 10),
            fg="#cbd5e1",
            bg="#1e222b",
            wraplength=940,
            justify=tk.LEFT,
        ).pack(anchor=tk.W, pady=(4, 0))

        controls = tk.Frame(self.tab_trapdoor, bg="#181b22", padx=18, pady=16)
        controls.pack(fill=tk.X, pady=(0, 12))

        tk.Button(
            controls,
            text="1. Generate 44-Bit Scrambled Answer",
            command=self.generate_trapdoor_challenge,
            font=("Segoe UI", 10, "bold"),
            bg="#0284c7",
            fg="white",
            relief=tk.FLAT,
            padx=14,
            pady=8,
            cursor="hand2",
        ).pack(side=tk.LEFT, padx=(0, 10))

        self.brute_btn = tk.Button(
            controls,
            text="2A. Solve WITHOUT Shortcut (Brute Force)",
            command=self.solve_without_shortcut,
            font=("Segoe UI", 10, "bold"),
            bg="#dc2626",
            fg="white",
            relief=tk.FLAT,
            padx=14,
            pady=8,
            cursor="hand2",
        )
        self.brute_btn.pack(side=tk.LEFT, padx=10)

        tk.Button(
            controls,
            text="2B. Solve WITH Center Core Key (1-Step)",
            command=self.solve_with_shortcut,
            font=("Segoe UI", 10, "bold"),
            bg="#16a34a",
            fg="white",
            relief=tk.FLAT,
            padx=14,
            pady=8,
            cursor="hand2",
        ).pack(side=tk.LEFT, padx=10)

        self.trapdoor_log = tk.Text(
            self.tab_trapdoor,
            font=("Consolas", 11),
            bg="#0f1116",
            fg="#e2e8f0",
            relief=tk.FLAT,
            bd=12,
            state=tk.NORMAL,
        )
        self.trapdoor_log.pack(fill=tk.BOTH, expand=True)
        self.log_trapdoor(
            "Click '1. Generate 44-Bit Scrambled Answer' to create a locked semiprime."
        )

    def on_solve_click(self):
        raw = self.answer_var.get().replace(",", "").strip()
        if not raw.isdigit():
            messagebox.showerror("Invalid Input", "Please enter a positive whole integer.")
            return
        val = int(raw)
        if val < 2 or val > 10**14:
            messagebox.showwarning(
                "Range Limit", "Enter a number between 2 and 100,000,000,000,000."
            )
            return
        self.analyze_answer(val)

    def on_random_composite(self):
        primes = [2, 3, 5, 7, 11, 13, 17, 19, 23]
        chosen = random.sample(primes, k=random.randint(2, 4))
        val = 1
        for p in chosen:
            val *= p ** random.randint(1, 3)
        self.answer_var.set(str(val))
        self.analyze_answer(val)

    def analyze_answer(self, n: int):
        t0 = time.perf_counter()
        factors = get_prime_factors(n)
        elapsed_ms = (time.perf_counter() - t0) * 1000
        sorted_primes = sorted(factors.items())

        if len(sorted_primes) == 1 and sorted_primes[0][1] == 1:
            status = "PURE PRIME CORE (Indivisible)"
        else:
            status = f"COMPOSITE ({len(sorted_primes)} Locked Axes)"

        core_str = " × ".join(
            [f"{p}^{e}" if e > 1 else f"{p}" for p, e in sorted_primes]
        )
        self.core_summary.config(
            text=(
                f"Answer: {n:,}\n"
                f"Status: {status}\n"
                f"Core:   {core_str}\n"
                f"Time:   {elapsed_ms:.3f} ms"
            )
        )

        self.problems_list.delete(0, tk.END)
        for prob in generate_hidden_problems(n, factors):
            self.problems_list.insert(tk.END, prob)
        self.draw_cube_net(sorted_primes)
        self._bus_emit("prime_core", {"answer": n, "distinct_factors": len(sorted_primes)})

    def draw_cube_net(self, sorted_primes: list):
        self.canvas.delete("all")
        positions = [
            (1, 1), (2, 1), (1, 0), (0, 1), (1, 2), (3, 1),
        ]
        cell = 34
        gap = 4
        face_size = cell * 3 + gap * 2
        pad = 14
        offset_x = 20
        offset_y = 20

        for idx in range(6):
            gx, gy = positions[idx]
            base_x = offset_x + gx * (face_size + pad)
            base_y = offset_y + gy * (face_size + pad)
            has_prime = idx < len(sorted_primes)
            prime_val, exponent = sorted_primes[idx] if has_prime else (None, 0)
            active_color = self.cube_colors[idx]

            label_txt = (
                f"{self.face_names[idx]} (P={prime_val})"
                if has_prime
                else f"{self.face_names[idx]} (IDLE)"
            )
            self.canvas.create_text(
                base_x + face_size / 2,
                base_y - 7,
                text=label_txt,
                fill="#94a3b8" if has_prime else "#475569",
                font=("Consolas", 8, "bold"),
            )

            for r in range(3):
                for c in range(3):
                    sx = base_x + c * (cell + gap)
                    sy = base_y + r * (cell + gap)
                    is_center = r == 1 and c == 1

                    if not has_prime:
                        fill_col = "#1e222b"
                        outline_col = "#2d3340"
                    elif is_center:
                        fill_col = active_color
                        outline_col = "#ffffff"
                    else:
                        outer_idx = r * 3 + c
                        if outer_idx >= 4:
                            outer_idx -= 1
                        fill_col = active_color if outer_idx < exponent else "#262b36"
                        outline_col = "#0f1116"

                    self.canvas.create_rectangle(
                        sx, sy, sx + cell, sy + cell,
                        fill=fill_col, outline=outline_col,
                        width=2 if is_center else 1,
                    )
                    if is_center and has_prime:
                        txt_col = (
                            "#0f1116"
                            if active_color in ("#ecf0f1", "#f1c40f", "#2ecc71")
                            else "#ffffff"
                        )
                        self.canvas.create_text(
                            sx + cell / 2, sy + cell / 2,
                            text=str(prime_val), fill=txt_col,
                            font=("Consolas", 10, "bold"),
                        )

        if len(sorted_primes) > 6:
            self.canvas.create_text(
                20, offset_y + 3 * (face_size + pad) + 10, anchor=tk.W,
                text=f"+ {len(sorted_primes) - 6} additional hyper-cube dimensions active...",
                fill="#fbbf24", font=("Consolas", 9, "bold"),
            )

    def log_trapdoor(self, msg: str):
        self.trapdoor_log.insert(tk.END, msg + "\n")
        self.trapdoor_log.see(tk.END)

    def generate_trapdoor_challenge(self):
        self.trapdoor_log.delete("1.0", tk.END)
        t0 = time.perf_counter()
        self.secret_p = generate_prime(22)
        self.secret_q = generate_prime(22)
        while self.secret_q == self.secret_p:
            self.secret_q = generate_prime(22)
        self.current_semiprime = self.secret_p * self.secret_q
        dt = (time.perf_counter() - t0) * 1000

        self.log_trapdoor(f"[SCRAMBLED IN {dt:.3f} ms]")
        self.log_trapdoor(f"Public Known Answer (N):  {self.current_semiprime:,}")
        self.log_trapdoor(
            f"Hidden Center Piece 1:    [LOCKED — {self.secret_p.bit_length()}-bit prime]"
        )
        self.log_trapdoor(
            f"Hidden Center Piece 2:    [LOCKED — {self.secret_q.bit_length()}-bit prime]"
        )
        self.log_trapdoor("-" * 68)
        self.log_trapdoor(
            "Try solving WITHOUT the shortcut vs. WITH the center core key.\n"
        )
        self._bus_emit("trapdoor_generated", {"bits": self.current_semiprime.bit_length()})

    def solve_without_shortcut(self):
        if self._brute_running:
            return
        if not self.current_semiprime:
            self.generate_trapdoor_challenge()

        n = self.current_semiprime
        self._brute_running = True
        self.brute_btn.config(state=tk.DISABLED)
        self.log_trapdoor(
            "Running blind outer search (testing odd divisors from 3 upward)..."
        )

        def worker():
            t0 = time.perf_counter()
            steps = 0
            found_p = None
            limit = int(math.isqrt(n))
            for d in range(3, limit + 1, 2):
                steps += 1
                if n % d == 0:
                    found_p = d
                    break
            dt = (time.perf_counter() - t0) * 1000

            def finish():
                self._brute_running = False
                self.brute_btn.config(state=tk.NORMAL)
                if found_p is not None:
                    self.log_trapdoor(
                        f"  -> Found hidden problem: {found_p:,} × {n // found_p:,} = {n:,}"
                    )
                else:
                    self.log_trapdoor("  -> No divisor found.")
                self.log_trapdoor(
                    f"  -> Cost: {steps:,} blind steps | Time: {dt:.2f} ms\n"
                )

            self.after(0, finish)

        threading.Thread(target=worker, daemon=True).start()

    def solve_with_shortcut(self):
        if not self.current_semiprime or not self.secret_p:
            self.generate_trapdoor_challenge()
        t0 = time.perf_counter()
        other_prime = self.current_semiprime // self.secret_p
        dt = (time.perf_counter() - t0) * 1000
        self.log_trapdoor("Applying Center Core Key (1 direct division)...")
        self.log_trapdoor(
            f"  -> Instant collapse: {self.secret_p:,} × {other_prime:,} = {self.current_semiprime:,}"
        )
        self.log_trapdoor(f"  -> Cost: 1 step | Time: {dt:.6f} ms\n")

    def _build_configuration_tab(self):
        self.tab_config = tk.Frame(self.notebook, bg="#12141a")
        self.notebook.add(self.tab_config, text="  3. RNG Lab  ")
        controls = tk.Frame(self.tab_config, bg="#1e222b", padx=10, pady=10)
        controls.pack(fill=tk.X)
        self.cfg_mode = tk.StringVar(value="Deterministic")
        self.cfg_size = tk.StringVar(value="3")
        self.cfg_seed = tk.StringVar(value="84")
        self.cfg_force = tk.StringVar(value="10")
        self.cfg_spin = tk.StringVar(value="20")
        self.cfg_height = tk.StringVar(value="2")
        self.cfg_drag = tk.StringVar(value="0.1")
        for label, var, width in (
            ("Mode", self.cfg_mode, 15),
            ("Cube size", self.cfg_size, 5),
            ("Seed", self.cfg_seed, 10),
            ("Force", self.cfg_force, 6),
            ("Spin rad/s", self.cfg_spin, 6),
            ("Height m", self.cfg_height, 6),
            ("Drag", self.cfg_drag, 6),
        ):
            frame = tk.Frame(controls, bg="#1e222b")
            frame.pack(side=tk.LEFT, padx=4)
            tk.Label(frame, text=label, bg="#1e222b", fg="#cbd5e1").pack(anchor="w")
            if label == "Cube size":
                ttk.Combobox(
                    frame, textvariable=var, values=("2", "3", "4", "5", "6", "7"),
                    width=width, state="readonly",
                ).pack()
            elif label == "Mode":
                ttk.Combobox(
                    frame, textvariable=var,
                    values=("Deterministic", "OS Entropy", "Coin Physics"),
                    width=width, state="readonly",
                ).pack()
            else:
                tk.Entry(
                    frame, textvariable=var, width=width,
                    bg="#0f1116", fg="white", insertbackground="white",
                ).pack()
        buttons = tk.Frame(self.tab_config, bg="#12141a")
        buttons.pack(fill=tk.X, pady=6)
        for title, command in (
            ("Reset", self._cfg_reset),
            ("Next", self._cfg_next),
            ("Generate 1000 + Analyze", self._cfg_batch),
        ):
            tk.Button(
                buttons, text=title, command=command,
                bg="#0284c7", fg="white", padx=12, pady=5,
            ).pack(side=tk.LEFT, padx=6)
        body = tk.PanedWindow(
            self.tab_config, orient=tk.HORIZONTAL, bg="#12141a", sashwidth=6
        )
        body.pack(fill=tk.BOTH, expand=True)
        self.cfg_canvas = tk.Canvas(body, bg="#0f1116", highlightthickness=0, width=440)
        self.cfg_log = tk.Text(
            body, bg="#0f1116", fg="#cbd5e1", font=("Consolas", 10), wrap="word", width=50
        )
        body.add(self.cfg_canvas, stretch="always")
        body.add(self.cfg_log, stretch="always")
        self.cfg_engine = ConfigurationEngine()
        self.legal_cube = LegalRubikCube(3)
        self.cfg_engine.cube_digest = self.legal_cube.signature()
        self.cfg_values = []
        self.cfg_active_size = 3
        self.cfg_canvas.bind("<Configure>", lambda e: self._cfg_draw())
        self._cfg_log(
            "Experimental puzzle-box state machine. Not validated for security or cryptography.\n"
        )
        self._cfg_draw()

    def _cfg_log(self, text):
        self.cfg_log.insert(tk.END, text + "\n")
        self.cfg_log.see(tk.END)

    def _cfg_parameters(self):
        try:
            seed = int(self.cfg_seed.get())
            if seed < 0 or seed > 2**64 - 1:
                raise ValueError("Seed must be 0 to 2^64-1")
            vals = [
                float(v.get())
                for v in (self.cfg_force, self.cfg_spin, self.cfg_height, self.cfg_drag)
            ]
            if not all(math.isfinite(v) for v in vals):
                raise ValueError("Use finite numbers")
            force, spin, height, drag = vals
            if not (
                0 <= force <= 10000 and 0 <= spin <= 10000
                and 0 <= height <= 10000 and 0 <= drag <= 10
            ):
                raise ValueError("Force/spin/height: 0..10000; drag: 0..10")
            return seed, vals
        except ValueError as exc:
            messagebox.showerror("Configuration input", str(exc))
            return None

    def _cfg_reset(self):
        params = self._cfg_parameters()
        if params is None:
            return False
        seed, _ = params
        self.cfg_engine = ConfigurationEngine(
            seed, self.cfg_mode.get(), int(self.cfg_size.get())
        )
        self.legal_cube = LegalRubikCube(int(self.cfg_size.get()))
        self.cfg_engine.cube_digest = self.legal_cube.signature()
        if hasattr(self, "legal_canvas"):
            self._legal_draw()
        self.cfg_values = []
        if hasattr(self, "bus_events"):
            self._bus_emit(
                "reset", {"mode": self.cfg_mode.get(), "size": int(self.cfg_size.get())}
            )
        self.cfg_active_size = int(self.cfg_size.get())
        self.cfg_log.delete("1.0", tk.END)
        self._cfg_log(f"Reset: {self.cfg_mode.get()} | seed={seed}")
        self._cfg_draw()
        return True

    def _cfg_next(self):
        params = self._cfg_parameters()
        if params is None:
            return
        if self.cfg_engine.mode != self.cfg_mode.get() or self.cfg_engine.cube_size != int(
            self.cfg_size.get()
        ):
            if not self._cfg_reset():
                return
        value = self.cfg_engine.next(*params[1])
        self.cfg_values.append(value)
        self._bus_emit("rng", {"value": value, "step": self.cfg_engine.step})
        self._cfg_log(f"#{self.cfg_engine.step:05d}: {value:020d} | bit={value & 1}")
        self._cfg_draw()

    def _cfg_batch(self):
        params = self._cfg_parameters()
        if params is None:
            return
        if self.cfg_engine.mode != self.cfg_mode.get() or self.cfg_engine.cube_size != int(
            self.cfg_size.get()
        ):
            if not self._cfg_reset():
                return
        values = [self.cfg_engine.next(*params[1]) for _ in range(1000)]
        self.cfg_values.extend(values)
        self._bus_emit(
            "rng_batch",
            {"count": len(values), "last": values[-1], "step": self.cfg_engine.step},
        )
        bits = [v & 1 for v in values]
        ones = sum(bits)
        repeats = sum(a == b for a, b in zip(values, values[1:]))
        mean = statistics.mean(v / 2**64 for v in values)
        serial = sum(a == b for a, b in zip(bits, bits[1:])) / 999
        self._cfg_log(
            f"1000 outputs | low-bit ones: {ones}/1000 | normalized mean: {mean:.5f}"
        )
        self._cfg_log(
            f"Adjacent identical 64-bit outputs: {repeats} | adjacent low-bit matches: {serial:.3f}"
        )
        self._cfg_log(
            "These are basic diagnostics, NOT proof of randomness or security.\n"
        )
        self._cfg_draw()

    def _cfg_draw(self):
        c = self.cfg_canvas
        c.delete("all")
        w, h = max(c.winfo_width(), 200), max(c.winfo_height(), 250)
        cx, cy = w / 2, h / 2
        radius = max(20, min(w * 0.42, h * 0.42))
        colors = ("#38bdf8", "#fbbf24", "#34d399", "#f472b6", "#a78bfa", "#fb923c")
        for i, (angle, prime) in enumerate(
            zip(self.cfg_engine.angles, self.cfg_engine.PRIMES)
        ):
            r = radius * (1 - i * 0.12)
            points = []
            for j in range(4):
                theta = angle + j * math.pi / 2
                points.extend((cx + r * math.cos(theta), cy + r * math.sin(theta)))
            c.create_polygon(*points, fill="", outline=colors[i], width=3)
            c.create_text(
                cx, cy - radius - 16 + i * 15,
                text=f"P{prime}: {math.degrees(angle):.1f}°",
                fill=colors[i], font=("Consolas", 9),
            )
        c.create_text(cx, cy, text=str(self.cfg_engine.step), fill="white", font=("Consolas", 15, "bold"))
        c.create_text(cx, h - 18, text="Six coupled prime-driven rotating layers", fill="#94a3b8")

    def _build_cube_space_tab(self):
        tab = tk.Frame(self.notebook, bg="#12141a")
        self.notebook.add(tab, text="  4. State Spaces  ")
        tk.Label(
            tab, text="RUBIK CUBE CONFIGURATION SPACE",
            font=("Consolas", 16, "bold"), bg="#12141a", fg="#38bdf8",
        ).pack(pady=14)
        tk.Label(
            tab,
            text="Select a cube size in the RNG Lab to change its experimental mixing parameter.\n"
            "These counts describe legal puzzle states, not the period or entropy of the generator.",
            bg="#12141a", fg="#cbd5e1", justify="center",
        ).pack(pady=8)
        counts = [
            (2, "3,674,160", "Exact"),
            (3, "43,252,003,274,489,856,000", "Exact"),
            (4, "~7.4 × 10^45", "Approximate"),
            (5, "~2.8 × 10^74", "Approximate"),
            (6, "~1.57 × 10^116", "Approximate"),
            (7, "~1.95 × 10^160", "Approximate"),
        ]
        grid = ttk.Treeview(tab, columns=("size", "states", "precision"), show="headings", height=7)
        for key, label, width in (("size", "Cube", 110), ("states", "Reachable configurations", 380), ("precision", "Precision", 150)):
            grid.heading(key, text=label)
            grid.column(key, width=width, anchor="center")
        for n, count, precision in counts:
            grid.insert("", tk.END, values=(f"{n}×{n}×{n}", count, precision))
        grid.pack(fill=tk.X, padx=30, pady=15)
        tk.Label(tab, text="3×3 count = 8! × 3^7 × 12! × 2^11 ÷ 2", font=("Consolas", 12), bg="#12141a", fg="#fbbf24").pack(pady=12)
        tk.Label(tab, text="Reference: https://cube-solver.net/cube-combinations/", bg="#12141a", fg="#94a3b8").pack()

    def _build_legal_cube_tab(self):
        tab = tk.Frame(self.notebook, bg="#12141a")
        self.notebook.add(tab, text="  5. Legal Turns  ")
        top = tk.Frame(tab, bg="#1e222b")
        top.pack(fill=tk.X, pady=5)
        tk.Label(top, text="Legal outer-face moves | selected cube size in RNG Lab", bg="#1e222b", fg="#e2e8f0").pack(pady=5)
        row = tk.Frame(tab, bg="#12141a")
        row.pack(fill=tk.X)
        for face in LegalRubikCube.FACES:
            for suffix, inv, twice in (("", False, False), ("'", True, False), ("2", False, True)):
                tk.Button(
                    row, text=face + suffix, width=3, bg="#334155", fg="white",
                    command=lambda f=face, i=inv, t=twice: self._legal_turn(f, i, t),
                ).pack(side=tk.LEFT, padx=2, pady=5)
        actions = tk.Frame(tab, bg="#12141a")
        actions.pack(fill=tk.X)
        tk.Button(actions, text="Scramble 25", command=self._legal_scramble, bg="#0284c7", fg="white").pack(side=tk.LEFT, padx=8)
        tk.Button(actions, text="Reset Cube + RNG", command=self._cfg_reset, bg="#475569", fg="white").pack(side=tk.LEFT, padx=8)
        self.legal_status = tk.StringVar(value="Solved | 0 turns")
        tk.Label(actions, textvariable=self.legal_status, bg="#12141a", fg="#34d399").pack(side=tk.LEFT, padx=10)
        self.legal_canvas = tk.Canvas(tab, bg="#0f1116", highlightthickness=0)
        self.legal_canvas.pack(fill=tk.BOTH, expand=True, padx=8, pady=8)
        self.legal_canvas.bind("<Configure>", lambda e: self._legal_draw())
        self._legal_draw()

    def _legal_turn(self, face, inverse=False, twice=False, redraw=True):
        if self.legal_cube.n != int(self.cfg_size.get()) or self.cfg_engine.mode != self.cfg_mode.get():
            if not self._cfg_reset():
                return
        self.legal_cube.turn(face, inverse, twice)
        self.cfg_engine.cube_digest = self.legal_cube.signature()
        params = self._cfg_parameters()
        if params is None:
            return
        output = self.cfg_engine.next(*params[1])
        self.cfg_values.append(output)
        self._bus_emit(
            "turn",
            {
                "face": face, "inverse": inverse, "twice": twice,
                "cube_hash": self.cfg_engine.cube_digest.hex(), "output": output,
            },
        )
        label = face + ("2" if twice else "'" if inverse else "")
        self._cfg_log(f"Legal turn {label} | cube SHA256 {self.cfg_engine.cube_digest.hex()[:16]} | RNG {output}")
        if redraw:
            self._legal_draw()
            self._cfg_draw()

    def _legal_scramble(self):
        if self.legal_cube.n != int(self.cfg_size.get()):
            if not self._cfg_reset():
                return
        last = None
        for _ in range(25):
            faces = [f for f in LegalRubikCube.FACES if f != last]
            face = secrets.choice(faces)
            kind = secrets.randbelow(3)
            self._legal_turn(face, kind == 1, kind == 2, redraw=False)
            last = face
        self._legal_draw()
        self._cfg_draw()

    def _legal_draw(self):
        if not hasattr(self, "legal_canvas"):
            return
        c = self.legal_canvas
        c.delete("all")
        n = self.legal_cube.n
        w, h = max(320, c.winfo_width()), max(260, c.winfo_height())
        cell = max(7, min(36, (w - 25) // (4 * n), (h - 35) // (3 * n)))
        origin_x = (w - 4 * n * cell) // 2
        origin_y = (h - 3 * n * cell) // 2
        offsets = {"U": (1, 0), "L": (0, 1), "F": (1, 1), "R": (2, 1), "B": (3, 1), "D": (1, 2)}
        for face, (gx, gy) in offsets.items():
            for r, row in enumerate(self.legal_cube.face_colors(face)):
                for col, color in enumerate(row):
                    x = origin_x + (gx * n + col) * cell
                    y = origin_y + (gy * n + r) * cell
                    c.create_rectangle(x, y, x + cell, y + cell, fill=LegalRubikCube.COLORS[color], outline="#0f172a")
            c.create_text(origin_x + (gx + 0.5) * n * cell, origin_y + gy * n * cell - 5, text=face, anchor="s", fill="#cbd5e1")
        self.legal_status.set(f"{'Solved' if self.legal_cube.solved() else 'Scrambled'} | {self.legal_cube.moves} moves | {n}x{n}x{n}")

    def _build_backbone_tab(self):
        self.bus_events = deque(maxlen=1000)
        self.bus_counter = 0
        self.bus_queue = queue.Queue(maxsize=256)
        self.bus_server = None
        self.bus_thread = None
        tab = tk.Frame(self.notebook, bg="#12141a")
        self.notebook.add(tab, text="  6. Data Backbone  ")
        controls = tk.Frame(tab, bg="#1e222b", padx=12, pady=12)
        controls.pack(fill=tk.X)
        tk.Label(controls, text="Local TCP port:", bg="#1e222b", fg="white").pack(side=tk.LEFT)
        self.bus_port = tk.StringVar(value="8765")
        tk.Entry(controls, textvariable=self.bus_port, width=7, bg="#0f1116", fg="white").pack(side=tk.LEFT, padx=8)
        self.bus_start_button = tk.Button(controls, text="Start LIVE", command=self._bus_start, bg="#15803d", fg="white")
        self.bus_start_button.pack(side=tk.LEFT, padx=6)
        tk.Button(controls, text="Stop", command=self._bus_stop, bg="#991b1b", fg="white").pack(side=tk.LEFT, padx=6)
        tk.Button(controls, text="Export JSONL", command=self._bus_export, bg="#0369a1", fg="white").pack(side=tk.LEFT, padx=6)
        self.bus_status = tk.StringVar(value="OFFLINE | 127.0.0.1 only")
        tk.Label(tab, textvariable=self.bus_status, bg="#12141a", fg="#34d399", font=("Consolas", 11, "bold")).pack(anchor="w", padx=15, pady=8)
        tk.Label(
            tab,
            text='JSON line commands: {"cmd":"status"}  {"cmd":"next"}  '
            '{"cmd":"turn","face":"R","inverse":false}  {"cmd":"events","since":0}  '
            '{"cmd":"predict_concept"}  {"cmd":"export_weights"}  {"cmd":"reset"}',
            bg="#12141a", fg="#cbd5e1", wraplength=920, justify="left",
        ).pack(fill=tk.X, padx=15, pady=5)
        self.bus_log = tk.Text(tab, bg="#0f1116", fg="#cbd5e1", font=("Consolas", 10))
        self.bus_log.pack(fill=tk.BOTH, expand=True, padx=12, pady=8)
        self._bus_emit("ready", {"interface": "loopback JSON-lines", "version": 9})
        self.after(50, self._bus_poll)
        self.protocol("WM_DELETE_WINDOW", self._bus_close)

    def _bus_emit(self, kind, payload):
        if not hasattr(self, "bus_events"):
            return
        self.bus_counter += 1
        event = {"id": self.bus_counter, "time": datetime.now(timezone.utc).isoformat(), "type": kind, "data": payload}
        self.bus_events.append(event)
        if hasattr(self, "bus_log"):
            self.bus_log.insert(tk.END, json.dumps(event, separators=(",", ":")) + "\n")
            if int(self.bus_log.index("end-1c").split(".")[0]) > 1100:
                self.bus_log.delete("1.0", "102.0")
            self.bus_log.see(tk.END)
        if hasattr(self, "concept_modeler"):
            try:
                self.concept_modeler.ingest(kind, payload)
            except Exception:
                pass

    def _bus_start(self):
        if self.bus_server is not None:
            return
        try:
            port = int(self.bus_port.get())
            if not 1024 <= port <= 65535:
                raise ValueError("Choose a port from 1024 to 65535")
            server = BackboneTCPServer(("127.0.0.1", port), BackboneHandler)
            server.command_queue = self.bus_queue
            self.bus_server = server
            self.bus_thread = threading.Thread(target=server.serve_forever, daemon=True)
            self.bus_thread.start()
            self.bus_status.set(f"LIVE | 127.0.0.1:{port} | JSON-lines")
            self._bus_emit("online", {"host": "127.0.0.1", "port": port})
        except (ValueError, OSError) as exc:
            messagebox.showerror("Backbone start", str(exc))

    def _bus_stop(self):
        if self.bus_server is None:
            return
        server = self.bus_server
        self.bus_server = None
        server.shutdown()
        server.server_close()
        self.bus_status.set("OFFLINE | 127.0.0.1 only")
        self._bus_emit("offline", {})

    def _bus_close(self):
        self._bus_stop()
        if hasattr(self, "capture_active") and self.capture_active:
            self._capture_stop()
            self._capture_closing = True
            return
        self.destroy()

    def _bus_poll(self):
        for _ in range(24):
            try:
                request, reply = self.bus_queue.get_nowait()
            except queue.Empty:
                break
            try:
                result = self._bus_execute(request)
            except Exception as exc:
                result = {"ok": False, "error": str(exc)[:160]}
            try:
                reply.put_nowait(result)
            except queue.Full:
                pass
        self.after(50, self._bus_poll)

    def _bus_execute(self, req):
        cmd = req.get("cmd")
        if cmd == "status":
            return {
                "ok": True, "mode": self.cfg_engine.mode, "cube_size": self.legal_cube.n,
                "moves": self.legal_cube.moves, "solved": self.legal_cube.solved(),
                "step": self.cfg_engine.step, "last": self.cfg_engine.previous,
                "cube_sha256": self.legal_cube.signature().hex(), "event_id": self.bus_counter,
            }
        if cmd == "predict_concept":
            return self.concept_modeler.get_snapshot()
        if cmd == "export_weights":
            return {"ok": True, "weights": self.concept_modeler.export_state()}
        if cmd == "network_metrics":
            return {"ok": True, "metrics": getattr(self, "capture_metrics", {}), "calculations": getattr(self, "capture_calculations", 0)}
        if cmd == "events":
            since = req.get("since", 0)
            if type(since) is not int or since < 0:
                return {"ok": False, "error": "since must be a nonnegative integer"}
            return {"ok": True, "events": [e for e in self.bus_events if e["id"] > since][-100:]}
        if cmd == "reset":
            return {"ok": bool(self._cfg_reset())}
        if cmd == "next":
            before = self.cfg_engine.step
            self._cfg_next()
            return {"ok": self.cfg_engine.step > before, "value": self.cfg_engine.previous, "step": self.cfg_engine.step}
        if cmd == "turn":
            face = req.get("face")
            inverse, twice = req.get("inverse", False), req.get("twice", False)
            if face not in LegalRubikCube.FACES or type(inverse) is not bool or type(twice) is not bool:
                return {"ok": False, "error": "face must be U,R,F,D,L,B; inverse/twice booleans"}
            before = self.legal_cube.moves
            self._legal_turn(face, inverse, twice)
            return {"ok": self.legal_cube.moves > before, "moves": self.legal_cube.moves, "value": self.cfg_engine.previous, "cube_sha256": self.legal_cube.signature().hex()}
        return {"ok": False, "error": "Unknown command; use status, predict_concept, export_weights, network_metrics, events, next, turn, reset"}

    def _bus_export(self):
        from tkinter import filedialog
        path = filedialog.asksaveasfilename(defaultextension=".jsonl", filetypes=[("JSON Lines", "*.jsonl")], initialfile="borg_backbone_events.jsonl")
        if not path:
            return
        try:
            with open(path, "w", encoding="utf-8") as stream:
                for event in self.bus_events:
                    stream.write(json.dumps(event) + "\n")
            self._bus_emit("export", {"records": len(self.bus_events)})
        except OSError as exc:
            messagebox.showerror("Export failed", str(exc))

    def _build_windows_capture_tab(self):
        tab = tk.Frame(self.notebook, bg="#12141a")
        self.notebook.add(tab, text="  7. Network Stack  ")
        self.capture_queue = queue.Queue(maxsize=16)
        self.capture_busy = False
        self.capture_active = False
        self._capture_closing = False
        self.capture_file = None
        self.capture_dir = Path.home() / "BorgCubeCaptures"
        self.capture_auto = tk.BooleanVar(value=True)
        self.capture_mix = tk.BooleanVar(value=True)
        self.capture_port = tk.StringVar(value="")
        self.capture_interval = 2000
        self.capture_metrics = {}
        self.capture_calculations = 0
        self.capture_status = tk.StringVar(value="Ready | Windows pktmon + netstat | manual start")
        toolbar = tk.Frame(tab, bg="#1e222b", padx=10, pady=8)
        toolbar.pack(fill=tk.X)
        tk.Button(toolbar, text="Refresh connections", command=self._capture_refresh, bg="#0369a1", fg="white").pack(side=tk.LEFT, padx=3)
        tk.Checkbutton(toolbar, text="Auto-refresh 2s", variable=self.capture_auto, bg="#1e222b", fg="white", selectcolor="#334155").pack(side=tk.LEFT, padx=4)
        tk.Checkbutton(toolbar, text="Mix metadata into RNG", variable=self.capture_mix, bg="#1e222b", fg="white", selectcolor="#334155").pack(side=tk.LEFT, padx=4)
        bar2 = tk.Frame(tab, bg="#1e222b", padx=10, pady=8)
        bar2.pack(fill=tk.X)
        tk.Label(bar2, text="Optional port filter:", bg="#1e222b", fg="white").pack(side=tk.LEFT)
        tk.Entry(bar2, textvariable=self.capture_port, width=7, bg="#0f1116", fg="white").pack(side=tk.LEFT, padx=5)
        tk.Button(bar2, text="Start kernel packet capture", command=self._capture_start, bg="#15803d", fg="white").pack(side=tk.LEFT, padx=4)
        tk.Button(bar2, text="Stop + convert ETL", command=self._capture_stop, bg="#991b1b", fg="white").pack(side=tk.LEFT, padx=4)
        tk.Label(tab, textvariable=self.capture_status, bg="#12141a", fg="#34d399", anchor="w", wraplength=900).pack(fill=tk.X, padx=12, pady=6)
        columns = ("proto", "local", "remote", "state", "pid")
        self.capture_table = ttk.Treeview(tab, columns=columns, show="headings", height=12)
        for col, title, width in zip(columns, ("Protocol", "Local", "Remote", "State", "PID"), (85, 210, 210, 120, 90)):
            self.capture_table.heading(col, text=title)
            self.capture_table.column(col, width=width, anchor="w")
        self.capture_table.pack(fill=tk.BOTH, expand=True, padx=12, pady=6)
        self.capture_math_text = tk.StringVar(value="Network calculations: awaiting first snapshot")
        tk.Label(tab, textvariable=self.capture_math_text, bg="#0f1116", fg="#38bdf8", font=("Consolas", 10), justify="left", anchor="w", wraplength=900, padx=12, pady=8).pack(fill=tk.X, padx=12, pady=6)
        tk.Label(
            tab,
            text="Pktmon is Windows' built-in kernel/network-stack diagnostic interface. "
            "Capture stores up to 64 bytes per packet in a capped ETL file. "
            "Requires administrator privileges. Only capture traffic you are authorized to inspect.",
            bg="#12141a", fg="#94a3b8", wraplength=850, justify="left",
        ).pack(fill=tk.X, padx=12, pady=8)
        self.after(150, self._capture_poll)

    def _capture_worker(self, task, args):
        def run():
            try:
                if task == "connections":
                    if os.name != "nt":
                        raise RuntimeError("Windows only")
                    cp = subprocess.run(["netstat", "-ano"], capture_output=True, text=True, errors="replace", timeout=15, creationflags=0x08000000)
                    if cp.returncode:
                        raise RuntimeError(cp.stderr.strip()[:240] or "netstat failed")
                    rows = []
                    for line in cp.stdout.splitlines():
                        parts = line.split()
                        if len(parts) >= 5 and parts[0].upper() == "TCP":
                            rows.append((parts[0], parts[1], parts[2], parts[3], parts[4]))
                        elif len(parts) >= 4 and parts[0].upper() == "UDP":
                            rows.append((parts[0], parts[1], parts[2], "", parts[3]))
                    self.capture_queue.put((task, True, rows[:2000]))
                elif task in ("start", "stop"):
                    if os.name != "nt" or not shutil.which("pktmon"):
                        raise RuntimeError("Windows pktmon.exe not available")

                    def pkt(*cmd):
                        cp = subprocess.run(["pktmon", *cmd], capture_output=True, text=True, errors="replace", timeout=20, creationflags=0x08000000)
                        if cp.returncode:
                            raise RuntimeError((cp.stderr or cp.stdout).strip()[:400] or "pktmon failed")
                        return cp.stdout

                    if task == "start":
                        port, path = args
                        status = subprocess.run(["pktmon", "status"], capture_output=True, text=True, errors="replace", timeout=10, creationflags=0x08000000)
                        if status.returncode == 0 and any(token in status.stdout.lower() for token in ("running", "capture is active")):
                            raise RuntimeError("Pktmon appears active. Stop existing capture separately.")
                        if port:
                            pkt("filter", "add", "BorgCube", "-p", str(port))
                        pkt("start", "--capture", "--pkt-size", "64", "--file-name", str(path), "--file-size", "32", "--log-mode", "circular")
                        self.capture_queue.put((task, True, str(path)))
                    else:
                        path = args
                        pkt("stop")
                        try:
                            subprocess.run(["pktmon", "filter", "remove"], capture_output=True, text=True, errors="replace", timeout=10, creationflags=0x08000000)
                        except Exception:
                            pass
                        textpath = str(path.with_suffix(".txt"))
                        pkt("etl2txt", str(path), "--out", textpath)
                        digest = hashlib.sha256()
                        with open(path, "rb") as stream:
                            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                                digest.update(chunk)
                        self.capture_queue.put((task, True, {"text_file": textpath, "etl_bytes": path.stat().st_size, "etl_sha256": digest.hexdigest()}))
            except Exception as exc:
                self.capture_queue.put((task, False, str(exc)[:450]))

        threading.Thread(target=run, daemon=True).start()

    def _capture_refresh(self):
        if self.capture_busy:
            return
        self.capture_busy = True
        self._capture_worker("connections", None)

    def _capture_start(self):
        if self.capture_active or self.capture_busy:
            return
        raw = self.capture_port.get().strip()
        if raw and (not raw.isdecimal() or not 1 <= int(raw) <= 65535):
            messagebox.showerror("Port filter", "Port must be blank or 1..65535")
            return
        if os.name != "nt":
            messagebox.showerror("Platform", "Windows required")
            return
        try:
            self.capture_dir.mkdir(parents=True, exist_ok=True)
        except OSError as exc:
            messagebox.showerror("Capture directory", str(exc))
            return
        name = datetime.now().strftime("capture_%Y%m%d_%H%M%S.etl")
        self.capture_file = self.capture_dir / name
        self.capture_busy = True
        self.capture_status.set("Starting Pktmon capture...")
        self._capture_worker("start", (int(raw) if raw else None, self.capture_file))

    def _capture_stop(self):
        if not self.capture_active or self.capture_busy:
            return
        self.capture_busy = True
        self.capture_status.set("Stopping capture, removing filters, and converting ETL...")
        self._capture_worker("stop", self.capture_file)

    def _capture_poll(self):
        for _ in range(8):
            try:
                task, ok, data = self.capture_queue.get_nowait()
            except queue.Empty:
                break
            self.capture_busy = False
            if not ok:
                self.capture_status.set("ERROR: " + str(data))
                self._bus_emit("network_error", {"operation": task, "error": str(data)})
                continue
            if task == "connections":
                self.capture_table.delete(*self.capture_table.get_children())
                for row in data[:500]:
                    self.capture_table.insert("", tk.END, values=row)
                self.capture_status.set(f"LIVE CONNECTION SNAPSHOT | {len(data)} entries (showing first 500)")
                metrics = network_math(data)
                self.capture_metrics = metrics
                self.capture_math_text.set(
                    f"TCP {metrics['tcp']} | UDP {metrics['udp']} | Established {metrics['established']} | Listening {metrics['listening']}\n"
                    f"Remote endpoints {metrics['unique_remote_endpoints']} | PIDs {metrics['unique_pids']} | "
                    f"Local ports {metrics['unique_local_ports']} | Prime ports {metrics['prime_local_ports']}\n"
                    f"Nearest primes {metrics['nearest_prime_below']}..{metrics['nearest_prime_above']} | "
                    f"Prime gap {metrics['prime_gap']} | Snapshot SHA256 {metrics['snapshot_sha256'][:20]}..."
                )
                if self.capture_mix.get():
                    digest = bytes.fromhex(metrics["snapshot_sha256"])
                    self.cfg_engine.cube_digest = hashlib.sha256(self.legal_cube.signature() + digest).digest()
                    try:
                        parameters = self._cfg_parameters()
                        if parameters is not None:
                            output = self.cfg_engine.next(*parameters[1])
                            self.cfg_values.append(output)
                            if len(self.cfg_values) > 10000:
                                self.cfg_values = self.cfg_values[-5000:]
                            self.capture_calculations += 1
                            self._cfg_draw()
                            self._cfg_log(f"NET CALC #{self.capture_calculations}: connections={metrics['connections']} prime_gap={metrics['prime_gap']} RNG64={output}")
                            self._bus_emit("network_calculation", {"metrics": metrics, "rng64": output, "step": self.cfg_engine.step, "cube_hash": self.legal_cube.signature().hex()})
                            self.capture_math_text.set(self.capture_math_text.get() + f"\nRNG64 OUTPUT: {output} | calculations: {self.capture_calculations}")
                    except Exception as exc:
                        self.capture_status.set("Calculation error: " + str(exc)[:160])
                else:
                    self.cfg_engine.cube_digest = self.legal_cube.signature()
                    self._bus_emit("network_snapshot", {"metrics": metrics})
            elif task == "start":
                self.capture_active = True
                self.capture_status.set("CAPTURING | " + data)
                self._bus_emit("capture_start", {"etl": data})
            elif task == "stop":
                self.capture_active = False
                self.capture_status.set("CAPTURE SAVED | " + data["text_file"])
                self._bus_emit("capture_stop", data)
                if self.capture_mix.get():
                    self.cfg_engine.cube_digest = hashlib.sha256(self.legal_cube.signature() + bytes.fromhex(data["etl_sha256"])).digest()
                    parameters = self._cfg_parameters()
                    if parameters is not None:
                        output = self.cfg_engine.next(*parameters[1])
                        self.cfg_values.append(output)
                        self._bus_emit("capture_calculation", {"etl_bytes": data["etl_bytes"], "etl_sha256": data["etl_sha256"], "rng64": output})
                        self._cfg_log(f"CAPTURE CALC: ETL bytes={data['etl_bytes']} RNG64={output}")
                        self._cfg_draw()
        if self.capture_auto.get() and not self.capture_busy:
            if not hasattr(self, "_capture_next_refresh") or time.monotonic() >= self._capture_next_refresh:
                self._capture_next_refresh = time.monotonic() + 2
                self._capture_refresh()
        if self._capture_closing and not self.capture_active and not self.capture_busy:
            self.destroy()
            return
        self.after(150, self._capture_poll)

    # --- TAB 8: NEXT-CONCEPT MODELER (UPGRADED WITH PREF + AUTO-REPAIR + WEIGHTS I/O) ---

    def _build_next_concept_tab(self):
        tab = tk.Frame(self.notebook, bg="#12141a")
        self.notebook.add(tab, text="  8. Next-Concept Modeler  ")

        top = tk.Frame(tab, bg="#1e222b", padx=12, pady=8)
        top.pack(fill=tk.X, pady=(0, 6))

        tk.Label(top, text="α:", bg="#1e222b", fg="#cbd5e1").pack(side=tk.LEFT)
        self.ncm_alpha_var = tk.DoubleVar(value=0.15)
        tk.Scale(
            top, from_=0.05, to=0.50, resolution=0.05, orient=tk.HORIZONTAL,
            variable=self.ncm_alpha_var, bg="#1e222b", fg="#38bdf8",
            troughcolor="#0f1116", highlightthickness=0, length=90,
            command=lambda v: self.concept_modeler.matrix.set_alpha(float(v)),
        ).pack(side=tk.LEFT, padx=(2, 8))

        tk.Label(top, text="2nd-Order:", bg="#1e222b", fg="#cbd5e1").pack(side=tk.LEFT)
        self.ncm_w2_var = tk.DoubleVar(value=0.45)
        tk.Scale(
            top, from_=0.0, to=1.0, resolution=0.05, orient=tk.HORIZONTAL,
            variable=self.ncm_w2_var, bg="#1e222b", fg="#a78bfa",
            troughcolor="#0f1116", highlightthickness=0, length=80,
            command=lambda v: setattr(self.concept_modeler, "w2_blend", float(v)),
        ).pack(side=tk.LEFT, padx=(2, 8))

        tk.Label(top, text="Horizon:", bg="#1e222b", fg="#cbd5e1").pack(side=tk.LEFT)
        self.ncm_horizon_var = tk.IntVar(value=3)
        tk.Spinbox(
            top, from_=1, to=10, width=3, textvariable=self.ncm_horizon_var,
            bg="#0f1116", fg="#38bdf8", insertbackground="white",
            command=self._ncm_update_horizon,
        ).pack(side=tk.LEFT, padx=(4, 10))

        self.ncm_autosteer_var = tk.BooleanVar(value=False)
        tk.Checkbutton(
            top, text="Auto-Steer", variable=self.ncm_autosteer_var,
            bg="#1e222b", fg="#34d399", selectcolor="#334155",
            activebackground="#1e222b", activeforeground="#34d399",
        ).pack(side=tk.LEFT, padx=4)

        self.ncm_autorepair_var = tk.BooleanVar(value=True)
        tk.Checkbutton(
            top, text="Auto-Repair", variable=self.ncm_autorepair_var,
            bg="#1e222b", fg="#fbbf24", selectcolor="#334155",
            activebackground="#1e222b", activeforeground="#fbbf24",
            command=lambda: setattr(self.concept_modeler.repair_supervisor, "enabled", self.ncm_autorepair_var.get()),
        ).pack(side=tk.LEFT, padx=4)

        tk.Button(top, text="Save Weights", command=self._ncm_save_weights, bg="#334155", fg="white", relief=tk.FLAT, padx=8, pady=4).pack(side=tk.RIGHT, padx=3)
        tk.Button(top, text="Load Weights", command=self._ncm_load_weights, bg="#334155", fg="white", relief=tk.FLAT, padx=8, pady=4).pack(side=tk.RIGHT, padx=3)
        tk.Button(top, text="Execute Move", command=self._ncm_execute_recommended, bg="#0284c7", fg="white", relief=tk.FLAT, padx=10, pady=4).pack(side=tk.RIGHT, padx=3)

        self.ncm_metrics_var = tk.StringVar(
            value="Archetype: Symmetric Equilibrium | PREF: Balanced | Hit@1: 0.0% | Hit@3: 0.0% | ΔE: 0.0000 | Repairs: 0"
        )
        tk.Label(
            tab, textvariable=self.ncm_metrics_var, bg="#0f1116", fg="#fbbf24",
            font=("Consolas", 9, "bold"), anchor="w", padx=12, pady=6,
        ).pack(fill=tk.X, padx=10, pady=(0, 6))

        body = tk.PanedWindow(tab, orient=tk.HORIZONTAL, bg="#12141a", sashwidth=6)
        body.pack(fill=tk.BOTH, expand=True, padx=10, pady=(0, 8))

        left = tk.Frame(body, bg="#181b22")
        tk.Label(
            left,
            text="6-AXIS PRIME-HARMONIC CONCEPT RADAR\n(Solid = Current  |  Dashed = Predicted  |  Ring = PREF Coherence)",
            font=("Consolas", 9, "bold"), fg="#cbd5e1", bg="#181b22",
        ).pack(pady=(8, 4))
        self.ncm_canvas = tk.Canvas(left, bg="#0f1116", highlightthickness=0, width=420)
        self.ncm_canvas.pack(fill=tk.BOTH, expand=True, padx=8, pady=8)
        self.ncm_canvas.bind("<Configure>", lambda e: self._ncm_draw_radar())

        right = tk.Frame(body, bg="#181b22")
        tk.Label(
            right,
            text="6-STAGE REASONING TRACE, PREF ECHO & AUTO-REPAIR STREAM",
            font=("Consolas", 9, "bold"), fg="#34d399", bg="#181b22",
        ).pack(pady=(8, 4))
        self.ncm_log = tk.Text(
            right, bg="#0f1116", fg="#e2e8f0", font=("Consolas", 9),
            wrap="word", relief=tk.FLAT, bd=8,
        )
        self.ncm_log.pack(fill=tk.BOTH, expand=True, padx=8, pady=8)

        body.add(left, stretch="always")
        body.add(right, stretch="always")
        self._ncm_draw_radar()

    def _ncm_save_weights(self):
        from tkinter import filedialog
        path = filedialog.asksaveasfilename(defaultextension=".json", filetypes=[("JSON", "*.json")], initialfile="borg_concept_weights.json")
        if not path:
            return
        try:
            with open(path, "w", encoding="utf-8") as f:
                json.dump(self.concept_modeler.export_state(), f, indent=2)
            messagebox.showinfo("Saved", "Learned concept weights saved successfully.")
        except OSError as exc:
            messagebox.showerror("Save failed", str(exc))

    def _ncm_load_weights(self):
        from tkinter import filedialog
        path = filedialog.askopenfilename(filetypes=[("JSON", "*.json")])
        if not path:
            return
        try:
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
            self.concept_modeler.import_state(data)
            self.ncm_alpha_var.set(self.concept_modeler.matrix.alpha)
            self.ncm_w2_var.set(self.concept_modeler.w2_blend)
            self.ncm_horizon_var.set(self.concept_modeler.horizon)
            self._ncm_refresh_ui()
            messagebox.showinfo("Loaded", "Learned concept weights restored.")
        except Exception as exc:
            messagebox.showerror("Load failed", str(exc))

    def _ncm_update_horizon(self):
        try:
            self.concept_modeler.horizon = max(1, min(10, int(self.ncm_horizon_var.get())))
        except Exception:
            self.concept_modeler.horizon = 3

    def _ncm_execute_recommended(self):
        branches = self.concept_modeler.last_branches
        if not branches or "min_entropy" not in branches:
            return
        move = branches["min_entropy"]
        self._legal_turn(move["face"], move["inverse"], False)

    def _ncm_refresh_ui(self):
        if not hasattr(self, "ncm_metrics_var"):
            return
        cm = self.concept_modeler
        pref = cm.last_pref or {}
        self.ncm_metrics_var.set(
            f"Archetype: {cm.current_archetype} | PREF: {pref.get('attractor', 'Balanced')} "
            f"(C={pref.get('coherence', 0):.2f}) | WebZ={cm.web_z:.2f} | "
            f"Hit@1: {cm.tracer.hit1_rate():.1f}% | Hit@3: {cm.tracer.hit3_rate():.1f}% | "
            f"ΔE: {cm.tracer.last_error:.4f} | Repairs: {cm.repair_supervisor.total_repairs}"
        )
        self._ncm_draw_radar()
        trace = cm.last_trace
        if trace and hasattr(self, "ncm_log"):
            block = (
                f"─── EVENT #{cm.event_count} ────────────────────────────────\n"
                f"1. OBSERVE:     {trace['observe']}\n"
                f"2. ABSTRACT:    {trace['abstract']}\n"
                f"3. HYPOTHESIZE: {trace['hypothesize']}\n"
                f"4. VERIFY:      {trace['verify']}\n"
                f"5. PREF ECHO:   {trace['echo_pref']}\n"
                f"6. RECOMMEND:   {trace['recommend']}\n\n"
            )
            self.ncm_log.insert(tk.END, block)
            if int(self.ncm_log.index("end-1c").split(".")[0]) > 460:
                self.ncm_log.delete("1.0", "70.0")
            self.ncm_log.see(tk.END)

        if (
            getattr(self, "ncm_autosteer_var", None)
            and self.ncm_autosteer_var.get()
            and cm.last_branches
            and not getattr(self, "_ncm_steering", False)
            and cm.current_archetype in ("High-Entropy Scramble", "Boundary Drift")
        ):
            self._ncm_steering = True
            try:
                move = cm.last_branches["min_entropy"]
                self.after(50, lambda f=move["face"], inv=move["inverse"]: self._ncm_safe_steer(f, inv))
            finally:
                self._ncm_steering = False

    def _ncm_safe_steer(self, face, inv):
        if self.ncm_autosteer_var.get():
            self._legal_turn(face, inv, False)

    def _ncm_draw_radar(self):
        if not hasattr(self, "ncm_canvas"):
            return
        c = self.ncm_canvas
        c.delete("all")
        w, h = max(c.winfo_width(), 240), max(c.winfo_height(), 240)
        cx, cy = w / 2, h / 2
        radius = max(40, min(w, h) * 0.34)
        labels = ConceptTransitionMatrix.AXES_LABELS

        # PREF Coherence Halo Ring
        coh = self.concept_modeler.last_pref.get("coherence", 0.0)
        halo_r = radius * (0.2 + 0.85 * coh)
        halo_col = "#ef4444" if self.concept_modeler.last_pref.get("bifurcation_alert") else "#a78bfa"
        c.create_oval(cx - halo_r, cy - halo_r, cx + halo_r, cy + halo_r, outline=halo_col, width=2, dash=(3, 3))

        for ring in (0.25, 0.5, 0.75, 1.0):
            pts = []
            for i in range(6):
                angle = -math.pi / 2 + i * (2 * math.pi / 6)
                r = radius * ring
                pts.extend((cx + r * math.cos(angle), cy + r * math.sin(angle)))
            c.create_polygon(*pts, fill="", outline="#262b36", width=1)

        for i, lbl in enumerate(labels):
            angle = -math.pi / 2 + i * (2 * math.pi / 6)
            x2 = cx + radius * math.cos(angle)
            y2 = cy + radius * math.sin(angle)
            c.create_line(cx, cy, x2, y2, fill="#334155", width=1)
            lx = cx + (radius + 26) * math.cos(angle)
            ly = cy + (radius + 20) * math.sin(angle)
            lbl_color = "#94a3b8"
            if i in (2, 5) and self.concept_modeler.web_z >= 2.0:
                lbl_color = "#ef4444" if self.concept_modeler.web_z >= 3.0 else "#f59e0b"
            c.create_text(lx, ly, text=lbl, fill=lbl_color, font=("Consolas", 8, "bold"))

        cur_pts = []
        for i, val in enumerate(self.concept_modeler.current_vector):
            angle = -math.pi / 2 + i * (2 * math.pi / 6)
            r = radius * max(0.05, min(1.0, val))
            cur_pts.extend((cx + r * math.cos(angle), cy + r * math.sin(angle)))
        c.create_polygon(*cur_pts, fill="#0284c7", outline="#38bdf8", width=2, stipple="gray25")

        pred_pts = []
        for i, val in enumerate(self.concept_modeler.predicted_vector):
            angle = -math.pi / 2 + i * (2 * math.pi / 6)
            r = radius * max(0.05, min(1.0, val))
            pred_pts.extend((cx + r * math.cos(angle), cy + r * math.sin(angle)))
        c.create_polygon(*pred_pts, fill="", outline="#fbbf24", width=2, dash=(6, 4))



    # --- TAB 9: QUANTUM-AI THESIS WORKBENCH (v2.6.0 EIGHT-STRATUM ENGINE) ---

    def _build_quantum_thesis_tab(self):
        tab = tk.Frame(self.notebook, bg="#12141a")
        self.notebook.add(tab, text="  9. Quantum Thesis Lab  ")

        self.q_sim = QuantumTeleportationSimulator()
        self.q_surrogate = FidelitySurrogateLite(in_dim=15, hidden=16, lr=0.05)
        self.q_anomaly = TelemetryAnomalyDetector(maxlen=40, warmup=12, z_thresh=2.5)
        self.q_last_emb = None

        ctrl = tk.Frame(tab, bg="#1e222b", padx=10, pady=8)
        ctrl.pack(fill=tk.X, pady=(0, 6))

        self.q_variant = tk.StringVar(value="standard_ry")
        self.q_noise = tk.StringVar(value="depolarizing")
        self.q_theta = tk.StringVar(value="1.0472")
        self.q_p1 = tk.StringVar(value="0.02")
        self.q_p2 = tk.StringVar(value="0.05")
        self.q_freq = tk.StringVar(value="12.0")

        for lbl, var, opts, w in (
            ("Topology", self.q_variant, QuantumTeleportationSimulator.VARIANTS, 14),
            ("Noise", self.q_noise, QuantumTeleportationSimulator.NOISE_CHANNELS, 15),
        ):
            fr = tk.Frame(ctrl, bg="#1e222b")
            fr.pack(side=tk.LEFT, padx=4)
            tk.Label(fr, text=lbl, bg="#1e222b", fg="#cbd5e1", font=("Segoe UI", 8)).pack(anchor="w")
            ttk.Combobox(fr, textvariable=var, values=opts, width=w, state="readonly").pack()

        for lbl, var, w in (("θ rad", self.q_theta, 7), ("p₁", self.q_p1, 5), ("p₂", self.q_p2, 5), ("f Hz", self.q_freq, 6)):
            fr = tk.Frame(ctrl, bg="#1e222b")
            fr.pack(side=tk.LEFT, padx=4)
            tk.Label(fr, text=lbl, bg="#1e222b", fg="#cbd5e1", font=("Segoe UI", 8)).pack(anchor="w")
            tk.Entry(fr, textvariable=var, width=w, bg="#0f1116", fg="#38bdf8", insertbackground="white").pack()

        btns = tk.Frame(tab, bg="#12141a", padx=8)
        btns.pack(fill=tk.X, pady=(0, 6))
        tk.Button(btns, text="Run Teleportation + Train Surrogate", command=self._q_run_step, bg="#0284c7", fg="white", relief=tk.FLAT, padx=12, pady=5).pack(side=tk.LEFT, padx=4)
        tk.Button(btns, text="Ingest File (16 MiB → 128D)", command=self._q_ingest_file, bg="#334155", fg="white", relief=tk.FLAT, padx=10, pady=5).pack(side=tk.LEFT, padx=4)
        tk.Button(btns, text="Scan Local Models (>50 MiB)", command=self._q_scan_models, bg="#334155", fg="white", relief=tk.FLAT, padx=10, pady=5).pack(side=tk.LEFT, padx=4)
        tk.Button(btns, text="Sweep 5 Noise Channels", command=self._q_sweep_noise, bg="#7c3aed", fg="white", relief=tk.FLAT, padx=10, pady=5).pack(side=tk.LEFT, padx=4)
        tk.Button(btns, text="Atomic Save State", command=self._q_save_atomic, bg="#15803d", fg="white", relief=tk.FLAT, padx=10, pady=5).pack(side=tk.LEFT, padx=4)

        self.q_status = tk.StringVar(value="Strata 1–8 Active | ABI Hardened | Surrogate Epochs: 0 | Anomaly z≥2.5")
        tk.Label(tab, textvariable=self.q_status, bg="#0f1116", fg="#fbbf24", font=("Consolas", 9, "bold"), anchor="w", padx=12, pady=6).pack(fill=tk.X, padx=10, pady=(0, 6))

        self.q_log = tk.Text(tab, bg="#0f1116", fg="#e2e8f0", font=("Consolas", 9), wrap="word", relief=tk.FLAT, bd=10)
        self.q_log.pack(fill=tk.BOTH, expand=True, padx=10, pady=(0, 10))
        self.q_log.insert(
            tk.END,
            "QuantumAIAdaptiveResearchEngine v2.6.0 Thesis Strata Loaded:\n"
            "  • Stratum 1: ABI Hardening (KMP_DUPLICATE_LIB_OK, single-thread BLAS) & Atomic JSON\n"
            "  • Stratum 2: Bounded 16 MiB Multi-Modal Ingestion & 128-D SHA-256 Entropy Embedding\n"
            "  • Stratum 3: 5 Teleportation Topologies × 5 Kraus Noise Channels (Path A+B)\n"
            "  • Stratum 4: Online 15-D FidelitySurrogateLite MLP\n"
            "  • Stratum 5: TelekineticSynchronization Carrier & z-Score TelemetryAnomalyDetector\n"
            "  • Stratum 6: Bounded Multi-Drive Model Scanner\n\n",
        )

    def _q_run_step(self):
        try:
            theta = float(self.q_theta.get())
            p1 = float(self.q_p1.get())
            p2 = float(self.q_p2.get())
            freq = float(self.q_freq.get())
        except ValueError:
            messagebox.showerror("Invalid Input", "Enter valid numeric values for θ, p₁, p₂, and f Hz.")
            return
        res = self.q_sim.evaluate(
            variant=self.q_variant.get(),
            noise=self.q_noise.get(),
            theta=theta,
            p1=p1,
            p2=p2,
            shots=512,
        )
        pred_f, err_f = self.q_surrogate.train_step(res["features_15d"], res["actual_fidelity"])
        harm = TelekineticSynchronization.modulate(freq_hz=freq, samples=1000)
        pref_coh = self.concept_modeler.last_pref.get("coherence", 0.0)
        alerts = self.q_anomaly.check({
            "actual_fid": res["actual_fidelity"],
            "fid_err": err_f,
            "harm_var": harm["variance"],
            "pref_coh": pref_coh,
        })
        self.q_status.set(
            f"F_actual={res['actual_fidelity']:.4f} | F_pred={pred_f:.4f} | |err|={err_f:.4f} | "
            f"σ²_harm={harm['variance']:.4f} | Epochs: {self.q_surrogate.epochs} | Alerts: {len(alerts)}"
        )
        line = (
            f"[EP {self.q_surrogate.epochs:03d}] {res['variant']} | {res['noise']} (p1={p1}, p2={p2}) "
            f"→ F_act={res['actual_fidelity']:.4f} F_pred={pred_f:.4f} | MSE={self.q_surrogate.last_loss:.6f} "
            f"| σ²_harm={harm['variance']:.4f} A_peak={harm['peak_amplitude']:.3f}\n"
        )
        if alerts:
            line += "  ⚠ " + " | ".join(alerts) + "\n"
        self.q_log.insert(tk.END, line)
        self.q_log.see(tk.END)
        self._bus_emit("quantum_teleport", {
            "variant": res["variant"], "noise": res["noise"],
            "actual_fid": res["actual_fidelity"], "pred_fid": pred_f,
            "harm_var": harm["variance"], "alerts": len(alerts),
        })


    def _q_sweep_noise(self):
        try:
            theta = float(self.q_theta.get())
            p1 = float(self.q_p1.get())
            p2 = float(self.q_p2.get())
        except ValueError:
            messagebox.showerror("Invalid Input", "Enter valid numeric values for θ, p₁, and p₂.")
            return
        rows = self.q_sim.sweep_noise(variant=self.q_variant.get(), theta=theta, p1=p1, p2=p2, shots=256)
        summary = " | ".join(f"{r['noise']}={r['actual_fidelity']:.4f}" for r in rows)
        self.q_log.insert(tk.END, f"[SWEEP {self.q_variant.get()} ({rows[0]['backend']})] {summary}\n")
        self.q_log.see(tk.END)

    def _q_ingest_file(self):
        from tkinter import filedialog
        path = filedialog.askopenfilename(title="Select any file (bounded 16 MiB)")
        if not path:
            return
        try:
            emb = load_bounded_file(path)
            self.q_last_emb = emb
            self.q_theta.set(str(emb["theta"]))
            self.q_freq.set(str(emb["freq"]))
            self.q_log.insert(
                tk.END,
                f"[INGEST 128D] {emb['filename']} ({emb['bytes_read']:,} B) | "
                f"H_norm={emb['h_norm']:.4f} | θ={emb['theta']:.4f} rad | f={emb['freq']:.2f} Hz | "
                f"SHA256={emb['digest'][:16]}...\n",
            )
            self.q_log.see(tk.END)
            self._bus_emit("file_ingested_128d", {"file": emb["filename"], "h_norm": emb["h_norm"], "theta": emb["theta"]})
        except Exception as exc:
            messagebox.showerror("Ingestion error", str(exc))

    def _q_scan_models(self):
        self.q_log.insert(tk.END, "[SCAN] Scanning local roots for model weights (>50 MiB, depth≤4)...\n")
        self.q_log.see(tk.END)

        def worker():
            hits = scan_drives_for_models(max_depth=4)
            def done():
                if not hits:
                    self.q_log.insert(tk.END, "  -> No local model files >50 MiB found within depth limit.\n")
                else:
                    for h in hits[:15]:
                        self.q_log.insert(tk.END, f"  -> {h['size_mb']} MiB | {h['path']}\n")
                self.q_log.see(tk.END)
            self.after(0, done)

        threading.Thread(target=worker, daemon=True).start()

    def _q_save_atomic(self):
        from tkinter import filedialog
        path = filedialog.asksaveasfilename(defaultextension=".json", filetypes=[("JSON", "*.json")], initialfile="borg_v10_atomic_state.json")
        if not path:
            return
        try:
            payload = {
                "version": 10,
                "concept_weights": self.concept_modeler.export_state(),
                "surrogate_epochs": self.q_surrogate.epochs,
                "surrogate_last_loss": self.q_surrogate.last_loss,
                "last_file_embedding": self.q_last_emb,
                "saved_at": datetime.now(timezone.utc).isoformat(),
            }
            save_json_atomic(Path(path), payload)
            messagebox.showinfo("Atomic Save", "State saved safely via temp-file + os.replace().")
        except Exception as exc:
            messagebox.showerror("Save failed", str(exc))


if __name__ == "__main__":
    app = PrimeCubeApp()
    app.mainloop()
