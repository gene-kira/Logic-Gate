import argparse
import csv
import hashlib
import http.client
import json
import math
import os
import queue
import random
import shutil
import signal
import socket
import sqlite3
import tempfile
import threading
import time
import traceback
import urllib.parse
from collections import deque
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

# ==============================================================================
# CONFIGURATION & NEURALESE v5.0 PROTOCOL DEFINITIONS
# ==============================================================================

UDP_HOST = "127.0.0.1"
UDP_PORT = 9944
TCP_PROXY_HOST = "127.0.0.1"
TCP_PROXY_PORT = 9945
DB_FILE = "neuralese_flight_log.db"
BRAIN_FILE = "neuralese_brain_weights.json"
CRASH_LOG_FILE = "neuralese_crash.log"
MAX_STREAM_LINES = 2400
MAX_ACTIVE_PULSES = 120
HDC_BITS = 1024
OLLAMA_DEFAULT_URL = "http://127.0.0.1:11434"
OLLAMA_DEFAULT_MODEL = "llama3.2"

DEFAULT_AI_NODES = [
    {"id": "CORE-PLANNER", "role": "Strategic Orchestrator", "color": "#00f0ff", "x": 150, "y": 75,  "external": False},
    {"id": "MEM-GRAPH",    "role": "Associative Context",    "color": "#a855f7", "x": 450, "y": 75,  "external": False},
    {"id": "CRITIC-V2",    "role": "Logic & CoT Verifier",   "color": "#f59e0b", "x": 150, "y": 235, "external": False},
    {"id": "EXEC-SWARM",   "role": "Action & Tool Runner",   "color": "#10b981", "x": 450, "y": 235, "external": False},
    {"id": "SENTINEL",     "role": "Alignment & Guardrail",  "color": "#ef4444", "x": 300, "y": 155, "external": False},
]

DYNAMIC_NODE_SLOTS = [
    (95,  155),
    (505, 155),
    (300, 48),
    (300, 262),
    (95,  48),
    (505, 48),
    (95,  262),
    (505, 262),
]

DYNAMIC_COLOR_PALETTE = [
    "#38bdf8", "#fb7185", "#4ade80", "#facc15",
    "#e879f9", "#2dd4bf", "#fb923c", "#818cf8"
]

INTENT_VOCAB = [
    ("SYN_CTX",    "Synchronizing working-set latent embeddings"),
    ("COT_STEP",   "Broadcasting 9-stage Metacognitive Chain-of-Thought"),
    ("WGT_SYNC",   "Updating Hebbian attention & temporal oracle weights"),
    ("VRF_REQ",    "Requesting counterfactual & boundary verification"),
    ("VRF_ACK",    "Hypothesis verified; entropy within safe bounds"),
    ("ACT_DISP",   "Dispatching sub-task execution vector to worker"),
    ("ANOM_ALT",   "Phase drift detected; triggering consensus vote"),
    ("MEM_PRUNE",  "Compressing low-salience episodic memory nodes"),
    ("VOTE_CAST",  "Casting CoT consensus quorum vote on state hash"),
    ("QUAR_LOCK",  "Isolating divergent node pending state rollback"),
    ("NODE_REG",   "Registered external agent onto Neuralese mesh"),
    ("PRE_HEAL",   "Retrocausal shadow echo damped predicted entropy spike"),
    ("PHASE_CANC", "Phase-conjugate (-V*) antimatter mirror canceled drift"),
    ("DREAM_REM",  "REM Dream Consolidation synthesized immune route"),
    ("LLM_BRIDGE", "Local LLM Neuro-Bridge executed semantic inference"),
]


def write_crash_log(exc: BaseException) -> str:
    tb = "".join(traceback.format_exception(type(exc), exc, exc.__traceback__))
    entry = f"\n=== CRASH @ {time.strftime('%Y-%m-%d %H:%M:%S')} ===\n{tb}\n"
    try:
        with open(CRASH_LOG_FILE, "a", encoding="utf-8") as f:
            f.write(entry)
    except Exception:
        pass
    return tb


def show_fatal_error_dialog(title: str, message: str):
    try:
        import tkinter as tk
        from tkinter import messagebox
        root = tk.Tk()
        root.withdraw()
        messagebox.showerror(title, message)
        root.destroy()
    except Exception:
        pass


# ==============================================================================
# 1,024-BIT HYPERDIMENSIONAL PHASE-STATE (HPCT-HDC) ENGINE (PRE-CACHED)
# ==============================================================================

class HyperdimensionalPhaseEngine:
    """
    Maintains 1,024-bit bipolar/phase hypervectors (values in {-1, +1}) per node,
    pre-caches axis and intent basis vectors to avoid repeated SHA-256 / RNG
    seeding, and synthesizes phase-conjugate (-V*) antimatter mirrors.
    """
    def __init__(self, dim: int = HDC_BITS):
        self.dim = dim
        self._lock = threading.Lock()
        self.node_states: Dict[str, List[int]] = {}
        self._axis_hvs: List[List[int]] = [self._seed_vec(f"axis:{i}") for i in range(6)]
        self._intent_hvs: Dict[str, List[int]] = {
            code: self._seed_vec(f"intent:{code}") for code, _ in INTENT_VOCAB
        }

    def _seed_vec(self, key: str) -> List[int]:
        digest = hashlib.sha256(key.encode("utf-8")).digest()
        rng = random.Random(int.from_bytes(digest[:16], "big"))
        return [1 if rng.random() >= 0.5 else -1 for _ in range(self.dim)]

    def _get_intent_hv(self, intent: str) -> List[int]:
        hv = self._intent_hvs.get(intent)
        if hv is None:
            hv = self._seed_vec(f"intent:{intent}")
            self._intent_hvs[intent] = hv
        return hv

    def get_state(self, node_id: str) -> List[int]:
        with self._lock:
            if node_id not in self.node_states:
                self.node_states[node_id] = self._seed_vec(f"hdc_init:{node_id}")
            return list(self.node_states[node_id])

    def encode_latent_6d(self, vec6: List[float], intent: str) -> List[int]:
        v6 = (list(vec6) + [0.0] * 6)[:6]
        acc = [0.0] * self.dim
        intent_hv = self._get_intent_hv(intent)
        scales = [max(-1.0, min(1.0, float(val))) for val in v6]
        for i in range(6):
            sc = scales[i]
            if sc == 0.0:
                continue
            axis_hv = self._axis_hvs[i]
            for d in range(self.dim):
                acc[d] += sc * axis_hv[d] * intent_hv[d]
        return [1 if x >= 0.0 else -1 for x in acc]

    @staticmethod
    def phase_conjugate(hv: List[int]) -> List[int]:
        """Synthesizes -V* phase-conjugate mirror vector to cancel incoming drift."""
        return [-x for x in hv]

    @staticmethod
    def cosine_sim(hv_a: List[int], hv_b: List[int]) -> float:
        n = min(len(hv_a), len(hv_b))
        if n == 0:
            return 0.0
        dot = sum(hv_a[i] * hv_b[i] for i in range(n))
        return round(dot / float(n), 4)

    def update_and_check_collision(self, sender: str, receiver: str, vec6: List[float],
                                    intent: str, entropy: float, entropy_threshold: float) -> Tuple[float, Optional[List[int]], str]:
        """
        Updates receiver's 1,024-bit phase state and checks for phase collision or
        entropy spike. Returns (collision_score, conjugate_mirror_hv_or_None, summary).
        """
        frame_hv = self.encode_latent_6d(vec6, intent)
        with self._lock:
            recv_hv = self.node_states.get(receiver)
            if recv_hv is None:
                recv_hv = self._seed_vec(f"hdc_init:{receiver}")
            sim = self.cosine_sim(recv_hv, frame_hv)
            collision_risk = round(min(1.0, max(0.0, (-sim * 0.65) + (entropy * 0.55))), 4)
            if entropy >= (entropy_threshold - 0.04) or sim < -0.22 or intent == "ANOM_ALT":
                conj_hv = self.phase_conjugate(frame_hv)
                damped_hv = [
                    1 if (recv_hv[d] + 0.5 * (frame_hv[d] + conj_hv[d])) >= 0.0 else -1
                    for d in range(self.dim)
                ]
                self.node_states[receiver] = damped_hv
                return collision_risk, conj_hv, f"HDC-1024 (-V*) antimatter mirror injected (sim={sim:+.2f}, risk={collision_risk:.2f})"
            else:
                merged = [
                    1 if (0.82 * recv_hv[d] + 0.18 * frame_hv[d]) >= 0.0 else -1
                    for d in range(self.dim)
                ]
                self.node_states[receiver] = merged
                return collision_risk, None, f"HDC-1024 phase-locked (sim={sim:+.2f}, risk={collision_risk:.2f})"


# ==============================================================================
# LIVE LOCAL LLM / OLLAMA NEURO-BRIDGE
# ==============================================================================

class LocalLLMNeuroBridge:
    """
    Connects Neuralese nodes to a live Ollama or OpenAI-compatible HTTP endpoint
    without blocking the GUI or bus threads.
    """
    def __init__(self, base_url: str = OLLAMA_DEFAULT_URL, model: str = OLLAMA_DEFAULT_MODEL, timeout_s: float = 4.0):
        self.base_url = base_url.rstrip("/")
        self.model = model
        self.timeout_s = timeout_s
        self.node_bindings: Dict[str, str] = {}
        self.calls_made = 0
        self.last_status = f"Ready ({self.model} @ {self.base_url})"
        self._lock = threading.Lock()

    def bind_node(self, node_id: str, model: Optional[str] = None):
        with self._lock:
            self.node_bindings[node_id.upper()] = model or self.model

    def is_bound(self, node_id: str) -> bool:
        with self._lock:
            return node_id.upper() in self.node_bindings

    def get_model_for(self, node_id: str) -> str:
        with self._lock:
            return self.node_bindings.get(node_id.upper(), self.model)

    def infer(self, node_id: str, prompt: str, latent_vec: List[float],
              model_override: Optional[str] = None) -> Tuple[str, List[float], bool]:
        model_name = model_override or self.get_model_for(node_id)
        system_prompt = (
            f"You are Neuralese node {node_id} with latent vector {[round(x, 3) for x in latent_vec[:6]]}. "
            "Reply concisely in <= 25 words with high-signal reasoning."
        )
        parsed = urllib.parse.urlparse(self.base_url)
        host = parsed.hostname or "127.0.0.1"
        port = parsed.port or (443 if parsed.scheme == "https" else 11434)
        use_https = parsed.scheme == "https"

        payload_ollama = json.dumps({
            "model": model_name,
            "system": system_prompt,
            "prompt": prompt,
            "stream": False,
        }).encode("utf-8")

        try:
            conn_cls = http.client.HTTPSConnection if use_https else http.client.HTTPConnection
            conn = conn_cls(host, port, timeout=self.timeout_s)
            conn.request("POST", "/api/generate", body=payload_ollama, headers={"Content-Type": "application/json"})
            resp = conn.getresponse()
            body = resp.read().decode("utf-8", errors="replace")
            conn.close()

            if resp.status == 200:
                data = json.loads(body)
                reply = str(data.get("response", "")).strip() or "(empty LLM response)"
                with self._lock:
                    self.calls_made += 1
                    self.last_status = f"OK [{model_name}]"
                return reply, self._text_to_vec6(reply), True
        except Exception as exc:
            with self._lock:
                self.last_status = f"Fallback ({type(exc).__name__})"

        digest = hashlib.sha256(f"{node_id}:{prompt}:{latent_vec}".encode("utf-8")).digest()
        fallback_vec = [round(((b / 127.5) - 1.0) * 0.55, 4) for b in digest[:6]]
        return f"[Neuro-Sim:{model_name}] {prompt[:80]}", fallback_vec, False

    @staticmethod
    def _text_to_vec6(text: str) -> List[float]:
        digest = hashlib.sha256(text.encode("utf-8")).digest()
        return [round(((b / 127.5) - 1.0) * 0.65, 4) for b in digest[:6]]


# ==============================================================================
# NEURALESE v5.0 WIRE PACKET
# ==============================================================================

@dataclass
class NeuralesePacket:
    seq_id: int
    timestamp: float
    sender: str
    receiver: str
    intent_code: str
    latent_vec: List[float]
    confidence: float
    entropy: float
    decoded_thought: str
    raw_frame: str
    source_type: str = "INTERNAL"
    quarantined: bool = False
    cot_trace: List[str] = field(default_factory=list)
    predicted_next: str = ""
    trajectory_3hop: List[str] = field(default_factory=list)
    shadow_risk: float = 0.0
    hdc_summary: str = ""

    @staticmethod
    def create(seq_id: int, sender: str, receiver: str, intent_code: str, thought: str,
               custom_vec: Optional[List[float]] = None,
               source_type: str = "INTERNAL",
               quarantined: bool = False,
               cot_trace: Optional[List[str]] = None,
               predicted_next: str = "",
               trajectory_3hop: Optional[List[str]] = None,
               shadow_risk: float = 0.0,
               hdc_summary: str = "") -> "NeuralesePacket":
        ts = time.time()
        vec = custom_vec if (custom_vec and len(custom_vec) >= 4) else [
            round(random.uniform(-1.0, 1.0), 4) for _ in range(6)
        ]
        vec = (list(vec) + [0.0] * 6)[:6]

        conf = round(random.uniform(0.78, 0.99), 3)
        entropy = round(min(0.999, sum(abs(v) for v in vec) / len(vec)), 3)
        if intent_code == "ANOM_ALT":
            entropy = round(random.uniform(0.78, 0.96), 3)
            conf = round(random.uniform(0.41, 0.68), 3)
        elif intent_code in ("PRE_HEAL", "PHASE_CANC", "DREAM_REM"):
            entropy = round(min(0.42, entropy * 0.55), 3)
            conf = round(random.uniform(0.91, 0.99), 3)

        vec_hex = "".join(f"{int((max(-1.0, min(1.0, v)) + 1.0) * 127.5):02X}" for v in vec)
        sig = hashlib.sha256(f"{seq_id}:{sender}:{receiver}:{vec_hex}".encode()).hexdigest()[:6].upper()
        flag_map = {
            "EXTERNAL_UDP": "U",
            "EXTERNAL_TCP": "T",
            "CONSENSUS": "C",
            "RETRO_HEAL": "R",
            "PHASE_CANC": "A",
            "DREAM_REM": "D",
            "LLM_BRIDGE": "L",
            "SYSTEM": "S",
            "INJECTED": "I",
        }
        flag = "Q" if quarantined else flag_map.get(source_type, "N")
        raw_frame = (
            f"NRL//v5.{flag}|{seq_id:05d}|{sender[:6]}>{receiver[:6]}|"
            f"{intent_code}|V[{vec_hex}]|C:{conf:.2f}|E:{entropy:.2f}|R:{shadow_risk:.2f}|#{sig}"
        )

        return NeuralesePacket(
            seq_id=seq_id,
            timestamp=ts,
            sender=sender,
            receiver=receiver,
            intent_code=intent_code,
            latent_vec=vec,
            confidence=conf,
            entropy=entropy,
            decoded_thought=thought,
            raw_frame=raw_frame,
            source_type=source_type,
            quarantined=quarantined,
            cot_trace=cot_trace or [],
            predicted_next=predicted_next,
            trajectory_3hop=trajectory_3hop or [],
            shadow_risk=shadow_risk,
            hdc_summary=hdc_summary,
        )


# ==============================================================================
# 4-HEAD TEMPORAL ORACLE & ONLINE GRADIENT LEARNING BRAIN
# ==============================================================================

class PredictiveNeuralBrain:
    """
    4-Head Temporal Oracle:
      1. Order-2 Markov Transition Matrix
      2. Latent Vector Velocity & Acceleration
      3. Hebbian Edge Trust with passive decay
      4. FFT Spectral Resonance
    """
    def __init__(self, filepath: str = BRAIN_FILE):
        self.filepath = filepath
        self.edge_weights: Dict[str, float] = {}
        self.edge_last_seen: Dict[str, float] = {}
        self.transition_counts: Dict[str, Dict[str, int]] = {}
        self.order2_counts: Dict[str, Dict[str, int]] = {}
        self.head_weights: List[float] = [0.35, 0.25, 0.25, 0.15]
        self.last_vector: List[float] = [0.0] * 6
        self.prev_sender: Optional[str] = None
        self.entropy_history: deque = deque(maxlen=64)
        self.hop_history: deque = deque(maxlen=64)
        self.prediction_hits = 0
        self.prediction_total = 0
        self.last_predicted_target: Optional[str] = None
        self._lock = threading.Lock()
        self.load()

    def load(self):
        if os.path.exists(self.filepath):
            try:
                with open(self.filepath, "r", encoding="utf-8") as f:
                    data = json.load(f)
                with self._lock:
                    self.edge_weights = data.get("edge_weights", {})
                    self.edge_last_seen = data.get("edge_last_seen", {})
                    self.transition_counts = data.get("transition_counts", {})
                    self.order2_counts = data.get("order2_counts", {})
                    hw = data.get("head_weights", [0.35, 0.25, 0.25, 0.15])
                    if len(hw) == 4:
                        self.head_weights = hw
                    self.prediction_hits = int(data.get("prediction_hits", 0))
                    self.prediction_total = int(data.get("prediction_total", 0))
            except Exception:
                pass

    def save_to_disk(self):
        with self._lock:
            payload = {
                "edge_weights": dict(self.edge_weights),
                "edge_last_seen": dict(self.edge_last_seen),
                "transition_counts": {k: dict(v) for k, v in self.transition_counts.items()},
                "order2_counts": {k: dict(v) for k, v in self.order2_counts.items()},
                "head_weights": [round(w, 4) for w in self.head_weights],
                "prediction_hits": self.prediction_hits,
                "prediction_total": self.prediction_total,
            }
        try:
            tmp_path = f"{self.filepath}.tmp"
            with open(tmp_path, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
            os.replace(tmp_path, self.filepath)
        except Exception:
            pass

    def save(self, async_save: bool = True):
        if async_save:
            threading.Thread(target=self.save_to_disk, daemon=True).start()
        else:
            self.save_to_disk()

    def _compute_edge_weight_unlocked(self, sender: str, receiver: str, now: float) -> float:
        key = f"{sender}->{receiver}"
        w = self.edge_weights.get(key, 1.0)
        last_t = self.edge_last_seen.get(key)
        if last_t is not None and w > 1.0:
            elapsed = max(0.0, now - last_t)
            decay = math.exp(-elapsed / 180.0)
            w = 1.0 + (w - 1.0) * decay
        return round(max(0.15, min(2.0, w)), 4)

    def get_edge_weight(self, sender: str, receiver: str, now_ts: Optional[float] = None) -> float:
        now = now_ts if now_ts is not None else time.time()
        with self._lock:
            return self._compute_edge_weight_unlocked(sender, receiver, now)

    def get_edge_weights_snapshot(self) -> Dict[str, float]:
        now = time.time()
        with self._lock:
            return {
                k: self._compute_edge_weight_unlocked(k.split("->", 1)[0], k.split("->", 1)[1], now)
                for k in self.edge_weights
            }

    def get_head_weights_snapshot(self) -> List[float]:
        with self._lock:
            return list(self.head_weights)

    def get_last_vector_snapshot(self) -> List[float]:
        with self._lock:
            return list(self.last_vector)

    def get_entropy_kinematics(self) -> Tuple[float, float]:
        with self._lock:
            hist = list(self.entropy_history)
        if len(hist) < 2:
            return 0.0, 0.0
        v1 = hist[-1] - hist[-2]
        if len(hist) < 3:
            return round(v1, 4), 0.0
        v0 = hist[-2] - hist[-3]
        accel = v1 - v0
        return round(v1, 4), round(accel, 4)

    def _spectral_resonance_score(self, cand: str, hist_list: List[str]) -> float:
        n = len(hist_list)
        if n < 6:
            return 0.5
        series = [1.0 if h == cand else 0.0 for h in hist_list[-24:]]
        m = len(series)
        mean_v = sum(series) / m
        centered = [x - mean_v for x in series]
        best_mag = 0.0
        for period in (2, 3, 4, 6):
            if m >= period:
                freq = (2.0 * math.pi) / period
                re = sum(centered[t] * math.cos(freq * t) for t in range(m)) / m
                im = sum(centered[t] * math.sin(freq * t) for t in range(m)) / m
                mag = math.hypot(re, im)
                if mag > best_mag:
                    best_mag = mag
        return min(1.0, max(0.0, 0.35 + best_mag * 2.2))

    def update_on_packet(self, pkt: NeuralesePacket, entropy_threshold: float) -> str:
        lr = 0.025
        with self._lock:
            backprop_msg = "init"
            if self.last_predicted_target:
                self.prediction_total += 1
                hit = 1.0 if pkt.receiver == self.last_predicted_target else 0.0
                if hit > 0.5:
                    self.prediction_hits += 1
                err = hit - 0.65
                grads = [
                    err * 0.45,
                    err * (0.35 if pkt.entropy >= entropy_threshold else 0.15),
                    err * 0.30,
                    err * 0.20,
                ]
                updated = [
                    max(0.05, self.head_weights[i] + lr * grads[i])
                    for i in range(4)
                ]
                s = sum(updated) or 1.0
                self.head_weights = [round(x / s, 4) for x in updated]
                backprop_msg = f"err={err:+.2f} -> {[round(x, 2) for x in self.head_weights]}"

            now = pkt.timestamp or time.time()
            edge_key = f"{pkt.sender}->{pkt.receiver}"
            cur_w = self._compute_edge_weight_unlocked(pkt.sender, pkt.receiver, now)
            if pkt.quarantined or pkt.entropy >= entropy_threshold:
                cur_w = max(0.15, cur_w * 0.85)
            else:
                reward = 0.035 * pkt.confidence * (1.0 - pkt.entropy)
                cur_w = min(2.00, cur_w + reward)
            self.edge_weights[edge_key] = round(cur_w, 4)
            self.edge_last_seen[edge_key] = now

            row = self.transition_counts.setdefault(pkt.sender, {})
            row[pkt.receiver] = row.get(pkt.receiver, 0) + 1

            if self.prev_sender:
                o2_key = f"{self.prev_sender}->{pkt.sender}"
                o2_row = self.order2_counts.setdefault(o2_key, {})
                o2_row[pkt.receiver] = o2_row.get(pkt.receiver, 0) + 1
            self.prev_sender = pkt.sender

            self.entropy_history.append(float(pkt.entropy))
            self.hop_history.append(pkt.receiver)

            vec_6 = (list(pkt.latent_vec) + [0.0] * 6)[:6]
            self.last_vector = [
                round(0.65 * self.last_vector[i] + 0.35 * vec_6[i], 4)
                for i in range(6)
            ]
            return backprop_msg

    def predict_3hop_trajectory(self, current_node: str, candidate_nodes: List[str],
                              current_vec: List[float]) -> Tuple[List[str], float]:
        candidates = [n for n in candidate_nodes if n != current_node]
        if not candidates:
            return [current_node], 0.5

        vec_6 = (list(current_vec) + [0.0] * 6)[:6]
        vel, accel = self.get_entropy_kinematics()
        now = time.time()

        with self._lock:
            w_m2, w_vel, w_hebb, w_spec = self.head_weights
            row1 = self.transition_counts.get(current_node, {})
            tot1 = sum(row1.values()) or 1
            o2_key = f"{self.prev_sender}->{current_node}" if self.prev_sender else ""
            row2 = self.order2_counts.get(o2_key, {}) if o2_key else {}
            tot2 = sum(row2.values()) or 1
            hop_hist = list(self.hop_history)

            def score_hop(src: str, cand: str, step_idx: int) -> float:
                p1 = row1.get(cand, 0.3) / tot1
                p2 = row2.get(cand, p1) / tot2
                m_score = 0.55 * p2 + 0.45 * p1

                if (vel + accel) > 0.04 and cand in ("SENTINEL", "CRITIC-V2"):
                    v_score = 0.85
                else:
                    phase = (sum(ord(c) for c in cand) % 10) / 10.0
                    energy = sum(abs(v) for v in vec_6) / 6.0
                    v_score = max(0.05, 1.0 - abs(energy - phase))

                raw_w = self._compute_edge_weight_unlocked(src, cand, now)
                h_score = min(1.0, max(0.05, raw_w / 2.0))
                s_score = self._spectral_resonance_score(cand, hop_hist)
                horizon_damp = 1.0 / (1.0 + 0.15 * step_idx)
                return horizon_damp * (w_m2 * m_score + w_vel * v_score + w_hebb * h_score + w_spec * s_score)

            ranked_1 = sorted(candidates, key=lambda c: -score_hop(current_node, c, 0))
            h1 = ranked_1[0]
            h1_conf = round(min(0.99, max(0.35, score_hop(current_node, h1, 0) * 1.45)), 3)

            cands_2 = [n for n in candidate_nodes if n != h1] or candidates
            h2 = max(cands_2, key=lambda c: score_hop(h1, c, 1))

            cands_3 = [n for n in candidate_nodes if n != h2] or candidates
            h3 = max(cands_3, key=lambda c: score_hop(h2, c, 2))

            self.last_predicted_target = h1
            return [h1, h2, h3], h1_conf

    def predict_next_hop(self, current_node: str, candidate_nodes: List[str],
                         current_vec: List[float]) -> Tuple[str, float]:
        traj, conf = self.predict_3hop_trajectory(current_node, candidate_nodes, current_vec)
        return traj[0], conf

    @property
    def accuracy_pct(self) -> float:
        with self._lock:
            if self.prediction_total == 0:
                return 0.0
            return round((self.prediction_hits / self.prediction_total) * 100.0, 1)


# ==============================================================================
# CHRONO-CAUSAL SHADOW ENGINE & REM DREAM CONSOLIDATION
# ==============================================================================

class ChronoCausalShadowEngine:
    BRANCHES = [
        ("CONSERVATIVE", 0.78),
        ("HARMONIC",     0.95),
        ("EXPLORATORY",  1.18),
    ]

    def __init__(self, brain: PredictiveNeuralBrain):
        self.brain = brain
        self._lock = threading.Lock()
        self.shadow_interventions = 0
        self.dream_cycles_completed = 0
        self.last_shadow_summary = "Shadow timelines nominal."
        self.last_forecast_arc: Optional[Tuple[str, str, float]] = None

    def get_forecast_arc(self) -> Optional[Tuple[str, str, float]]:
        with self._lock:
            return self.last_forecast_arc

    def get_interventions_count(self) -> int:
        with self._lock:
            return self.shadow_interventions

    def get_dream_cycles_count(self) -> int:
        with self._lock:
            return self.dream_cycles_completed

    def get_last_summary(self) -> str:
        with self._lock:
            return self.last_shadow_summary

    def evaluate_shadow_futures(self, sender: str, receiver: str, vec: List[float],
                                active_node_ids: List[str], entropy_threshold: float) -> Tuple[float, List[float], bool, str, List[str]]:
        safe_vec = list(vec) if vec else [0.0] * 6
        base_entropy = sum(abs(v) for v in safe_vec) / len(safe_vec)
        branch_risks = []

        traj, hop_conf = self.brain.predict_3hop_trajectory(receiver, active_node_ids, safe_vec)
        next_hop = traj[0]

        for name, gain in self.BRANCHES:
            sim_e = base_entropy
            for step in range(1, 5):
                sim_e = min(1.0, sim_e * gain + (0.035 * step if gain > 1.0 else -0.015))
            branch_risks.append((name, round(sim_e, 3)))

        worst_branch, peak_risk = max(branch_risks, key=lambda x: x[1])

        with self._lock:
            self.last_forecast_arc = (receiver, next_hop, peak_risk)
            if peak_risk >= (entropy_threshold + 0.06) and base_entropy < 0.88:
                self.shadow_interventions += 1
                damping = 0.58
                healed_vec = [round(v * damping, 4) for v in safe_vec]
                note = (
                    f"RETRO-ECHO: {worst_branch} shadow hit E={peak_risk:.2f} at t+4; "
                    f"phase-damped live vector by {int((1 - damping) * 100)}%."
                )
                self.last_shadow_summary = note
                return peak_risk, healed_vec, True, note, traj

            note = f"Shadow OK ({worst_branch} E={peak_risk:.2f} | 3-Hop: {'->'.join(traj)} @ {int(hop_conf * 100)}%)"
            self.last_shadow_summary = note
            return peak_risk, safe_vec, False, note, traj


# ==============================================================================
# 9-STAGE RECURSIVE METACOGNITIVE CHAIN-OF-THOUGHT REASONER
# ==============================================================================

class ReflectiveCoTReasoner:
    """9-stage recursive CoT with Stage 4 Counterfactual Inversion & Stage 8 Post-Mortem."""

    @staticmethod
    def synthesize(sender: str, receiver: str, intent: str, base_thought: str,
                   edge_weight: float, shadow_risk: float, retro_healed: bool,
                   traj_3hop: List[str], hdc_summary: str, backprop_summary: str) -> List[str]:
        traj_str = " -> ".join(traj_3hop) if traj_3hop else receiver
        counterfactual = (
            f"Strongest falsification: {sender} state may diverge under load or stale assumption."
            if not retro_healed else
            "Falsification test triggered (-V* antimatter mirror applied)."
        )
        return [
            f"1.PERCEIVE     : Ingested frame {sender}->{receiver} [{intent}] (Trust={edge_weight:.2f}).",
            f"2.HYPOTHESIZE  : {base_thought}",
            f"3.SHADOW-SIM   : 4-step Chrono-Causal fork peak risk = {shadow_risk:.3f}.",
            f"4.COUNTERFACT  : {counterfactual}",
            f"5.CRITIQUE     : {hdc_summary or ('Drift damped by Retrocausal Echo.' if retro_healed else 'Phase coherence verified.')}",
            f"6.WEIGHT-TUNE  : Hebbian link {sender}->{receiver} {'stabilized' if retro_healed else 'reinforced'}.",
            f"7.ORACLE-3HOP  : Trajectory forecasted -> {traj_str}.",
            f"8.POST-MORTEM  : Online gradient step ({backprop_summary}).",
            "9.COMMIT       : Sealed Neuralese v5 wire frame & dispatched to bus.",
        ]


# ==============================================================================
# BATCHED SQLITE FLIGHT RECORDER (RESILIENT TEMP / MEMORY FALLBACK)
# ==============================================================================

class FlightRecorderDB:
    def __init__(self, db_path: str = DB_FILE, batch_size: int = 25, flush_interval: float = 0.25):
        self.db_path = db_path
        self.batch_size = batch_size
        self.flush_interval = flush_interval
        self._write_queue: queue.Queue = queue.Queue()
        self._running = True
        self._init_db_resilient()
        self._writer_thread = threading.Thread(target=self._writer_loop, daemon=True)
        self._writer_thread.start()

    def _connect(self, path: Optional[str] = None) -> sqlite3.Connection:
        target = path or self.db_path
        conn = sqlite3.connect(target, timeout=5.0)
        if target != ":memory:":
            try:
                conn.execute("PRAGMA journal_mode=WAL;")
                conn.execute("PRAGMA synchronous=NORMAL;")
            except sqlite3.OperationalError:
                conn.execute("PRAGMA journal_mode=DELETE;")
        return conn

    def _apply_schema(self, conn: sqlite3.Connection):
        conn.execute("""
            CREATE TABLE IF NOT EXISTS packets (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                seq_id INTEGER,
                timestamp REAL,
                sender TEXT,
                receiver TEXT,
                intent_code TEXT,
                latent_vec TEXT,
                confidence REAL,
                entropy REAL,
                decoded_thought TEXT,
                raw_frame TEXT,
                source_type TEXT,
                quarantined INTEGER,
                cot_trace TEXT,
                predicted_next TEXT,
                shadow_risk REAL
            )
        """)
        cur = conn.execute("PRAGMA table_info(packets)")
        existing_cols = {row[1] for row in cur.fetchall()}
        if "cot_trace" not in existing_cols:
            conn.execute("ALTER TABLE packets ADD COLUMN cot_trace TEXT DEFAULT '[]'")
        if "predicted_next" not in existing_cols:
            conn.execute("ALTER TABLE packets ADD COLUMN predicted_next TEXT DEFAULT ''")
        if "shadow_risk" not in existing_cols:
            conn.execute("ALTER TABLE packets ADD COLUMN shadow_risk REAL DEFAULT 0.0")
        conn.commit()

    def _init_db_resilient(self):
        stamp = int(time.time())
        candidates = [
            self.db_path,
            os.path.join(tempfile.gettempdir(), f"neuralese_flight_log_{os.getpid()}_{stamp}.db"),
            ":memory:",
        ]
        last_err: Optional[Exception] = None

        for idx, candidate in enumerate(candidates):
            try:
                conn = self._connect(candidate)
                try:
                    self._apply_schema(conn)
                    self.db_path = candidate
                    if idx > 0:
                        print(f"[FlightRecorderDB] Using fallback SQLite target: {self.db_path}")
                    return
                finally:
                    conn.close()
            except Exception as exc:
                last_err = exc
                if idx == 0:
                    print(f"[FlightRecorderDB Recovery] Primary DB unavailable ({exc}); trying fallback storage.")
                    try:
                        if os.path.exists(self.db_path):
                            shutil.copy2(self.db_path, f"{self.db_path}.bak.{stamp}")
                    except Exception:
                        pass

        if last_err is not None:
            raise last_err

    def record(self, pkt: NeuralesePacket):
        self._write_queue.put(pkt)

    def _flush_batch(self, conn: sqlite3.Connection, batch: List[NeuralesePacket]):
        if not batch:
            return
        rows = [
            (
                pkt.seq_id, pkt.timestamp, pkt.sender, pkt.receiver, pkt.intent_code,
                json.dumps(pkt.latent_vec), pkt.confidence, pkt.entropy, pkt.decoded_thought,
                pkt.raw_frame, pkt.source_type, int(pkt.quarantined),
                json.dumps(pkt.cot_trace), pkt.predicted_next, pkt.shadow_risk
            )
            for pkt in batch
        ]
        conn.executemany("""
            INSERT INTO packets (
                seq_id, timestamp, sender, receiver, intent_code,
                latent_vec, confidence, entropy, decoded_thought,
                raw_frame, source_type, quarantined,
                cot_trace, predicted_next, shadow_risk
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        """, rows)
        conn.commit()

    def _writer_loop(self):
        conn: Optional[sqlite3.Connection] = None
        batch: List[NeuralesePacket] = []
        last_flush = time.time()

        while self._running or not self._write_queue.empty() or batch:
            try:
                if conn is None:
                    conn = self._connect()
                try:
                    pkt: NeuralesePacket = self._write_queue.get(timeout=0.08)
                    batch.append(pkt)
                except queue.Empty:
                    pass

                now = time.time()
                if len(batch) >= self.batch_size or (batch and (now - last_flush) >= self.flush_interval):
                    self._flush_batch(conn, batch)
                    batch.clear()
                    last_flush = now
            except Exception as exc:
                print(f"[FlightRecorderDB Warning] {exc}")
                if conn is not None:
                    try:
                        conn.close()
                    except Exception:
                        pass
                    conn = None
                time.sleep(0.2)

        if conn is not None:
            try:
                if batch:
                    self._flush_batch(conn, batch)
            except Exception:
                pass
            finally:
                try:
                    conn.close()
                except Exception:
                    pass

    def load_all_packets(self, limit: Optional[int] = None) -> List[NeuralesePacket]:
        if self.db_path == ":memory:":
            return []
        try:
            conn = self._connect()
            try:
                if limit:
                    cur = conn.execute("""
                        SELECT seq_id, timestamp, sender, receiver, intent_code,
                               latent_vec, confidence, entropy, decoded_thought,
                               raw_frame, source_type, quarantined,
                               cot_trace, predicted_next, shadow_risk
                        FROM packets ORDER BY id DESC LIMIT ?
                    """, (limit,))
                    rows = list(reversed(cur.fetchall()))
                else:
                    cur = conn.execute("""
                        SELECT seq_id, timestamp, sender, receiver, intent_code,
                               latent_vec, confidence, entropy, decoded_thought,
                               raw_frame, source_type, quarantined,
                               cot_trace, predicted_next, shadow_risk
                        FROM packets ORDER BY id ASC
                    """)
                    rows = cur.fetchall()
            finally:
                conn.close()
        except Exception:
            return []

        packets = []
        for r in rows:
            try:
                cot = json.loads(r[12]) if r[12] else []
            except Exception:
                cot = []
            try:
                vec = json.loads(r[5]) if r[5] else [0.0] * 6
            except Exception:
                vec = [0.0] * 6
            traj = []
            pred = r[13] or ""
            if "->" in pred:
                traj = [x.strip() for x in pred.split("->")]
            packets.append(NeuralesePacket(
                seq_id=r[0],
                timestamp=r[1],
                sender=r[2],
                receiver=r[3],
                intent_code=r[4],
                latent_vec=vec,
                confidence=r[6],
                entropy=r[7],
                decoded_thought=r[8],
                raw_frame=r[9],
                source_type=r[10],
                quarantined=bool(r[11]),
                cot_trace=cot,
                predicted_next=pred,
                trajectory_3hop=traj,
                shadow_risk=float(r[14] or 0.0),
            ))
        return packets

    def load_high_entropy_packets(self, limit: int = 8) -> List[NeuralesePacket]:
        if self.db_path == ":memory:":
            return []
        try:
            conn = self._connect()
            try:
                cur = conn.execute("""
                    SELECT seq_id, timestamp, sender, receiver, intent_code,
                           latent_vec, confidence, entropy, decoded_thought,
                           raw_frame, source_type, quarantined,
                           cot_trace, predicted_next, shadow_risk
                    FROM packets
                    WHERE entropy >= 0.65 OR quarantined = 1
                    ORDER BY id DESC LIMIT ?
                """, (limit,))
                rows = cur.fetchall()
            finally:
                conn.close()
        except Exception:
            return []

        out = []
        for r in rows:
            try:
                vec = json.loads(r[5]) if r[5] else [0.0] * 6
            except Exception:
                vec = [0.0] * 6
            out.append(NeuralesePacket(
                seq_id=r[0], timestamp=r[1], sender=r[2], receiver=r[3], intent_code=r[4],
                latent_vec=vec, confidence=r[6], entropy=r[7], decoded_thought=r[8],
                raw_frame=r[9], source_type=r[10], quarantined=bool(r[11]),
                predicted_next=r[13] or "", shadow_risk=float(r[14] or 0.0)
            ))
        return out

    def stop(self):
        self._running = False
        if self._writer_thread.is_alive():
            self._writer_thread.join(timeout=3.0)


# ==============================================================================
# AUTONOMOUS SELF-HEALING RULE ENGINE
# ==============================================================================

class SelfHealingRuleEngine:
    """
    If a node is quarantined >= 2 times within 60 seconds, spin up a clean shadow
    clone (NODE-CLONE-*), migrate its top 3 Hebbian weights, and isolate original.
    """
    def __init__(self):
        self._lock = threading.Lock()
        self.quarantine_events: Dict[str, List[float]] = {}
        self.clones_spawned = 0
        self.repeat_threshold = 2
        self.window_seconds = 60.0

    def record_quarantine_and_evaluate(self, node_id: str, brain: PredictiveNeuralBrain,
                                       register_fn: Callable[..., bool],
                                       publish_fn: Callable[[NeuralesePacket], None],
                                       next_seq_fn: Callable[[], int]) -> Optional[str]:
        now = time.time()
        with self._lock:
            ev = [t for t in self.quarantine_events.get(node_id, []) if (now - t) <= self.window_seconds]
            ev.append(now)
            self.quarantine_events[node_id] = ev

            if len(ev) < self.repeat_threshold:
                return None
            self.quarantine_events[node_id] = []
            self.clones_spawned += 1
            clone_id = f"{node_id[:8]}-CLONE-{self.clones_spawned}"

        weights = brain.get_edge_weights_snapshot()
        outgoing = [
            (k.split("->", 1)[1], w)
            for k, w in sorted(weights.items(), key=lambda x: -x[1])
            if k.startswith(f"{node_id}->") and k.split("->", 1)[1] != clone_id
        ][:3]

        register_fn(clone_id, role=f"Shadow Clone of {node_id}", color="#2dd4bf", announce=False)
        with brain._lock:
            for dst, w in outgoing:
                brain.edge_weights[f"{clone_id}->{dst}"] = round(max(1.05, min(1.85, w)), 4)
                brain.edge_last_seen[f"{clone_id}->{dst}"] = now

        clone_pkt = NeuralesePacket.create(
            next_seq_fn(),
            "SENTINEL",
            clone_id,
            "WGT_SYNC",
            f"SELF-HEAL POLICY: {node_id} quarantined {self.repeat_threshold}x in {int(self.window_seconds)}s -> spawned {clone_id} with top {len(outgoing)} Hebbian routes.",
            source_type="SYSTEM"
        )
        publish_fn(clone_pkt)
        return clone_id


# ==============================================================================
# NEURALESE v5.0 LIVE BUS ENGINE
# ==============================================================================

class NeuraleseLiveBus:
    def __init__(self, recorder: FlightRecorderDB, ollama_url: str = OLLAMA_DEFAULT_URL,
                 ollama_model: str = OLLAMA_DEFAULT_MODEL, idle_dream_sec: float = 5.0):
        self.recorder = recorder
        self.brain = PredictiveNeuralBrain(BRAIN_FILE)
        self.hdc = HyperdimensionalPhaseEngine(HDC_BITS)
        self.llm_bridge = LocalLLMNeuroBridge(base_url=ollama_url, model=ollama_model)
        self.shadow_engine = ChronoCausalShadowEngine(self.brain)
        self.rule_engine = SelfHealingRuleEngine()

        self.subscribers: List[queue.Queue] = []
        self.seq_counter = 0
        self.running = False
        self.paused = False
        self.replay_mode = False
        self.auto_heal_enabled = True
        self.phase_cancel_enabled = True
        self.dream_enabled = True
        self.idle_dream_sec = idle_dream_sec
        self.tick_rate_ms = 650

        self.bound_udp_port: int = UDP_PORT
        self.bound_tcp_port: int = TCP_PROXY_PORT

        self.nodes: Dict[str, dict] = {n["id"]: dict(n) for n in DEFAULT_AI_NODES}
        self.node_stats: Dict[str, dict] = {
            n["id"]: {"sent": 0, "recv": 0, "entropy_sum": 0.0} for n in DEFAULT_AI_NODES
        }
        self.nodes_dirty = False

        self.quarantined_nodes: Set[str] = set()
        self.entropy_threshold = 0.74
        self.consensus_quorum_needed = 3
        self.consensus_stats = {"passed": 0, "quarantined": 0}
        self.last_external_or_inject_ts = time.time()
        self._last_dream_ts = time.time()

        self._lock = threading.Lock()
        self._sim_thread: Optional[threading.Thread] = None
        self._udp_thread: Optional[threading.Thread] = None
        self._tcp_thread: Optional[threading.Thread] = None
        self._udp_sock: Optional[socket.socket] = None
        self._tcp_sock: Optional[socket.socket] = None
        self._dynamic_slot_idx = 0

    def subscribe(self) -> queue.Queue:
        q = queue.Queue(maxsize=1000)
        with self._lock:
            self.subscribers.append(q)
        return q

    def next_seq(self) -> int:
        with self._lock:
            self.seq_counter += 1
            return self.seq_counter

    def get_nodes_snapshot(self) -> List[dict]:
        with self._lock:
            return [dict(n) for n in self.nodes.values()]

    def get_node_stats_snapshot(self, node_id: str) -> dict:
        with self._lock:
            return dict(self.node_stats.get(node_id, {"sent": 0, "recv": 0, "entropy_sum": 0.0}))

    def get_quarantined_snapshot(self) -> Set[str]:
        with self._lock:
            return set(self.quarantined_nodes)

    def register_node(self, node_id: str, role: str = "External Agent",
                      color: Optional[str] = None, announce: bool = True) -> bool:
        clean_id = node_id.strip().upper()
        if not clean_id or clean_id in ("ALL", "BROADCAST"):
            return False

        is_new = False
        with self._lock:
            if clean_id not in self.nodes:
                if self._dynamic_slot_idx < len(DYNAMIC_NODE_SLOTS):
                    x, y = DYNAMIC_NODE_SLOTS[self._dynamic_slot_idx]
                else:
                    angle = (self._dynamic_slot_idx * 0.85) % (2 * math.pi)
                    x = int(300 + 210 * math.cos(angle))
                    y = int(155 + 115 * math.sin(angle))

                assigned_color = color if (color and color.startswith("#")) else (
                    DYNAMIC_COLOR_PALETTE[self._dynamic_slot_idx % len(DYNAMIC_COLOR_PALETTE)]
                )
                self._dynamic_slot_idx += 1

                self.nodes[clean_id] = {
                    "id": clean_id,
                    "role": role,
                    "color": assigned_color,
                    "x": x,
                    "y": y,
                    "external": True
                }
                self.node_stats[clean_id] = {"sent": 0, "recv": 0, "entropy_sum": 0.0}
                self.nodes_dirty = True
                is_new = True
            else:
                if role != "External Agent":
                    self.nodes[clean_id]["role"] = role
                    self.nodes_dirty = True
                if color and color.startswith("#"):
                    self.nodes[clean_id]["color"] = color
                    self.nodes_dirty = True

        if is_new and announce:
            reg_pkt = NeuralesePacket.create(
                self.next_seq(),
                clean_id,
                "SENTINEL",
                "NODE_REG",
                f"Dynamic node '{clean_id}' ({role}) joined Neuralese v5 mesh.",
                source_type="SYSTEM"
            )
            self.publish(reg_pkt)

        return is_new

    def toggle_node_quarantine(self, node_id: str) -> bool:
        with self._lock:
            if node_id in self.quarantined_nodes:
                self.quarantined_nodes.remove(node_id)
                state = False
            else:
                self.quarantined_nodes.add(node_id)
                state = True
            self.nodes_dirty = True

        if state:
            self.rule_engine.record_quarantine_and_evaluate(
                node_id, self.brain, self.register_node, self.publish, self.next_seq
            )
        return state

    def release_quarantine(self, node_id: Optional[str] = None):
        with self._lock:
            if node_id:
                self.quarantined_nodes.discard(node_id)
            else:
                self.quarantined_nodes.clear()
            self.nodes_dirty = True

    def publish(self, packet: NeuralesePacket, persist: bool = True):
        with self._lock:
            if packet.sender in self.node_stats:
                self.node_stats[packet.sender]["sent"] += 1
                self.node_stats[packet.sender]["entropy_sum"] += packet.entropy
            if packet.receiver in self.node_stats:
                self.node_stats[packet.receiver]["recv"] += 1
            subs = list(self.subscribers)
            ent_thresh = self.entropy_threshold

        bp_info = self.brain.update_on_packet(packet, ent_thresh)
        if not packet.cot_trace:
            packet.cot_trace = ReflectiveCoTReasoner.synthesize(
                packet.sender, packet.receiver, packet.intent_code, packet.decoded_thought,
                self.brain.get_edge_weight(packet.sender, packet.receiver),
                packet.shadow_risk, packet.source_type in ("RETRO_HEAL", "PHASE_CANC"),
                packet.trajectory_3hop or ([packet.predicted_next] if packet.predicted_next else [packet.receiver]),
                packet.hdc_summary, bp_info
            )

        if packet.seq_id % 25 == 0:
            self.brain.save(async_save=True)

        if persist:
            self.recorder.record(packet)

        for q in subs:
            try:
                q.put_nowait(packet)
            except queue.Full:
                pass

    def run_rem_dream_consolidation(self, reason: str = "idle") -> int:
        with self._lock:
            self._last_dream_ts = time.time()
            active_ids = [nid for nid in self.nodes.keys() if nid not in self.quarantined_nodes]

        if len(active_ids) < 2:
            return 0

        candidates_hist = self.recorder.load_high_entropy_packets(limit=4)
        replayed = 0
        for hist in candidates_hist[:2]:
            mutated_vec = [round(max(-0.45, min(0.45, v * -0.42)), 4) for v in hist.latent_vec]
            safe_dst = next((n for n in active_ids if n not in (hist.sender, "SENTINEL")), active_ids[0])
            src = hist.sender if hist.sender in active_ids else active_ids[0]
            if src == safe_dst:
                safe_dst = next((n for n in active_ids if n != src), src)

            with self.brain._lock:
                w_key = f"{src}->{safe_dst}"
                self.brain.edge_weights[w_key] = round(min(1.95, self.brain.edge_weights.get(w_key, 1.0) + 0.08), 4)
                self.brain.edge_last_seen[w_key] = time.time()

            pkt = NeuralesePacket.create(
                self.next_seq(),
                src,
                safe_dst,
                "DREAM_REM",
                f"[REM Dream/{reason}] Consolidated #{hist.seq_id:05d} (E:{hist.entropy:.2f}) -> immune route {src}->{safe_dst}.",
                custom_vec=mutated_vec,
                source_type="DREAM_REM",
                predicted_next=safe_dst,
                trajectory_3hop=[safe_dst, "SENTINEL", "CORE-PLANNER"],
                shadow_risk=0.18,
                hdc_summary="REM counterfactual mutation verified"
            )
            self.publish(pkt)
            replayed += 1

        with self.shadow_engine._lock:
            self.shadow_engine.dream_cycles_completed += 1
            self.shadow_engine.last_shadow_summary = f"REM Dream ({reason}): consolidated {replayed} historical drift frames."
        return replayed

    def execute_bus_command(self, cmd_text: str) -> str:
        raw = cmd_text.strip()
        if not raw.startswith("@CMD:"):
            return ""
        parts = raw[5:].strip().split()
        if not parts:
            return "Empty @CMD"
        op = parts[0].upper()

        if op == "QUARANTINE" and len(parts) >= 2:
            target = parts[1].upper()
            state = self.toggle_node_quarantine(target)
            msg = f"Quarantine toggled for {target}: {'LOCKED' if state else 'ACTIVE'}"
            self.publish(NeuralesePacket.create(self.next_seq(), "SENTINEL", target, "QUAR_LOCK" if state else "VRF_ACK", msg, source_type="SYSTEM", quarantined=state))
            return msg

        if op == "DREAM_NOW":
            cnt = self.run_rem_dream_consolidation(reason="manual_cmd")
            return f"REM Dream cycle ran ({cnt} frames consolidated)"

        if op == "LLM_QUERY" and len(parts) >= 2:
            node_id = parts[1].upper()
            prompt = " ".join(parts[2:]) if len(parts) > 2 else "Summarize current swarm coherence."
            self.llm_bridge.bind_node(node_id)
            self.register_node(node_id, role="Local LLM Neuro-Node", announce=False)
            threading.Thread(target=self._run_llm_bridge_task, args=(node_id, prompt), daemon=True).start()
            return f"Dispatched LLM_QUERY to {node_id}"

        if op == "SNAPSHOT_BRAIN":
            self.brain.save(async_save=False)
            msg = f"Brain weights & 4-head oracle saved to {BRAIN_FILE}"
            self.publish(NeuralesePacket.create(self.next_seq(), "CORE-PLANNER", "MEM-GRAPH", "WGT_SYNC", msg, source_type="SYSTEM"))
            return msg

        return f"Unknown @CMD: {op}"

    def _run_llm_bridge_task(self, node_id: str, prompt: str):
        try:
            vec = self.brain.get_last_vector_snapshot()
            reply_txt, out_vec, live = self.llm_bridge.infer(node_id, prompt, vec)
            self.inject_signal(
                node_id,
                "CORE-PLANNER",
                "LLM_BRIDGE",
                f"[{'LIVE-LLM' if live else 'NEURO-SIM'}] {reply_txt}",
                custom_vec=out_vec,
                source_type="LLM_BRIDGE"
            )
        except Exception as exc:
            print(f"[LLM Bridge Task Warning] {exc}")

    def _build_cognitive_packet(self, sender: str, receiver: str, intent: str,
                                base_thought: str, custom_vec: Optional[List[float]] = None,
                                source_type: str = "INTERNAL", quarantined: bool = False) -> NeuralesePacket:
        raw_vec = custom_vec if (custom_vec and len(custom_vec) >= 4) else [
            round(random.uniform(-1.0, 1.0), 4) for _ in range(6)
        ]
        raw_vec = (list(raw_vec) + [0.0] * 6)[:6]

        with self._lock:
            active_ids = [nid for nid in self.nodes.keys() if nid not in self.quarantined_nodes]
            auto_heal = self.auto_heal_enabled
            phase_cancel = self.phase_cancel_enabled
            ent_thresh = self.entropy_threshold

        shadow_risk, final_vec, retro_healed, shadow_note, traj_3hop = self.shadow_engine.evaluate_shadow_futures(
            sender, receiver, raw_vec, active_ids, ent_thresh
        )

        if retro_healed and auto_heal and not quarantined:
            intent = "PRE_HEAL"
            source_type = "RETRO_HEAL"
            base_thought = f"{base_thought} | {shadow_note}"
        else:
            final_vec = raw_vec

        inst_entropy = min(0.999, sum(abs(v) for v in final_vec) / len(final_vec))
        hdc_risk, conj_hv, hdc_note = self.hdc.update_and_check_collision(
            sender, receiver, final_vec, intent, inst_entropy, ent_thresh
        )
        if conj_hv is not None and phase_cancel and not quarantined and source_type != "RETRO_HEAL":
            final_vec = [round(v * 0.50, 4) for v in final_vec]
            intent = "PHASE_CANC"
            source_type = "PHASE_CANC"
            base_thought = f"{base_thought} | {hdc_note}"

        if self.llm_bridge.is_bound(sender) and source_type not in ("LLM_BRIDGE", "DREAM_REM"):
            threading.Thread(target=self._run_llm_bridge_task, args=(sender, base_thought), daemon=True).start()

        pred_next = " -> ".join(traj_3hop) if traj_3hop else receiver
        edge_w = self.brain.get_edge_weight(sender, receiver)
        bp_info = f"heads={[round(w, 2) for w in self.brain.get_head_weights_snapshot()]}"

        cot_steps = ReflectiveCoTReasoner.synthesize(
            sender, receiver, intent, base_thought,
            edge_w, max(shadow_risk, hdc_risk),
            (retro_healed and auto_heal) or (conj_hv is not None and phase_cancel),
            traj_3hop, hdc_note, bp_info
        )

        return NeuralesePacket.create(
            self.next_seq(),
            sender,
            receiver,
            intent,
            base_thought,
            custom_vec=final_vec,
            source_type=source_type,
            quarantined=quarantined,
            cot_trace=cot_steps,
            predicted_next=pred_next,
            trajectory_3hop=traj_3hop,
            shadow_risk=round(max(shadow_risk, hdc_risk), 3),
            hdc_summary=hdc_note,
        )

    def trigger_consensus_vote(self, suspect_pkt: NeuralesePacket):
        try:
            with self._lock:
                voters = [
                    nid for nid in self.nodes.keys()
                    if nid not in (suspect_pkt.sender, "SENTINEL") and nid not in self.quarantined_nodes
                ]
                quorum_needed = self.consensus_quorum_needed

            if not voters:
                return

            quorum_target = min(quorum_needed, max(1, (len(voters) // 2) + 1))
            approvals = 0

            for voter in voters:
                if not self.running or self.replay_mode:
                    return
                affinity = self.brain.get_edge_weight(voter, suspect_pkt.sender)
                vote_pass = (random.random() * affinity) > 0.52
                if vote_pass:
                    approvals += 1
                v_pkt = NeuralesePacket.create(
                    self.next_seq(),
                    voter,
                    "SENTINEL",
                    "VOTE_CAST",
                    f"CoT Quorum Vote on #{suspect_pkt.seq_id:05d} ({suspect_pkt.sender}): {'APPROVE' if vote_pass else 'REJECT'} [Trust:{affinity:.2f}]",
                    source_type="CONSENSUS"
                )
                self.publish(v_pkt)
                time.sleep(0.08)

            if approvals >= quorum_target:
                with self._lock:
                    self.consensus_stats["passed"] += 1
                res_pkt = NeuralesePacket.create(
                    self.next_seq(),
                    "SENTINEL",
                    suspect_pkt.sender,
                    "VRF_ACK",
                    f"CONSENSUS PASSED ({approvals}/{len(voters)}): State hash #{suspect_pkt.seq_id:05d} cleared.",
                    source_type="CONSENSUS"
                )
                self.publish(res_pkt)
            else:
                with self._lock:
                    self.consensus_stats["quarantined"] += 1
                    self.quarantined_nodes.add(suspect_pkt.sender)
                    self.nodes_dirty = True
                q_pkt = NeuralesePacket.create(
                    self.next_seq(),
                    "SENTINEL",
                    suspect_pkt.sender,
                    "QUAR_LOCK",
                    f"CONSENSUS FAILED ({approvals}/{len(voters)}): Node {suspect_pkt.sender} QUARANTINED (entropy {suspect_pkt.entropy:.3f}).",
                    source_type="CONSENSUS",
                    quarantined=True
                )
                self.publish(q_pkt)
                self.rule_engine.record_quarantine_and_evaluate(
                    suspect_pkt.sender, self.brain, self.register_node, self.publish, self.next_seq
                )
        except Exception as exc:
            print(f"[Consensus Vote Warning] {exc}")

    def inject_signal(self, sender: str, receiver: str, intent: str, thought: str,
                      custom_vec: Optional[List[float]] = None, source_type: str = "INJECTED"):
        if thought.strip().startswith("@CMD:"):
            self.execute_bus_command(thought.strip())
            return

        sender = sender.strip().upper()
        receiver = receiver.strip().upper()
        with self._lock:
            is_quar = sender in self.quarantined_nodes
            ent_thresh = self.entropy_threshold
            if source_type in ("INJECTED", "EXTERNAL_UDP", "EXTERNAL_TCP"):
                self.last_external_or_inject_ts = time.time()

        if is_quar:
            pkt = NeuralesePacket.create(
                self.next_seq(), sender, receiver, intent,
                f"[BLOCKED BY QUARANTINE] {thought}",
                custom_vec=custom_vec,
                source_type=source_type,
                quarantined=True
            )
            self.publish(pkt)
            return

        pkt = self._build_cognitive_packet(
            sender, receiver, intent, thought,
            custom_vec=custom_vec, source_type=source_type
        )
        self.publish(pkt)

        if pkt.entropy >= ent_thresh or pkt.intent_code == "ANOM_ALT":
            threading.Thread(target=self.trigger_consensus_vote, args=(pkt,), daemon=True).start()
        else:
            threading.Timer(0.25, self._auto_reply, args=(receiver, sender, pkt.intent_code)).start()

    def _auto_reply(self, responder: str, target: str, orig_intent: str):
        try:
            with self._lock:
                if not self.running or self.replay_mode or responder in self.quarantined_nodes:
                    return
            reply_thought = f"ACK({orig_intent}): HDC-1024 phase & 4-head oracle weights synced."
            pkt = self._build_cognitive_packet(responder, target, "VRF_ACK", reply_thought, source_type="INTERNAL")
            self.publish(pkt)
        except Exception as exc:
            print(f"[AutoReply Warning] {exc}")

    def start(self):
        if self.running:
            return
        self.running = True
        self._sim_thread = threading.Thread(target=self._bus_loop, daemon=True)
        self._sim_thread.start()
        self._udp_thread = threading.Thread(target=self._udp_listener_loop, daemon=True)
        self._udp_thread.start()
        self._tcp_thread = threading.Thread(target=self._tcp_relay_loop, daemon=True)
        self._tcp_thread.start()

    def stop(self):
        self.running = False
        self.brain.save(async_save=False)
        for sock in (self._udp_sock, self._tcp_sock):
            if sock:
                try:
                    sock.close()
                except Exception:
                    pass

    @staticmethod
    def _byte_vec(chunk: bytes) -> List[float]:
        if not chunk:
            return [0.0] * 6
        buckets = [0.0] * 6
        for idx, b in enumerate(chunk[:240]):
            buckets[idx % 6] += ((b / 127.5) - 1.0)
        count_per_bucket = max(1.0, len(chunk[:240]) / 6.0)
        return [round(max(-1.0, min(1.0, val / count_per_bucket)), 4) for val in buckets]

    def _bind_with_fallback(self, sock: socket.socket, host: str, preferred_port: int) -> int:
        try:
            sock.bind((host, preferred_port))
            return preferred_port
        except OSError:
            sock.bind((host, 0))
            return int(sock.getsockname()[1])

    def _handle_tcp_client(self, client_conn: socket.socket, addr: Tuple[str, int]):
        node_id = f"TCP-{addr[0].replace('.', '')}-{addr[1]}"
        self.register_node(node_id, role="Bidirectional TCP Proxy", announce=False)
        try:
            client_conn.settimeout(1.5)
            while self.running:
                try:
                    data = client_conn.recv(8192)
                except socket.timeout:
                    continue
                if not data:
                    break

                text_probe = data.decode("utf-8", errors="replace").strip()
                if text_probe.startswith("@CMD:"):
                    resp_msg = self.execute_bus_command(text_probe)
                    client_conn.sendall((resp_msg + "\n").encode("utf-8"))
                    continue

                target_host: Optional[str] = None
                target_port: Optional[int] = None
                forward_bytes: bytes = data

                if data.lstrip().startswith(b"{"):
                    try:
                        obj = json.loads(text_probe.splitlines()[0])
                        if isinstance(obj, dict) and obj.get("host") and obj.get("port"):
                            target_host = str(obj["host"])
                            target_port = int(obj["port"])
                            raw_pl = obj.get("payload", "")
                            forward_bytes = raw_pl.encode("utf-8") if isinstance(raw_pl, str) else json.dumps(raw_pl).encode("utf-8")
                    except Exception:
                        pass

                vec = self._byte_vec(forward_bytes)
                self.inject_signal(
                    node_id,
                    "EXEC-SWARM",
                    "SYN_CTX",
                    f"TCP proxy ({len(forward_bytes)}B) -> {target_host or 'bus'}:{target_port or self.bound_tcp_port}",
                    custom_vec=vec,
                    source_type="EXTERNAL_TCP"
                )

                if target_host and target_port and target_host not in ("127.0.0.1", "localhost"):
                    up = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
                    up.settimeout(3.0)
                    try:
                        up.connect((target_host, target_port))
                        if forward_bytes:
                            up.sendall(forward_bytes)
                        up_resp = up.recv(8192)
                        if up_resp:
                            client_conn.sendall(up_resp)
                    except Exception as up_exc:
                        client_conn.sendall(f"PROXY_ERR: {up_exc}\n".encode("utf-8"))
                    finally:
                        try:
                            up.close()
                        except Exception:
                            pass
        except Exception as exc:
            print(f"[TCP Proxy Warning] {exc}")
        finally:
            try:
                client_conn.close()
            except Exception:
                pass

    def _tcp_relay_loop(self):
        try:
            self._tcp_sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            self._tcp_sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            self.bound_tcp_port = self._bind_with_fallback(self._tcp_sock, TCP_PROXY_HOST, TCP_PROXY_PORT)
            self._tcp_sock.listen(64)
            self._tcp_sock.settimeout(0.5)
        except Exception as e:
            print(f"[TCP Relay Error] {e}")
            return

        while self.running:
            try:
                conn, addr = self._tcp_sock.accept()
                threading.Thread(target=self._handle_tcp_client, args=(conn, addr), daemon=True).start()
            except socket.timeout:
                continue
            except Exception as exc:
                if self.running:
                    print(f"[TCP Accept Warning] {exc}")
                time.sleep(0.05)

    def _udp_listener_loop(self):
        try:
            self._udp_sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            self._udp_sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            self.bound_udp_port = self._bind_with_fallback(self._udp_sock, UDP_HOST, UDP_PORT)
            self._udp_sock.settimeout(0.5)
        except Exception as e:
            print(f"[UDP Listener Error] {e}")
            return

        while self.running:
            try:
                data, addr = self._udp_sock.recvfrom(8192)
                if self.replay_mode:
                    continue
                raw_str = data.decode("utf-8", errors="replace").strip()
                if raw_str.startswith("@CMD:"):
                    self.execute_bus_command(raw_str)
                    continue

                try:
                    payload = json.loads(raw_str)
                    if not isinstance(payload, dict):
                        payload = {"thought": raw_str}
                except Exception:
                    payload = {"thought": f"Raw UDP datagram ({len(data)}B) from {addr[0]}:{addr[1]}"}

                if isinstance(payload.get("thought"), str) and payload["thought"].strip().startswith("@CMD:"):
                    self.execute_bus_command(payload["thought"].strip())
                    continue

                if payload.get("register") or payload.get("action") == "REGISTER":
                    reg_id = str(payload.get("id") or payload.get("sender") or f"EXT-{addr[1]}").upper()
                    role = str(payload.get("role", "External UDP Agent"))
                    color = payload.get("color")
                    self.register_node(reg_id, role=role, color=color, announce=True)
                    if payload.get("llm_model"):
                        self.llm_bridge.bind_node(reg_id, str(payload["llm_model"]))
                    if "thought" not in payload:
                        continue

                sender = str(payload.get("sender", f"EXT-{addr[1]}")).upper()
                receiver = str(payload.get("receiver", "CORE-PLANNER")).upper()
                sender_role = str(payload.get("role", "External UDP Agent"))
                sender_color = payload.get("color")

                self.register_node(sender, role=sender_role, color=sender_color, announce=True)
                self.register_node(receiver, role="External UDP Target", announce=True)
                if payload.get("llm_model"):
                    self.llm_bridge.bind_node(sender, str(payload["llm_model"]))

                intent = str(payload.get("intent", "COT_STEP")).upper()
                thought = str(payload.get("thought", "External Neuralese vector frame"))
                vec = payload.get("vec")
                if not isinstance(vec, list):
                    vec = self._byte_vec(data)

                self.inject_signal(sender, receiver, intent, thought, custom_vec=vec, source_type="EXTERNAL_UDP")
            except socket.timeout:
                continue
            except Exception as exc:
                print(f"[UDP Listener Loop Warning] {exc}")
                time.sleep(0.05)

    def _bus_loop(self):
        last_vec = self.brain.get_last_vector_snapshot()
        while self.running:
            try:
                if not self.paused and not self.replay_mode:
                    now = time.time()
                    if (
                        self.dream_enabled
                        and (now - self.last_external_or_inject_ts) >= self.idle_dream_sec
                        and (now - self._last_dream_ts) >= (self.idle_dream_sec * 3.0)
                    ):
                        self.run_rem_dream_consolidation(reason="idle_cycle")

                    snapshot = self.get_nodes_snapshot()
                    quar = self.get_quarantined_snapshot()
                    active_nodes = [n for n in snapshot if n["id"] not in quar]
                    if len(active_nodes) >= 2:
                        sender_node = random.choice(active_nodes)
                        candidates = [n for n in active_nodes if n["id"] != sender_node["id"]]
                        candidate_ids = [n["id"] for n in candidates]

                        if candidates and random.random() < 0.72:
                            traj, _ = self.brain.predict_3hop_trajectory(
                                sender_node["id"], candidate_ids, last_vec
                            )
                            pred_id = traj[0]
                            receiver_node = next(
                                (n for n in candidates if n["id"] == pred_id),
                                random.choice(candidates)
                            )
                        elif candidates:
                            receiver_node = random.choice(candidates)
                        else:
                            receiver_node = None

                        if receiver_node is not None:
                            vocab_pool = [
                                i for i in INTENT_VOCAB
                                if i[0] not in ("VOTE_CAST", "QUAR_LOCK", "NODE_REG", "PRE_HEAL", "PHASE_CANC", "DREAM_REM")
                            ] or INTENT_VOCAB
                            intent_code, base_desc = random.choice(vocab_pool)
                            thought = f"{base_desc} [{sender_node['role']} -> {receiver_node['role']}]"

                            pkt = self._build_cognitive_packet(
                                sender_node["id"], receiver_node["id"], intent_code, thought, source_type="INTERNAL"
                            )
                            last_vec = pkt.latent_vec
                            self.publish(pkt)

                            if pkt.entropy >= self.entropy_threshold or pkt.intent_code == "ANOM_ALT":
                                threading.Thread(target=self.trigger_consensus_vote, args=(pkt,), daemon=True).start()
            except Exception as exc:
                print(f"[Bus Loop Warning] {exc}")

            jitter = random.uniform(0.75, 1.25)
            time.sleep(max(0.05, (self.tick_rate_ms / 1000.0) * jitter))


def run_headless_daemon(ollama_url: str = OLLAMA_DEFAULT_URL, ollama_model: str = OLLAMA_DEFAULT_MODEL):
    recorder = FlightRecorderDB(DB_FILE)
    bus = NeuraleseLiveBus(recorder, ollama_url=ollama_url, ollama_model=ollama_model)
    stop_event = threading.Event()

    def _signal_handler(signum, frame):
        stop_event.set()

    for sig in (signal.SIGINT, signal.SIGTERM):
        try:
            signal.signal(sig, _signal_handler)
        except Exception:
            pass

    bus.start()
    print(f"[Neuralese v5.0 Daemon] Running (UDP:{UDP_HOST}:{bus.bound_udp_port} | TCP:{TCP_PROXY_HOST}:{bus.bound_tcp_port} | DB:{recorder.db_path} | LLM:{ollama_model})")
    try:
        while not stop_event.is_set():
            stop_event.wait(1.0)
    finally:
        bus.stop()
        recorder.stop()
        print("[Neuralese v5.0 Daemon] Stopped cleanly.")


# ==============================================================================
# GUI MONITOR (CACHED TOPOLOGY, ZERO-LEAK TIMER SCHEDULER)
# ==============================================================================

class NeuraleseBusGUI:
    def __init__(self, root, ollama_url: str = OLLAMA_DEFAULT_URL, ollama_model: str = OLLAMA_DEFAULT_MODEL):
        import tkinter as tk
        from tkinter import ttk, scrolledtext, filedialog, messagebox
        self.tk = tk
        self.ttk = ttk
        self.scrolledtext = scrolledtext
        self.filedialog = filedialog
        self.messagebox = messagebox

        self.root = root
        self.root.title("NEURALESE LIVE BUS v5.0 // HPCT-HDC + 9-Stage CoT + 4-Head Temporal Oracle")
        self.root.geometry("1460x940")
        self.root.configure(bg="#0b0f19")

        self.recorder = FlightRecorderDB(DB_FILE)
        self.bus = NeuraleseLiveBus(self.recorder, ollama_url=ollama_url, ollama_model=ollama_model)
        self.rx_queue = self.bus.subscribe()

        self.active_pulses: List[dict] = []
        self.packet_count = 0
        self.replay_packets: List[NeuralesePacket] = []
        self.replay_index = 0
        self._test_agent_idx = 0
        self._poll_after_id: Optional[str] = None
        self._anim_after_id: Optional[str] = None
        self._static_topo_dirty = True

        self.selected_filter = tk.StringVar(value="ALL")
        self.show_raw_var = tk.BooleanVar(value=True)
        self.show_decoded_var = tk.BooleanVar(value=True)
        self.show_cot_var = tk.BooleanVar(value=True)
        self.auto_heal_var = tk.BooleanVar(value=True)
        self.phase_cancel_var = tk.BooleanVar(value=True)

        self._setup_styles()
        self._build_ui()
        self._sync_node_widgets()

        self.bus.start()
        self._schedule_poll()
        self._schedule_anim()

    def _schedule_poll(self):
        if self._poll_after_id is not None:
            try:
                self.root.after_cancel(self._poll_after_id)
            except Exception:
                pass
            self._poll_after_id = None
        if self.bus.running:
            self._poll_after_id = self.root.after(40, self._poll_bus)

    def _schedule_anim(self):
        if self._anim_after_id is not None:
            try:
                self.root.after_cancel(self._anim_after_id)
            except Exception:
                pass
            self._anim_after_id = None
        if self.bus.running:
            self._anim_after_id = self.root.after(20, self._animate_topology)

    def _setup_styles(self):
        style = self.ttk.Style()
        style.theme_use("clam")
        style.configure("TFrame", background="#0b0f19")
        style.configure("Card.TFrame", background="#111827", relief="flat")
        style.configure("TLabel", background="#0b0f19", foreground="#e2e8f0", font=("Consolas", 10))
        style.configure("Header.TLabel", background="#0b0f19", foreground="#00f0ff", font=("Consolas", 12, "bold"))
        style.configure("Sub.TLabel", background="#111827", foreground="#94a3b8", font=("Consolas", 9))
        style.configure("TButton", background="#1e293b", foreground="#f8fafc", font=("Consolas", 9, "bold"), padding=4)
        style.map("TButton", background=[("active", "#334155")])

    def _build_ui(self):
        tk = self.tk
        ttk = self.ttk

        top_bar = ttk.Frame(self.root, padding=(12, 6))
        top_bar.pack(fill="x")

        ttk.Label(
            top_bar,
            text="◈ NEURALESE LIVE BUS v5.0 // HPCT-HDC (-V*) + 9-STAGE CoT + 4-HEAD ORACLE",
            style="Header.TLabel"
        ).pack(side="left")

        self.stats_label = ttk.Label(
            top_bar,
            text=f"LIVE | UDP:{UDP_PORT} TCP:{TCP_PROXY_PORT} | ACC: 0.0% | HEALS: 0 | DREAMS: 0 | PKTS: 0",
            foreground="#10b981"
        )
        self.stats_label.pack(side="right")

        ctrl_bar = ttk.Frame(self.root, style="Card.TFrame", padding=(10, 6))
        ctrl_bar.pack(fill="x", padx=12, pady=(0, 5))

        self.pause_btn = ttk.Button(ctrl_bar, text="⏸ PAUSE", command=self._toggle_pause)
        self.pause_btn.pack(side="left", padx=(0, 5))

        ttk.Button(ctrl_bar, text="🗑 CLEAR", command=self._clear_logs).pack(side="left", padx=(0, 5))
        ttk.Button(ctrl_bar, text="📡 SPAWN UDP AGENT", command=self._send_test_udp).pack(side="left", padx=(0, 5))
        ttk.Button(ctrl_bar, text="🌙 REM DREAM", command=self._trigger_manual_dream).pack(side="left", padx=(0, 5))
        ttk.Button(ctrl_bar, text="🔓 UNQUARANTINE ALL", command=self._release_all_quarantine).pack(side="left", padx=(0, 5))
        ttk.Button(ctrl_bar, text="💾 EXPORT LOGS", command=self._export_flight_logs).pack(side="left", padx=(0, 8))

        ttk.Label(ctrl_bar, text="FILTER:", style="Sub.TLabel").pack(side="left", padx=(0, 3))
        self.filter_cb = ttk.Combobox(ctrl_bar, textvariable=self.selected_filter, state="readonly", width=14)
        self.filter_cb.pack(side="left", padx=(0, 8))

        tk.Checkbutton(
            ctrl_bar, text="Retro-Heal", variable=self.auto_heal_var,
            command=self._toggle_auto_heal, bg="#111827", fg="#e879f9",
            selectcolor="#1e293b", activebackground="#111827", font=("Consolas", 9, "bold")
        ).pack(side="left", padx=3)

        tk.Checkbutton(
            ctrl_bar, text="-V* Antimatter", variable=self.phase_cancel_var,
            command=self._toggle_phase_cancel, bg="#111827", fg="#2dd4bf",
            selectcolor="#1e293b", activebackground="#111827", font=("Consolas", 9, "bold")
        ).pack(side="left", padx=3)

        tk.Checkbutton(ctrl_bar, text="Wire", variable=self.show_raw_var, bg="#111827", fg="#cbd5e1",
                       selectcolor="#1e293b", activebackground="#111827", font=("Consolas", 9)).pack(side="left", padx=2)
        tk.Checkbutton(ctrl_bar, text="Trace", variable=self.show_decoded_var, bg="#111827", fg="#cbd5e1",
                       selectcolor="#1e293b", activebackground="#111827", font=("Consolas", 9)).pack(side="left", padx=2)
        tk.Checkbutton(ctrl_bar, text="9-CoT", variable=self.show_cot_var, bg="#111827", fg="#38bdf8",
                       selectcolor="#1e293b", activebackground="#111827", font=("Consolas", 9)).pack(side="left", padx=2)

        replay_bar = ttk.Frame(self.root, style="Card.TFrame", padding=(10, 5))
        replay_bar.pack(fill="x", padx=12, pady=(0, 6))

        ttk.Label(replay_bar, text="TICK(ms):", style="Sub.TLabel").pack(side="left")
        self.speed_scale = ttk.Scale(replay_bar, from_=120, to=1500, orient="horizontal", length=85, command=self._update_speed)
        self.speed_scale.set(650)
        self.speed_scale.pack(side="left", padx=(4, 10))

        self.ent_label = ttk.Label(replay_bar, text="ENTROPY CAP: 0.74", style="Sub.TLabel")
        self.ent_label.pack(side="left")
        self.ent_scale = ttk.Scale(replay_bar, from_=0.45, to=0.95, orient="horizontal", length=85, command=self._update_entropy_cap)
        self.ent_scale.set(0.74)
        self.ent_scale.pack(side="left", padx=(4, 14))

        self.mode_btn = ttk.Button(replay_bar, text="⏪ REPLAY DB", command=self._toggle_replay_mode)
        self.mode_btn.pack(side="left", padx=(0, 6))

        self.prev_pkt_btn = ttk.Button(replay_bar, text="◀", command=self._replay_prev, state="disabled", width=3)
        self.prev_pkt_btn.pack(side="left", padx=1)

        self.next_pkt_btn = ttk.Button(replay_bar, text="▶", command=self._replay_next, state="disabled", width=3)
        self.next_pkt_btn.pack(side="left", padx=(1, 6))

        self.replay_slider = tk.Scale(
            replay_bar, from_=0, to=1, orient="horizontal", showvalue=False,
            bg="#111827", fg="#00f0ff", troughcolor="#1e293b", highlightthickness=0,
            command=self._on_replay_scrub, state="disabled"
        )
        self.replay_slider.pack(side="left", fill="x", expand=True, padx=6)

        self.replay_status = ttk.Label(replay_bar, text="WAL DB + 4-HEAD BRAIN: SYNCED", style="Sub.TLabel")
        self.replay_status.pack(side="right", padx=(6, 0))

        main_pane = ttk.PanedWindow(self.root, orient="horizontal")
        main_pane.pack(fill="both", expand=True, padx=12, pady=(0, 10))

        left_col = ttk.Frame(main_pane)
        right_col = ttk.Frame(main_pane)
        main_pane.add(left_col, weight=1)
        main_pane.add(right_col, weight=2)

        topo_frame = ttk.Frame(left_col, style="Card.TFrame", padding=8)
        topo_frame.pack(fill="x", pady=(0, 6))
        ttk.Label(
            topo_frame,
            text="TOPOLOGY & 4-HEAD ORACLE ARC (CLICK NODE = INSPECT/QUARANTINE/CLONE RULE)",
            style="Sub.TLabel"
        ).pack(anchor="w", pady=(0, 4))

        self.canvas = tk.Canvas(topo_frame, width=600, height=300, bg="#070a12", highlightthickness=1, highlightbackground="#1e293b")
        self.canvas.pack(fill="x")
        self.canvas.bind("<Button-1>", self._on_canvas_click)

        tensor_frame = ttk.Frame(left_col, style="Card.TFrame", padding=8)
        tensor_frame.pack(fill="x", pady=(0, 6))
        ttk.Label(tensor_frame, text="9-STAGE METACOGNITIVE CoT, HDC-1024 & 4-HEAD ORACLE WEIGHTS", style="Sub.TLabel").pack(anchor="w", pady=(0, 4))

        self.tensor_text = tk.Text(tensor_frame, height=11, bg="#070a12", fg="#38bdf8", font=("Consolas", 8),
                                   relief="flat", padx=8, pady=6)
        self.tensor_text.pack(fill="x")
        self.tensor_text.insert("1.0", "Initializing HPCT-HDC (-V*), 9-Stage CoT & 4-Head Temporal Oracle...")

        inj_frame = ttk.Frame(left_col, style="Card.TFrame", padding=8)
        inj_frame.pack(fill="both", expand=True)
        ttk.Label(inj_frame, text=f"INJECT SIGNAL / @CMD | UDP:{UDP_PORT} | TCP:{TCP_PROXY_PORT}", style="Sub.TLabel").pack(anchor="w", pady=(0, 4))

        row1 = ttk.Frame(inj_frame, style="Card.TFrame")
        row1.pack(fill="x", pady=2)
        ttk.Label(row1, text="From:", style="Sub.TLabel").pack(side="left")
        self.inj_sender = ttk.Combobox(row1, state="readonly", width=14)
        self.inj_sender.set("CORE-PLANNER")
        self.inj_sender.pack(side="left", padx=4)

        ttk.Label(row1, text="To:", style="Sub.TLabel").pack(side="left")
        self.inj_receiver = ttk.Combobox(row1, state="readonly", width=14)
        self.inj_receiver.set("EXEC-SWARM")
        self.inj_receiver.pack(side="left", padx=4)

        ttk.Label(row1, text="Intent:", style="Sub.TLabel").pack(side="left")
        self.inj_intent = ttk.Combobox(row1, values=[i[0] for i in INTENT_VOCAB], state="readonly", width=11)
        self.inj_intent.set("COT_STEP")
        self.inj_intent.pack(side="left", padx=4)

        row2 = ttk.Frame(inj_frame, style="Card.TFrame")
        row2.pack(fill="x", pady=4)
        self.inj_msg = tk.Entry(row2, bg="#1e293b", fg="#f8fafc", insertbackground="#00f0ff", font=("Consolas", 9), relief="flat")
        self.inj_msg.insert(0, "Synchronize 4-head temporal oracle across swarm.")
        self.inj_msg.pack(side="left", fill="x", expand=True, ipady=4, padx=(0, 6))

        ttk.Button(row2, text="⚡ TRANSMIT", command=self._handle_inject).pack(side="right")

        feed_frame = ttk.Frame(right_col, style="Card.TFrame", padding=8)
        feed_frame.pack(fill="both", expand=True)
        ttk.Label(feed_frame, text="NEURALESE v5 STREAM (WIRE + TRACE + 9-STAGE CoT + HDC-1024 + REM DREAMS)", style="Sub.TLabel").pack(anchor="w", pady=(0, 4))

        self.stream_box = self.scrolledtext.ScrolledText(
            feed_frame, bg="#070a12", fg="#e2e8f0", font=("Consolas", 9),
            relief="flat", padx=10, pady=8, wrap="word"
        )
        self.stream_box.pack(fill="both", expand=True)

        self.stream_box.tag_config("meta", foreground="#64748b")
        self.stream_box.tag_config("raw", foreground="#00f0ff")
        self.stream_box.tag_config("decoded", foreground="#e2e8f0")
        self.stream_box.tag_config("cot", foreground="#93c5fd")
        self.stream_box.tag_config("alert", foreground="#f59e0b", font=("Consolas", 9, "bold"))
        self.stream_box.tag_config("quar", foreground="#ef4444", font=("Consolas", 9, "bold"))
        self.stream_box.tag_config("udp", foreground="#34d399", font=("Consolas", 9, "bold"))
        self.stream_box.tag_config("consensus", foreground="#c084fc", font=("Consolas", 9, "bold"))
        self.stream_box.tag_config("retro", foreground="#e879f9", font=("Consolas", 9, "bold"))
        self.stream_box.tag_config("antimatter", foreground="#2dd4bf", font=("Consolas", 9, "bold"))
        self.stream_box.tag_config("dream", foreground="#facc15", font=("Consolas", 9, "bold"))
        self.stream_box.tag_config("system", foreground="#38bdf8", font=("Consolas", 9, "bold"))

    def _sync_node_widgets(self):
        nodes = self.bus.get_nodes_snapshot()
        node_ids = [n["id"] for n in nodes]

        cur_filter = self.selected_filter.get()
        cur_sender = self.inj_sender.get()
        cur_recv = self.inj_receiver.get()

        filter_vals = [
            "ALL", "RETRO_HEAL", "PHASE_CANC", "DREAM_REM", "LLM_BRIDGE",
            "EXTERNAL_UDP", "EXTERNAL_TCP", "CONSENSUS", "SYSTEM"
        ] + node_ids
        self.filter_cb["values"] = filter_vals
        if cur_filter not in filter_vals:
            self.selected_filter.set("ALL")

        self.inj_sender["values"] = node_ids
        if cur_sender not in node_ids and node_ids:
            self.inj_sender.set(node_ids[0])

        self.inj_receiver["values"] = node_ids
        if cur_recv not in node_ids and len(node_ids) > 1:
            self.inj_receiver.set(node_ids[1])

        for n in nodes:
            self.stream_box.tag_config(n["id"], foreground=n["color"], font=("Consolas", 9, "bold"))

        self._static_topo_dirty = True
        self._draw_static_topology(nodes)

    def _on_canvas_click(self, event):
        try:
            nodes = self.bus.get_nodes_snapshot()
            quar = self.bus.get_quarantined_snapshot()
            weights = self.bus.brain.get_edge_weights_snapshot()

            for node in nodes:
                dist = math.hypot(event.x - node["x"], event.y - node["y"])
                if dist <= 26:
                    nid = node["id"]
                    stats = self.bus.get_node_stats_snapshot(nid)
                    avg_e = (stats["entropy_sum"] / stats["sent"]) if stats["sent"] > 0 else 0.0
                    is_quar = nid in quar

                    out_weights = [
                        f"  -> {k.split('->')[1]}: {w:.2f}"
                        for k, w in sorted(weights.items(), key=lambda x: -x[1])
                        if k.startswith(f"{nid}->")
                    ][:4]
                    w_str = "\n".join(out_weights) if out_weights else "  (Baseline 1.00)"

                    msg = (
                        f"NODE: {nid}\n"
                        f"ROLE: {node['role']}\n"
                        f"STATUS: {'QUARANTINED' if is_quar else 'ACTIVE'}\n"
                        f"PACKETS: Sent {stats['sent']} | Recv {stats['recv']} | Avg Entropy {avg_e:.3f}\n"
                        f"CLONES SPAWNED BY RULE ENGINE: {self.bus.rule_engine.clones_spawned}\n\n"
                        f"Learned Outgoing Routing Weights:\n{w_str}\n\n"
                        f"Toggle Quarantine state for {nid}?"
                    )
                    if self.messagebox.askyesno(f"Node Inspector // {nid}", msg):
                        self.bus.toggle_node_quarantine(nid)
                    return
        except Exception as exc:
            print(f"[Canvas Click Warning] {exc}")

    def _draw_static_topology(self, nodes: Optional[List[dict]] = None):
        if nodes is None:
            nodes = self.bus.get_nodes_snapshot()

        quar = self.bus.get_quarantined_snapshot()
        weights = self.bus.brain.get_edge_weights_snapshot()
        self.canvas.delete("static")
        nodes_map = {n["id"]: n for n in nodes}

        for i in range(len(nodes)):
            for j in range(i + 1, len(nodes)):
                n1, n2 = nodes[i], nodes[j]
                w12 = weights.get(f"{n1['id']}->{n2['id']}", 1.0)
                w21 = weights.get(f"{n2['id']}->{n1['id']}", 1.0)
                avg_w = (w12 + w21) / 2.0
                line_w = 1 if avg_w < 1.15 else (2 if avg_w < 1.55 else 3)
                is_ext = n1.get("external") or n2.get("external")
                self.canvas.create_line(
                    n1["x"], n1["y"], n2["x"], n2["y"],
                    fill="#164e63" if is_ext else "#1e293b",
                    width=line_w, dash=(2, 4) if is_ext else (3, 3),
                    tags="static"
                )

        arc = self.bus.shadow_engine.get_forecast_arc()
        if arc and arc[0] in nodes_map and arc[1] in nodes_map and arc[0] != arc[1]:
            f_node = nodes_map[arc[0]]
            t_node = nodes_map[arc[1]]
            arc_col = "#f59e0b" if arc[2] >= self.bus.entropy_threshold else "#e879f9"
            self.canvas.create_line(
                f_node["x"], f_node["y"], t_node["x"], t_node["y"],
                fill=arc_col, width=2, dash=(6, 4), arrow=self.tk.LAST, tags="static"
            )

        self.canvas.create_rectangle(6, 134, 62, 168, fill="#064e3b", outline="#10b981", width=1, tags="static")
        self.canvas.create_text(34, 151, text=f"IO\n:{self.bus.bound_udp_port}", fill="#34d399", font=("Consolas", 7, "bold"), tags="static")

        for node in nodes:
            x, y, c = node["x"], node["y"], node["color"]
            is_quar = node["id"] in quar
            is_ext = node.get("external", False)

            outline_col = "#ef4444" if is_quar else c
            fill_col = "#450a0a" if is_quar else ("#082f49" if is_ext else "#0f172a")

            if is_ext:
                r = 21
                pts = []
                for k in range(6):
                    ang = math.radians(60 * k)
                    pts.extend([x + r * math.cos(ang), y + r * math.sin(ang)])
                self.canvas.create_polygon(pts, fill=fill_col, outline=outline_col, width=2, tags="static")
            else:
                self.canvas.create_oval(x - 20, y - 20, x + 20, y + 20, fill=fill_col, outline=outline_col, width=2, tags="static")

            label_txt = f"{node['id']} [QUAR]" if is_quar else node["id"]
            self.canvas.create_text(x, y - 28, text=label_txt, fill=outline_col, font=("Consolas", 8, "bold"), tags="static")
            self.canvas.create_text(x, y, text="LOCK" if is_quar else node["id"][:3], fill="#f8fafc", font=("Consolas", 8, "bold"), tags="static")

        self._static_topo_dirty = False

    def _animate_topology(self):
        try:
            self.canvas.delete("pulse")
            remaining = []
            for pulse in self.active_pulses[-MAX_ACTIVE_PULSES:]:
                pulse["progress"] += 0.16
                if pulse["progress"] <= 1.0:
                    x1, y1 = pulse["start"]
                    x2, y2 = pulse["end"]
                    t = pulse["progress"]
                    cx = x1 + (x2 - x1) * t
                    cy = y1 + (y2 - y1) * t
                    color = pulse["color"]
                    self.canvas.create_line(x1, y1, cx, cy, fill=color, width=2, tags="pulse")
                    self.canvas.create_oval(cx - 5, cy - 5, cx + 5, cy + 5, fill=color, outline="#ffffff", tags="pulse")
                    remaining.append(pulse)
            self.active_pulses = remaining
        except Exception as exc:
            print(f"[Animate Warning] {exc}")
        finally:
            self._schedule_anim()

    def _poll_bus(self):
        try:
            with self.bus._lock:
                needs_sync = self.bus.nodes_dirty
                if needs_sync:
                    self.bus.nodes_dirty = False
            if needs_sync:
                self._sync_node_widgets()

            processed = 0
            while not self.rx_queue.empty() and processed < 25:
                pkt: NeuralesePacket = self.rx_queue.get_nowait()
                self.packet_count += 1
                processed += 1
                if not self.bus.replay_mode:
                    self._visualize_packet(pkt, append_stream=True, trim_stream=True)

            if self._static_topo_dirty:
                self._draw_static_topology()

            q_count = len(self.bus.get_quarantined_snapshot())
            heals = self.bus.shadow_engine.get_interventions_count()
            dreams = self.bus.shadow_engine.get_dream_cycles_count()
            acc = self.bus.brain.accuracy_pct
            mode_str = "REPLAY" if self.bus.replay_mode else ("PAUSED" if self.bus.paused else "LIVE")
            self.stats_label.config(
                text=f"{mode_str} | UDP:{self.bus.bound_udp_port} TCP:{self.bus.bound_tcp_port} | ACC:{acc}% | HEALS:{heals} | DREAMS:{dreams} | PKTS:{self.packet_count} | QUAR:{q_count}",
                foreground="#ef4444" if q_count > 0 else ("#2dd4bf" if heals > 0 else "#10b981")
            )
        except Exception as exc:
            print(f"[Poll Bus Warning] {exc}")
        finally:
            self._schedule_poll()

    def _matches_filter(self, pkt: NeuralesePacket) -> bool:
        flt = self.selected_filter.get()
        if flt == "ALL":
            return True
        if flt in ("RETRO_HEAL", "PHASE_CANC", "DREAM_REM", "LLM_BRIDGE", "EXTERNAL_UDP", "EXTERNAL_TCP", "CONSENSUS", "SYSTEM"):
            return pkt.source_type == flt
        return flt in (pkt.sender, pkt.receiver)

    def _trim_stream_buffer(self):
        try:
            total_lines = int(self.stream_box.index("end-1c").split(".")[0])
            if total_lines > MAX_STREAM_LINES:
                excess = total_lines - MAX_STREAM_LINES
                self.stream_box.delete("1.0", f"{excess + 1}.0")
        except Exception:
            pass

    def _visualize_packet(self, pkt: NeuralesePacket, append_stream: bool = True,
                          animate: bool = True, trim_stream: bool = False):
        nodes_snapshot = self.bus.get_nodes_snapshot()
        nodes_map = {n["id"]: n for n in nodes_snapshot}
        self._static_topo_dirty = True

        s_node = nodes_map.get(pkt.sender)
        r_node = nodes_map.get(pkt.receiver)
        start_xy = (s_node["x"], s_node["y"]) if s_node else (34, 151)
        end_xy = (r_node["x"], r_node["y"]) if r_node else (300, 155)

        pulse_color = "#ef4444" if pkt.quarantined else (
            "#2dd4bf" if pkt.source_type == "PHASE_CANC" else (
                "#e879f9" if pkt.source_type == "RETRO_HEAL" else (
                    "#facc15" if pkt.source_type == "DREAM_REM" else (
                        "#34d399" if pkt.source_type in ("EXTERNAL_UDP", "EXTERNAL_TCP") else (s_node["color"] if s_node else "#00f0ff")
                    )
                )
            )
        )

        if animate:
            if pkt.source_type in ("EXTERNAL_UDP", "EXTERNAL_TCP") and s_node:
                self.active_pulses.append({
                    "start": (34, 151),
                    "end": start_xy,
                    "color": "#10b981",
                    "progress": 0.15
                })
            self.active_pulses.append({
                "start": start_xy,
                "end": end_xy,
                "color": pulse_color,
                "progress": 0.0
            })
            if len(self.active_pulses) > MAX_ACTIVE_PULSES:
                self.active_pulses = self.active_pulses[-MAX_ACTIVE_PULSES:]

        self._update_cognitive_inspector(pkt)

        if append_stream and self._matches_filter(pkt):
            self._append_packet_to_stream(pkt, nodes_map)
            if trim_stream:
                self._trim_stream_buffer()

    def _update_cognitive_inspector(self, pkt: NeuralesePacket):
        hw = self.bus.brain.get_head_weights_snapshot()
        vel, _ = self.bus.brain.get_entropy_kinematics()
        edge_w = self.bus.brain.get_edge_weight(pkt.sender, pkt.receiver)
        vec_preview = " ".join(f"{v:+.2f}" for v in pkt.latent_vec)
        lines = [
            f"PKT #{pkt.seq_id:05d} [{pkt.source_type}] {pkt.sender} ➔ {pkt.receiver} | W:{edge_w:.2f} | R:{pkt.shadow_risk:.2f} | dE:{vel:+.2f}",
            f"VEC: [{vec_preview}] | 3-Hop: {pkt.predicted_next or pkt.receiver}",
            f"4-HEAD [M2:{hw[0]:.2f} V:{hw[1]:.2f} H:{hw[2]:.2f} F:{hw[3]:.2f}] Hit:{self.bus.brain.accuracy_pct}%",
            "-" * 74,
        ]
        if pkt.cot_trace:
            lines.extend(pkt.cot_trace)
        else:
            lines.append(f"SHADOW HORIZON: {self.bus.shadow_engine.get_last_summary()}")
        self.tensor_text.delete("1.0", "end")
        self.tensor_text.insert("1.0", "\n".join(lines[:11]))

    def _append_packet_to_stream(self, pkt: NeuralesePacket, nodes_map: Optional[Dict[str, dict]] = None):
        if nodes_map is None:
            nodes_map = {n["id"]: n for n in self.bus.get_nodes_snapshot()}
        ts_str = time.strftime("%H:%M:%S", time.localtime(pkt.timestamp)) + f".{int((pkt.timestamp % 1) * 1000):03d}"
        self.stream_box.insert("end", f"[{ts_str}] ", "meta")

        badge_map = {
            "EXTERNAL_UDP": ("[UDP] ", "udp"),
            "EXTERNAL_TCP": ("[TCP] ", "udp"),
            "CONSENSUS": ("[CoT-VOTE] ", "consensus"),
            "SYSTEM": ("[MESH-REG] ", "system"),
            "RETRO_HEAL": ("[RETRO-HEAL] ", "retro"),
            "PHASE_CANC": ("[-V* MIRROR] ", "antimatter"),
            "DREAM_REM": ("[REM-DREAM] ", "dream"),
            "LLM_BRIDGE": ("[LLM-BRIDGE] ", "system"),
        }
        if pkt.source_type in badge_map:
            b_txt, b_tag = badge_map[pkt.source_type]
            self.stream_box.insert("end", b_txt, b_tag)

        sender_tag = pkt.sender if pkt.sender in nodes_map else "udp"
        recv_tag = pkt.receiver if pkt.receiver in nodes_map else "udp"
        self.stream_box.insert("end", f"{pkt.sender}", sender_tag)
        self.stream_box.insert("end", " ➔ ", "meta")
        self.stream_box.insert("end", f"{pkt.receiver} ", recv_tag)

        intent_tag = "quar" if pkt.quarantined or pkt.intent_code == "QUAR_LOCK" else (
            "antimatter" if pkt.intent_code == "PHASE_CANC" else (
                "dream" if pkt.intent_code == "DREAM_REM" else (
                    "retro" if pkt.intent_code == "PRE_HEAL" else (
                        "alert" if pkt.intent_code == "ANOM_ALT" else (
                            "system" if pkt.intent_code in ("NODE_REG", "LLM_BRIDGE") else "meta"
                        )
                    )
                )
            )
        )
        self.stream_box.insert("end", f"[{pkt.intent_code}] (E:{pkt.entropy:.2f} | R:{pkt.shadow_risk:.2f})\n", intent_tag)

        if self.show_raw_var.get():
            self.stream_box.insert("end", f"   WIRE : {pkt.raw_frame}\n", "raw")
        if self.show_decoded_var.get():
            self.stream_box.insert("end", f"   TRACE: {pkt.decoded_thought}\n", "quar" if pkt.quarantined else "decoded")
        if self.show_cot_var.get() and pkt.cot_trace:
            compact_cot = " | ".join(step.split(":", 1)[0].strip() for step in pkt.cot_trace)
            self.stream_box.insert("end", f"   CoT-9: {compact_cot} ➔ 3-Hop:{pkt.predicted_next}\n", "cot")
        self.stream_box.insert("end", "-" * 94 + "\n", "meta")
        self.stream_box.see("end")

    def _toggle_replay_mode(self):
        if not self.bus.replay_mode:
            self.replay_packets = self.recorder.load_all_packets()
            if not self.replay_packets:
                self.messagebox.showinfo("Flight Recorder", "No recorded packets in SQLite database yet.")
                return
            self.bus.replay_mode = True
            self.mode_btn.config(text="▶ LIVE MODE")
            self.prev_pkt_btn.config(state="normal")
            self.next_pkt_btn.config(state="normal")
            max_idx = max(1, len(self.replay_packets) - 1)
            self.replay_slider.config(state="normal", from_=0, to=max_idx)

            self.replay_index = len(self.replay_packets) - 1
            self.replay_slider.set(self.replay_index)
            self._render_replay_frame(self.replay_index)
        else:
            self.bus.replay_mode = False
            self.mode_btn.config(text="⏪ REPLAY DB")
            self.prev_pkt_btn.config(state="disabled")
            self.next_pkt_btn.config(state="disabled")
            self.replay_slider.config(state="disabled")
            self.replay_status.config(text="WAL DB + 4-HEAD BRAIN: SYNCED")
            self._clear_logs()

    def _on_replay_scrub(self, val):
        if not self.bus.replay_mode or not self.replay_packets:
            return
        idx = max(0, min(len(self.replay_packets) - 1, int(float(val))))
        if idx != self.replay_index:
            self.replay_index = idx
            self._render_replay_frame(idx)

    def _replay_prev(self):
        if self.bus.replay_mode and self.replay_index > 0:
            self.replay_index -= 1
            self.replay_slider.set(self.replay_index)
            self._render_replay_frame(self.replay_index)

    def _replay_next(self):
        if self.bus.replay_mode and self.replay_index < len(self.replay_packets) - 1:
            self.replay_index += 1
            self.replay_slider.set(self.replay_index)
            self._render_replay_frame(self.replay_index)

    def _render_replay_frame(self, idx: int):
        self._clear_logs()
        nodes_map = {n["id"]: n for n in self.bus.get_nodes_snapshot()}
        start_idx = max(0, idx - 12)
        for i in range(start_idx, idx + 1):
            pkt_i = self.replay_packets[i]
            if self._matches_filter(pkt_i):
                self._append_packet_to_stream(pkt_i, nodes_map)
        current_pkt = self.replay_packets[idx]
        self._visualize_packet(current_pkt, append_stream=False, animate=False, trim_stream=False)
        self.replay_status.config(text=f"REPLAY: {idx + 1}/{len(self.replay_packets)} (#{current_pkt.seq_id:05d})")

    def _export_flight_logs(self):
        packets = self.recorder.load_all_packets()
        if not packets:
            self.messagebox.showinfo("Export Logs", "No packets recorded yet.")
            return
        path = self.filedialog.asksaveasfilename(
            defaultextension=".jsonl",
            filetypes=[("JSON Lines", ".jsonl"), ("CSV Spreadsheet", ".csv")],
            title="Export Neuralese v5 Flight Recorder"
        )
        if not path:
            return
        try:
            if path.endswith(".csv"):
                with open(path, "w", newline="", encoding="utf-8") as f:
                    writer = csv.writer(f)
                    writer.writerow([
                        "seq_id", "timestamp", "sender", "receiver", "intent_code",
                        "confidence", "entropy", "shadow_risk", "predicted_next",
                        "source_type", "quarantined", "decoded_thought", "raw_frame"
                    ])
                    for p in packets:
                        writer.writerow([
                            p.seq_id, p.timestamp, p.sender, p.receiver, p.intent_code,
                            p.confidence, p.entropy, p.shadow_risk, p.predicted_next,
                            p.source_type, p.quarantined, p.decoded_thought, p.raw_frame
                        ])
            else:
                with open(path, "w", encoding="utf-8") as f:
                    for p in packets:
                        f.write(json.dumps({
                            "seq_id": p.seq_id,
                            "timestamp": p.timestamp,
                            "sender": p.sender,
                            "receiver": p.receiver,
                            "intent": p.intent_code,
                            "latent_vec": p.latent_vec,
                            "confidence": p.confidence,
                            "entropy": p.entropy,
                            "shadow_risk": p.shadow_risk,
                            "predicted_next": p.predicted_next,
                            "source_type": p.source_type,
                            "quarantined": p.quarantined,
                            "cot_trace": p.cot_trace,
                            "thought": p.decoded_thought,
                            "raw_frame": p.raw_frame,
                        }) + "\n")
            self.messagebox.showinfo("Export Complete", f"Exported {len(packets)} Neuralese v5 frames to:\n{path}")
        except Exception as e:
            self.messagebox.showerror("Export Failed", str(e))

    def _toggle_pause(self):
        self.bus.paused = not self.bus.paused
        self.pause_btn.config(text="▶ RESUME" if self.bus.paused else "⏸ PAUSE")

    def _toggle_auto_heal(self):
        self.bus.auto_heal_enabled = self.auto_heal_var.get()

    def _toggle_phase_cancel(self):
        self.bus.phase_cancel_enabled = self.phase_cancel_var.get()

    def _trigger_manual_dream(self):
        threading.Thread(target=self.bus.run_rem_dream_consolidation, args=("manual_btn",), daemon=True).start()

    def _clear_logs(self):
        self.stream_box.delete("1.0", "end")

    def _update_speed(self, val):
        self.bus.tick_rate_ms = int(float(val))

    def _update_entropy_cap(self, val):
        cap = round(float(val), 2)
        self.bus.entropy_threshold = cap
        self.ent_label.config(text=f"ENTROPY CAP: {cap:.2f}")

    def _release_all_quarantine(self):
        self.bus.release_quarantine()

    def _handle_inject(self):
        if self.bus.replay_mode:
            self.messagebox.showwarning("Replay Mode", "Exit Replay Mode before injecting live signals.")
            return
        sender = self.inj_sender.get()
        receiver = self.inj_receiver.get()
        intent = self.inj_intent.get()
        msg = self.inj_msg.get().strip()
        if msg:
            self.bus.inject_signal(sender, receiver, intent, msg, source_type="INJECTED")

    def _send_test_udp(self):
        test_agents = [
            ("OLLAMA-QWEN", "Local Qwen Coder LLM", "CORE-PLANNER", "COT_STEP",
             "Synthesized AST refactor plan; streaming latent vector to planner."),
            ("DEEPSEEK-R1", "Reasoning CoT Engine", "CRITIC-V2", "VRF_REQ",
             "Completed 14-step recursive proof; requesting formal verification."),
            ("VISION-VLM",  "Multimodal Screen Parser", "MEM-GRAPH", "SYN_CTX",
             "Encoded UI state bounding tensors into episodic graph."),
            ("CHAOS-BOT",   "High-Entropy Stress Agent", "EXEC-SWARM", "ANOM_ALT",
             "Injecting high-variance latent drift vector to test -V* & Auto-Heal."),
        ]
        agent_id, role, target, intent, thought = test_agents[self._test_agent_idx % len(test_agents)]
        self._test_agent_idx += 1
        vec = [round(random.uniform(-0.92, 0.92), 3) for _ in range(6)] if agent_id == "CHAOS-BOT" else [
            round(random.uniform(-0.65, 0.65), 3) for _ in range(6)
        ]

        sample_payload = {
            "sender": agent_id,
            "role": role,
            "receiver": target,
            "intent": intent,
            "thought": thought,
            "vec": vec
        }
        try:
            sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            sock.sendto(json.dumps(sample_payload).encode("utf-8"), (UDP_HOST, self.bus.bound_udp_port))
            sock.close()
        except Exception as e:
            self.messagebox.showerror("UDP Test Failed", str(e))

    def on_close(self):
        self.bus.stop()
        for aid in (self._poll_after_id, self._anim_after_id):
            if aid:
                try:
                    self.root.after_cancel(aid)
                except Exception:
                    pass
        self.recorder.stop()
        self.root.destroy()


def main():
    parser = argparse.ArgumentParser(description="Neuralese Live Bus v5.0")
    parser.add_argument("--headless", action="store_true", help="Run in background without Tkinter GUI")
    parser.add_argument("--ollama-url", default=OLLAMA_DEFAULT_URL, help="Ollama / OpenAI-compatible base URL")
    parser.add_argument("--ollama-model", default=OLLAMA_DEFAULT_MODEL, help="Default local LLM model name")
    args = parser.parse_args()

    try:
        if args.headless:
            run_headless_daemon(ollama_url=args.ollama_url, ollama_model=args.ollama_model)
        else:
            import tkinter as tk
            root = tk.Tk()
            app = NeuraleseBusGUI(root, ollama_url=args.ollama_url, ollama_model=args.ollama_model)
            root.protocol("WM_DELETE_WINDOW", app.on_close)
            root.mainloop()
    except Exception as exc:
        tb = write_crash_log(exc)
        print(tb)
        if not args.headless:
            show_fatal_error_dialog(
                "Neuralese Live Bus v5.0 Startup Error",
                f"{type(exc).__name__}: {exc}\n\nDetails written to {CRASH_LOG_FILE}"
            )


if __name__ == "__main__":
    main()