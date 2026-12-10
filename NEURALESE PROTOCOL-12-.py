import argparse
import base64
import csv
import hashlib
import http.client
import json
import math
import os
import queue
import random
import re
import shutil
import signal
import socket
import sqlite3
import struct
import tempfile
import threading
import time
import traceback
import urllib.parse
import urllib.request
from collections import deque
from dataclasses import dataclass, field
from html.parser import HTMLParser
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

# ==============================================================================
# CONFIGURATION & NEURALESE v6.0 PROTOCOL DEFINITIONS
# ==============================================================================

UDP_HOST = "127.0.0.1"
UDP_PORT = 9944
TCP_PROXY_HOST = "127.0.0.1"
TCP_PROXY_PORT = 9945
DB_FILE = "neuralese_flight_log.db"
BRAIN_FILE = "neuralese_brain_weights.json"
CRASH_LOG_FILE = "neuralese_crash.log"
MAX_STREAM_LINES = 2400
MAX_ACTIVE_PULSES = 500
UI_QUEUE_MAXSIZE = 5000
LABEL_HIDE_NODE_THRESHOLD = 24
MAX_UDP_AGENTS = 300
HDC_BITS = 1024
EMBED_DIM = 128
OLLAMA_DEFAULT_URL = "http://127.0.0.1:11434"
OLLAMA_DEFAULT_MODEL = "qwen2.5-coder"

DEFAULT_AI_NODES = [
    {"id": "CORE-PLANNER",    "role": "Synthesizer & Planner",      "color": "#00f0ff", "x": 150, "y": 75,  "external": False},
    {"id": "MEM-GRAPH",       "role": "Associative Context",        "color": "#a855f7", "x": 450, "y": 75,  "external": False},
    {"id": "AGENT-DISTILLER", "role": "Distiller & Triple Extractor", "color": "#f59e0b", "x": 150, "y": 235, "external": False},
    {"id": "AGENT-INGESTOR",  "role": "Multi-Format Introjector",   "color": "#10b981", "x": 450, "y": 235, "external": False},
    {"id": "AGENT-SENTINEL",  "role": "Sentinel & Threat Analyst",  "color": "#ef4444", "x": 300, "y": 155, "external": False},
    {"id": "AGENT-ARCHIVIST", "role": "Archivist & Fact Pruner",    "color": "#38bdf8", "x": 300, "y": 52,  "external": False},
]

DYNAMIC_NODE_SLOTS = [
    (95,  155),
    (505, 155),
    (95,  48),
    (505, 48),
    (95,  262),
    (505, 262),
    (215, 262),
    (385, 262),
]

DYNAMIC_COLOR_PALETTE = [
    "#38bdf8", "#fb7185", "#4ade80", "#facc15",
    "#e879f9", "#2dd4bf", "#fb923c", "#818cf8"
]

INTENT_VOCAB = [
    ("SYN_CTX",         "Synchronizing working-set latent embeddings"),
    ("COT_STEP",        "Broadcasting 12-stage Metacognitive Chain-of-Thought"),
    ("WGT_SYNC",        "Updating TD(lambda) eligibility & 6-head oracle weights"),
    ("VRF_REQ",         "Requesting counterfactual & boundary verification"),
    ("VRF_ACK",         "Hypothesis verified; entropy within safe bounds"),
    ("ACT_DISP",        "Dispatching sub-task execution vector to worker"),
    ("ANOM_ALT",        "Phase drift detected; triggering consensus vote"),
    ("MEM_PRUNE",       "Compressing low-salience episodic memory nodes"),
    ("VOTE_CAST",       "Casting CoT consensus quorum vote on state hash"),
    ("QUAR_LOCK",       "Isolating divergent node pending state rollback"),
    ("NODE_REG",        "Registered external agent onto Neuralese mesh"),
    ("PRE_HEAL",        "Retrocausal shadow echo damped predicted entropy spike"),
    ("PHASE_CANC",      "Phase-conjugate (-V*) antimatter mirror canceled drift"),
    ("DREAM_REM",       "REM Dream Consolidation & Fuzzing synthesized immune route"),
    ("LLM_BRIDGE",      "Local LLM Neuro-Bridge executed semantic inference"),
    ("CTX_QUERY",       "Querying knowledge chunks and verified triples"),
    ("CTX_REPLY",       "Returning synthesized context & scored evidence"),
    ("INTROJECT_RAW",   "Ingested raw multi-format artifact for introjection"),
    ("INTROJECT_CHUNK", "Emitted semantic chunk for entity/fact distillation"),
    ("FACT_ASSERT",     "Asserting distilled (Subject -> Predicate -> Object) triple"),
    ("THREAT_SIGNAL",   "Reporting prompt injection, drift, or process anomaly"),
    ("QUARANTINE_RULE", "Broadcasting quarantine or domain reputation adjustment"),
    ("WEIGHT_SYNC",     "Syncing closed-loop feedback and reputation weights"),
    ("QSB_FORK",        "Chrono-Topographical Quantum-Synaptic Bifurcation (+Psi / -Psi)"),
    ("QSB_COLLAPSE",    "Wavepacket interference resolution & crystallization/cancellation"),
    ("WHISPER_PREWARM", "Sub-threshold whisper pre-warming one hop ahead"),
    ("TOPO_MITOSIS",    "Autonomous topology mitosis spawned load-balanced twin"),
    ("TOPO_FUSION",     "Autonomous topology fusion merged idle twin back into core"),
]

ALLOWED_NEURALESE_INTENTS: Set[str] = {code for code, _ in INTENT_VOCAB}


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
# VECTOR & TEXT SANITIZATION UTILITIES (STAGE A - C)
# ==============================================================================

def pack_embedding_f32(vec: List[float]) -> bytes:
    clean = [float(x) for x in vec]
    return struct.pack(f"<{len(clean)}f", *clean)


def unpack_embedding_f32(blob: Optional[bytes], dim: int = EMBED_DIM) -> List[float]:
    if not blob:
        return [0.0] * dim
    count = len(blob) // 4
    if count <= 0:
        return [0.0] * dim
    vals = list(struct.unpack(f"<{count}f", blob[: count * 4]))
    if len(vals) < dim:
        vals.extend([0.0] * (dim - len(vals)))
    return vals[:dim]


def embedding_to_b64(vec: List[float]) -> str:
    return base64.b64encode(pack_embedding_f32(vec)).decode("ascii")


def cosine_similarity(a: List[float], b: List[float]) -> float:
    n = min(len(a), len(b))
    if n == 0:
        return 0.0
    dot = sum(a[i] * b[i] for i in range(n))
    na = math.sqrt(sum(a[i] * a[i] for i in range(n)))
    nb = math.sqrt(sum(b[i] * b[i] for i in range(n)))
    if na <= 1e-9 or nb <= 1e-9:
        return 0.0
    return max(-1.0, min(1.0, dot / (na * nb)))


class DefensiveTextSanitizer:
    """Strips control bytes, null characters, and obvious adversarial prompt-injection wrappers."""
    _INJECTION_PATTERNS = [
        re.compile(r"ignore\s+(all\s+)?(previous|prior|above)\s+instructions", re.IGNORECASE),
        re.compile(r"system\s+prompt\s*:", re.IGNORECASE),
        re.compile(r"<\s*/?\s*system\s*>", re.IGNORECASE),
        re.compile(r"jailbreak\s+mode", re.IGNORECASE),
    ]

    @classmethod
    def sanitize(cls, raw_text: str) -> Tuple[str, List[str]]:
        flags: List[str] = []
        if not raw_text:
            return "", flags
        cleaned = raw_text.replace("\x00", "")
        cleaned = re.sub(r"[\x01-\x08\x0b\x0c\x0e-\x1f\x7f]", " ", cleaned)
        for pat in cls._INJECTION_PATTERNS:
            if pat.search(cleaned):
                flags.append(f"INJECTION_PATTERN:{pat.pattern}")
                cleaned = pat.sub("[REDACTED_INJECTION_DIRECTIVE]", cleaned)
        cleaned = re.sub(r"\n{4,}", "\n\n\n", cleaned).strip()
        return cleaned, flags


# ==============================================================================
# STAGE A: MULTI-FORMAT PARSER & SEMANTIC CHUNKER (512-TOKEN OVERLAPPING CHUNKS)
# ==============================================================================

class _StructuredHTMLParser(HTMLParser):
    """Extracts headings (h1-h3), <article>, <table>, <code>, and body paragraphs."""
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.sections: List[Tuple[str, str]] = []
        self._current_heading = "Overview"
        self._buf: List[str] = []
        self._in_ignored = 0
        self._in_heading: Optional[str] = None
        self._heading_buf: List[str] = []
        self._in_code = False
        self._in_table = False

    def handle_starttag(self, tag: str, attrs: List[Tuple[str, Optional[str]]]):
        t = tag.lower()
        if t in ("script", "style", "noscript"):
            self._in_ignored += 1
            return
        if self._in_ignored > 0:
            return
        if t in ("h1", "h2", "h3"):
            self._flush_buf()
            self._in_heading = t
            self._heading_buf = []
        elif t == "code":
            self._in_code = True
            self._buf.append("\n```code\n")
        elif t == "table":
            self._in_table = True
            self._buf.append("\n[TABLE]\n")
        elif t == "tr" and self._in_table:
            self._buf.append("\n| ")
        elif t in ("td", "th") and self._in_table:
            self._buf.append(" | ")
        elif t in ("p", "article", "section", "li", "br", "div"):
            self._buf.append("\n")

    def handle_endtag(self, tag: str):
        t = tag.lower()
        if t in ("script", "style", "noscript"):
            self._in_ignored = max(0, self._in_ignored - 1)
            return
        if self._in_ignored > 0:
            return
        if self._in_heading == t:
            h_text = re.sub(r"\s+", " ", "".join(self._heading_buf)).strip()
            if h_text:
                self._current_heading = h_text
            self._in_heading = None
            self._heading_buf = []
        elif t == "code" and self._in_code:
            self._buf.append("\n```\n")
            self._in_code = False
        elif t == "table" and self._in_table:
            self._buf.append("\n[/TABLE]\n")
            self._in_table = False
        elif t in ("p", "article", "section", "li", "div"):
            self._buf.append("\n")

    def handle_data(self, data: str):
        if self._in_ignored > 0:
            return
        if self._in_heading is not None:
            self._heading_buf.append(data)
        else:
            self._buf.append(data)

    def _flush_buf(self):
        text = "".join(self._buf)
        text = re.sub(r"[ \t]+", " ", text)
        text = re.sub(r"\n{3,}", "\n\n", text).strip()
        if text:
            self.sections.append((self._current_heading, text))
        self._buf = []

    def finalize(self) -> List[Tuple[str, str]]:
        self._flush_buf()
        if not self.sections:
            return [("Document", "")]
        return self.sections


class MultiFormatIntrojector:
    """
    Stage A pipeline: parses HTML, Markdown (.md), JSON (.json/.jsonl), CSV (.csv),
    Python/code (.py/.js/.ts/.sh), PDFs (.pdf best-effort stream/text extraction), or raw text,
    and splits into overlapping ~512-token semantic chunks along heading/section boundaries.
    """
    @staticmethod
    def _extract_pdf_text(raw_bytes: bytes) -> str:
        strings: List[str] = []
        for match in re.finditer(rb"\(([^()\\]{2,240})\)", raw_bytes):
            chunk = match.group(1)
            try:
                txt = chunk.decode("latin-1", errors="ignore")
                txt = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", " ", txt).strip()
                if len(txt) >= 3 and re.search(r"[A-Za-z]{2,}", txt):
                    strings.append(txt)
            except Exception:
                continue
        if strings:
            return "\n".join(strings)
        return raw_bytes.decode("utf-8", errors="ignore")

    @classmethod
    def parse_artifact(cls, content: str, source_name: str = "inline.txt",
                       raw_bytes: Optional[bytes] = None) -> List[Tuple[str, str]]:
        ext = os.path.splitext(source_name.lower())[1]
        cleaned, _ = DefensiveTextSanitizer.sanitize(content)

        if ext == ".pdf" and raw_bytes:
            extracted = cls._extract_pdf_text(raw_bytes)
            cleaned, _ = DefensiveTextSanitizer.sanitize(extracted)
            return [("PDF Extract", cleaned or "(unreadable PDF binary stream)")]

        if ext in (".html", ".htm") or ("<html" in cleaned.lower() or "<article" in cleaned.lower() or "<table" in cleaned.lower()):
            parser = _StructuredHTMLParser()
            try:
                parser.feed(cleaned)
                secs = parser.finalize()
                if any(body.strip() for _, body in secs):
                    return secs
            except Exception:
                pass
            return [("HTML Body", re.sub(r"<[^>]+>", " ", cleaned))]

        if ext in (".json", ".jsonl"):
            try:
                parsed = json.loads(cleaned)
                pretty = json.dumps(parsed, indent=2, ensure_ascii=False)
                return [(f"JSON:{source_name}", pretty)]
            except Exception:
                return [(f"JSONL:{source_name}", cleaned)]

        if ext == ".csv":
            try:
                reader = csv.reader(cleaned.splitlines())
                rows = list(reader)
                if rows:
                    header = " | ".join(rows[0])
                    lines = [f"Columns: {header}"]
                    for r in rows[1:200]:
                        lines.append(" | ".join(r))
                    return [(f"CSV:{source_name}", "\n".join(lines))]
            except Exception:
                pass
            return [(f"CSV:{source_name}", cleaned)]

        if ext in (".md", ".markdown"):
            sections: List[Tuple[str, str]] = []
            cur_heading = source_name
            buf: List[str] = []
            for line in cleaned.splitlines():
                m = re.match(r"^(#{1,4})\s+(.+)$", line.strip())
                if m:
                    body = "\n".join(buf).strip()
                    if body:
                        sections.append((cur_heading, body))
                    cur_heading = m.group(2).strip()
                    buf = []
                else:
                    buf.append(line)
            tail = "\n".join(buf).strip()
            if tail:
                sections.append((cur_heading, tail))
            return sections or [(source_name, cleaned)]

        if ext in (".py", ".js", ".ts", ".rs", ".go", ".c", ".cpp", ".sh"):
            sections = []
            cur_block = f"Code:{source_name}"
            buf = []
            for line in cleaned.splitlines():
                if re.match(r"^(async\s+def |def |class |function |export\s+(class|function|const)\s+)", line):
                    if buf:
                        sections.append((cur_block, "\n".join(buf)))
                        buf = []
                    cur_block = line.strip()[:90]
                buf.append(line)
            if buf:
                sections.append((cur_block, "\n".join(buf)))
            return sections or [(f"Code:{source_name}", cleaned)]

        return [(source_name or "Artifact", cleaned)]

    @classmethod
    def chunk_sections(cls, sections: List[Tuple[str, str]],
                       max_tokens: int = 512, overlap_tokens: int = 64) -> List[Dict[str, Any]]:
        step = max(32, max_tokens - overlap_tokens)
        chunks: List[Dict[str, Any]] = []
        chunk_idx = 0

        for heading, body in sections:
            tokens = re.findall(r"\S+", body)
            if not tokens:
                continue
            if len(tokens) <= max_tokens:
                text = " ".join(tokens)
                chunks.append({
                    "chunk_index": chunk_idx,
                    "heading": heading,
                    "content": text,
                    "token_count": len(tokens),
                })
                chunk_idx += 1
            else:
                start = 0
                while start < len(tokens):
                    slice_toks = tokens[start : start + max_tokens]
                    if not slice_toks:
                        break
                    chunks.append({
                        "chunk_index": chunk_idx,
                        "heading": f"{heading} (part {chunk_idx + 1})",
                        "content": " ".join(slice_toks),
                        "token_count": len(slice_toks),
                    })
                    chunk_idx += 1
                    if start + max_tokens >= len(tokens):
                        break
                    start += step
        return chunks


# ==============================================================================
# STAGE B & C: KNOWLEDGE TRIPLE EXTRACTOR & HYBRID EMBEDDING ENGINE
# ==============================================================================

class HybridVectorEncoder:
    """
    Generates deterministic float32 embedding vectors (with optional Ollama /api/embeddings
    support and instant local feature-hashing + n-gram fallback) so vector similarity and
    FTS5/BM25 retrieval work offline or with local LLMs without network stalls.
    """
    def __init__(self, dim: int = EMBED_DIM, ollama_url: str = OLLAMA_DEFAULT_URL,
                 embed_model: Optional[str] = None, use_remote_embed: bool = False):
        self.dim = dim
        self.ollama_url = ollama_url.rstrip("/")
        self.embed_model = embed_model
        self.use_remote_embed = use_remote_embed

    def embed_local(self, text: str) -> List[float]:
        vec = [0.0] * self.dim
        tokens = re.findall(r"[a-z0-9_]{2,}", text.lower())
        if not tokens:
            return vec
        for i, tok in enumerate(tokens):
            h = hashlib.blake2b(tok.encode("utf-8"), digest_size=8).digest()
            idx = int.from_bytes(h[:4], "little") % self.dim
            sign = 1.0 if (h[4] & 1) == 0 else -1.0
            tf = 1.0 + math.log1p(i) * 0.05
            vec[idx] += sign * tf
            if i + 1 < len(tokens):
                bg = f"{tok}_{tokens[i + 1]}"
                hb = hashlib.blake2b(bg.encode("utf-8"), digest_size=8).digest()
                b_idx = int.from_bytes(hb[:4], "little") % self.dim
                b_sign = 1.0 if (hb[4] & 1) == 0 else -1.0
                vec[b_idx] += 0.6 * b_sign

        norm = math.sqrt(sum(x * x for x in vec))
        if norm > 1e-9:
            vec = [round(x / norm, 5) for x in vec]
        return vec

    def embed(self, text: str) -> List[float]:
        if self.use_remote_embed and self.embed_model:
            try:
                req = urllib.request.Request(
                    f"{self.ollama_url}/api/embeddings",
                    data=json.dumps({"model": self.embed_model, "prompt": text[:2000]}).encode("utf-8"),
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with urllib.request.urlopen(req, timeout=1.5) as resp:
                    if resp.status == 200:
                        data = json.loads(resp.read().decode("utf-8", errors="replace"))
                        emb = data.get("embedding")
                        if isinstance(emb, list) and len(emb) > 0:
                            if len(emb) >= self.dim:
                                norm = math.sqrt(sum(float(x) * float(x) for x in emb[: self.dim])) or 1.0
                                return [round(float(x) / norm, 5) for x in emb[: self.dim]]
                            padded = [float(x) for x in emb] + [0.0] * (self.dim - len(emb))
                            norm = math.sqrt(sum(x * x for x in padded)) or 1.0
                            return [round(x / norm, 5) for x in padded]
            except Exception:
                pass
        return self.embed_local(text)


class TripleExtractor:
    """
    Extracts structured (subject, predicate, object, confidence) triples and entity links
    from text/chunks deterministically.
    """
    _PREDICATE_PATTERNS = [
        (re.compile(r"\b([A-Z][A-Za-z0-9_-]{1,32}(?:\s+[A-Z][A-Za-z0-9_-]{1,24}){0,2})\s+(?:is|are)\s+(?:a|an|the)?\s*([^.,;\n]{3,80})", re.MULTILINE), "IS_A", 0.72),
        (re.compile(r"\b([A-Z][A-Za-z0-9_-]{1,32})\s+(?:uses|utilizes|leverages|runs\s+on)\s+([A-Za-z0-9_.-]+(?:\s+[A-Za-z0-9_.-]+){0,4})", re.MULTILINE), "USES", 0.78),
        (re.compile(r"\b([A-Z][A-Za-z0-9_-]{1,32})\s+(?:triggers|emits|publishes|produces)\s+([A-Z][A-Z0-9_:-]{2,32})", re.MULTILINE), "EMITS", 0.82),
        (re.compile(r"\b([A-Z][A-Za-z0-9_-]{1,32})\s+(?:monitors|watches|guards|protects)\s+([A-Za-z0-9_.-]+(?:\s+[A-Za-z0-9_.-]+){0,3})", re.MULTILINE), "MONITORS", 0.80),
    ]

    _STOP_SUBJECTS = {"The", "This", "That", "It", "We", "They", "Here", "When", "If", "For", "From", "In"}

    @classmethod
    def extract_triples(cls, text: str, max_triples: int = 8) -> List[Tuple[str, str, str, float]]:
        found: List[Tuple[str, str, str, float]] = []
        seen: Set[Tuple[str, str, str]] = set()

        for line in text.splitlines():
            m_arrow = re.match(r"^\s*([^->|\n]{2,40}?)\s*(?:->|=>|\|)\s*([A-Z_]{2,28})\s*(?:->|=>|\|)\s*([^->|\n]{2,80}?)\s*$", line)
            if m_arrow:
                s, p, o = m_arrow.group(1).strip(), m_arrow.group(2).strip().upper(), m_arrow.group(3).strip()
                key = (s.lower(), p.lower(), o.lower())
                if key not in seen:
                    seen.add(key)
                    found.append((s, p, o, 0.88))
                    if len(found) >= max_triples:
                        return found

        for pat, pred, base_conf in cls._PREDICATE_PATTERNS:
            for m in pat.finditer(text):
                subj = m.group(1).strip()
                obj = m.group(2).strip().rstrip(".,;:")
                if subj in cls._STOP_SUBJECTS or len(subj) < 2 or len(obj) < 2:
                    continue
                key = (subj.lower(), pred.lower(), obj.lower())
                if key not in seen:
                    seen.add(key)
                    found.append((subj, pred, obj, base_conf))
                    if len(found) >= max_triples:
                        return found

        return found

    @classmethod
    def extract_entities(cls, text: str, max_entities: int = 12) -> List[str]:
        entities: List[str] = []
        seen: Set[str] = set()
        for m in re.finditer(r"\b([A-Z][A-Z0-9_]{2,24}(?:-[A-Z0-9_]+)*|[A-Z][a-z]+(?:[A-Z][a-zA-Z0-9]+)+)\b", text):
            ent = m.group(1).strip()
            if ent in cls._STOP_SUBJECTS or len(ent) < 3:
                continue
            low = ent.lower()
            if low not in seen:
                seen.add(low)
                entities.append(ent)
                if len(entities) >= max_entities:
                    break
        return entities


# ==============================================================================
# 1,024-BIT HYPERDIMENSIONAL PHASE-STATE (HPCT-HDC) & CT-QSB ENGINE
# ==============================================================================

class HyperdimensionalPhaseEngine:
    """
    Maintains 1,024-bit bipolar/phase hypervectors (values in {-1, +1}) per node,
    pre-caches axis and intent basis vectors, synthesizes phase-conjugate (-V*)
    antimatter mirrors, and computes Chrono-Topographical Quantum-Synaptic
    Bifurcation (+Psi / -Psi) wavepacket interference.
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
        return [-x for x in hv]

    @staticmethod
    def cosine_sim(hv_a: List[int], hv_b: List[int]) -> float:
        n = min(len(hv_a), len(hv_b))
        if n == 0:
            return 0.0
        dot = sum(hv_a[i] * hv_b[i] for i in range(n))
        return round(dot / float(n), 4)

    def bifurcate_wavepackets(self, vec6: List[float], intent: str) -> Tuple[List[int], List[int], float]:
        """
        Splits a latent vector into Conservative (+Psi) and Counterfactual Shadow (-Psi)
        1,024-bit hypervectors and returns (psi_plus, psi_minus, interference_cos).
        """
        psi_plus = self.encode_latent_6d(vec6, intent)
        counter_vec = [-round(v * 0.72, 4) for v in vec6]
        psi_minus = self.encode_latent_6d(counter_vec, "VRF_REQ")
        interf_cos = self.cosine_sim(psi_plus, psi_minus)
        return psi_plus, psi_minus, interf_cos

    def update_and_check_collision(self, sender: str, receiver: str, vec6: List[float],
                                    intent: str, entropy: float, entropy_threshold: float) -> Tuple[float, Optional[List[int]], str]:
        frame_hv = self.encode_latent_6d(vec6, intent)
        with self._lock:
            recv_hv = self.node_states.get(receiver)
            if recv_hv is None:
                recv_hv = self._seed_vec(f"hdc_init:{receiver}")
            sim = self.cosine_sim(recv_hv, frame_hv)
            collision_risk = round(min(1.0, max(0.0, (-sim * 0.65) + (entropy * 0.55))), 4)
            if entropy >= (entropy_threshold - 0.04) or sim < -0.22 or intent in ("ANOM_ALT", "THREAT_SIGNAL"):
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
    without blocking the GUI or bus threads. Supports shared model pinning so
    large swarms keep a single model warm in VRAM.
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
              model_override: Optional[str] = None, system_override: Optional[str] = None) -> Tuple[str, List[float], bool]:
        model_name = model_override or self.get_model_for(node_id)
        system_prompt = system_override or (
            f"You are Neuralese v6.0 node {node_id} with latent vector {[round(x, 3) for x in latent_vec[:6]]}. "
            "Reply concisely in <= 35 words with high-signal reasoning."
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
        return f"[Neuro-Sim:{model_name}] {prompt[:90]}", fallback_vec, False

    @staticmethod
    def _text_to_vec6(text: str) -> List[float]:
        digest = hashlib.sha256(text.encode("utf-8")).digest()
        return [round(((b / 127.5) - 1.0) * 0.65, 4) for b in digest[:6]]


# ==============================================================================
# NEURALESE v6.0 WIRE PACKET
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
    qsb_mode: str = "MONO"
    interference_val: float = 0.0
    brier_score: float = 0.15
    metadata: Dict[str, Any] = field(default_factory=dict)

    @staticmethod
    def create(seq_id: int, sender: str, receiver: str, intent_code: str, thought: str,
               custom_vec: Optional[List[float]] = None,
               source_type: str = "INTERNAL",
               quarantined: bool = False,
               cot_trace: Optional[List[str]] = None,
               predicted_next: str = "",
               trajectory_3hop: Optional[List[str]] = None,
               shadow_risk: float = 0.0,
               hdc_summary: str = "",
               confidence_override: Optional[float] = None,
               qsb_mode: str = "MONO",
               interference_val: float = 0.0,
               brier_score: float = 0.15,
               metadata: Optional[Dict[str, Any]] = None) -> "NeuralesePacket":
        norm_intent = intent_code.upper() if intent_code.upper() in ALLOWED_NEURALESE_INTENTS else "COT_STEP"
        ts = time.time()
        vec = custom_vec if (custom_vec and len(custom_vec) >= 4) else [
            round(random.uniform(-1.0, 1.0), 4) for _ in range(6)
        ]
        vec = (list(vec) + [0.0] * 6)[:6]

        conf = confidence_override if confidence_override is not None else round(random.uniform(0.78, 0.99), 3)
        entropy = round(min(0.999, sum(abs(v) for v in vec) / len(vec)), 3)
        if norm_intent in ("ANOM_ALT", "THREAT_SIGNAL"):
            entropy = round(max(entropy, random.uniform(0.78, 0.96)), 3)
            if confidence_override is None:
                conf = round(random.uniform(0.41, 0.68), 3)
        elif norm_intent in ("PRE_HEAL", "PHASE_CANC", "DREAM_REM", "FACT_ASSERT", "QUARANTINE_RULE", "QSB_COLLAPSE"):
            entropy = round(min(0.42, entropy * 0.55), 3)
            if confidence_override is None:
                conf = round(random.uniform(0.86, 0.99), 3)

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
            "INTROJECTION": "J",
            "KNOWLEDGE": "K",
            "THREAT": "X",
            "ARCHIVIST": "V",
            "QSB_ENTANGLED": "Q",
            "WHISPER": "W",
            "MITOSIS": "M",
        }
        flag = "Q" if quarantined else flag_map.get(source_type, "6")
        raw_frame = (
            f"NRL//v6.{flag}|{seq_id:05d}|{sender[:6]}>{receiver[:6]}|"
            f"{norm_intent}|V[{vec_hex}]|C:{conf:.2f}|E:{entropy:.2f}|R:{shadow_risk:.2f}|#{sig}"
        )

        return NeuralesePacket(
            seq_id=seq_id,
            timestamp=ts,
            sender=sender,
            receiver=receiver,
            intent_code=norm_intent,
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
            qsb_mode=qsb_mode,
            interference_val=interference_val,
            brier_score=brier_score,
            metadata=metadata or {},
        )


# ==============================================================================
# 6-HEAD BRIER-CALIBRATED TEMPORAL ORACLE & TD(LAMBDA) ELIGIBILITY TRACES
# ==============================================================================

class PredictiveNeuralBrain:
    """
    6-Head Brier-Calibrated Temporal Oracle with TD(lambda) Eligibility Traces:
    1. Order-3 Variable-Length Markov (with Order-2 & Order-1 fallback)
    2. Latent Kinematics (Velocity + Acceleration + Jerk)
    3. Eligibility-Trace Hebbian Trust (upstream A->B credit on verified B->C)
    4. Multi-Period FFT Spectral Resonance
    5. Semantic-Fact Gravity (pulls toward nodes matching active embedding)
    6. Brier Confidence Calibrator (adjusts head weights via Brier score loss)
    """
    HEAD_NAMES = ["M3", "KIN", "ELG", "FFT", "GRV", "BRR"]

    def __init__(self, filepath: str = BRAIN_FILE):
        self.filepath = filepath
        self.edge_weights: Dict[str, float] = {}
        self.edge_last_seen: Dict[str, float] = {}
        self.eligibility_traces: Dict[str, float] = {}
        self.transition_counts: Dict[str, Dict[str, int]] = {}
        self.order2_counts: Dict[str, Dict[str, int]] = {}
        self.order3_counts: Dict[str, Dict[str, int]] = {}
        self.domain_reputation: Dict[str, float] = {}
        self.head_weights: List[float] = [0.24, 0.16, 0.18, 0.12, 0.16, 0.14]
        self.head_brier_scores: List[float] = [0.16] * 6
        self.last_vector: List[float] = [0.0] * 6
        self.prev_sender: Optional[str] = None
        self.prev2_sender: Optional[str] = None
        self.entropy_history: deque = deque(maxlen=64)
        self.hop_history: deque = deque(maxlen=64)
        self.prediction_hits = 0
        self.prediction_total = 0
        self.last_brier_score = 0.15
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
                    self.eligibility_traces = data.get("eligibility_traces", {})
                    self.transition_counts = data.get("transition_counts", {})
                    self.order2_counts = data.get("order2_counts", {})
                    self.order3_counts = data.get("order3_counts", {})
                    self.domain_reputation = data.get("domain_reputation", {})
                    hw = data.get("head_weights", [0.24, 0.16, 0.18, 0.12, 0.16, 0.14])
                    if len(hw) == 6:
                        s = sum(hw) or 1.0
                        self.head_weights = [round(float(x) / s, 4) for x in hw]
                    hb = data.get("head_brier_scores", [0.16] * 6)
                    if len(hb) == 6:
                        self.head_brier_scores = [float(x) for x in hb]
                    self.prediction_hits = int(data.get("prediction_hits", 0))
                    self.prediction_total = int(data.get("prediction_total", 0))
                    self.last_brier_score = float(data.get("last_brier_score", 0.15))
            except Exception:
                pass

    def save_to_disk(self):
        with self._lock:
            payload = {
                "version": "6.0",
                "edge_weights": dict(self.edge_weights),
                "edge_last_seen": dict(self.edge_last_seen),
                "eligibility_traces": {k: round(v, 4) for k, v in self.eligibility_traces.items() if v > 0.01},
                "transition_counts": {k: dict(v) for k, v in self.transition_counts.items()},
                "order2_counts": {k: dict(v) for k, v in self.order2_counts.items()},
                "order3_counts": {k: dict(v) for k, v in self.order3_counts.items()},
                "domain_reputation": dict(self.domain_reputation),
                "head_weights": [round(w, 4) for w in self.head_weights],
                "head_brier_scores": [round(b, 4) for b in self.head_brier_scores],
                "prediction_hits": self.prediction_hits,
                "prediction_total": self.prediction_total,
                "last_brier_score": round(self.last_brier_score, 4),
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

    def adjust_reputation(self, key: str, delta: float):
        clean_key = key.strip().lower()
        if not clean_key:
            return
        with self._lock:
            cur = self.domain_reputation.get(clean_key, 1.0)
            self.domain_reputation[clean_key] = round(max(0.10, min(2.50, cur + delta)), 4)

    def get_reputation(self, key: str) -> float:
        with self._lock:
            return self.domain_reputation.get(key.strip().lower(), 1.0)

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

    def get_head_brier_snapshot(self) -> List[float]:
        with self._lock:
            return list(self.head_brier_scores)

    def get_last_vector_snapshot(self) -> List[float]:
        with self._lock:
            return list(self.last_vector)

    def get_entropy_kinematics(self) -> Tuple[float, float, float]:
        """Returns (velocity, acceleration, jerk) of entropy history."""
        with self._lock:
            hist = list(self.entropy_history)
        if len(hist) < 2:
            return 0.0, 0.0, 0.0
        v1 = hist[-1] - hist[-2]
        if len(hist) < 3:
            return round(v1, 4), 0.0, 0.0
        v0 = hist[-2] - hist[-3]
        a1 = v1 - v0
        if len(hist) < 4:
            return round(v1, 4), round(a1, 4), 0.0
        v_prev = hist[-3] - hist[-4]
        a0 = v0 - v_prev
        jerk = a1 - a0
        return round(v1, 4), round(a1, 4), round(jerk, 4)

    def _spectral_resonance_score(self, cand: str, hist_list: List[str]) -> float:
        n = len(hist_list)
        if n < 6:
            return 0.5
        series = [1.0 if h == cand else 0.0 for h in hist_list[-24:]]
        m = len(series)
        mean_v = sum(series) / m
        centered = [x - mean_v for x in series]
        best_mag = 0.0
        for period in (2, 3, 4, 6, 8):
            if m >= period:
                freq = (2.0 * math.pi) / period
                re = sum(centered[t] * math.cos(freq * t) for t in range(m)) / m
                im = sum(centered[t] * math.sin(freq * t) for t in range(m)) / m
                mag = math.hypot(re, im)
                if mag > best_mag:
                    best_mag = mag
        return min(1.0, max(0.0, 0.35 + best_mag * 2.2))

    def update_on_packet(self, pkt: NeuralesePacket, entropy_threshold: float) -> str:
        lam = 0.72
        gamma = 0.90
        lr = 0.035
        with self._lock:
            backprop_msg = "init"
            outcome = 0.0 if (pkt.quarantined or pkt.entropy >= entropy_threshold or pkt.intent_code == "THREAT_SIGNAL") else 1.0

            if self.last_predicted_target:
                self.prediction_total += 1
                hit = 1.0 if pkt.receiver == self.last_predicted_target else 0.0
                if hit > 0.5:
                    self.prediction_hits += 1
                prob = max(0.05, min(0.95, float(pkt.confidence)))
                brier = round((prob - hit) ** 2, 4)
                self.last_brier_score = brier
                pkt.brier_score = brier

                # Calibrate 6 heads via Brier loss and inverse-Brier weighting
                head_probs = [
                    0.75 if hit > 0.5 else 0.30,
                    0.70 if pkt.entropy < entropy_threshold else 0.35,
                    0.78 if hit > 0.5 else 0.32,
                    0.65,
                    0.72 if outcome > 0.5 else 0.35,
                    1.0 - min(0.85, brier),
                ]
                inv_losses = []
                for i in range(6):
                    hb = round(0.8 * self.head_brier_scores[i] + 0.2 * ((head_probs[i] - hit) ** 2), 4)
                    self.head_brier_scores[i] = hb
                    inv_losses.append(max(0.04, 1.0 / (0.12 + hb)))
                s_inv = sum(inv_losses) or 1.0
                target_w = [x / s_inv for x in inv_losses]
                blended = [max(0.04, (1.0 - lr) * self.head_weights[i] + lr * target_w[i]) for i in range(6)]
                sb = sum(blended) or 1.0
                self.head_weights = [round(x / sb, 4) for x in blended]
                backprop_msg = f"brier={brier:.3f} -> {[round(x, 2) for x in self.head_weights]}"

            now = pkt.timestamp or time.time()
            edge_key = f"{pkt.sender}->{pkt.receiver}"

            # TD(lambda) Eligibility Traces across recent edges
            for ek in list(self.eligibility_traces.keys()):
                decayed_e = self.eligibility_traces[ek] * gamma * lam
                if decayed_e < 0.01:
                    del self.eligibility_traces[ek]
                else:
                    self.eligibility_traces[ek] = decayed_e
            self.eligibility_traces[edge_key] = min(2.0, self.eligibility_traces.get(edge_key, 0.0) + 1.0)

            td_delta = (outcome * pkt.confidence * (1.0 - pkt.entropy * 0.5)) - (0.35 if outcome == 0.0 else 0.15)
            for ek, e_trace in list(self.eligibility_traces.items()):
                parts = ek.split("->", 1)
                if len(parts) == 2:
                    cur_ew = self._compute_edge_weight_unlocked(parts[0], parts[1], now)
                    step_adj = 0.03 * td_delta * e_trace
                    self.edge_weights[ek] = round(max(0.15, min(2.0, cur_ew + step_adj)), 4)
                    self.edge_last_seen[ek] = now

            # Order-1, Order-2, Order-3 Markov updates
            row = self.transition_counts.setdefault(pkt.sender, {})
            row[pkt.receiver] = row.get(pkt.receiver, 0) + 1

            if self.prev_sender:
                o2_key = f"{self.prev_sender}->{pkt.sender}"
                o2_row = self.order2_counts.setdefault(o2_key, {})
                o2_row[pkt.receiver] = o2_row.get(pkt.receiver, 0) + 1

                if self.prev2_sender:
                    o3_key = f"{self.prev2_sender}->{self.prev_sender}->{pkt.sender}"
                    o3_row = self.order3_counts.setdefault(o3_key, {})
                    o3_row[pkt.receiver] = o3_row.get(pkt.receiver, 0) + 1

            self.prev2_sender = self.prev_sender
            self.prev_sender = pkt.sender

            self.entropy_history.append(float(pkt.entropy))
            self.hop_history.append(pkt.receiver)

            vec_6 = (list(pkt.latent_vec) + [0.0] * 6)[:6]
            self.last_vector = [
                round(0.65 * self.last_vector[i] + 0.35 * vec_6[i], 4)
                for i in range(6)
            ]
            return backprop_msg

    def predict_4hop_trajectory(self, current_node: str, candidate_nodes: List[str],
                              current_vec: List[float],
                              gravity_scores: Optional[Dict[str, float]] = None) -> Tuple[List[str], float]:
        candidates = [n for n in candidate_nodes if n != current_node]
        if not candidates:
            return [current_node], 0.5

        vec_6 = (list(current_vec) + [0.0] * 6)[:6]
        vel, accel, jerk = self.get_entropy_kinematics()
        now = time.time()
        g_map = gravity_scores or {}

        with self._lock:
            w_m3, w_kin, w_elg, w_fft, w_grv, w_brr = self.head_weights
            row1 = self.transition_counts.get(current_node, {})
            tot1 = sum(row1.values()) or 1

            o2_key = f"{self.prev_sender}->{current_node}" if self.prev_sender else ""
            row2 = self.order2_counts.get(o2_key, {}) if o2_key else {}
            tot2 = sum(row2.values()) or 1

            o3_key = (
                f"{self.prev2_sender}->{self.prev_sender}->{current_node}"
                if (self.prev2_sender and self.prev_sender) else ""
            )
            row3 = self.order3_counts.get(o3_key, {}) if o3_key else {}
            tot3 = sum(row3.values()) or 1

            hop_hist = list(self.hop_history)
            brier_factor = max(0.25, 1.0 - self.last_brier_score)

            def score_hop(src: str, cand: str, step_idx: int) -> float:
                p1 = row1.get(cand, 0.3) / tot1
                p2 = row2.get(cand, p1) / tot2
                p3 = row3.get(cand, p2) / tot3
                m3_score = 0.50 * p3 + 0.30 * p2 + 0.20 * p1

                kin_signal = vel + accel + (0.6 * jerk)
                if kin_signal > 0.035 and cand in ("AGENT-SENTINEL", "MEM-GRAPH"):
                    kin_score = 0.88
                else:
                    phase = (sum(ord(c) for c in cand) % 10) / 10.0
                    energy = sum(abs(v) for v in vec_6) / 6.0
                    kin_score = max(0.05, 1.0 - abs(energy - phase))

                raw_w = self._compute_edge_weight_unlocked(src, cand, now)
                elg_bonus = self.eligibility_traces.get(f"{src}->{cand}", 0.0) * 0.15
                elg_score = min(1.0, max(0.05, (raw_w / 2.0) + elg_bonus))

                fft_score = self._spectral_resonance_score(cand, hop_hist)
                grv_score = min(1.0, max(0.15, g_map.get(cand, 0.35)))
                brr_score = brier_factor

                horizon_damp = 1.0 / (1.0 + 0.12 * step_idx)
                return horizon_damp * (
                    w_m3 * m3_score
                    + w_kin * kin_score
                    + w_elg * elg_score
                    + w_fft * fft_score
                    + w_grv * grv_score
                    + w_brr * brr_score
                )

            ranked_1 = sorted(candidates, key=lambda c: -score_hop(current_node, c, 0))
            h1 = ranked_1[0]
            h1_conf = round(min(0.99, max(0.35, score_hop(current_node, h1, 0) * 1.45)), 3)

            cands_2 = [n for n in candidate_nodes if n != h1] or candidates
            h2 = max(cands_2, key=lambda c: score_hop(h1, c, 1))

            cands_3 = [n for n in candidate_nodes if n != h2] or candidates
            h3 = max(cands_3, key=lambda c: score_hop(h2, c, 2))

            cands_4 = [n for n in candidate_nodes if n != h3] or candidates
            h4 = max(cands_4, key=lambda c: score_hop(h3, c, 3))

            self.last_predicted_target = h1
            return [h1, h2, h3, h4], h1_conf

    def predict_3hop_trajectory(self, current_node: str, candidate_nodes: List[str],
                              current_vec: List[float]) -> Tuple[List[str], float]:
        traj4, conf = self.predict_4hop_trajectory(current_node, candidate_nodes, current_vec)
        return traj4[:3], conf

    def predict_next_hop(self, current_node: str, candidate_nodes: List[str],
                         current_vec: List[float]) -> Tuple[str, float]:
        traj4, conf = self.predict_4hop_trajectory(current_node, candidate_nodes, current_vec)
        return traj4[0], conf

    @property
    def accuracy_pct(self) -> float:
        with self._lock:
            if self.prediction_total == 0:
                return 0.0
            return round((self.prediction_hits / self.prediction_total) * 100.0, 1)


# ==============================================================================
# CHRONO-CAUSAL SHADOW ENGINE & REM DREAM CONSOLIDATION + FUZZING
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
        self.fuzzed_scenarios_tested = 0
        self.last_shadow_summary = "Shadow timelines nominal (6-step horizon)."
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
                                active_node_ids: List[str], entropy_threshold: float,
                                gravity_scores: Optional[Dict[str, float]] = None) -> Tuple[float, List[float], bool, str, List[str]]:
        safe_vec = list(vec) if vec else [0.0] * 6
        base_entropy = sum(abs(v) for v in safe_vec) / len(safe_vec)
        branch_risks = []

        traj4, hop_conf = self.brain.predict_4hop_trajectory(receiver, active_node_ids, safe_vec, gravity_scores=gravity_scores)
        next_hop = traj4[0]

        for name, gain in self.BRANCHES:
            sim_e = base_entropy
            for step in range(1, 7):
                sim_e = min(1.0, sim_e * gain + (0.032 * step if gain > 1.0 else -0.015))
            branch_risks.append((name, round(sim_e, 3)))

        worst_branch, peak_risk = max(branch_risks, key=lambda x: x[1])

        with self._lock:
            self.last_forecast_arc = (receiver, next_hop, peak_risk)
            if peak_risk >= (entropy_threshold + 0.06) and base_entropy < 0.88:
                self.shadow_interventions += 1
                damping = 0.58
                healed_vec = [round(v * damping, 4) for v in safe_vec]
                note = (
                    f"RETRO-ECHO: {worst_branch} shadow hit E={peak_risk:.2f} at t+6; "
                    f"phase-damped live vector by {int((1 - damping) * 100)}%."
                )
                self.last_shadow_summary = note
                return peak_risk, healed_vec, True, note, traj4

            note = f"Shadow OK ({worst_branch} E={peak_risk:.2f} t+6 | 4-Hop: {'->'.join(traj4)} @ {int(hop_conf * 100)}%)"
            self.last_shadow_summary = note
            return peak_risk, safe_vec, False, note, traj4


# ==============================================================================
# 12-STAGE RECURSIVE METACOGNITIVE CHAIN-OF-THOUGHT REASONER (CoT-12)
# ==============================================================================

class ReflectiveCoTReasoner:
    """12-stage recursive CoT with CT-QSB fork/interference, 6-step shadow sim, and Brier calibration."""

    @staticmethod
    def synthesize(sender: str, receiver: str, intent: str, base_thought: str,
                   edge_weight: float, shadow_risk: float, retro_healed: bool,
                   traj_4hop: List[str], hdc_summary: str, backprop_summary: str,
                   context_summary: str = "", qsb_summary: str = "",
                   repair_summary: str = "") -> List[str]:
        traj_str = " -> ".join(traj_4hop) if traj_4hop else receiver
        ctx_line = context_summary or "Hybrid index nominal (0 prior hits)."
        qsb_line = qsb_summary or "+Psi / -Psi balanced; no wavepacket collapse."
        rep_line = repair_summary or (
            "Applied -V* phase-conjugate damping delta." if retro_healed else "No corrective delta required."
        )
        falsify_line = (
            f"Falsification test: {sender} premise may drift under high concurrency or stale assumptions."
            if not retro_healed else
            "Falsification triggered (-V* antimatter mirror engaged)."
        )
        return [
            f"01.PERCEIVE        : Frame {sender}->{receiver} [{intent}] (EdgeW={edge_weight:.2f}).",
            f"02.CONTEXT-PULL    : {ctx_line}",
            f"03.HYPOTHESIZE     : {base_thought}",
            f"04.QUANTUM-FORK    : {qsb_line}",
            f"05.SHADOW-SIM      : 6-step Chrono-Causal peak risk = {shadow_risk:.3f}.",
            f"06.FALSIFY         : {falsify_line}",
            f"07.INTERFERENCE    : {hdc_summary or 'HDC-1024 coherence nominal.'}",
            f"08.REPAIR-SYNTH    : {rep_line}",
            f"09.WEIGHT-TUNE     : TD(lambda) eligibility & Hebbian decay applied to {sender}->{receiver}.",
            f"10.ORACLE-4HOP     : 4-hop forecast -> {traj_str}.",
            f"11.BRIER-CALIBRATE : {backprop_summary}",
            "12.COMMIT & SEAL   : Sealed Neuralese v6.0 wire frame & dispatched to bus.",
        ]


# ==============================================================================
# BATCHED SQLITE FLIGHT RECORDER + INTROJECTION, KNOWLEDGE GRAPH & HYBRID SEARCH
# ==============================================================================

class FlightRecorderDB:
    def __init__(self, db_path: str = DB_FILE, batch_size: int = 25,
                 flush_interval: float = 0.25, embedder: Optional[HybridVectorEncoder] = None):
        self.db_path = db_path
        self.batch_size = batch_size
        self.flush_interval = flush_interval
        self.embedder = embedder or HybridVectorEncoder(dim=EMBED_DIM)
        self._write_queue: queue.Queue = queue.Queue()
        self._db_lock = threading.RLock()
        self._read_conn: Optional[sqlite3.Connection] = None
        self._fts_enabled = False
        self._running = True
        self._init_db_resilient()
        self._writer_thread = threading.Thread(target=self._writer_loop, daemon=True)
        self._writer_thread.start()

    def _connect(self, path: Optional[str] = None) -> sqlite3.Connection:
        target = path or self.db_path
        conn = sqlite3.connect(target, timeout=10.0)
        if target != ":memory:":
            try:
                conn.execute("PRAGMA journal_mode=WAL;")
                conn.execute("PRAGMA synchronous=NORMAL;")
            except sqlite3.OperationalError:
                conn.execute("PRAGMA journal_mode=DELETE;")
        return conn

    def _get_read_conn(self) -> sqlite3.Connection:
        """Returns a persistent, thread-safe (under self._db_lock) connection to self.db_path."""
        if self._read_conn is not None:
            try:
                self._read_conn.execute("SELECT 1")
                return self._read_conn
            except Exception:
                try:
                    self._read_conn.close()
                except Exception:
                    pass
                self._read_conn = None
        self._read_conn = self._connect(self.db_path)
        return self._read_conn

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
                shadow_risk REAL,
                embedding_b64 TEXT DEFAULT ''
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
        if "embedding_b64" not in existing_cols:
            conn.execute("ALTER TABLE packets ADD COLUMN embedding_b64 TEXT DEFAULT ''")

        conn.execute("""
            CREATE TABLE IF NOT EXISTS page_chunks (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                source_url TEXT,
                heading TEXT,
                chunk_index INTEGER,
                content TEXT,
                token_count INTEGER,
                embedding_blob BLOB,
                learning_weight REAL DEFAULT 1.0,
                usage_count INTEGER DEFAULT 0,
                created_at REAL,
                last_used_at REAL
            )
        """)

        conn.execute("""
            CREATE TABLE IF NOT EXISTS knowledge_facts (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                source_url TEXT,
                subject TEXT,
                predicate TEXT,
                object TEXT,
                confidence REAL DEFAULT 0.8,
                learning_weight REAL DEFAULT 1.0,
                usage_count INTEGER DEFAULT 0,
                contradictions INTEGER DEFAULT 0,
                embedding_blob BLOB,
                extracted_at REAL
            )
        """)

        conn.execute("""
            CREATE TABLE IF NOT EXISTS entity_links (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                entity TEXT,
                target_id TEXT,
                target_type TEXT,
                weight REAL DEFAULT 1.0
            )
        """)

        try:
            conn.execute("""
                CREATE VIRTUAL TABLE IF NOT EXISTS page_chunks_fts
                USING fts5(heading, content, source_url, content='page_chunks', content_rowid='id')
            """)
            self._fts_enabled = True
        except sqlite3.OperationalError:
            self._fts_enabled = False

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
                    with self._db_lock:
                        if self._read_conn is not None:
                            try:
                                self._read_conn.close()
                            except Exception:
                                pass
                            self._read_conn = None
                        self._get_read_conn()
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
                json.dumps(pkt.cot_trace), pkt.predicted_next, pkt.shadow_risk,
                embedding_to_b64(self.embedder.embed_local(pkt.decoded_thought))
            )
            for pkt in batch
        ]
        with self._db_lock:
            conn.executemany("""
                INSERT INTO packets (
                    seq_id, timestamp, sender, receiver, intent_code,
                    latent_vec, confidence, entropy, decoded_thought,
                    raw_frame, source_type, quarantined,
                    cot_trace, predicted_next, shadow_risk, embedding_b64
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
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

    def store_chunks(self, source_url: str, chunks: List[Dict[str, Any]]) -> List[int]:
        if not chunks:
            return []
        now = time.time()
        inserted_ids: List[int] = []
        with self._db_lock:
            conn = self._get_read_conn()
            for ch in chunks:
                content = str(ch.get("content", ""))
                heading = str(ch.get("heading", "Section"))
                c_idx = int(ch.get("chunk_index", 0))
                tok_cnt = int(ch.get("token_count", len(content.split())))
                emb = self.embedder.embed(f"{heading}: {content}")
                blob = pack_embedding_f32(emb)
                cur = conn.execute("""
                    INSERT INTO page_chunks (
                        source_url, heading, chunk_index, content, token_count,
                        embedding_blob, learning_weight, usage_count, created_at, last_used_at
                    ) VALUES (?, ?, ?, ?, ?, ?, 1.0, 0, ?, ?)
                """, (source_url, heading, c_idx, content, tok_cnt, blob, now, now))
                row_id = int(cur.lastrowid)
                inserted_ids.append(row_id)
                if self._fts_enabled:
                    try:
                        conn.execute(
                            "INSERT INTO page_chunks_fts(rowid, heading, content, source_url) VALUES (?, ?, ?, ?)",
                            (row_id, heading, content, source_url)
                        )
                    except sqlite3.OperationalError:
                        pass
            conn.commit()
        return inserted_ids

    def store_fact(self, subject: str, predicate: str, obj: str,
                   source_url: str = "neuralese://fact", confidence: float = 0.85,
                   weight: float = 1.0) -> Tuple[int, bool, Optional[int]]:
        subj_c = subject.strip()
        pred_c = predicate.strip().upper()
        obj_c = obj.strip()
        if not subj_c or not pred_c or not obj_c:
            return -1, False, None

        now = time.time()
        contradiction_found = False
        conflicting_id: Optional[int] = None
        emb = self.embedder.embed(f"{subj_c} {pred_c} {obj_c}")
        blob = pack_embedding_f32(emb)

        with self._db_lock:
            conn = self._get_read_conn()
            existing = conn.execute(
                "SELECT id, object, confidence, learning_weight FROM knowledge_facts WHERE lower(subject)=lower(?) AND predicate=?",
                (subj_c, pred_c)
            ).fetchall()
            for ex_id, ex_obj, ex_conf, ex_lw in existing:
                if ex_obj.strip().lower() != obj_c.lower():
                    contradiction_found = True
                    conflicting_id = int(ex_id)
                    if confidence > ex_conf + 0.05:
                        conn.execute(
                            "UPDATE knowledge_facts SET contradictions = contradictions + 1, learning_weight = MAX(0.15, learning_weight * 0.78) WHERE id=?",
                            (ex_id,)
                        )
                    else:
                        weight = max(0.30, weight * 0.72)

            cur = conn.execute("""
                INSERT INTO knowledge_facts (
                    source_url, subject, predicate, object, confidence,
                    learning_weight, usage_count, contradictions, embedding_blob, extracted_at
                ) VALUES (?, ?, ?, ?, ?, ?, 0, ?, ?, ?)
            """, (
                source_url, subj_c, pred_c, obj_c, float(confidence),
                float(weight), 1 if contradiction_found else 0, blob, now
            ))
            fact_id = int(cur.lastrowid)

            for ent in (subj_c, obj_c):
                conn.execute(
                    "INSERT INTO entity_links (entity, target_id, target_type, weight) VALUES (?, ?, 'FACT', ?)",
                    (ent, str(fact_id), float(weight))
                )
            conn.commit()
            return fact_id, contradiction_found, conflicting_id

    def deprecate_fact(self, fact_id: int, penalty_delta: float = -0.35) -> bool:
        with self._db_lock:
            conn = self._get_read_conn()
            cur = conn.execute("""
                UPDATE knowledge_facts
                SET learning_weight = MAX(0.10, learning_weight + ?),
                    contradictions = contradictions + 1
                WHERE id = ?
            """, (penalty_delta, int(fact_id)))
            conn.commit()
            return cur.rowcount > 0

    def list_recent_facts(self, limit: int = 35) -> List[Dict[str, Any]]:
        with self._db_lock:
            try:
                conn = self._get_read_conn()
                rows = conn.execute("""
                    SELECT id, subject, predicate, object, confidence, learning_weight, contradictions, source_url
                    FROM knowledge_facts ORDER BY id DESC LIMIT ?
                """, (limit,)).fetchall()
                return [
                    {
                        "id": int(r[0]),
                        "subject": str(r[1]),
                        "predicate": str(r[2]),
                        "object": str(r[3]),
                        "confidence": float(r[4] or 0.8),
                        "learning_weight": float(r[5] or 1.0),
                        "contradictions": int(r[6] or 0),
                        "source_url": str(r[7] or ""),
                    }
                    for r in rows
                ]
            except Exception:
                return []

    def link_entities(self, entities: List[str], target_id: str, target_type: str = "CHUNK", weight: float = 1.0):
        if not entities:
            return
        with self._db_lock:
            conn = self._get_read_conn()
            for ent in entities:
                conn.execute(
                    "INSERT INTO entity_links (entity, target_id, target_type, weight) VALUES (?, ?, ?, ?)",
                    (ent.strip(), str(target_id), target_type, float(weight))
                )
            conn.commit()

    def hybrid_search(self, query: str, top_k: int = 5) -> Dict[str, List[Dict[str, Any]]]:
        q_vec = self.embedder.embed(query)
        q_terms = [t.lower() for t in re.findall(r"[a-z0-9_]{3,}", query.lower())]

        chunk_hits: List[Dict[str, Any]] = []
        fact_hits: List[Dict[str, Any]] = []

        with self._db_lock:
            conn = self._get_read_conn()
            fts_scores: Dict[int, float] = {}
            if self._fts_enabled and q_terms:
                fts_q = " OR ".join(f'"{t}"' for t in q_terms[:8])
                try:
                    for row_id, bm25_val in conn.execute(
                        "SELECT rowid, bm25(page_chunks_fts) FROM page_chunks_fts WHERE page_chunks_fts MATCH ? LIMIT 25",
                        (fts_q,)
                    ):
                        fts_scores[int(row_id)] = 1.0 / (1.0 + max(0.0, float(bm25_val) * -1.0))
                except sqlite3.OperationalError:
                    pass

            rows = conn.execute("""
                SELECT id, source_url, heading, content, embedding_blob, learning_weight, usage_count
                FROM page_chunks ORDER BY id DESC LIMIT 120
            """).fetchall()

            for cid, src_url, heading, content, blob, lw, ucnt in rows:
                c_vec = unpack_embedding_f32(blob, dim=self.embedder.dim)
                cos = max(0.0, cosine_similarity(q_vec, c_vec))
                lex = fts_scores.get(int(cid), 0.0)
                if lex == 0.0 and q_terms:
                    low_c = f"{heading} {content}".lower()
                    hits = sum(1 for qt in q_terms if qt in low_c)
                    lex = min(1.0, hits / float(len(q_terms)))
                hybrid = (0.55 * cos + 0.45 * lex) * float(lw or 1.0)
                chunk_hits.append({
                    "id": int(cid),
                    "source_url": src_url,
                    "heading": heading,
                    "snippet": content[:240],
                    "score": round(hybrid, 4),
                    "cosine": round(cos, 4),
                    "lexical": round(lex, 4),
                    "learning_weight": float(lw or 1.0),
                    "usage_count": int(ucnt or 0),
                })

            f_rows = conn.execute("""
                SELECT id, source_url, subject, predicate, object, confidence, learning_weight, contradictions, embedding_blob
                FROM knowledge_facts ORDER BY id DESC LIMIT 120
            """).fetchall()

            for fid, src_url, subj, pred, obj, conf, lw, contra, f_blob in f_rows:
                f_vec = unpack_embedding_f32(f_blob, dim=self.embedder.dim)
                cos = max(0.0, cosine_similarity(q_vec, f_vec))
                low_f = f"{subj} {pred} {obj}".lower()
                lex = (sum(1 for qt in q_terms if qt in low_f) / float(len(q_terms))) if q_terms else 0.0
                penalty = 0.80 if (contra and int(contra) > 0) else 1.0
                score = (0.50 * cos + 0.50 * lex) * float(conf or 0.8) * float(lw or 1.0) * penalty
                fact_hits.append({
                    "id": int(fid),
                    "source_url": src_url,
                    "subject": subj,
                    "predicate": pred,
                    "object": obj,
                    "confidence": float(conf or 0.8),
                    "learning_weight": float(lw or 1.0),
                    "contradictions": int(contra or 0),
                    "score": round(score, 4),
                })

        chunk_hits.sort(key=lambda x: -x["score"])
        fact_hits.sort(key=lambda x: -x["score"])
        return {
            "chunks": chunk_hits[:top_k],
            "facts": fact_hits[:top_k],
        }

    def apply_feedback_weight(self, target_id: Optional[str], target_type: str = "FACT",
                            delta: float = 0.12, used_in_reply: bool = False) -> str:
        now = time.time()
        with self._db_lock:
            conn = self._get_read_conn()
            if target_type.upper() == "CHUNK":
                if target_id:
                    conn.execute("""
                        UPDATE page_chunks
                        SET learning_weight = MIN(2.50, MAX(0.10, learning_weight + ?)),
                            usage_count = usage_count + ?,
                            last_used_at = ?
                        WHERE id = ?
                    """, (delta, 1 if used_in_reply else 0, now, int(target_id)))
                else:
                    conn.execute("""
                        UPDATE page_chunks
                        SET learning_weight = MIN(2.50, MAX(0.10, learning_weight + ?)),
                            last_used_at = ?
                        WHERE id IN (SELECT id FROM page_chunks ORDER BY id DESC LIMIT 3)
                    """, (delta, now))
            else:
                if target_id:
                    conn.execute("""
                        UPDATE knowledge_facts
                        SET learning_weight = MIN(2.50, MAX(0.10, learning_weight + ?)),
                            usage_count = usage_count + ?
                        WHERE id = ?
                    """, (delta, 1 if used_in_reply else 0, int(target_id)))
                else:
                    conn.execute("""
                        UPDATE knowledge_facts
                        SET learning_weight = MIN(2.50, MAX(0.10, learning_weight + ?))
                        WHERE id IN (SELECT id FROM knowledge_facts ORDER BY id DESC LIMIT 3)
                    """, (delta,))
            conn.commit()
            return f"Feedback applied ({target_type}:{target_id or 'latest'} delta={delta:+.2f})"

    def decay_unused_and_prune(self, max_age_sec: float = 120.0, decay_step: float = 0.05) -> Tuple[int, List[Tuple[str, str, str]]]:
        now = time.time()
        distilled_summaries: List[Tuple[str, str, str]] = []
        pruned_count = 0

        with self._db_lock:
            conn = self._get_read_conn()
            conn.execute("""
                UPDATE page_chunks
                SET learning_weight = MAX(0.15, learning_weight - ?)
                WHERE (? - COALESCE(last_used_at, created_at)) > ?
            """, (decay_step, now, max_age_sec * 0.5))

            conn.execute("""
                UPDATE knowledge_facts
                SET learning_weight = MAX(0.15, learning_weight - ?)
                WHERE usage_count = 0 AND (? - extracted_at) > ?
            """, (decay_step * 0.5, now, max_age_sec))

            stale_chunks = conn.execute("""
                SELECT id, source_url, heading, content
                FROM page_chunks
                WHERE (? - created_at) > ? AND usage_count = 0
                ORDER BY id ASC LIMIT 5
            """, (now, max_age_sec)).fetchall()

            for cid, src_url, heading, content in stale_chunks:
                summary_obj = re.sub(r"\s+", " ", content)[:110].strip()
                subj = heading[:40] or (src_url or "Archive")
                distilled_summaries.append((subj, "ARCHIVED_SUMMARY", summary_obj))
                conn.execute("DELETE FROM page_chunks WHERE id = ?", (cid,))
                if self._fts_enabled:
                    try:
                        conn.execute("DELETE FROM page_chunks_fts WHERE rowid = ?", (cid,))
                    except sqlite3.OperationalError:
                        pass
                pruned_count += 1

            conn.commit()

        for s, p, o in distilled_summaries:
            self.store_fact(s, p, o, source_url="neuralese://archivist", confidence=0.90, weight=1.15)

        return pruned_count, distilled_summaries

    def load_all_packets(self, limit: Optional[int] = None) -> List[NeuralesePacket]:
        if self.db_path == ":memory:":
            return []
        try:
            with self._db_lock:
                conn = self._get_read_conn()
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
            with self._db_lock:
                conn = self._get_read_conn()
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

    def get_knowledge_counts(self) -> Dict[str, int]:
        try:
            with self._db_lock:
                conn = self._get_read_conn()
                c_cnt = conn.execute("SELECT COUNT(*) FROM page_chunks").fetchone()[0]
                f_cnt = conn.execute("SELECT COUNT(*) FROM knowledge_facts").fetchone()[0]
                e_cnt = conn.execute("SELECT COUNT(*) FROM entity_links").fetchone()[0]
                return {"chunks": int(c_cnt), "facts": int(f_cnt), "entities": int(e_cnt)}
        except Exception:
            return {"chunks": 0, "facts": 0, "entities": 0}

    def stop(self):
        self._running = False
        if self._writer_thread.is_alive():
            self._writer_thread.join(timeout=3.0)
        with self._db_lock:
            if self._read_conn is not None:
                try:
                    self._read_conn.close()
                except Exception:
                    pass
                self._read_conn = None


# ==============================================================================
# AUTONOMOUS SELF-HEALING & TOPOLOGY MITOSIS / FUSION RULE ENGINE
# ==============================================================================

class SelfHealingRuleEngine:
    """
    If a node is quarantined >= 2 times within 60 seconds, spin up a clean shadow
    clone (NODE-CLONE-*), migrate its top 3 Hebbian weights, and isolate original.
    Also tracks spawned mitosis twins for idle fusion.
    """
    def __init__(self):
        self._lock = threading.Lock()
        self.quarantine_events: Dict[str, List[float]] = {}
        self.clones_spawned = 0
        self.mitosis_twins: List[str] = []
        self.fusion_count = 0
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
            "AGENT-SENTINEL",
            clone_id,
            "WGT_SYNC",
            f"SELF-HEAL POLICY: {node_id} quarantined {self.repeat_threshold}x in {int(self.window_seconds)}s -> spawned {clone_id} with top {len(outgoing)} Hebbian routes.",
            source_type="SYSTEM"
        )
        publish_fn(clone_pkt)
        return clone_id


# ==============================================================================
# SPECIALIZED MULTI-AGENT ORCHESTRATOR (INGESTOR, DISTILLER, SENTINEL, PLANNER, ARCHIVIST)
# ==============================================================================

class SpecializedAgentSuite:
    def __init__(self, bus: "NeuraleseLiveBus"):
        self.bus = bus
        self.introjected_docs = 0
        self.distilled_facts = 0
        self.threats_handled = 0
        self.queries_planned = 0
        self.pruned_total = 0
        self.contradictions_resolved = 0
        self._last_archive_ts = time.time()

    def introject_artifact(self, content: str, source_name: str = "artifact.md",
                           raw_bytes: Optional[bytes] = None, emit_bus: bool = True) -> Dict[str, Any]:
        cleaned, inj_flags = DefensiveTextSanitizer.sanitize(content)
        if inj_flags and emit_bus:
            self.bus.inject_signal(
                "AGENT-INGESTOR",
                "AGENT-SENTINEL",
                "THREAT_SIGNAL",
                f"Prompt injection pattern detected during introjection of '{source_name}': {', '.join(inj_flags)}",
                source_type="THREAT",
                skip_role_dispatch=True
            )

        sections = MultiFormatIntrojector.parse_artifact(cleaned, source_name=source_name, raw_bytes=raw_bytes)
        chunks = MultiFormatIntrojector.chunk_sections(sections, max_tokens=512, overlap_tokens=64)
        chunk_ids = self.bus.recorder.store_chunks(source_name, chunks)
        self.introjected_docs += 1

        if emit_bus:
            raw_pkt = NeuralesePacket.create(
                self.bus.next_seq(),
                "AGENT-INGESTOR",
                "AGENT-DISTILLER",
                "INTROJECT_RAW",
                f"Introjected '{source_name}' ({len(sections)} sections -> {len(chunks)} chunks).",
                source_type="INTROJECTION",
                metadata={"source_name": source_name, "chunk_ids": chunk_ids}
            )
            self.bus.publish(raw_pkt)

            for cid, ch in zip(chunk_ids, chunks):
                c_pkt = NeuralesePacket.create(
                    self.bus.next_seq(),
                    "AGENT-INGESTOR",
                    "AGENT-DISTILLER",
                    "INTROJECT_CHUNK",
                    f"Chunk #{cid} [{ch['heading']}] ({ch['token_count']} tok): {ch['content'][:140]}",
                    source_type="INTROJECTION",
                    metadata={"chunk_id": cid, "source_name": source_name, "content": ch["content"]}
                )
                self.bus.publish(c_pkt)
                self.distill_chunk(cid, ch["content"], source_name=source_name, emit_fact_bus=True)

        return {
            "source_name": source_name,
            "sections": len(sections),
            "chunks": len(chunks),
            "chunk_ids": chunk_ids,
            "injection_flags": inj_flags,
        }

    def _auto_resolve_contradiction(self, subj: str, pred: str, new_obj: str,
                                    new_conf: float, source_name: str,
                                    old_fact_id: Optional[int], emit_fact_bus: bool):
        src_rep = self.bus.brain.get_reputation(source_name)
        score_new = round(new_conf * src_rep, 3)
        deprecate_old = (old_fact_id is not None) and (score_new >= 0.55)
        if deprecate_old and old_fact_id is not None:
            self.bus.recorder.deprecate_fact(old_fact_id, penalty_delta=-0.35)
        self.contradictions_resolved += 1

        if emit_fact_bus:
            verdict = f"DEPRECATED stale fact #{old_fact_id} in favor of '{new_obj}' (score={score_new:.2f})" if deprecate_old else f"KEPT prior fact; dampened '{new_obj}' (score={score_new:.2f})"
            res_pkt = NeuralesePacket.create(
                self.bus.next_seq(),
                "AGENT-SENTINEL",
                "CORE-PLANNER",
                "VRF_ACK",
                f"AUTO-CONTRADICTION RESOLVER [{subj} {pred}]: {verdict}.",
                source_type="CONSENSUS",
                metadata={"subject": subj, "predicate": pred, "old_fact_id": old_fact_id, "score_new": score_new}
            )
            self.bus.publish(res_pkt)

    def distill_chunk(self, chunk_id: int, text: str, source_name: str = "chunk",
                      emit_fact_bus: bool = True) -> List[Tuple[str, str, str]]:
        triples = TripleExtractor.extract_triples(text, max_triples=6)
        entities = TripleExtractor.extract_entities(text, max_entities=10)

        if not triples and text.strip():
            summary_obj = re.sub(r"\s+", " ", text)[:90].strip()
            triples = [(source_name[:36], "CONTAINS_TOPIC", summary_obj, 0.65)]

        self.bus.recorder.link_entities(entities, target_id=str(chunk_id), target_type="CHUNK", weight=1.0)

        created: List[Tuple[str, str, str]] = []
        for subj, pred, obj, conf in triples:
            fact_id, had_conflict, conflict_id = self.bus.recorder.store_fact(
                subj, pred, obj, source_url=source_name, confidence=conf, weight=1.0
            )
            if fact_id > 0:
                self.distilled_facts += 1
                created.append((subj, pred, obj))
                if emit_fact_bus:
                    msg = f"FACT: ({subj}) -[{pred}]-> ({obj}) [conf={conf:.2f}]"
                    if had_conflict:
                        msg += " [CONTRADICTION_AUTO_PATCH]"
                    f_pkt = NeuralesePacket.create(
                        self.bus.next_seq(),
                        "AGENT-DISTILLER",
                        "CORE-PLANNER",
                        "FACT_ASSERT",
                        msg,
                        source_type="KNOWLEDGE",
                        confidence_override=conf,
                        metadata={"fact_id": fact_id, "subject": subj, "predicate": pred, "object": obj, "conflict": had_conflict}
                    )
                    self.bus.publish(f_pkt)
                if had_conflict:
                    self._auto_resolve_contradiction(subj, pred, obj, conf, source_name, conflict_id, emit_fact_bus=emit_fact_bus)
        return created

    def handle_threat_signal(self, pkt: NeuralesePacket):
        self.threats_handled += 1
        target_node = pkt.metadata.get("suspect_node") or (
            pkt.sender if pkt.sender not in ("AGENT-SENTINEL", "SENTINEL", "CORE-PLANNER") else None
        )
        domain_key = str(pkt.metadata.get("domain") or target_node or pkt.sender).lower()
        self.bus.brain.adjust_reputation(domain_key, -0.25)

        if target_node and (pkt.entropy >= self.bus.entropy_threshold or pkt.metadata.get("severe")):
            with self.bus._lock:
                self.bus.quarantined_nodes.add(target_node)
                self.bus.nodes_dirty = True
            self.bus.rule_engine.record_quarantine_and_evaluate(
                target_node, self.bus.brain, self.bus.register_node, self.bus.publish, self.bus.next_seq
            )

        rule_pkt = NeuralesePacket.create(
            self.bus.next_seq(),
            "AGENT-SENTINEL",
            "CORE-PLANNER",
            "QUARANTINE_RULE",
            f"Sentinel lowered reputation for '{domain_key}' ({self.bus.brain.get_reputation(domain_key):.2f}); "
            f"{'quarantined ' + target_node if target_node and target_node in self.bus.get_quarantined_snapshot() else 'monitored'}.",
            source_type="THREAT",
            quarantined=bool(target_node and target_node in self.bus.get_quarantined_snapshot()),
            metadata={"domain": domain_key, "target_node": target_node}
        )
        self.bus.publish(rule_pkt)

    def plan_and_answer_query(self, query_text: str, requester: str = "CORE-PLANNER") -> Dict[str, Any]:
        self.queries_planned += 1
        words = [w for w in re.findall(r"[A-Za-z0-9_-]{3,}", query_text) if w.lower() not in {"what", "how", "why", "with", "from", "that", "this"}]
        sub_queries = [query_text]
        if len(words) >= 2:
            sub_queries.append(" ".join(words[:2]))
        if len(words) >= 4:
            sub_queries.append(" ".join(words[2:5]))

        for idx, sq in enumerate(sub_queries):
            q_pkt = NeuralesePacket.create(
                self.bus.next_seq(),
                "CORE-PLANNER",
                "MEM-GRAPH",
                "CTX_QUERY",
                f"Sub-query [{idx + 1}/{len(sub_queries)}]: {sq}",
                source_type="KNOWLEDGE",
                metadata={"sub_query": sq}
            )
            self.bus.publish(q_pkt)

        results = self.bus.recorder.hybrid_search(query_text, top_k=4)
        used_facts: List[str] = []
        for f in results["facts"]:
            self.bus.recorder.apply_feedback_weight(str(f["id"]), target_type="FACT", delta=0.06, used_in_reply=True)
            self.bus.brain.adjust_reputation(f["source_url"], +0.04)
            used_facts.append(f"({f['subject']} -[{f['predicate']}]-> {f['object']} [w={f['learning_weight']:.2f}])")

        for c in results["chunks"]:
            self.bus.recorder.apply_feedback_weight(str(c["id"]), target_type="CHUNK", delta=0.05, used_in_reply=True)

        ordered_facts = sorted(results["facts"], key=lambda x: (-x["score"], x["contradictions"]))
        fact_lines = [f"{x['subject']} {x['predicate']} {x['object']}" for x in ordered_facts[:3]]
        chunk_lines = [f"[{x['heading']}] {x['snippet'][:110]}" for x in results["chunks"][:2]]

        synthesis = " | ".join(fact_lines + chunk_lines) if (fact_lines or chunk_lines) else f"No indexed matches yet for '{query_text}'."
        reply_pkt = NeuralesePacket.create(
            self.bus.next_seq(),
            "MEM-GRAPH",
            requester,
            "CTX_REPLY",
            f"Synthesized ({len(results['facts'])} facts, {len(results['chunks'])} chunks): {synthesis[:240]}",
            source_type="KNOWLEDGE",
            metadata={"query": query_text, "used_facts": used_facts}
        )
        self.bus.publish(reply_pkt)

        sync_pkt = NeuralesePacket.create(
            self.bus.next_seq(),
            "CORE-PLANNER",
            "AGENT-DISTILLER",
            "WEIGHT_SYNC",
            f"Reinforced {len(results['facts'])} facts & {len(results['chunks'])} chunks used in CTX_REPLY.",
            source_type="KNOWLEDGE"
        )
        self.bus.publish(sync_pkt)

        return {
            "query": query_text,
            "sub_queries": sub_queries,
            "facts": results["facts"],
            "chunks": results["chunks"],
            "synthesis": synthesis,
        }

    def run_archivist_cycle(self, max_age_sec: float = 90.0) -> int:
        self._last_archive_ts = time.time()
        pruned, summaries = self.bus.recorder.decay_unused_and_prune(max_age_sec=max_age_sec)
        self.pruned_total += pruned
        if pruned > 0 or summaries:
            pkt = NeuralesePacket.create(
                self.bus.next_seq(),
                "AGENT-ARCHIVIST",
                "MEM-GRAPH",
                "MEM_PRUNE",
                f"Archivist distilled {len(summaries)} summaries into knowledge_facts and pruned {pruned} stale chunks.",
                source_type="ARCHIVIST"
            )
            self.bus.publish(pkt)
        return pruned


# ==============================================================================
# NEURALESE v6.0 LIVE BUS ENGINE (CT-QSB + WHISPER + MITOSIS/FUSION + REM FUZZ)
# ==============================================================================

class NeuraleseLiveBus:
    def __init__(self, recorder: FlightRecorderDB, ollama_url: str = OLLAMA_DEFAULT_URL,
                 ollama_model: str = OLLAMA_DEFAULT_MODEL, idle_dream_sec: float = 5.0,
                 queue_maxsize: int = UI_QUEUE_MAXSIZE, max_udp_agents: int = MAX_UDP_AGENTS,
                 udp_port: int = UDP_PORT, tcp_port: int = TCP_PROXY_PORT,
                 tick_rate_ms: int = 650, entropy_cap: float = 0.74):
        self.recorder = recorder
        self.brain = PredictiveNeuralBrain(BRAIN_FILE)
        self.hdc = HyperdimensionalPhaseEngine(HDC_BITS)
        self.llm_bridge = LocalLLMNeuroBridge(base_url=ollama_url, model=ollama_model)
        self.shadow_engine = ChronoCausalShadowEngine(self.brain)
        self.rule_engine = SelfHealingRuleEngine()
        self.agents = SpecializedAgentSuite(self)

        self.queue_maxsize = queue_maxsize
        self.max_udp_agents = max(1, min(MAX_UDP_AGENTS, int(max_udp_agents)))
        self.subscribers: List[queue.Queue] = []
        self.seq_counter = 0
        self.running = False
        self.paused = False
        self.replay_mode = False
        self.auto_heal_enabled = True
        self.phase_cancel_enabled = True
        self.qsb_enabled = True
        self.mitosis_enabled = True
        self.dream_enabled = True
        self.idle_dream_sec = idle_dream_sec
        self.tick_rate_ms = max(60, int(tick_rate_ms))

        self.preferred_udp_port: int = int(udp_port)
        self.preferred_tcp_port: int = int(tcp_port)
        self.bound_udp_port: int = int(udp_port)
        self.bound_tcp_port: int = int(tcp_port)

        self.nodes: Dict[str, dict] = {n["id"]: dict(n) for n in DEFAULT_AI_NODES}
        self.node_stats: Dict[str, dict] = {
            n["id"]: {"sent": 0, "recv": 0, "entropy_sum": 0.0} for n in DEFAULT_AI_NODES
        }
        self.nodes_dirty = False
        self._udp_agent_order: List[str] = []
        self._mitosis_twins: List[str] = []
        self.last_qsb_summary = "CT-QSB ready (+Psi / -Psi bifurcation)."
        self.last_whisper_target = ""
        self._last_ctx_pull_ts = 0.0
        self._cached_ctx_hits: Dict[str, List[Dict[str, Any]]] = {"facts": [], "chunks": []}

        self.quarantined_nodes: Set[str] = set()
        self.entropy_threshold = round(max(0.45, min(0.95, float(entropy_cap))), 2)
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
        q = queue.Queue(maxsize=self.queue_maxsize)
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

    def get_udp_agent_count(self) -> int:
        with self._lock:
            return len(self._udp_agent_order)

    def _next_slot_xy(self) -> Tuple[int, int]:
        if self._dynamic_slot_idx < len(DYNAMIC_NODE_SLOTS):
            x, y = DYNAMIC_NODE_SLOTS[self._dynamic_slot_idx]
        else:
            angle = (self._dynamic_slot_idx * 0.61803398875 * 2 * math.pi) % (2 * math.pi)
            radius = 95 + (self._dynamic_slot_idx % 4) * 35
            x = int(max(78, min(522, 300 + radius * math.cos(angle))))
            y = int(max(28, min(274, 155 + (radius * 0.68) * math.sin(angle))))
        _ = DYNAMIC_COLOR_PALETTE[self._dynamic_slot_idx % len(DYNAMIC_COLOR_PALETTE)]
        self._dynamic_slot_idx += 1
        return x, y

    def set_udp_agent_target_count(self, target_count: int) -> int:
        """
        Scales external UDP agents up or down toward target_count (clamped to [0, max_udp_agents]),
        evicting oldest dynamic UDP agents when scaling down so total UDP agents never exceed the cap.
        """
        clamped = max(0, min(self.max_udp_agents, int(target_count)))
        added: List[str] = []
        removed: List[str] = []

        with self._lock:
            cur = len(self._udp_agent_order)
            if clamped > cur:
                for _ in range(clamped - cur):
                    idx = self._dynamic_slot_idx + 1
                    nid = f"AUTO-UDP-{idx:03d}"
                    while nid in self.nodes:
                        idx += 1
                        nid = f"AUTO-UDP-{idx:03d}"

                    slot_color = DYNAMIC_COLOR_PALETTE[self._dynamic_slot_idx % len(DYNAMIC_COLOR_PALETTE)]
                    x, y = self._next_slot_xy()

                    self.nodes[nid] = {
                        "id": nid,
                        "role": "AI Auto-Scaled UDP Agent",
                        "color": slot_color,
                        "x": x,
                        "y": y,
                        "external": True,
                    }
                    self.node_stats[nid] = {"sent": 0, "recv": 0, "entropy_sum": 0.0}
                    self._udp_agent_order.append(nid)
                    added.append(nid)
                    self.nodes_dirty = True
            elif clamped < cur:
                while len(self._udp_agent_order) > clamped:
                    evicted_id = self._udp_agent_order.pop(0)
                    self.nodes.pop(evicted_id, None)
                    self.node_stats.pop(evicted_id, None)
                    self.quarantined_nodes.discard(evicted_id)
                    removed.append(evicted_id)
                    self.nodes_dirty = True

        if added and len(added) <= 4:
            for nid in added:
                self.publish(NeuralesePacket.create(
                    self.next_seq(), nid, "AGENT-SENTINEL", "NODE_REG",
                    f"AI Auto-Scaler provisioned UDP agent '{nid}' ({len(self._udp_agent_order)}/{self.max_udp_agents} cap).",
                    source_type="SYSTEM"
                ))
        elif added:
            self.publish(NeuralesePacket.create(
                self.next_seq(), added[-1], "AGENT-SENTINEL", "NODE_REG",
                f"AI Auto-Scaler provisioned +{len(added)} UDP agents -> {len(self._udp_agent_order)}/{self.max_udp_agents} active.",
                source_type="SYSTEM"
            ))

        if removed:
            self.publish(NeuralesePacket.create(
                self.next_seq(), "CORE-PLANNER", "AGENT-ARCHIVIST", "MEM_PRUNE",
                f"AI Auto-Scaler reclaimed {len(removed)} idle UDP agents -> {len(self._udp_agent_order)}/{self.max_udp_agents} active.",
                source_type="ARCHIVIST"
            ))

        return len(self._udp_agent_order)

    def register_node(self, node_id: str, role: str = "External Agent",
                      color: Optional[str] = None, announce: bool = True,
                      track_udp: bool = True) -> bool:
        clean_id = node_id.strip().upper()
        if not clean_id or clean_id in ("ALL", "BROADCAST"):
            return False

        is_new = False
        evicted_id: Optional[str] = None
        with self._lock:
            if clean_id not in self.nodes:
                if track_udp and len(self._udp_agent_order) >= self.max_udp_agents:
                    evicted_id = self._udp_agent_order.pop(0)
                    self.nodes.pop(evicted_id, None)
                    self.node_stats.pop(evicted_id, None)
                    self.quarantined_nodes.discard(evicted_id)

                slot_col = DYNAMIC_COLOR_PALETTE[self._dynamic_slot_idx % len(DYNAMIC_COLOR_PALETTE)]
                x, y = self._next_slot_xy()
                assigned_color = color if (color and color.startswith("#")) else slot_col

                self.nodes[clean_id] = {
                    "id": clean_id,
                    "role": role,
                    "color": assigned_color,
                    "x": x,
                    "y": y,
                    "external": track_udp
                }
                self.node_stats[clean_id] = {"sent": 0, "recv": 0, "entropy_sum": 0.0}
                if track_udp:
                    self._udp_agent_order.append(clean_id)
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
            suffix = f" (evicted {evicted_id} at {self.max_udp_agents}-agent cap)" if evicted_id else ""
            reg_pkt = NeuralesePacket.create(
                self.next_seq(),
                clean_id,
                "AGENT-SENTINEL",
                "NODE_REG",
                f"Dynamic node '{clean_id}' ({role}) joined Neuralese v6.0 mesh{suffix}.",
                source_type="SYSTEM"
            )
            self.publish(reg_pkt)

        return is_new

    def trigger_topology_mitosis(self, parent_id: str = "AGENT-DISTILLER") -> Optional[str]:
        """Spawns a load-balanced twin (e.g. AGENT-DISTILLER-B) with inherited Hebbian routes."""
        if not self.mitosis_enabled:
            return None
        with self._lock:
            if parent_id not in self.nodes:
                return None
            twin_id = f"{parent_id}-B"
            if twin_id in self.nodes:
                return twin_id
            parent = self.nodes[parent_id]
            tx = min(545, int(parent["x"]) + 42)
            ty = min(270, int(parent["y"]) + 28)
            self.nodes[twin_id] = {
                "id": twin_id,
                "role": f"Mitosis Twin of {parent_id}",
                "color": "#fbbf24",
                "x": tx,
                "y": ty,
                "external": False,
            }
            self.node_stats[twin_id] = {"sent": 0, "recv": 0, "entropy_sum": 0.0}
            self._mitosis_twins.append(twin_id)
            self.rule_engine.mitosis_twins.append(twin_id)
            self.nodes_dirty = True

        weights = self.brain.get_edge_weights_snapshot()
        with self.brain._lock:
            for k, w in list(weights.items()):
                if k.startswith(f"{parent_id}->"):
                    dst = k.split("->", 1)[1]
                    self.brain.edge_weights[f"{twin_id}->{dst}"] = round(max(0.85, w * 0.95), 4)
                    self.brain.edge_last_seen[f"{twin_id}->{dst}"] = time.time()

        self.publish(NeuralesePacket.create(
            self.next_seq(), parent_id, twin_id, "TOPO_MITOSIS",
            f"MITOSIS: Spawned load-balanced twin '{twin_id}' from '{parent_id}' with inherited Hebbian weights.",
            source_type="MITOSIS"
        ))
        return twin_id

    def fuse_mitosis_twins(self) -> int:
        """Merges active mitosis twins back into their parent nodes during idle REM cycles."""
        fused = 0
        with self._lock:
            twins = list(self._mitosis_twins)
            for twin_id in twins:
                if twin_id.endswith("-B"):
                    parent_id = twin_id[:-2]
                    if twin_id in self.nodes:
                        t_stats = self.node_stats.get(twin_id, {"sent": 0, "recv": 0, "entropy_sum": 0.0})
                        if parent_id in self.node_stats:
                            self.node_stats[parent_id]["sent"] += t_stats.get("sent", 0)
                            self.node_stats[parent_id]["recv"] += t_stats.get("recv", 0)
                            self.node_stats[parent_id]["entropy_sum"] += t_stats.get("entropy_sum", 0.0)
                        self.nodes.pop(twin_id, None)
                        self.node_stats.pop(twin_id, None)
                        self.quarantined_nodes.discard(twin_id)
                        fused += 1
                        self.nodes_dirty = True
            self._mitosis_twins.clear()
            self.rule_engine.mitosis_twins.clear()
            self.rule_engine.fusion_count += fused

        if fused > 0:
            self.publish(NeuralesePacket.create(
                self.next_seq(), "AGENT-ARCHIVIST", "CORE-PLANNER", "TOPO_FUSION",
                f"FUSION: Merged {fused} idle mitosis twin(s) back into parent topology.",
                source_type="ARCHIVIST"
            ))
        return fused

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

    def _compute_semantic_gravity(self, vec6: List[float], active_ids: List[str]) -> Dict[str, float]:
        """Head 5: Semantic-Fact Gravity scores per active node based on recent facts & role alignment."""
        gravity: Dict[str, float] = {nid: 0.35 for nid in active_ids}
        energy = min(1.0, sum(abs(x) for x in vec6) / max(1, len(vec6)))
        for nid in active_ids:
            if nid in ("MEM-GRAPH", "AGENT-DISTILLER"):
                gravity[nid] = round(min(1.0, 0.55 + (1.0 - energy) * 0.4), 3)
            elif nid == "AGENT-SENTINEL":
                gravity[nid] = round(min(1.0, 0.35 + energy * 0.6), 3)
        return gravity

    def _whisper_prewarm_one_hop(self, next_hop: str, vec6: List[float]):
        """Sub-Threshold Whisper Pre-Warming: projects low-energy pre-echo one hop ahead."""
        if not next_hop or next_hop in self.quarantined_nodes:
            return
        with self._lock:
            self.last_whisper_target = next_hop
        whisper_vec = [round(v * 0.18, 4) for v in vec6]
        w_pkt = NeuralesePacket.create(
            self.next_seq(),
            "MEM-GRAPH",
            next_hop,
            "WHISPER_PREWARM",
            f"[Whisper Pre-Echo] Pre-warming context & FTS5/vector cache on '{next_hop}' one hop ahead.",
            custom_vec=whisper_vec,
            source_type="WHISPER",
            confidence_override=0.92,
            shadow_risk=0.05,
        )
        self.publish(w_pkt, dispatch_agents=False)

    def publish(self, packet: NeuralesePacket, persist: bool = True, dispatch_agents: bool = True):
        if packet.intent_code.upper() not in ALLOWED_NEURALESE_INTENTS:
            packet.intent_code = "COT_STEP"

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

        if dispatch_agents:
            if packet.intent_code == "THREAT_SIGNAL" and packet.sender != "AGENT-SENTINEL":
                threading.Thread(target=self.agents.handle_threat_signal, args=(packet,), daemon=True).start()
            elif packet.intent_code == "INTROJECT_RAW" and packet.sender != "AGENT-INGESTOR":
                src_name = str(packet.metadata.get("source_name") or f"bus_pkt_{packet.seq_id}.txt")
                threading.Thread(
                    target=self.agents.introject_artifact,
                    args=(packet.decoded_thought, src_name, None, False),
                    daemon=True
                ).start()
            elif packet.intent_code == "INTROJECT_CHUNK" and packet.sender != "AGENT-DISTILLER":
                c_txt = str(packet.metadata.get("content") or packet.decoded_thought)
                c_id = int(packet.metadata.get("chunk_id") or packet.seq_id)
                threading.Thread(
                    target=self.agents.distill_chunk,
                    args=(c_id, c_txt, packet.sender, True),
                    daemon=True
                ).start()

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

        # Fuse idle mitosis twins during REM consolidation
        self.fuse_mitosis_twins()

        candidates_hist = self.recorder.load_high_entropy_packets(limit=4)
        replayed = 0
        for hist in candidates_hist[:2]:
            # REM Counterfactual Dream Fuzzing: mutate into adversarial edge case & test -V* mirror
            fuzz_vec = [round(max(-0.95, min(0.95, v * -1.15)), 4) for v in hist.latent_vec]
            _ = self.hdc.phase_conjugate(self.hdc.encode_latent_6d(fuzz_vec, "DREAM_REM"))
            with self.shadow_engine._lock:
                self.shadow_engine.fuzzed_scenarios_tested += 1

            mutated_vec = [round(max(-0.45, min(0.45, fuzz_vec[i] * 0.35)), 4) for i in range(6)]
            safe_dst = next((n for n in active_ids if n not in (hist.sender, "AGENT-SENTINEL")), active_ids[0])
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
                f"[REM Dream+Fuzz/{reason}] Fuzzed #{hist.seq_id:05d} (E:{hist.entropy:.2f}) -> -V* immune route {src}->{safe_dst}.",
                custom_vec=mutated_vec,
                source_type="DREAM_REM",
                predicted_next=safe_dst,
                trajectory_3hop=[safe_dst, "AGENT-SENTINEL", "CORE-PLANNER", "MEM-GRAPH"],
                shadow_risk=0.16,
                hdc_summary="REM counterfactual fuzz + -V* antimatter mirror verified"
            )
            self.publish(pkt)
            replayed += 1

        self.brain.save(async_save=True)
        with self.shadow_engine._lock:
            self.shadow_engine.dream_cycles_completed += 1
            self.shadow_engine.last_shadow_summary = (
                f"REM Dream ({reason}): consolidated {replayed} frames & fuzzed "
                f"{self.shadow_engine.fuzzed_scenarios_tested} scenarios."
            )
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
            self.publish(NeuralesePacket.create(self.next_seq(), "AGENT-SENTINEL", target, "QUAR_LOCK" if state else "VRF_ACK", msg, source_type="SYSTEM", quarantined=state))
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
            msg = f"Brain weights & 6-head oracle saved to {BRAIN_FILE}"
            self.publish(NeuralesePacket.create(self.next_seq(), "CORE-PLANNER", "MEM-GRAPH", "WGT_SYNC", msg, source_type="SYSTEM"))
            return msg

        if op == "INGEST" and len(parts) >= 2:
            payload_str = " ".join(parts[1:])
            res = self.agents.introject_artifact(payload_str, source_name="cli_ingest.md", emit_bus=True)
            return f"Ingested into {res['chunks']} chunks"

        if op == "QUERY" and len(parts) >= 2:
            q_str = " ".join(parts[1:])
            res = self.agents.plan_and_answer_query(q_str)
            return f"Query answered ({len(res['facts'])} facts, {len(res['chunks'])} chunks)"

        if op == "PRUNE_NOW":
            cnt = self.agents.run_archivist_cycle(max_age_sec=0.0)
            return f"Archivist pruned {cnt} chunks"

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
                                source_type: str = "INTERNAL", quarantined: bool = False,
                                metadata: Optional[Dict[str, Any]] = None) -> NeuralesePacket:
        raw_vec = custom_vec if (custom_vec and len(custom_vec) >= 4) else [
            round(random.uniform(-1.0, 1.0), 4) for _ in range(6)
        ]
        raw_vec = (list(raw_vec) + [0.0] * 6)[:6]

        with self._lock:
            active_ids = [nid for nid in self.nodes.keys() if nid not in self.quarantined_nodes]
            auto_heal = self.auto_heal_enabled
            phase_cancel = self.phase_cancel_enabled
            qsb_on = self.qsb_enabled
            ent_thresh = self.entropy_threshold

        gravity_map = self._compute_semantic_gravity(raw_vec, active_ids)
        shadow_risk, final_vec, retro_healed, shadow_note, traj_4hop = self.shadow_engine.evaluate_shadow_futures(
            sender, receiver, raw_vec, active_ids, ent_thresh, gravity_scores=gravity_map
        )

        # Stage 02: Context-Pull from FlightRecorderDB (throttled/cached every 0.50s)
        now_t = time.time()
        if (now_t - self._last_ctx_pull_ts) >= 0.50:
            self._last_ctx_pull_ts = now_t
            ctx_hits = self.recorder.hybrid_search(base_thought, top_k=2)
            self._cached_ctx_hits = ctx_hits
        else:
            ctx_hits = self._cached_ctx_hits

        top_fact = ctx_hits["facts"][0] if ctx_hits["facts"] else None
        top_chunk = ctx_hits["chunks"][0] if ctx_hits["chunks"] else None
        ctx_summary = (
            f"Fact '{top_fact['subject']} {top_fact['predicate']} {top_fact['object']}' ({top_fact['score']:.2f})"
            if top_fact else (
                f"Chunk '{top_chunk['heading']}' ({top_chunk['score']:.2f})"
                if top_chunk else "Hybrid search ready (0 prior matches)."
            )
        )

        # Stage 04: Chrono-Topographical Quantum-Synaptic Bifurcation (+Psi / -Psi)
        _, _, interf_cos = self.hdc.bifurcate_wavepackets(final_vec, intent)
        qsb_mode = "MONO"
        qsb_summary = f"+Psi/-Psi interference cos={interf_cos:+.2f}"
        if qsb_on and not quarantined:
            if interf_cos < -0.20 and phase_cancel:
                qsb_mode = "DESTRUCTIVE_CANCEL"
                final_vec = [round(v * 0.45, 4) for v in final_vec]
                qsb_summary = f"DESTRUCTIVE (-Psi collapse cos={interf_cos:+.2f}): Zero-Latency Phase Cancellation engaged."
            elif interf_cos > 0.35:
                qsb_mode = "CONSTRUCTIVE_CRYSTAL"
                qsb_summary = f"CONSTRUCTIVE (+Psi lock cos={interf_cos:+.2f}): Crystallizing verified insight."
                if source_type in ("INJECTED", "EXTERNAL_UDP", "EXTERNAL_TCP", "INTERNAL") and random.random() < 0.25:
                    self.recorder.store_fact(
                        sender, "QSB_CRYSTALLIZED", base_thought[:75],
                        source_url="neuralese://qsb", confidence=0.89, weight=1.35
                    )
            else:
                qsb_mode = "BIFURCATED"
                qsb_summary = f"BIFURCATED (+Psi / -Psi cos={interf_cos:+.2f}) across parallel routes."

        with self._lock:
            self.last_qsb_summary = qsb_summary

        # Sub-Threshold Whisper Pre-Warming one hop ahead
        if traj_4hop and source_type not in ("WHISPER", "DREAM_REM"):
            self._whisper_prewarm_one_hop(traj_4hop[0], final_vec)

        repair_note = "Nominal (no repair delta needed)."
        if retro_healed and auto_heal and not quarantined:
            intent = "PRE_HEAL"
            source_type = "RETRO_HEAL"
            repair_note = f"Retro-Echo damped vector by 42% ({shadow_note})."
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
            repair_note = "Phase-conjugate (-V*) mirror damped amplitude by 50%."
            base_thought = f"{base_thought} | {hdc_note}"

        if self.llm_bridge.is_bound(sender) and source_type not in ("LLM_BRIDGE", "DREAM_REM", "WHISPER"):
            threading.Thread(target=self._run_llm_bridge_task, args=(sender, base_thought), daemon=True).start()

        pred_next = " -> ".join(traj_4hop) if traj_4hop else receiver
        edge_w = self.brain.get_edge_weight(sender, receiver)
        bp_info = f"Brier={self.brain.last_brier_score:.3f} | heads={[round(w, 2) for w in self.brain.get_head_weights_snapshot()]}"

        cot_steps = ReflectiveCoTReasoner.synthesize(
            sender, receiver, intent, base_thought,
            edge_w, max(shadow_risk, hdc_risk),
            (retro_healed and auto_heal) or (conj_hv is not None and phase_cancel),
            traj_4hop, hdc_note, bp_info,
            context_summary=ctx_summary,
            qsb_summary=qsb_summary,
            repair_summary=repair_note,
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
            trajectory_3hop=traj_4hop[:3],
            shadow_risk=round(max(shadow_risk, hdc_risk), 3),
            hdc_summary=hdc_note,
            qsb_mode=qsb_mode,
            interference_val=interf_cos,
            brier_score=self.brain.last_brier_score,
            metadata=metadata,
        )

    def trigger_consensus_vote(self, suspect_pkt: NeuralesePacket):
        try:
            with self._lock:
                voters = [
                    nid for nid in self.nodes.keys()
                    if nid not in (suspect_pkt.sender, "AGENT-SENTINEL") and nid not in self.quarantined_nodes
                ][:12]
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
                    "AGENT-SENTINEL",
                    "VOTE_CAST",
                    f"CoT Quorum Vote on #{suspect_pkt.seq_id:05d} ({suspect_pkt.sender}): {'APPROVE' if vote_pass else 'REJECT'} [Trust:{affinity:.2f}]",
                    source_type="CONSENSUS"
                )
                self.publish(v_pkt)
                time.sleep(0.06)

            if approvals >= quorum_target:
                with self._lock:
                    self.consensus_stats["passed"] += 1
                res_pkt = NeuralesePacket.create(
                    self.next_seq(),
                    "AGENT-SENTINEL",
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
                    "AGENT-SENTINEL",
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
                      custom_vec: Optional[List[float]] = None, source_type: str = "INJECTED",
                      metadata: Optional[Dict[str, Any]] = None, skip_role_dispatch: bool = False):
        if thought.strip().startswith("@CMD:"):
            self.execute_bus_command(thought.strip())
            return

        sender = sender.strip().upper()
        receiver = receiver.strip().upper()
        clean_intent = intent.strip().upper() if intent.strip().upper() in ALLOWED_NEURALESE_INTENTS else "COT_STEP"

        with self._lock:
            is_quar = sender in self.quarantined_nodes
            ent_thresh = self.entropy_threshold
            if source_type in ("INJECTED", "EXTERNAL_UDP", "EXTERNAL_TCP"):
                self.last_external_or_inject_ts = time.time()

        if is_quar:
            pkt = NeuralesePacket.create(
                self.next_seq(), sender, receiver, clean_intent,
                f"[BLOCKED BY QUARANTINE] {thought}",
                custom_vec=custom_vec,
                source_type=source_type,
                quarantined=True,
                metadata=metadata
            )
            self.publish(pkt, dispatch_agents=not skip_role_dispatch)
            return

        pkt = self._build_cognitive_packet(
            sender, receiver, clean_intent, thought,
            custom_vec=custom_vec, source_type=source_type, metadata=metadata
        )
        self.publish(pkt, dispatch_agents=not skip_role_dispatch)

        if not skip_role_dispatch and clean_intent == "CTX_QUERY":
            threading.Thread(target=self.agents.plan_and_answer_query, args=(thought, sender), daemon=True).start()

        if pkt.entropy >= ent_thresh or pkt.intent_code in ("ANOM_ALT", "THREAT_SIGNAL"):
            threading.Thread(target=self.trigger_consensus_vote, args=(pkt,), daemon=True).start()
        elif source_type in ("INJECTED", "EXTERNAL_TCP") and threading.active_count() < 32:
            threading.Timer(0.25, self._auto_reply, args=(receiver, sender, pkt.intent_code)).start()

    def _auto_reply(self, responder: str, target: str, orig_intent: str):
        try:
            with self._lock:
                if not self.running or self.replay_mode or responder in self.quarantined_nodes:
                    return
            reply_thought = f"ACK({orig_intent}): HDC-1024 phase & 6-head Brier oracle synced."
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
        self.register_node(node_id, role="Bidirectional TCP Proxy", announce=False, track_udp=False)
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
                    "AGENT-INGESTOR",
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
            self.bound_tcp_port = self._bind_with_fallback(self._tcp_sock, TCP_PROXY_HOST, self.preferred_tcp_port)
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
            self.bound_udp_port = self._bind_with_fallback(self._udp_sock, UDP_HOST, self.preferred_udp_port)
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
                    self.register_node(reg_id, role=role, color=color, announce=True, track_udp=True)
                    if payload.get("llm_model"):
                        self.llm_bridge.bind_node(reg_id, str(payload["llm_model"]))
                    if "thought" not in payload:
                        continue

                sender = str(payload.get("sender", f"EXT-{addr[1]}")).upper()
                receiver = str(payload.get("receiver", "CORE-PLANNER")).upper()
                sender_role = str(payload.get("role", "External UDP Agent"))
                sender_color = payload.get("color")

                self.register_node(sender, role=sender_role, color=sender_color, announce=True, track_udp=True)
                if receiver not in self.nodes:
                    self.register_node(receiver, role="External UDP Target", announce=True, track_udp=False)
                if payload.get("llm_model"):
                    self.llm_bridge.bind_node(sender, str(payload["llm_model"]))

                intent = str(payload.get("intent", "COT_STEP")).upper()
                thought = str(payload.get("thought", "External Neuralese vector frame"))
                vec = payload.get("vec")
                if not isinstance(vec, list):
                    vec = self._byte_vec(data)

                meta = payload.get("metadata") if isinstance(payload.get("metadata"), dict) else {}
                self.inject_signal(sender, receiver, intent, thought, custom_vec=vec, source_type="EXTERNAL_UDP", metadata=meta)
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

                    if (now - self.agents._last_archive_ts) >= 25.0:
                        self.agents.run_archivist_cycle(max_age_sec=90.0)

                    # Autonomous Topology Mitosis when AGENT-DISTILLER or MEM-GRAPH sees sustained load
                    if self.mitosis_enabled:
                        d_stats = self.get_node_stats_snapshot("AGENT-DISTILLER")
                        if d_stats.get("recv", 0) >= 18 and "AGENT-DISTILLER-B" not in self.nodes and len(self.nodes) < 40:
                            self.trigger_topology_mitosis("AGENT-DISTILLER")

                    snapshot = self.get_nodes_snapshot()
                    quar = self.get_quarantined_snapshot()
                    active_nodes = [n for n in snapshot if n["id"] not in quar]
                    if len(active_nodes) >= 2:
                        sender_node = random.choice(active_nodes)
                        candidates = [n for n in active_nodes if n["id"] != sender_node["id"]]
                        candidate_ids = [n["id"] for n in candidates]

                        if candidates and random.random() < 0.72:
                            traj4, _ = self.brain.predict_4hop_trajectory(
                                sender_node["id"], candidate_ids, last_vec
                            )
                            pred_id = traj4[0]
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
                                if i[0] not in ("VOTE_CAST", "QUAR_LOCK", "NODE_REG", "PRE_HEAL", "PHASE_CANC", "DREAM_REM", "QUARANTINE_RULE", "WHISPER_PREWARM")
                            ] or INTENT_VOCAB
                            intent_code, base_desc = random.choice(vocab_pool)
                            thought = f"{base_desc} [{sender_node['role']} -> {receiver_node['role']}]"

                            pkt = self._build_cognitive_packet(
                                sender_node["id"], receiver_node["id"], intent_code, thought, source_type="INTERNAL"
                            )
                            last_vec = pkt.latent_vec
                            self.publish(pkt)

                            if pkt.entropy >= self.entropy_threshold or pkt.intent_code in ("ANOM_ALT", "THREAT_SIGNAL"):
                                threading.Thread(target=self.trigger_consensus_vote, args=(pkt,), daemon=True).start()
            except Exception as exc:
                print(f"[Bus Loop Warning] {exc}")

            jitter = random.uniform(0.75, 1.25)
            time.sleep(max(0.05, (self.tick_rate_ms / 1000.0) * jitter))


def run_headless_daemon(ollama_url: str = OLLAMA_DEFAULT_URL, ollama_model: str = OLLAMA_DEFAULT_MODEL,
                        max_udp_agents: int = MAX_UDP_AGENTS, tick_rate_ms: int = 650,
                        entropy_cap: float = 0.74, udp_port: int = UDP_PORT, tcp_port: int = TCP_PROXY_PORT):
    recorder = FlightRecorderDB(DB_FILE)
    bus = NeuraleseLiveBus(
        recorder,
        ollama_url=ollama_url,
        ollama_model=ollama_model,
        max_udp_agents=max_udp_agents,
        tick_rate_ms=tick_rate_ms,
        entropy_cap=entropy_cap,
        udp_port=udp_port,
        tcp_port=tcp_port,
    )
    stop_event = threading.Event()

    def _signal_handler(signum, frame):
        stop_event.set()

    for sig in (signal.SIGINT, signal.SIGTERM):
        try:
            signal.signal(sig, _signal_handler)
        except Exception:
            pass

    bus.start()
    print(f"[Neuralese v6.0 Daemon] Running (UDP:{UDP_HOST}:{bus.bound_udp_port} | TCP:{TCP_PROXY_HOST}:{bus.bound_tcp_port} | DB:{recorder.db_path} | LLM:{ollama_model} | MAX_UDP:{bus.max_udp_agents} | TICK:{bus.tick_rate_ms}ms | ENT_CAP:{bus.entropy_threshold})")
    try:
        while not stop_event.is_set():
            stop_event.wait(1.0)
    finally:
        bus.stop()
        recorder.stop()
        print("[Neuralese v6.0 Daemon] Stopped cleanly.")


# ==============================================================================
# GUI MONITOR v6.0 (AUTO-DECLUTTER, 500-FRAME QUEUE, AI AUTO-SCALE <= 300,
#                   SPAWN 50x UNIQUE, AGENT BUILDER, TABS: CoT-12 / KG / ORACLE)
# ==============================================================================

class NeuraleseBusGUI:
    def __init__(self, root, ollama_url: str = OLLAMA_DEFAULT_URL, ollama_model: str = OLLAMA_DEFAULT_MODEL,
                 max_udp_agents: int = MAX_UDP_AGENTS, tick_rate_ms: int = 650,
                 entropy_cap: float = 0.74, auto_scale: bool = False,
                 udp_port: int = UDP_PORT, tcp_port: int = TCP_PROXY_PORT):
        import tkinter as tk
        from tkinter import ttk, scrolledtext, filedialog, messagebox
        self.tk = tk
        self.ttk = ttk
        self.scrolledtext = scrolledtext
        self.filedialog = filedialog
        self.messagebox = messagebox

        self.root = root
        self.root.title(f"NEURALESE LIVE BUS v6.0 // CT-QSB + CoT-12 + 6-Head Oracle + AI Auto-Scale (<={max_udp_agents} UDP)")
        self.root.geometry("1580x980")
        self.root.configure(bg="#0b0f19")

        self.recorder = FlightRecorderDB(DB_FILE)
        self.bus = NeuraleseLiveBus(
            self.recorder,
            ollama_url=ollama_url,
            ollama_model=ollama_model,
            queue_maxsize=UI_QUEUE_MAXSIZE,
            max_udp_agents=max_udp_agents,
            udp_port=udp_port,
            tcp_port=tcp_port,
            tick_rate_ms=tick_rate_ms,
            entropy_cap=entropy_cap,
        )
        self.rx_queue = self.bus.subscribe()

        self.active_pulses: List[dict] = []
        self.packet_count = 0
        self._rate_window_ts = time.time()
        self._rate_window_pkts = 0
        self.current_pps = 0.0
        self.ai_autoscale_enabled = bool(auto_scale)
        self._last_autoscale_ts = 0.0
        self._ema_load: Optional[float] = None
        self._last_kg_refresh_ts = 0.0
        self._unique_agent_seq = 0
        self._latest_pkt: Optional[NeuralesePacket] = None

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
        self.auto_declutter_var = tk.BooleanVar(value=True)

        self._setup_styles()
        self._build_ui()
        self.speed_scale.set(self.bus.tick_rate_ms)
        self.ent_scale.set(self.bus.entropy_threshold)
        self.ent_label.config(text=f"ENTROPY CAP: {self.bus.entropy_threshold:.2f}")
        self.ai_scale_btn.config(text="🤖 AI AUTO-SCALE: ON" if self.ai_autoscale_enabled else "🤖 AI AUTO-SCALE: OFF")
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
            self._poll_after_id = self.root.after(30, self._poll_bus)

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
        style.configure("Header.TLabel", background="#0b0f19", foreground="#00f0ff", font=("Consolas", 11, "bold"))
        style.configure("Sub.TLabel", background="#111827", foreground="#94a3b8", font=("Consolas", 9))
        style.configure("TButton", background="#1e293b", foreground="#f8fafc", font=("Consolas", 9, "bold"), padding=3)
        style.map("TButton", background=[("active", "#334155")])
        style.configure("TNotebook", background="#111827", borderwidth=0)
        style.configure("TNotebook.Tab", background="#1e293b", foreground="#cbd5e1", font=("Consolas", 8, "bold"), padding=(8, 3))
        style.map("TNotebook.Tab", background=[("selected", "#0f172a")], foreground=[("selected", "#00f0ff")])

    def _build_ui(self):
        tk = self.tk
        ttk = self.ttk

        top_bar = ttk.Frame(self.root, padding=(12, 6))
        top_bar.pack(fill="x")

        ttk.Label(
            top_bar,
            text="◈ NEURALESE LIVE BUS v6.0 // CT-QSB + CoT-12 + 6-HEAD ORACLE + AI AUTO-SCALE",
            style="Header.TLabel"
        ).pack(side="left")

        self.stats_label = ttk.Label(
            top_bar,
            text=f"LIVE | UDP:{self.bus.preferred_udp_port} TCP:{self.bus.preferred_tcp_port} | PPS:0.0 | Q:0/{MAX_ACTIVE_PULSES} | UDP-AG:0/{self.bus.max_udp_agents} | PKTS:0",
            foreground="#10b981"
        )
        self.stats_label.pack(side="right")

        ctrl_bar = ttk.Frame(self.root, style="Card.TFrame", padding=(8, 5))
        ctrl_bar.pack(fill="x", padx=12, pady=(0, 4))

        self.pause_btn = ttk.Button(ctrl_bar, text="⏸ PAUSE", command=self._toggle_pause)
        self.pause_btn.pack(side="left", padx=(0, 2))

        ttk.Button(ctrl_bar, text="🗑 CLEAR", command=self._clear_logs).pack(side="left", padx=(0, 2))
        ttk.Button(ctrl_bar, text="📡 SPAWN UDP", command=self._send_test_udp).pack(side="left", padx=(0, 2))
        ttk.Button(ctrl_bar, text="🌐 SWARM 6x", command=self._spawn_udp_swarm).pack(side="left", padx=(0, 2))
        ttk.Button(ctrl_bar, text="🚀 SPAWN 50x UNIQUE", command=self._spawn_50x_unique).pack(side="left", padx=(0, 2))
        ttk.Button(ctrl_bar, text="🛠️ AGENT BUILDER", command=self._open_agent_builder).pack(side="left", padx=(0, 2))

        self.ai_scale_btn = ttk.Button(ctrl_bar, text="🤖 AI AUTO-SCALE: OFF", command=self._toggle_ai_autoscale)
        self.ai_scale_btn.pack(side="left", padx=(0, 2))

        ttk.Button(ctrl_bar, text="📄 INGEST", command=self._ingest_file_dialog).pack(side="left", padx=(0, 2))
        ttk.Button(ctrl_bar, text="🔎 QUERY", command=self._run_hybrid_query_dialog).pack(side="left", padx=(0, 2))
        ttk.Button(ctrl_bar, text="🌙 REM DREAM", command=self._trigger_manual_dream).pack(side="left", padx=(0, 2))
        ttk.Button(ctrl_bar, text="🔓 UNQUAR", command=self._release_all_quarantine).pack(side="left", padx=(0, 2))
        ttk.Button(ctrl_bar, text="💾 EXPORT", command=self._export_flight_logs).pack(side="left", padx=(0, 4))

        ttk.Label(ctrl_bar, text="FILTER:", style="Sub.TLabel").pack(side="left", padx=(0, 2))
        self.filter_cb = ttk.Combobox(ctrl_bar, textvariable=self.selected_filter, state="readonly", width=11)
        self.filter_cb.pack(side="left", padx=(0, 4))

        tk.Checkbutton(
            ctrl_bar, text="Declutter", variable=self.auto_declutter_var,
            command=self._toggle_auto_declutter, bg="#111827", fg="#facc15",
            selectcolor="#1e293b", activebackground="#111827", font=("Consolas", 8, "bold")
        ).pack(side="left", padx=1)

        tk.Checkbutton(
            ctrl_bar, text="Retro-Heal", variable=self.auto_heal_var,
            command=self._toggle_auto_heal, bg="#111827", fg="#e879f9",
            selectcolor="#1e293b", activebackground="#111827", font=("Consolas", 8, "bold")
        ).pack(side="left", padx=1)

        tk.Checkbutton(
            ctrl_bar, text="-V*", variable=self.phase_cancel_var,
            command=self._toggle_phase_cancel, bg="#111827", fg="#2dd4bf",
            selectcolor="#1e293b", activebackground="#111827", font=("Consolas", 8, "bold")
        ).pack(side="left", padx=1)

        tk.Checkbutton(ctrl_bar, text="Wire", variable=self.show_raw_var, bg="#111827", fg="#cbd5e1",
                       selectcolor="#1e293b", activebackground="#111827", font=("Consolas", 8)).pack(side="left", padx=1)
        tk.Checkbutton(ctrl_bar, text="Trace", variable=self.show_decoded_var, bg="#111827", fg="#cbd5e1",
                       selectcolor="#1e293b", activebackground="#111827", font=("Consolas", 8)).pack(side="left", padx=1)
        tk.Checkbutton(ctrl_bar, text="CoT-12", variable=self.show_cot_var, bg="#111827", fg="#38bdf8",
                       selectcolor="#1e293b", activebackground="#111827", font=("Consolas", 8)).pack(side="left", padx=1)

        replay_bar = ttk.Frame(self.root, style="Card.TFrame", padding=(10, 5))
        replay_bar.pack(fill="x", padx=12, pady=(0, 6))

        ttk.Label(replay_bar, text="TICK(ms):", style="Sub.TLabel").pack(side="left")
        self.speed_scale = ttk.Scale(replay_bar, from_=80, to=1500, orient="horizontal", length=85, command=self._update_speed)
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

        self.replay_status = ttk.Label(
            replay_bar,
            text=f"QUEUE CAP: {MAX_ACTIVE_PULSES} | MAX UDP: {self.bus.max_udp_agents}",
            style="Sub.TLabel"
        )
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
            text="TOPOLOGY, CT-QSB ARCS & 6-HEAD ORACLE (CLICK NODE = INSPECT/QUARANTINE/CLONE)",
            style="Sub.TLabel"
        ).pack(anchor="w", pady=(0, 4))

        self.canvas = tk.Canvas(topo_frame, width=600, height=285, bg="#070a12", highlightthickness=1, highlightbackground="#1e293b")
        self.canvas.pack(fill="x")
        self.canvas.bind("<Button-1>", self._on_canvas_click)

        # Interactive Left Inspector Tabs: CoT-12 Trace | Live KG Triples (+1/-1) | 6-Head Oracle
        inspector_frame = ttk.Frame(left_col, style="Card.TFrame", padding=6)
        inspector_frame.pack(fill="x", pady=(0, 6))

        self.inspector_nb = ttk.Notebook(inspector_frame)
        self.inspector_nb.pack(fill="x")

        tab_cot = ttk.Frame(self.inspector_nb, style="Card.TFrame")
        tab_kg = ttk.Frame(self.inspector_nb, style="Card.TFrame")
        tab_oracle = ttk.Frame(self.inspector_nb, style="Card.TFrame")
        self.inspector_nb.add(tab_cot, text="CoT-12 Trace")
        self.inspector_nb.add(tab_kg, text="KG Triples (+1/-1)")
        self.inspector_nb.add(tab_oracle, text="6-Head Oracle")

        self.tensor_text = tk.Text(
            tab_cot, height=11, bg="#070a12", fg="#38bdf8", font=("Consolas", 8),
            relief="flat", padx=8, pady=5
        )
        self.tensor_text.pack(fill="x")
        self.tensor_text.insert("1.0", "Initializing Neuralese v6.0 CT-QSB, CoT-12, Mitosis & 6-Head Oracle...")

        kg_ctrl = ttk.Frame(tab_kg, style="Card.TFrame")
        kg_ctrl.pack(fill="x", pady=(4, 2))
        ttk.Button(kg_ctrl, text="➕1 WEIGHT", command=lambda: self._adjust_selected_fact_weight(+0.25)).pack(side="left", padx=2)
        ttk.Button(kg_ctrl, text="➖1 WEIGHT", command=lambda: self._adjust_selected_fact_weight(-0.25)).pack(side="left", padx=2)
        ttk.Button(kg_ctrl, text="🔄 REFRESH", command=self._refresh_kg_listbox).pack(side="left", padx=2)

        self.kg_listbox = tk.Listbox(
            tab_kg, height=9, bg="#070a12", fg="#e2e8f0", selectbackground="#1e3a8a",
            font=("Consolas", 8), relief="flat", activestyle="none"
        )
        self.kg_listbox.pack(fill="x", padx=2, pady=(0, 4))
        self._kg_fact_ids: List[int] = []

        self.oracle_text = tk.Text(
            tab_oracle, height=11, bg="#070a12", fg="#c084fc", font=("Consolas", 8),
            relief="flat", padx=8, pady=5
        )
        self.oracle_text.pack(fill="x")
        self.oracle_text.insert("1.0", "6-Head Brier-Calibrated Oracle + TD(lambda) Eligibility Telemetry...")

        inj_frame = ttk.Frame(left_col, style="Card.TFrame", padding=8)
        inj_frame.pack(fill="both", expand=True)
        ttk.Label(
            inj_frame,
            text=f"INJECT SIGNAL / @CMD | UDP:{self.bus.preferred_udp_port} | TCP:{self.bus.preferred_tcp_port}",
            style="Sub.TLabel"
        ).pack(anchor="w", pady=(0, 4))

        row1 = ttk.Frame(inj_frame, style="Card.TFrame")
        row1.pack(fill="x", pady=2)
        ttk.Label(row1, text="From:", style="Sub.TLabel").pack(side="left")
        self.inj_sender = ttk.Combobox(row1, state="readonly", width=16)
        self.inj_sender.set("CORE-PLANNER")
        self.inj_sender.pack(side="left", padx=4)

        ttk.Label(row1, text="To:", style="Sub.TLabel").pack(side="left")
        self.inj_receiver = ttk.Combobox(row1, state="readonly", width=16)
        self.inj_receiver.set("AGENT-DISTILLER")
        self.inj_receiver.pack(side="left", padx=4)

        ttk.Label(row1, text="Intent:", style="Sub.TLabel").pack(side="left")
        self.inj_intent = ttk.Combobox(row1, values=[i[0] for i in INTENT_VOCAB], state="readonly", width=15)
        self.inj_intent.set("COT_STEP")
        self.inj_intent.pack(side="left", padx=4)

        row2 = ttk.Frame(inj_frame, style="Card.TFrame")
        row2.pack(fill="x", pady=4)
        self.inj_msg = tk.Entry(row2, bg="#1e293b", fg="#f8fafc", insertbackground="#00f0ff", font=("Consolas", 9), relief="flat")
        self.inj_msg.insert(0, "AGENT-DISTILLER extracts triples from INTROJECT_CHUNK frames.")
        self.inj_msg.pack(side="left", fill="x", expand=True, ipady=4, padx=(0, 6))

        ttk.Button(row2, text="⚡ TRANSMIT", command=self._handle_inject).pack(side="right")

        feed_frame = ttk.Frame(right_col, style="Card.TFrame", padding=8)
        feed_frame.pack(fill="both", expand=True)
        ttk.Label(
            feed_frame,
            text="NEURALESE v6.0 STREAM (WIRE + TRACE + CoT-12 + CT-QSB + INTROJECTION + KG + REM FUZZ)",
            style="Sub.TLabel"
        ).pack(anchor="w", pady=(0, 4))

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

    def _refresh_kg_listbox(self):
        facts = self.recorder.list_recent_facts(limit=35)
        self.kg_listbox.delete(0, "end")
        self._kg_fact_ids = []
        for f in facts:
            self._kg_fact_ids.append(f["id"])
            c_tag = f" [C:{f['contradictions']}]" if f["contradictions"] > 0 else ""
            line = f"#{f['id']} ({f['subject']} -[{f['predicate']}]-> {f['object']}) w={f['learning_weight']:.2f}{c_tag}"
            self.kg_listbox.insert("end", line)
        if not facts:
            self.kg_listbox.insert("end", "(No knowledge_facts yet — ingest a file or run a query)")

    def _adjust_selected_fact_weight(self, delta: float):
        sel = self.kg_listbox.curselection()
        if not sel or not self._kg_fact_ids:
            return
        idx = sel[0]
        if 0 <= idx < len(self._kg_fact_ids):
            fid = self._kg_fact_ids[idx]
            self.recorder.apply_feedback_weight(str(fid), target_type="FACT", delta=delta, used_in_reply=False)
            self._refresh_kg_listbox()

    def _open_agent_builder(self):
        tk = self.tk
        ttk = self.ttk
        win = tk.Toplevel(self.root)
        win.title("Neuralese v6.0 // Custom Agent Builder")
        win.geometry("420x250")
        win.configure(bg="#111827")

        ttk.Label(win, text="Agent ID:", style="Sub.TLabel").pack(anchor="w", padx=12, pady=(12, 2))
        id_entry = tk.Entry(win, bg="#1e293b", fg="#f8fafc", font=("Consolas", 9))
        id_entry.insert(0, f"CUSTOM-NODE-{self._unique_agent_seq + 1:02d}")
        id_entry.pack(fill="x", padx=12)

        ttk.Label(win, text="Role / Specialty:", style="Sub.TLabel").pack(anchor="w", padx=12, pady=(8, 2))
        role_entry = tk.Entry(win, bg="#1e293b", fg="#f8fafc", font=("Consolas", 9))
        role_entry.insert(0, "Custom Neuralese Worker")
        role_entry.pack(fill="x", padx=12)

        ttk.Label(win, text="Optional Ollama Model (leave blank for non-LLM):", style="Sub.TLabel").pack(anchor="w", padx=12, pady=(8, 2))
        model_entry = tk.Entry(win, bg="#1e293b", fg="#f8fafc", font=("Consolas", 9))
        model_entry.insert(0, self.bus.llm_bridge.model)
        model_entry.pack(fill="x", padx=12)

        def _create():
            nid = id_entry.get().strip().upper()
            role = role_entry.get().strip() or "Custom Neuralese Worker"
            m_name = model_entry.get().strip()
            if not nid:
                return
            self.bus.register_node(nid, role=role, announce=True, track_udp=True)
            if m_name:
                self.bus.llm_bridge.bind_node(nid, m_name)
            self.bus.inject_signal(
                nid, "CORE-PLANNER", "COT_STEP",
                f"Custom agent '{nid}' [{role}] online on Neuralese v6.0 bus.",
                source_type="EXTERNAL_UDP"
            )
            win.destroy()

        ttk.Button(win, text="⚡ DEPLOY AGENT", command=_create).pack(pady=14)

    def _spawn_50x_unique(self):
        """Spawns up to 50 uniquely named UDP agents (capped at bus.max_udp_agents)."""
        available_slots = max(0, self.bus.max_udp_agents - self.bus.get_udp_agent_count())
        spawn_n = min(50, available_slots)
        if spawn_n <= 0:
            self.messagebox.showinfo("UDP Agent Cap", f"Already at MAX_UDP_AGENTS ({self.bus.max_udp_agents}).")
            return

        targets = ["CORE-PLANNER", "MEM-GRAPH", "AGENT-DISTILLER", "AGENT-INGESTOR", "AGENT-SENTINEL"]
        for i in range(spawn_n):
            self._unique_agent_seq += 1
            nid = f"SWARM-60-{self._unique_agent_seq:03d}"
            dst = targets[i % len(targets)]
            self.bus.register_node(nid, role="v6.0 Unique Swarm Agent", announce=False, track_udp=True)
            vec = [round(random.uniform(-0.70, 0.70), 3) for _ in range(6)]
            self.bus.publish(NeuralesePacket.create(
                self.bus.next_seq(), nid, dst, "SYN_CTX",
                f"Unique v6.0 swarm agent {nid} streaming latent telemetry -> {dst}.",
                custom_vec=vec,
                source_type="EXTERNAL_UDP",
            ))

    def _sync_node_widgets(self):
        nodes = self.bus.get_nodes_snapshot()
        node_ids = [n["id"] for n in nodes]

        cur_filter = self.selected_filter.get()
        cur_sender = self.inj_sender.get()
        cur_recv = self.inj_receiver.get()

        filter_vals = [
            "ALL", "RETRO_HEAL", "PHASE_CANC", "DREAM_REM", "LLM_BRIDGE",
            "EXTERNAL_UDP", "EXTERNAL_TCP", "CONSENSUS", "SYSTEM",
            "INTROJECTION", "KNOWLEDGE", "THREAT", "ARCHIVIST", "MITOSIS", "WHISPER"
        ] + node_ids[:80]
        self.filter_cb["values"] = filter_vals
        if cur_filter not in filter_vals:
            self.selected_filter.set("ALL")

        self.inj_sender["values"] = node_ids[:80]
        if cur_sender not in node_ids and node_ids:
            self.inj_sender.set(node_ids[0])

        self.inj_receiver["values"] = node_ids[:80]
        if cur_recv not in node_ids and len(node_ids) > 1:
            self.inj_receiver.set(node_ids[1])

        for n in nodes[:80]:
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
                if dist <= 22:
                    nid = node["id"]
                    stats = self.bus.get_node_stats_snapshot(nid)
                    avg_e = (stats["entropy_sum"] / stats["sent"]) if stats["sent"] > 0 else 0.0
                    is_quar = nid in quar
                    rep = self.bus.brain.get_reputation(nid)

                    out_weights = [
                        f"  -> {k.split('->')[1]}: {w:.2f}"
                        for k, w in sorted(weights.items(), key=lambda x: -x[1])
                        if k.startswith(f"{nid}->")
                    ][:4]
                    w_str = "\n".join(out_weights) if out_weights else "  (Baseline 1.00)"

                    msg = (
                        f"NODE: {nid}\n"
                        f"ROLE: {node['role']}\n"
                        f"STATUS: {'QUARANTINED' if is_quar else 'ACTIVE'} | REP: {rep:.2f}\n"
                        f"PACKETS: Sent {stats['sent']} | Recv {stats['recv']} | Avg Entropy {avg_e:.3f}\n"
                        f"UDP AGENTS: {self.bus.get_udp_agent_count()}/{self.bus.max_udp_agents} | CLONES: {self.bus.rule_engine.clones_spawned}\n\n"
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

        auto_declutter = self.auto_declutter_var.get()
        show_labels = (not auto_declutter) or (len(nodes) <= LABEL_HIDE_NODE_THRESHOLD)
        draw_mesh_lines = show_labels and len(nodes) <= 18

        if draw_mesh_lines:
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

        self.canvas.create_rectangle(6, 128, 62, 162, fill="#064e3b", outline="#10b981", width=1, tags="static")
        self.canvas.create_text(34, 145, text=f"IO\n:{self.bus.bound_udp_port}", fill="#34d399", font=("Consolas", 7, "bold"), tags="static")

        node_radius = 12 if not show_labels else 19
        for node in nodes:
            x, y, c = node["x"], node["y"], node["color"]
            is_quar = node["id"] in quar
            is_ext = node.get("external", False)

            outline_col = "#ef4444" if is_quar else c
            fill_col = "#450a0a" if is_quar else ("#082f49" if is_ext else "#0f172a")

            if is_ext:
                r = node_radius + 1
                pts = []
                for k in range(6):
                    ang = math.radians(60 * k)
                    pts.extend([x + r * math.cos(ang), y + r * math.sin(ang)])
                self.canvas.create_polygon(pts, fill=fill_col, outline=outline_col, width=2 if show_labels else 1, tags="static")
            else:
                self.canvas.create_oval(
                    x - node_radius, y - node_radius, x + node_radius, y + node_radius,
                    fill=fill_col, outline=outline_col, width=2 if show_labels else 1, tags="static"
                )

            if show_labels:
                label_txt = f"{node['id']} [QUAR]" if is_quar else node["id"]
                self.canvas.create_text(x, y - 26, text=label_txt, fill=outline_col, font=("Consolas", 8, "bold"), tags="static")
                self.canvas.create_text(x, y, text="LOCK" if is_quar else node["id"][:3], fill="#f8fafc", font=("Consolas", 8, "bold"), tags="static")

        if not show_labels:
            self.canvas.create_text(
                310, 13,
                text=f"AUTO-DECLUTTER ACTIVE ({len(nodes)} nodes > {LABEL_HIDE_NODE_THRESHOLD}: labels hidden)",
                fill="#facc15", font=("Consolas", 8, "bold"), tags="static"
            )

        self._static_topo_dirty = False

    def _animate_topology(self):
        try:
            self.canvas.delete("pulse")
            remaining = []
            for pulse in self.active_pulses[-MAX_ACTIVE_PULSES:]:
                pulse["progress"] += 0.20
                if pulse["progress"] <= 1.0:
                    x1, y1 = pulse["start"]
                    x2, y2 = pulse["end"]
                    t = pulse["progress"]
                    cx = x1 + (x2 - x1) * t
                    cy = y1 + (y2 - y1) * t
                    color = pulse["color"]
                    self.canvas.create_line(x1, y1, cx, cy, fill=color, width=2, tags="pulse")
                    self.canvas.create_oval(cx - 4, cy - 4, cx + 4, cy + 4, fill=color, outline="#ffffff", tags="pulse")
                    remaining.append(pulse)
            self.active_pulses = remaining
        except Exception as exc:
            print(f"[Animate Warning] {exc}")
        finally:
            self._schedule_anim()

    def _run_ai_autoscale_tick(self, now: float):
        if not self.ai_autoscale_enabled or self.bus.paused or self.bus.replay_mode:
            return
        if (now - self._last_autoscale_ts) < 2.5:
            return
        self._last_autoscale_ts = now

        q_depth = self.rx_queue.qsize()
        pulse_depth = len(self.active_pulses)
        # Exclude self-generated auto-scaler chatter by using queue + pulse pressure gently
        raw_load = (min(self.current_pps, 60.0) * 1.5) + (q_depth * 0.04) + (pulse_depth * 0.08)
        self._ema_load = (self._ema_load if self._ema_load is not None else raw_load) * 0.7 + raw_load * 0.3

        desired_udp_agents = max(4, min(self.bus.max_udp_agents, int(round(self._ema_load))))
        cur_udp = self.bus.get_udp_agent_count()

        if abs(desired_udp_agents - cur_udp) >= 3:
            step_target = cur_udp + max(-10, min(10, desired_udp_agents - cur_udp))
            self.bus.set_udp_agent_target_count(step_target)

    def _poll_bus(self):
        try:
            now = time.time()
            elapsed_rate = now - self._rate_window_ts
            if elapsed_rate >= 1.0:
                self.current_pps = round(self._rate_window_pkts / elapsed_rate, 1)
                self._rate_window_ts = now
                self._rate_window_pkts = 0

            with self.bus._lock:
                needs_sync = self.bus.nodes_dirty
                if needs_sync:
                    self.bus.nodes_dirty = False
            if needs_sync:
                self._sync_node_widgets()

            processed = 0
            last_pkt: Optional[NeuralesePacket] = None
            while not self.rx_queue.empty() and processed < MAX_ACTIVE_PULSES:
                pkt: NeuralesePacket = self.rx_queue.get_nowait()
                self.packet_count += 1
                self._rate_window_pkts += 1
                processed += 1
                last_pkt = pkt
                if not self.bus.replay_mode:
                    append_s = processed <= 40
                    self._visualize_packet(pkt, append_stream=append_s, trim_stream=append_s)

            if last_pkt is not None and not self.bus.replay_mode:
                self._latest_pkt = last_pkt
                self._update_cognitive_inspector(last_pkt)

            if (now - self._last_kg_refresh_ts) >= 2.0:
                self._last_kg_refresh_ts = now
                self._refresh_kg_listbox()

            self._run_ai_autoscale_tick(now)

            if self._static_topo_dirty:
                self._draw_static_topology()

            q_count = len(self.bus.get_quarantined_snapshot())
            udp_cnt = self.bus.get_udp_agent_count()
            pulse_cnt = len(self.active_pulses)
            mode_str = "REPLAY" if self.bus.replay_mode else ("PAUSED" if self.bus.paused else "LIVE")
            ai_tag = "AI:ON" if self.ai_autoscale_enabled else "AI:OFF"
            self.stats_label.config(
                text=f"{mode_str} | {ai_tag} | PPS:{self.current_pps} | Q:{pulse_cnt}/{MAX_ACTIVE_PULSES} | UDP-AG:{udp_cnt}/{self.bus.max_udp_agents} | PKTS:{self.packet_count} | QUAR:{q_count}",
                foreground="#ef4444" if q_count > 0 else ("#facc15" if self.ai_autoscale_enabled else "#10b981")
            )
        except Exception as exc:
            print(f"[Poll Bus Warning] {exc}")
        finally:
            self._schedule_poll()

    def _matches_filter(self, pkt: NeuralesePacket) -> bool:
        flt = self.selected_filter.get()
        if flt == "ALL":
            return True
        if flt in (
            "RETRO_HEAL", "PHASE_CANC", "DREAM_REM", "LLM_BRIDGE",
            "EXTERNAL_UDP", "EXTERNAL_TCP", "CONSENSUS", "SYSTEM",
            "INTROJECTION", "KNOWLEDGE", "THREAT", "ARCHIVIST", "MITOSIS", "WHISPER"
        ):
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
        start_xy = (s_node["x"], s_node["y"]) if s_node else (34, 145)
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
                    "start": (34, 145),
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

        if append_stream and self._matches_filter(pkt):
            self._append_packet_to_stream(pkt, nodes_map)
            if trim_stream:
                self._trim_stream_buffer()

    def _update_cognitive_inspector(self, pkt: NeuralesePacket):
        hw = self.bus.brain.get_head_weights_snapshot()
        hb = self.bus.brain.get_head_brier_snapshot()
        vel, accel, jerk = self.bus.brain.get_entropy_kinematics()
        edge_w = self.bus.brain.get_edge_weight(pkt.sender, pkt.receiver)
        vec_preview = " ".join(f"{v:+.2f}" for v in pkt.latent_vec)

        lines = [
            f"PKT #{pkt.seq_id:05d} [{pkt.source_type}/{pkt.qsb_mode}] {pkt.sender} ➔ {pkt.receiver} | W:{edge_w:.2f} | R:{pkt.shadow_risk:.2f}",
            f"VEC: [{vec_preview}] | 4-Hop: {pkt.predicted_next or pkt.receiver}",
        ]
        if pkt.cot_trace:
            lines.extend(pkt.cot_trace[:9])
        self.tensor_text.delete("1.0", "end")
        self.tensor_text.insert("1.0", "\n".join(lines[:11]))

        oracle_lines = [
            f"6-HEAD ORACLE | Acc: {self.bus.brain.accuracy_pct}% ({self.bus.brain.prediction_hits}/{self.bus.brain.prediction_total}) | Brier: {self.bus.brain.last_brier_score:.3f}",
            f"H1(M3)  w={hw[0]:.3f} brier={hb[0]:.3f} | H2(KIN) w={hw[1]:.3f} brier={hb[1]:.3f}",
            f"H3(ELG) w={hw[2]:.3f} brier={hb[2]:.3f} | H4(FFT) w={hw[3]:.3f} brier={hb[3]:.3f}",
            f"H5(GRV) w={hw[4]:.3f} brier={hb[4]:.3f} | H6(BRR) w={hw[5]:.3f} brier={hb[5]:.3f}",
            f"KINEMATICS: v={vel:+.4f}  a={accel:+.4f}  j={jerk:+.4f}",
            f"QSB STATE : {self.bus.last_qsb_summary}",
            f"WHISPER   : last target = {self.bus.last_whisper_target or 'none'}",
            f"MITOSIS   : twins={len(self.bus.rule_engine.mitosis_twins)} fused={self.bus.rule_engine.fusion_count} | REM fuzz={self.bus.shadow_engine.fuzzed_scenarios_tested}",
            f"SHADOW    : {self.bus.shadow_engine.get_last_summary()}",
        ]
        self.oracle_text.delete("1.0", "end")
        self.oracle_text.insert("1.0", "\n".join(oracle_lines))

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
            "INTROJECTION": ("[INTROJECT] ", "system"),
            "KNOWLEDGE": ("[KG-FACT] ", "dream"),
            "THREAT": ("[THREAT] ", "quar"),
            "ARCHIVIST": ("[ARCHIVE] ", "retro"),
            "MITOSIS": ("[MITOSIS] ", "dream"),
            "WHISPER": ("[WHISPER] ", "system"),
        }
        if pkt.source_type in badge_map:
            b_txt, b_tag = badge_map[pkt.source_type]
            self.stream_box.insert("end", b_txt, b_tag)

        sender_tag = pkt.sender if pkt.sender in nodes_map else "udp"
        recv_tag = pkt.receiver if pkt.receiver in nodes_map else "udp"
        self.stream_box.insert("end", f"{pkt.sender}", sender_tag)
        self.stream_box.insert("end", " ➔ ", "meta")
        self.stream_box.insert("end", f"{pkt.receiver} ", recv_tag)

        intent_tag = "quar" if pkt.quarantined or pkt.intent_code in ("QUAR_LOCK", "THREAT_SIGNAL", "QUARANTINE_RULE") else (
            "antimatter" if pkt.intent_code in ("PHASE_CANC", "QSB_COLLAPSE") else (
                "dream" if pkt.intent_code in ("DREAM_REM", "FACT_ASSERT", "CTX_REPLY", "TOPO_MITOSIS", "TOPO_FUSION") else (
                    "retro" if pkt.intent_code in ("PRE_HEAL", "MEM_PRUNE") else (
                        "alert" if pkt.intent_code == "ANOM_ALT" else (
                            "system" if pkt.intent_code in ("NODE_REG", "LLM_BRIDGE", "INTROJECT_RAW", "INTROJECT_CHUNK", "CTX_QUERY", "WEIGHT_SYNC", "QSB_FORK", "WHISPER_PREWARM") else "meta"
                        )
                    )
                )
            )
        )
        self.stream_box.insert("end", f"[{pkt.intent_code}] (E:{pkt.entropy:.2f} | R:{pkt.shadow_risk:.2f})\n", intent_tag)

        if self.show_raw_var.get():
            self.stream_box.insert("end", f"   WIRE  : {pkt.raw_frame}\n", "raw")
        if self.show_decoded_var.get():
            self.stream_box.insert("end", f"   TRACE : {pkt.decoded_thought}\n", "quar" if pkt.quarantined else "decoded")
        if self.show_cot_var.get() and pkt.cot_trace:
            compact_cot = " | ".join(step.split(":", 1)[0].strip() for step in pkt.cot_trace)
            self.stream_box.insert("end", f"   CoT-12: {compact_cot} ➔ 4-Hop:{pkt.predicted_next}\n", "cot")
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
            self.replay_status.config(text=f"QUEUE CAP: {MAX_ACTIVE_PULSES} | MAX UDP: {self.bus.max_udp_agents}")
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
        self._update_cognitive_inspector(current_pkt)
        self.replay_status.config(text=f"REPLAY: {idx + 1}/{len(self.replay_packets)} (#{current_pkt.seq_id:05d})")

    def _export_flight_logs(self):
        packets = self.recorder.load_all_packets()
        if not packets:
            self.messagebox.showinfo("Export Logs", "No packets recorded yet.")
            return
        path = self.filedialog.asksaveasfilename(
            defaultextension=".jsonl",
            filetypes=[("JSON Lines", ".jsonl"), ("CSV Spreadsheet", ".csv")],
            title="Export Neuralese v6.0 Flight Recorder"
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
            self.messagebox.showinfo("Export Complete", f"Exported {len(packets)} Neuralese v6.0 frames to:\n{path}")
        except Exception as e:
            self.messagebox.showerror("Export Failed", str(e))

    def _ingest_file_dialog(self):
        path = self.filedialog.askopenfilename(
            title="Introject Multi-Format Artifact",
            filetypes=[
                ("Supported Artifacts", "*.md *.txt *.json *.jsonl *.csv *.py *.html *.htm *.pdf"),
                ("All Files", "*.*"),
            ]
        )
        if not path:
            return
        try:
            with open(path, "rb") as f:
                raw_b = f.read()
            txt = raw_b.decode("utf-8", errors="replace")
            res = self.bus.agents.introject_artifact(txt, source_name=os.path.basename(path), raw_bytes=raw_b, emit_bus=True)
            self._refresh_kg_listbox()
            self.messagebox.showinfo(
                "Introjection Complete",
                f"Source: {res['source_name']}\nSections: {res['sections']} | Chunks: {res['chunks']}\nFacts distilled automatically via AGENT-DISTILLER."
            )
        except Exception as e:
            self.messagebox.showerror("Introjection Failed", str(e))

    def _run_hybrid_query_dialog(self):
        q_txt = self.inj_msg.get().strip() or "Neuralese multi-agent introjection"
        res = self.bus.agents.plan_and_answer_query(q_txt)
        fact_preview = "\n".join(
            f"- {f['subject']} [{f['predicate']}] {f['object']} (score={f['score']:.3f}, w={f['learning_weight']:.2f})"
            for f in res["facts"]
        ) or "(none)"
        chunk_preview = "\n".join(
            f"- {c['heading']} (score={c['score']:.3f}): {c['snippet'][:90]}"
            for c in res["chunks"]
        ) or "(none)"
        self.messagebox.showinfo(
            "Hybrid Vector + FTS5 Retrieval",
            f"Query: {res['query']}\nSub-queries: {res['sub_queries']}\n\nTop Facts:\n{fact_preview}\n\nTop Chunks:\n{chunk_preview}"
        )

    def _toggle_pause(self):
        self.bus.paused = not self.bus.paused
        self.pause_btn.config(text="▶ RESUME" if self.bus.paused else "⏸ PAUSE")

    def _toggle_auto_declutter(self):
        self._static_topo_dirty = True
        self._draw_static_topology()

    def _toggle_ai_autoscale(self):
        self.ai_autoscale_enabled = not self.ai_autoscale_enabled
        self.ai_scale_btn.config(text="🤖 AI AUTO-SCALE: ON" if self.ai_autoscale_enabled else "🤖 AI AUTO-SCALE: OFF")
        if self.ai_autoscale_enabled:
            self._last_autoscale_ts = 0.0
            self._run_ai_autoscale_tick(time.time())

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
        shared_model = self.bus.llm_bridge.model or "qwen2.5-coder"
        test_agents = [
            ("OLLAMA-QWEN",   "Local Qwen Coder LLM",      "CORE-PLANNER",    "COT_STEP",
             "Synthesized AST refactor plan; streaming latent vector to planner.", shared_model),
            ("DEEPSEEK-R1",   "Reasoning CoT Engine",      "AGENT-DISTILLER", "VRF_REQ",
             "Completed 14-step recursive proof; requesting formal verification.", shared_model),
            ("MISTRAL-LOGIC", "Symbolic Logic Verifier",   "AGENT-DISTILLER", "VRF_ACK",
             "Validated modal logic invariants across active branch.", shared_model),
            ("VISION-VLM",    "Multimodal Screen Parser",  "MEM-GRAPH",       "SYN_CTX",
             "Encoded UI state bounding tensors into episodic graph.", None),
            ("AUDIO-EAR",     "Acoustic Telemetry Parser", "MEM-GRAPH",       "SYN_CTX",
             "Mapped harmonic spectral peaks into 6D latent embedding.", None),
            ("RAG-INDEXER",   "Vector Episodic Retriever", "CORE-PLANNER",    "MEM_PRUNE",
             "Retrieved top-k semantic anchors; pruned stale context.", None),
            ("SYS-KERNEL",    "OS Telemetry & Scheduler",  "AGENT-INGESTOR",  "ACT_DISP",
             "Adjusted thread quantum & working-set budget.", None),
            ("NET-GATEWAY",   "External API & Socket IO",  "AGENT-INGESTOR",  "ACT_DISP",
             "Bridged outbound payload through verified sandbox.", None),
            ("HEBBIAN-OPT",   "Synaptic Weight Optimizer", "MEM-GRAPH",       "WGT_SYNC",
             "Rebalanced decaying edges using 6-head oracle gradients.", None),
            ("ZERO-TRUST",    "Cryptographic Auditor",     "AGENT-SENTINEL",  "VRF_REQ",
             "Auditing frame signatures and quorum trust thresholds.", None),
            ("CHAOS-BOT",     "High-Entropy Stress Agent", "AGENT-SENTINEL",  "ANOM_ALT",
             "Injecting high-variance latent drift vector to test -V* & Auto-Heal.", None),
            ("DRIFT-PROBE",   "Phase-Conjugate Tester",    "AGENT-SENTINEL",  "ANOM_ALT",
             "Simulating adversarial phase inversion to trigger (-V*) mirror.", None),
        ]

        agent_id, role, target, intent, thought, llm_model = test_agents[self._test_agent_idx % len(test_agents)]
        self._test_agent_idx += 1

        is_chaos = agent_id in ("CHAOS-BOT", "DRIFT-PROBE")
        vec = [round(random.uniform(-0.94, 0.94), 3) for _ in range(6)] if is_chaos else [
            round(random.uniform(-0.62, 0.62), 3) for _ in range(6)
        ]

        sample_payload = {
            "sender": agent_id,
            "role": role,
            "receiver": target,
            "intent": intent,
            "thought": thought,
            "vec": vec,
        }
        if llm_model:
            sample_payload["llm_model"] = llm_model

        try:
            sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            sock.sendto(json.dumps(sample_payload).encode("utf-8"), (UDP_HOST, self.bus.bound_udp_port))
            sock.close()
        except Exception as e:
            self.messagebox.showerror("UDP Test Failed", str(e))

    def _spawn_udp_swarm(self):
        for i in range(6):
            self.root.after(i * 120, self._send_test_udp)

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
    parser = argparse.ArgumentParser(description="Neuralese Live Bus v6.0")
    parser.add_argument("--headless", action="store_true", help="Run in background without Tkinter GUI")
    parser.add_argument("--ollama-url", default=OLLAMA_DEFAULT_URL, help="Ollama / OpenAI-compatible base URL")
    parser.add_argument("--ollama-model", default=OLLAMA_DEFAULT_MODEL, help="Default local LLM model name")
    parser.add_argument("--max-udp-agents", type=int, default=MAX_UDP_AGENTS, help="Maximum concurrent UDP agents (<= 300)")
    parser.add_argument("--tick-ms", type=int, default=650, help="Bus simulation tick interval in milliseconds")
    parser.add_argument("--entropy-cap", type=float, default=0.74, help="Entropy threshold for anomaly/quorum triggers")
    parser.add_argument("--auto-scale", action="store_true", help="Enable AI Auto-Scaler at startup")
    parser.add_argument("--port-udp", type=int, default=UDP_PORT, help="Preferred UDP listener port")
    parser.add_argument("--port-tcp", type=int, default=TCP_PROXY_PORT, help="Preferred TCP proxy port")
    args = parser.parse_args()

    try:
        if args.headless:
            run_headless_daemon(
                ollama_url=args.ollama_url,
                ollama_model=args.ollama_model,
                max_udp_agents=args.max_udp_agents,
                tick_rate_ms=args.tick_ms,
                entropy_cap=args.entropy_cap,
                udp_port=args.port_udp,
                tcp_port=args.port_tcp,
            )
        else:
            import tkinter as tk
            root = tk.Tk()
            app = NeuraleseBusGUI(
                root,
                ollama_url=args.ollama_url,
                ollama_model=args.ollama_model,
                max_udp_agents=args.max_udp_agents,
                tick_rate_ms=args.tick_ms,
                entropy_cap=args.entropy_cap,
                auto_scale=args.auto_scale,
                udp_port=args.port_udp,
                tcp_port=args.port_tcp,
            )
            root.protocol("WM_DELETE_WINDOW", app.on_close)
            root.mainloop()
    except Exception as exc:
        tb = write_crash_log(exc)
        print(tb)
        if not args.headless:
            show_fatal_error_dialog(
                "Neuralese Live Bus v6.0 Startup Error",
                f"{type(exc).__name__}: {exc}\n\nDetails written to {CRASH_LOG_FILE}"
            )


if __name__ == "__main__":
    main()