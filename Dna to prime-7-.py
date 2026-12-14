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
from typing import Deque, Dict, List, Optional, Tuple

try:
    import psutil  # type: ignore
except ImportError:
    psutil = None

try:
    import serial  # type: ignore
except ImportError:
    serial = None
# ==============================================================================
# 1. DNA-PRIME CODON ENGINE (BOUNDED PRECISION + REVERSE COMPLEMENT + VERIFY)
# ==============================================================================

BASES = ("A", "C", "G", "T")
CODONS = tuple(a + b + c for a in BASES for b in BASES for c in BASES)
COMPLEMENT_MAP = {"A": "T", "T": "A", "C": "G", "G": "C"}
DIBIT_TO_BASE = {"00": "A", "01": "C", "10": "G", "11": "T"}
MODULUS = 1_000_000_007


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
COMPLEMENT_PAIR_SUMS = {PRIMES_64[i] + PRIMES_64[63 - i] for i in range(64)}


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
        return [CODON_TO_PRIME[c] for c in self.codons()]

    def modular_signature(self, mod: int = MODULUS) -> int:
        acc = 1
        for p in self.to_primes():
            try:
                acc = (acc * p) % mod
            except Exception:
                return 0
        return acc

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
# 2. LIVE SYSTEM TELEMETRY & MULTI-TRANSPORT INGESTION ADAPTER
# ==============================================================================


def sample_system_telemetry() -> Tuple[bytes, int]:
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
    return raw_bytes, composite


class IngestionWorker(threading.Thread):
    def __init__(
        self,
        mode: str,
        host: str,
        port: int,
        interval_ms: int,
        out_queue: queue.Queue,
        stop_event: threading.Event,
    ):
        super().__init__(daemon=True)
        self.mode = mode
        self.host = host
        self.port = port
        self.interval_s = max(0.05, interval_ms / 1000.0)
        self.out_queue = out_queue
        self.stop_event = stop_event

    def _emit(self, source_label: str, raw_bytes: bytes, numeric_hint: int):
        try:
            self.out_queue.put_nowait((source_label, raw_bytes, numeric_hint))
        except queue.Full:
            pass

    def run(self):
        if self.mode == "System Telemetry":
            self._run_telemetry()
        elif self.mode == "Simulated Wave":
            self._run_simulated()
        elif self.mode == "UDP Listener":
            self._run_udp()
        elif self.mode == "TCP Client":
            self._run_tcp()
        elif self.mode == "Serial / COM":
            self._run_serial()

    def _run_telemetry(self):
        tag = "SYS+" if psutil is not None else "SYS"
        while not self.stop_event.is_set():
            raw, val = sample_system_telemetry()
            self._emit(tag, raw, val)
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
            self._emit("SIM", struct.pack(">I", val), val)
            self.stop_event.wait(self.interval_s)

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
                        self._emit(f"UDP:{addr[1]}", data, hint)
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
                        self._emit("TCP", data, hint)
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
                    self._emit(self.host, data, hint)
        except Exception as exc:
            self._emit("ERR", str(exc).encode("utf-8", errors="ignore"), 0)
        finally:
            if ser and ser.is_open:
                ser.close()
# ==============================================================================
# 3. LIVE WORKBENCH GUI v4 (AUTOLOADER + EVOLUTION + RESONANCE + HEATMAP)
# ==============================================================================


class DNAPrimeWorkbenchV4(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title(
            "DNA-Prime Live Workbench v4 - Autoloader, Evolution & Resonance"
        )
        self.geometry("1260x820")
        self.configure(bg="#0f172a")

        self.in_queue: queue.Queue = queue.Queue(maxsize=500)
        self.stop_event = threading.Event()
        self.worker: Optional[IngestionWorker] = None

        # Evolution & Analytics State
        self.generation = 0
        self.verified_count = 0
        self.fault_count = 0
        self.resonance_hits = 0
        self.fitness_score = 1.0
        self.codon_drift = 0.0
        self.prev_strand = DNAPrimeStrand.from_int(2026)

        self.memory: Deque[Dict] = deque(maxlen=1000)
        self.signature_cache: Deque[int] = deque(maxlen=250)
        self.codon_counts: Counter = Counter()
        self.fault_locations: Counter = Counter()
        self.history_raw: List[float] = list()
        self.history_mut: List[float] = list()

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
            font=("Segoe UI", 9, "bold"),
        )
        style.configure(
            "CardVal.TLabel",
            background="#1e293b",
            foreground="#f8fafc",
            font=("Consolas", 12, "bold"),
        )
        style.configure(
            "Treeview",
            background="#1e293b",
            foreground="#e2e8f0",
            fieldbackground="#1e293b",
            font=("Consolas", 9),
        )
        style.configure(
            "Treeview.Heading",
            background="#334155",
            foreground="#f8fafc",
            font=("Segoe UI", 9, "bold"),
        )
    def _build_layout(self):
        # 1. Header + Autoloader Lib Badge
        header = ttk.Frame(self, padding=(14, 10))
        header.pack(fill="x")
        ttk.Label(
            header,
            text="DNA-PRIME LIVE WORKBENCH v4",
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
        ).pack(side="left", padx=16)

        self.status_lbl = ttk.Label(
            header,
            text="STATUS: READY",
            background="#0f172a",
            foreground="#fbbf24",
            font=("Consolas", 10, "bold"),
        )
        self.status_lbl.pack(side="right")

        # 2. Controls
        controls = ttk.Frame(self, style="Card.TFrame", padding=10)
        controls.pack(fill="x", padx=14, pady=(0, 10))

        ttk.Label(controls, text="Source:", style="CardTitle.TLabel").pack(
            side="left", padx=(0, 4)
        )
        self.mode_var = tk.StringVar(value="System Telemetry")
        ttk.Combobox(
            controls,
            textvariable=self.mode_var,
            values=[
                "System Telemetry",
                "Simulated Wave",
                "UDP Listener",
                "TCP Client",
                "Serial / COM",
            ],
            state="readonly",
            width=16,
        ).pack(side="left", padx=(0, 8))

        ttk.Label(controls, text="Host/COM:", style="CardTitle.TLabel").pack(
            side="left", padx=(0, 4)
        )
        self.host_var = tk.StringVar(value="127.0.0.1")
        ttk.Entry(controls, textvariable=self.host_var, width=11).pack(
            side="left", padx=(0, 8)
        )

        ttk.Label(controls, text="Port/Baud:", style="CardTitle.TLabel").pack(
            side="left", padx=(0, 4)
        )
        self.port_var = tk.StringVar(value="9955")
        ttk.Entry(controls, textvariable=self.port_var, width=7).pack(
            side="left", padx=(0, 8)
        )

        ttk.Label(controls, text="Mutate:", style="CardTitle.TLabel").pack(
            side="left", padx=(0, 4)
        )
        self.mut_var = tk.DoubleVar(value=0.20)
        ttk.Scale(
            controls, from_=0.0, to=0.8, variable=self.mut_var, length=80
        ).pack(side="left", padx=(0, 8))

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
            font=("Segoe UI", 9, "bold"),
        ).pack(side="left", padx=(0, 8))

        self.start_btn = tk.Button(
            controls,
            text="START",
            bg="#10b981",
            fg="#0f172a",
            font=("Segoe UI", 9, "bold"),
            relief="flat",
            padx=10,
            pady=3,
            command=self.start_stream,
        )
        self.start_btn.pack(side="left", padx=3)

        self.stop_btn = tk.Button(
            controls,
            text="STOP",
            bg="#ef4444",
            fg="#ffffff",
            font=("Segoe UI", 9, "bold"),
            relief="flat",
            padx=10,
            pady=3,
            state="disabled",
            command=self.stop_stream,
        )
        self.stop_btn.pack(side="left", padx=3)

        tk.Button(
            controls,
            text="UDP TEST",
            bg="#8b5cf6",
            fg="#ffffff",
            font=("Segoe UI", 9, "bold"),
            relief="flat",
            padx=8,
            pady=3,
            command=self.send_udp_test_burst,
        ).pack(side="left", padx=3)

        tk.Button(
            controls,
            text="EXPORT",
            bg="#3b82f6",
            fg="#ffffff",
            font=("Segoe UI", 9, "bold"),
            relief="flat",
            padx=8,
            pady=3,
            command=self.export_memory,
        ).pack(side="left", padx=3)

        tk.Button(
            controls,
            text="CLEAR",
            bg="#475569",
            fg="#ffffff",
            font=("Segoe UI", 9, "bold"),
            relief="flat",
            padx=8,
            pady=3,
            command=self.clear_all,
        ).pack(side="left", padx=3)

        # 3. KPI Cards
        kpi_row = ttk.Frame(self)
        kpi_row.pack(fill="x", padx=14, pady=(0, 10))
        self.kpi_gen = self._create_card(kpi_row, "GENERATION / MEM", "0 / 1000")
        self.kpi_mod = self._create_card(kpi_row, "MODULAR PRIME SIG", "---")
        self.kpi_res = self._create_card(kpi_row, "PRIME RESONANCE", "0 hits")
        self.kpi_fit = self._create_card(kpi_row, "FITNESS / DRIFT", "1.00 / 0.00")
        self.kpi_int = self._create_card(kpi_row, "DUAL-STRAND INTEGRITY", "100.0%")
   # 4. Dual-Strand & Reverse-Complement Inspector
        inspector = ttk.Frame(self, style="Card.TFrame", padding=10)
        inspector.pack(fill="x", padx=14, pady=(0, 10))
        self.primary_lbl = ttk.Label(
            inspector,
            text="5' PRIMARY     : ---",
            background="#1e293b",
            foreground="#38bdf8",
            font=("Consolas", 10, "bold"),
        )
        self.primary_lbl.pack(anchor="w")

        self.comp_lbl = ttk.Label(
            inspector,
            text="3' COMPLEMENT  : ---",
            background="#1e293b",
            foreground="#a78bfa",
            font=("Consolas", 10, "bold"),
        )
        self.comp_lbl.pack(anchor="w", pady=(2, 0))

        self.rev_lbl = ttk.Label(
            inspector,
            text="3'->5' REV-COMP: ---",
            background="#1e293b",
            foreground="#f472b6",
            font=("Consolas", 9, "bold"),
        )
        self.rev_lbl.pack(anchor="w", pady=(2, 0))

        self.primes_lbl = ttk.Label(
            inspector,
            text="PRIME FACTORS  : ---",
            background="#1e293b",
            foreground="#34d399",
            font=("Consolas", 9),
        )
        self.primes_lbl.pack(anchor="w", pady=(2, 0))

        # 5. Middle Visual Row: Glow Waveform + Codon Heatmap & Fault Analytics
        vis_row = ttk.Frame(self)
        vis_row.pack(fill="x", padx=14, pady=(0, 10))

        wave_card = ttk.Frame(vis_row, style="Card.TFrame", padding=8)
        wave_card.pack(side="left", fill="both", expand=True, padx=(0, 6))
        ttk.Label(
            wave_card,
            text="GLOW PRIME WAVEFORM (Cyan = Primary | Magenta = Mutated)",
            style="CardTitle.TLabel",
        ).pack(anchor="w", pady=(0, 4))
        self.canvas = tk.Canvas(
            wave_card, height=175, bg="#0b1120", highlightthickness=0
        )
        self.canvas.pack(fill="both", expand=True)
        self.canvas.bind("<Configure>", lambda e: self._draw_waveform())

        heat_card = ttk.Frame(vis_row, style="Card.TFrame", padding=8)
        heat_card.pack(side="right", fill="y", padx=(6, 0))
        ttk.Label(
            heat_card,
            text="TOP CODON HEATMAP & FAULT MAP",
            style="CardTitle.TLabel",
        ).pack(anchor="w", pady=(0, 4))
        self.heatmap_canvas = tk.Canvas(
            heat_card, width=320, height=175, bg="#0b1120", highlightthickness=0
        )
        self.heatmap_canvas.pack(fill="both", expand=True)

        # 6. Live Log Table
        table_frame = ttk.Frame(self, style="Card.TFrame", padding=8)
        table_frame.pack(fill="both", expand=True, padx=14, pady=(0, 14))
        cols = (
            "gen",
            "src",
            "primary_dna",
            "rev_comp",
            "primes",
            "mod_sig",
            "fitness",
            "verify",
        )
        self.tree = ttk.Treeview(
            table_frame, columns=cols, show="headings", height=8
        )
        headers = {
            "gen": ("Gen", 55),
            "src": ("Src", 75),
            "primary_dna": ("5' Primary DNA", 210),
            "rev_comp": ("3'->5' Rev-Comp", 210),
            "primes": ("Prime Codon Factors", 230),
            "mod_sig": ("Mod Signature", 115),
            "fitness": ("Fit/Drift", 95),
            "verify": ("Dual-Strand Check", 145),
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
        card = ttk.Frame(parent, style="Card.TFrame", padding=9)
        card.pack(side="left", fill="x", expand=True, padx=4)
        ttk.Label(card, text=title, style="CardTitle.TLabel").pack(anchor="w")
        lbl = ttk.Label(card, text=initial_val, style="CardVal.TLabel")
        lbl.pack(anchor="w", pady=(3, 0))
        return lbl
    def start_stream(self):
        if self.worker and self.worker.is_alive():
            self.stop_event.set()
            self.worker.join(timeout=0.5)
        self.stop_event.clear()

        mode = self.mode_var.get()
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
                    time.sleep(0.07)
            finally:
                sock.close()

        threading.Thread(target=_burst, daemon=True).start()

    def clear_all(self):
        for item in self.tree.get_children():
            self.tree.delete(item)
        self.generation = 0
        self.verified_count = 0
        self.fault_count = 0
        self.resonance_hits = 0
        self.memory.clear()
        self.signature_cache.clear()
        self.codon_counts.clear()
        self.fault_locations.clear()
        self.history_raw.clear()
        self.history_mut.clear()
        self.canvas.delete("all")
        self.heatmap_canvas.delete("all")

        self.kpi_gen.config(text="0 / 1000")
        self.kpi_mod.config(text="---")
        self.kpi_res.config(text="0 hits")
        self.kpi_fit.config(text="1.00 / 0.00")
        self.kpi_int.config(text="100.0%", foreground="#f8fafc")

    def _poll_queue(self):
        processed = 0
        while not self.in_queue.empty() and processed < 25:
            src, raw_bytes, numeric_hint = self.in_queue.get_nowait()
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
            self._process_sample(src, raw_bytes)

        if processed > 0:
            self._draw_waveform()
            self._draw_heatmap()
        self.after(60, self._poll_queue)

    def _process_sample(self, src: str, raw_bytes: bytes):
        self.generation += 1
        primary = DNAPrimeStrand.from_bytes(raw_bytes)
        comp = primary.complement()
        rev_comp = primary.reverse_complement()

        if self.fault_var.get() and random.random() < 0.35:
            comp = comp.mutate(rate=0.25)

        ok, verify_msg, bad_indices = primary.verify_dual_strand(comp)
        if ok:
            self.verified_count += 1
        else:
            self.fault_count += 1
            for idx in bad_indices:
                self.fault_locations[idx] += 1

        mutated = primary.mutate(rate=self.mut_var.get()).crossover(
            self.prev_strand
        )
        self.codon_drift = primary.hamming_drift(self.prev_strand)
        self.prev_strand = primary

        primes = primary.to_primes()
        mod_sig = primary.modular_signature()
        mut_sig = mutated.modular_signature()

        if mod_sig in self.signature_cache:
            self.resonance_hits += 1
        self.signature_cache.append(mod_sig)

        diversity = len(set(primes)) / max(1, len(primes))
        self.fitness_score = round(
            (0.65 * (1.0 if ok else 0.0)) + (0.35 * diversity), 2
        )
        self.codon_counts.update(primary.codons())

        record = {
            "generation": self.generation,
            "timestamp": datetime.now().isoformat(),
            "source": src,
            "primary_dna": primary.seq,
            "complement_dna": comp.seq,
            "reverse_complement": rev_comp.seq,
            "prime_factors": primes,
            "modular_signature": mod_sig,
            "mutated_signature": mut_sig,
            "fitness": self.fitness_score,
            "codon_drift": round(self.codon_drift, 3),
            "verified": ok,
            "status": verify_msg,
        }
        self.memory.append(record)

        self.history_raw.append(mod_sig / MODULUS)
        self.history_mut.append(mut_sig / MODULUS)
        if len(self.history_raw) > 100:
            self.history_raw.pop(0)
        if len(self.history_mut) > 100:
            self.history_mut.pop(0)

        integrity_pct = (
            self.verified_count / max(1, self.generation)
        ) * 100.0
        self.kpi_gen.config(text=f"{self.generation} / {len(self.memory)}")
        self.kpi_mod.config(text=str(mod_sig))
        self.kpi_res.config(text=f"{self.resonance_hits} hits")
        self.kpi_fit.config(
            text=f"{self.fitness_score:.2f} / {self.codon_drift:.2f}"
        )
        self.kpi_int.config(
            text=f"{integrity_pct:.1f}%",
            foreground="#34d399" if ok else "#f87171",
        )

        g5 = " ".join(primary.codons())
        g3 = " ".join(comp.codons())
        gr = " ".join(rev_comp.codons())
        self.primary_lbl.config(text=f"5' PRIMARY     : {g5}")
        self.comp_lbl.config(text=f"3' COMPLEMENT  : {g3}")
        self.rev_lbl.config(text=f"3'->5' REV-COMP: {gr}")
        self.primes_lbl.config(
            text=f"PRIME FACTORS  : {primes}  |  MUTATED SIG: {mut_sig}"
        )

        try:
            self.tree.insert(
                "",
                0,
                values=(
                    self.generation,
                    src,
                    g5,
                    gr,
                    str(primes),
                    mod_sig,
                    f"{self.fitness_score:.2f}/{self.codon_drift:.2f}",
                    verify_msg,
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

        n = len(self.history_raw)
        step_x = w / max(1, n - 1)
        raw_pts: List[float] = list()
        mut_pts: List[float] = list()

        for i in range(n):
            x = i * step_x
            y_raw = h - (self.history_raw[i] * (h - 20) + 10)
            y_mut = h - (self.history_mut[i] * (h - 20) + 10)
            raw_pts.extend((x, y_raw))
            mut_pts.extend((x, y_mut))

        if len(raw_pts) > 3:
            self.canvas.create_line(
                *raw_pts, fill="#38bdf8", width=5, stipple="gray50", smooth=True
            )
            self.canvas.create_line(
                *raw_pts, fill="#38bdf8", width=2, smooth=True
            )
        if len(mut_pts) > 3:
            self.canvas.create_line(
                *mut_pts, fill="#e879f9", width=5, stipple="gray50", smooth=True
            )
            self.canvas.create_line(
                *mut_pts, fill="#e879f9", width=2, smooth=True
            )

    def _draw_heatmap(self):
        self.heatmap_canvas.delete("all")
        top_codons = self.codon_counts.most_common(6)
        if not top_codons:
            return

        max_count = max(1, top_codons[0][1])
        y = 12
        for codon, count in top_codons:
            prime_val = CODON_TO_PRIME[codon]
            bar_w = int((count / max_count) * 165)
            self.heatmap_canvas.create_text(
                10,
                y + 7,
                anchor="w",
                text=f"{codon} (p={prime_val:<3})",
                fill="#e2e8f0",
                font=("Consolas", 8, "bold"),
            )
            self.heatmap_canvas.create_rectangle(
                110, y, 110 + bar_w, y + 13, fill="#38bdf8", outline=""
            )
            self.heatmap_canvas.create_text(
                282,
                y + 7,
                anchor="w",
                text=str(count),
                fill="#94a3b8",
                font=("Consolas", 8),
            )
            y += 20

        fault_summary = (
            ", ".join(
                f"@{k}:{v}" for k, v in sorted(self.fault_locations.items())[:4]
            )
            if self.fault_locations
            else "None"
        )
        self.heatmap_canvas.create_line(
            8, 138, 312, 138, fill="#334155", dash=(2, 2)
        )
        self.heatmap_canvas.create_text(
            10,
            154,
            anchor="w",
            text=f"FAULTS ({self.fault_count}): {fault_summary}",
            fill="#fca5a5" if self.fault_count else "#34d399",
            font=("Consolas", 8, "bold"),
        )

    def export_memory(self):
        if not self.memory:
            messagebox.showinfo("Export", "No DNA strands in memory bank yet.")
            return
        records = list(self.memory)
        path = filedialog.asksaveasfilename(
            defaultextension=".json",
            filetypes=[("JSON File", "*.json"), ("CSV File", "*.csv")],
            initialfile=f"dna_prime_v4_{datetime.now().strftime('%Y%m%d_%H%M%S')}",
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
            "Export Complete", f"Exported {len(records)} strands to:\n{path}"
        )

    def _on_close(self):
        self.stop_event.set()
        if self.worker and self.worker.is_alive():
            self.worker.join(timeout=0.5)
        self.destroy()


def main():
    app = DNAPrimeWorkbenchV4()
    app.mainloop()


if __name__ == "__main__":
    main()