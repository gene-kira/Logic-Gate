"""System Overwatch & Adaptive Defense Console.

Requires: pip install psutil
Run: python "Left in the dark_fixed.py"
"""

from __future__ import annotations

import ipaddress
import json
import os
import queue
import subprocess
import threading
import time
from dataclasses import asdict, dataclass, field
from datetime import datetime
from pathlib import Path
import tkinter as tk
from tkinter import ttk, messagebox

try:
    import psutil
except ImportError as exc:
    raise SystemExit("Missing dependency. Install it with: py -m pip install psutil") from exc

APP_DIR = Path(__file__).resolve().parent
STATE_FILE = APP_DIR / "overwatch_weights.json"
LOG_FILE = APP_DIR / "overwatch_audit.log"
POLL_SECONDS = 2.0

# Never automatically suspend these critical operating-system processes.
PROTECTED_PROCESSES = {
    "system", "idle", "smss.exe", "csrss.exe", "wininit.exe",
    "services.exe", "lsass.exe", "svchost.exe", "explorer.exe",
    "systemd", "init", "kthreadd", "sshd", "python.exe", "python3",
}


@dataclass
class AdaptiveWeights:
    """EMA baselines and normalized feature weights, persisted between runs."""
    alpha: float = 0.08
    cpu_baseline: float = 15.0
    mem_baseline: float = 40.0
    conn_baseline: float = 25.0
    w_cpu: float = 0.35
    w_mem: float = 0.25
    w_conn: float = 0.40
    threshold: float = 0.72
    total_cycles: int = 0
    history: list = field(default_factory=list)

    def __post_init__(self) -> None:
        self.alpha = self._clamp(self.alpha, 0.001, 0.5, 0.08)
        self.cpu_baseline = self._clamp(self.cpu_baseline, 0, 100, 15)
        self.mem_baseline = self._clamp(self.mem_baseline, 0, 100, 40)
        self.conn_baseline = self._clamp(self.conn_baseline, 0, 100000, 25)
        self.threshold = self._clamp(self.threshold, 0.05, 1.0, 0.72)
        self.total_cycles = max(0, int(self.total_cycles))
        self._normalize_weights()

    @staticmethod
    def _clamp(value, low: float, high: float, fallback: float) -> float:
        try:
            value = float(value)
            if value != value or value in (float("inf"), float("-inf")):
                return fallback
            return max(low, min(high, value))
        except (TypeError, ValueError):
            return fallback

    def _normalize_weights(self) -> None:
        self.w_cpu = self._clamp(self.w_cpu, 0.01, 1.0, 0.35)
        self.w_mem = self._clamp(self.w_mem, 0.01, 1.0, 0.25)
        self.w_conn = self._clamp(self.w_conn, 0.01, 1.0, 0.40)
        total = self.w_cpu + self.w_mem + self.w_conn
        self.w_cpu /= total
        self.w_mem /= total
        self.w_conn /= total

    def update_baselines(self, cpu: float, mem: float, conns: int) -> None:
        a = self.alpha
        self.cpu_baseline = (1 - a) * self.cpu_baseline + a * cpu
        self.mem_baseline = (1 - a) * self.mem_baseline + a * mem
        self.conn_baseline = (1 - a) * self.conn_baseline + a * conns
        self.total_cycles += 1

    def adjust_weights(self, dominant_feature: str, reward: float) -> None:
        """Small bounded feedback update; reward should be -1 or +1."""
        reward = self._clamp(reward, -1.0, 1.0, 0.0)
        attr = {"cpu": "w_cpu", "mem": "w_mem", "conn": "w_conn"}.get(dominant_feature)
        if attr:
            setattr(self, attr, self._clamp(getattr(self, attr) + 0.03 * reward, 0.05, 0.85, 0.3))
            self._normalize_weights()

    def save(self) -> None:
        data = {
            "alpha": self.alpha,
            "cpu_baseline": self.cpu_baseline,
            "mem_baseline": self.mem_baseline,
            "conn_baseline": self.conn_baseline,
            "w_cpu": self.w_cpu,
            "w_mem": self.w_mem,
            "w_conn": self.w_conn,
            "threshold": self.threshold,
            "total_cycles": self.total_cycles,
            "history": self.history[-100:],
        }
        temp_path = STATE_FILE.with_suffix(STATE_FILE.suffix + ".tmp")
        try:
            temp_path.write_text(json.dumps(data, indent=2), encoding="utf-8")
            os.replace(temp_path, STATE_FILE)
        except OSError as exc:
            self._log_standalone(f"State save failed: {exc}")

    @classmethod
    def load(cls) -> "AdaptiveWeights":
        try:
            data = json.loads(STATE_FILE.read_text(encoding="utf-8"))
            if not isinstance(data, dict):
                return cls()
            allowed = {"alpha", "cpu_baseline", "mem_baseline", "conn_baseline",
                       "w_cpu", "w_mem", "w_conn", "threshold", "total_cycles", "history"}
            clean = {key: value for key, value in data.items() if key in allowed}
            return cls(**clean)
        except (OSError, json.JSONDecodeError, TypeError, ValueError):
            return cls()


def _log_standalone(message: str) -> None:
    try:
        with LOG_FILE.open("a", encoding="utf-8") as handle:
            handle.write(f"{datetime.now().isoformat(timespec='seconds')} [SYSTEM] {message}\n")
    except OSError:
        pass


class ReasoningEngine:
    """Transparent telemetry scoring and decision trace."""

    def __init__(self, weights: AdaptiveWeights):
        self.weights = weights
        self.last_dominant = "conn"

    def evaluate(self, telemetry: dict) -> dict:
        cpu = float(telemetry["cpu"])
        mem = float(telemetry["mem"])
        conns = int(telemetry["ext_conns"])
        top_proc = telemetry["top_proc"]

        cpu_dev = min(1.0, max(0.0, (cpu - self.weights.cpu_baseline) /
                               max(10.0, 100.0 - self.weights.cpu_baseline)))
        mem_dev = min(1.0, max(0.0, (mem - self.weights.mem_baseline) /
                               max(10.0, 100.0 - self.weights.mem_baseline)))
        conn_dev = min(1.0, max(0.0, (conns - self.weights.conn_baseline) /
                                max(10.0, self.weights.conn_baseline * 2.0)))

        contributions = {
            "cpu": cpu_dev * self.weights.w_cpu,
            "mem": mem_dev * self.weights.w_mem,
            "conn": conn_dev * self.weights.w_conn,
        }
        dominant = max(contributions, key=contributions.get)
        self.last_dominant = dominant
        score = sum(contributions.values())

        trace = [
            f"[1. OBSERVE] CPU={cpu:.1f}% (base {self.weights.cpu_baseline:.1f}%), "
            f"MEM={mem:.1f}% (base {self.weights.mem_baseline:.1f}%), "
            f"EXT_CONNS={conns} (base {self.weights.conn_baseline:.1f})",
            f"[2. DEVIATION] CPU={cpu_dev:.2f}, MEM={mem_dev:.2f}, CONN={conn_dev:.2f} | "
            f"Primary driver: {dominant.upper()}",
            f"[3. WEIGHTED SCORE] Risk={score:.3f} vs threshold={self.weights.threshold:.2f} "
            f"(C={self.weights.w_cpu:.2f}, M={self.weights.w_mem:.2f}, N={self.weights.w_conn:.2f})",
        ]

        if score >= self.weights.threshold:
            status = "ALERT"
            name = str(top_proc.get("name") or "unknown")
            pid = int(top_proc.get("pid") or -1)
            action = ("LOG_ONLY (top process is protected)" if name.lower() in PROTECTED_PROCESSES
                      else f"REVIEW / OPTIONAL SUSPEND PID {pid} ({name})")
            trace.append(f"[4. DECISION] Threshold exceeded -> {action}")
        else:
            status = "NOMINAL"
            action = "UPDATE_BASELINE"
            # Baselines are only trained on nominal cycles to reduce alert contamination.
            self.weights.update_baselines(cpu, mem, conns)
            trace.append("[4. DECISION] Within normal envelope -> baselines updated.")

        self.weights.history.append({"time": datetime.now().isoformat(timespec="seconds"),
                                     "score": round(score, 4), "status": status,
                                     "dominant": dominant})
        self.weights.history = self.weights.history[-100:]
        return {"timestamp": datetime.now().strftime("%H:%M:%S"), "status": status,
                "score": score, "dominant": dominant, "action": action,
                "trace": trace, "top_proc": top_proc}


class OverwatchGUI:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("System Overwatch & Adaptive Defense Console")
        self.root.geometry("1120x760")
        self.root.minsize(850, 560)
        self.root.configure(bg="#0f141a")

        self.weights = AdaptiveWeights.load()
        self.engine = ReasoningEngine(self.weights)
        self.running = threading.Event()
        self.running.set()
        self.results: queue.Queue = queue.Queue(maxsize=4)
        self.monitor_thread: threading.Thread | None = None
        self.auto_mitigate = tk.BooleanVar(value=False)  # Explicit opt-in; observe-only by default.
        self.flagged_pids: set[int] = set()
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
                        font=("Consolas", 14, "bold"))

        top = ttk.Frame(self.root, padding=10)
        top.pack(fill=tk.X)
        ttk.Label(top, text="SYSTEM OVERWATCH // ADAPTIVE TELEMETRY & REASONING",
                  style="Header.TLabel").pack(side=tk.LEFT)
        self.status_lbl = tk.Label(top, text=" STATUS: STARTING ", bg="#1f6feb", fg="white",
                                   font=("Consolas", 10, "bold"), padx=8, pady=4)
        self.status_lbl.pack(side=tk.RIGHT)

        metrics = ttk.Frame(self.root, padding=(10, 0, 10, 10))
        metrics.pack(fill=tk.X)
        self.cpu_var = tk.StringVar(value="CPU: --")
        self.mem_var = tk.StringVar(value="MEM: --")
        self.conn_var = tk.StringVar(value="EXT CONNS: --")
        self.score_var = tk.StringVar(value="RISK SCORE: --")
        self.weights_var = tk.StringVar(value="WEIGHTS: --")
        for var in (self.cpu_var, self.mem_var, self.conn_var, self.score_var, self.weights_var):
            card = tk.Frame(metrics, bg="#161b22", bd=1, relief=tk.SOLID, padx=10, pady=9)
            card.pack(side=tk.LEFT, expand=True, fill=tk.X, padx=3)
            tk.Label(card, textvariable=var, bg="#161b22", fg="#79c0ff",
                     font=("Consolas", 9, "bold")).pack()

        controls = tk.Frame(self.root, bg="#161b22", padx=10, pady=8)
        controls.pack(fill=tk.X, padx=10, pady=(0, 10))
        tk.Checkbutton(controls, text="Enable auto-suspend (use cautiously)",
                       variable=self.auto_mitigate, bg="#161b22", fg="#f0883e",
                       selectcolor="#0f141a", activebackground="#161b22",
                       activeforeground="#f0883e", font=("Consolas", 9, "bold")).pack(side=tk.LEFT)
        self._make_button(controls, "Reinforce (+)", lambda: self._feedback(1.0), "#238636").pack(side=tk.RIGHT, padx=3)
        self._make_button(controls, "False Positive (-)", lambda: self._feedback(-1.0), "#da3633").pack(side=tk.RIGHT, padx=3)
        self._make_button(controls, "Resume Suspended", self._resume_all, "#8957e5").pack(side=tk.RIGHT, padx=3)
        self._make_button(controls, "Flush DNS", self._flush_dns, "#30363d").pack(side=tk.RIGHT, padx=3)

        paned = tk.PanedWindow(self.root, orient=tk.HORIZONTAL, bg="#0f141a", sashwidth=6)
        paned.pack(fill=tk.BOTH, expand=True, padx=10, pady=(0, 10))
        left = tk.Frame(paned, bg="#161b22")
        tk.Label(left, text="DIAGNOSTIC & AUDIT TRACE", bg="#21262d", fg="#c9d1d9",
                 font=("Consolas", 10, "bold"), anchor="w", padx=8, pady=4).pack(fill=tk.X)
        self.trace_box = tk.Text(left, bg="#0d1117", fg="#c9d1d9", font=("Consolas", 9),
                                 wrap=tk.WORD, state=tk.DISABLED)
        self.trace_box.pack(fill=tk.BOTH, expand=True)
        paned.add(left, width=640)
        right = tk.Frame(paned, bg="#161b22")
        tk.Label(right, text="TOP PROCESSES & EXTERNAL SOCKETS", bg="#21262d", fg="#c9d1d9",
                 font=("Consolas", 10, "bold"), anchor="w", padx=8, pady=4).pack(fill=tk.X)
        self.proc_box = tk.Text(right, bg="#0d1117", fg="#a5d6ff", font=("Consolas", 9),
                                wrap=tk.NONE, state=tk.DISABLED)
        self.proc_box.pack(fill=tk.BOTH, expand=True)
        paned.add(right, width=450)

    @staticmethod
    def _make_button(parent, text, command, color):
        return tk.Button(parent, text=text, command=command, bg=color, fg="white",
                         font=("Consolas", 9, "bold"), relief=tk.FLAT, padx=9, pady=4)

    def _collect_telemetry(self) -> dict:
        cpu = psutil.cpu_percent(interval=0.35)
        mem = psutil.virtual_memory().percent
        external = []
        try:
            for conn in psutil.net_connections(kind="inet"):
                if conn.status != psutil.CONN_ESTABLISHED or not conn.raddr:
                    continue
                ip_text = conn.raddr.ip
                try:
                    address = ipaddress.ip_address(ip_text)
                    if not (address.is_private or address.is_loopback or address.is_link_local
                            or address.is_multicast or address.is_unspecified):
                        external.append(f"{ip_text}:{conn.raddr.port} (PID {conn.pid})")
                except ValueError:
                    continue
        except (psutil.AccessDenied, psutil.Error, OSError):
            pass

        processes = []
        for proc in psutil.process_iter(["pid", "name", "cpu_percent", "memory_percent"]):
            try:
                info = proc.info
                processes.append(info)
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                continue
        processes.sort(key=lambda item: (item.get("cpu_percent") or 0.0) +
                        (item.get("memory_percent") or 0.0), reverse=True)
        top_proc = processes[0] if processes else {"pid": -1, "name": "none", "cpu_percent": 0.0}
        return {"cpu": cpu, "mem": mem, "ext_conns": len(external),
                "conn_list": external[:30], "top_procs": processes[:15], "top_proc": top_proc}

    def _start_monitor_thread(self) -> None:
        self.monitor_thread = threading.Thread(target=self._monitor_loop,
                                               name="OverwatchMonitor", daemon=True)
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
                    self.weights.save()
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
            return f"SUSPENDED PID {pid} ({name}); operator review required."
        except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.Error) as exc:
            return f"Could not suspend PID {pid} ({name}): {exc}"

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
        self.weights.adjust_weights(dominant, reward)
        self.weights.save()
        self._append_trace([f"[OPERATOR FEEDBACK] Reward={reward:+.1f} applied to {dominant.upper()} weight."])

    def _flush_dns(self) -> None:
        try:
            if os.name == "nt":
                cmd = ["ipconfig", "/flushdns"]
            else:
                cmd = ["resolvectl", "flush-caches"]
            completed = subprocess.run(cmd, capture_output=True, text=True, timeout=10, check=False)
            output = (completed.stdout or completed.stderr or "Command completed.").strip()
            self._append_trace([f"[MANUAL ACTION] DNS flush exit={completed.returncode}: {output[:500]}"])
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
        # Bound the text widget to avoid unbounded memory growth.
        try:
            line_count = int(self.trace_box.index("end-1c").split(".")[0])
            if line_count > 2500:
                self.trace_box.delete("1.0", f"{line_count - 2000}.0")
        except (tk.TclError, ValueError):
            pass
        self.trace_box.see(tk.END)
        self.trace_box.configure(state=tk.DISABLED)

    def _update_right_panel(self, telemetry: dict) -> None:
        self.proc_box.configure(state=tk.NORMAL)
        self.proc_box.delete("1.0", tk.END)
        self.proc_box.insert(tk.END, "=== TOP PROCESSES (CPU + MEM) ===\n")
        for proc in telemetry["top_procs"]:
            self.proc_box.insert(tk.END,
                f"PID {proc.get('pid', -1):<6} | CPU {proc.get('cpu_percent') or 0:>5.1f}% | "
                f"MEM {proc.get('memory_percent') or 0:>5.1f}% | {proc.get('name') or '?'}\n")
        self.proc_box.insert(tk.END, "\n=== ESTABLISHED EXTERNAL SOCKETS ===\n")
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
            mitigation_note = self._mitigate_process(int(top.get("pid", -1)),
                                                     str(top.get("name") or "unknown"))
        self.cpu_var.set(f"CPU: {telemetry['cpu']:.1f}%")
        self.mem_var.set(f"MEM: {telemetry['mem']:.1f}%")
        self.conn_var.set(f"EXT CONNS: {telemetry['ext_conns']}")
        self.score_var.set(f"RISK SCORE: {result['score']:.3f}")
        self.weights_var.set(f"WEIGHTS: C={self.weights.w_cpu:.2f} M={self.weights.w_mem:.2f} N={self.weights.w_conn:.2f}")
        if result["status"] == "ALERT":
            self.status_lbl.configure(text=" STATUS: ANOMALY ALERT ", bg="#da3633")
        else:
            self.status_lbl.configure(text=" STATUS: NOMINAL ", bg="#238636")
        lines = [f"--- Cycle @ {result['timestamp']} ({result['status']}) ---"] + result["trace"]
        if mitigation_note:
            lines.append(f"[5. AUTO-MITIGATION] {mitigation_note}")
        self._append_trace(lines)
        self._update_right_panel(telemetry)

    def on_close(self) -> None:
        if not messagebox.askyesno("Exit Overwatch", "Close Overwatch and resume processes suspended by this session?"):
            return
        self.running.clear()
        if self.monitor_thread and self.monitor_thread.is_alive():
            self.monitor_thread.join(timeout=2.5)
        self._resume_all()
        self.weights.save()
        self.root.destroy()


def main() -> None:
    root = tk.Tk()
    app = OverwatchGUI(root)
    root.protocol("WM_DELETE_WINDOW", app.on_close)
    root.mainloop()


if __name__ == "__main__":
    main()
