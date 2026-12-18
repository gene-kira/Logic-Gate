import os
import sys
import time
import ctypes
import threading
import tkinter as tk
from tkinter import ttk
import psutil

# Native Windows Kernel32 & WinMM API bindings for high-precision scheduling
kernel32 = ctypes.windll.kernel32
winmm = ctypes.windll.winmm

PROCESS_ALL_ACCESS = 0x1F0FFF
HIGH_PRIORITY_CLASS = 0x00000080

# Protected Windows kernel/system processes that must NEVER be touched
PROTECTED_PROCESSES = {
    "system", "registry", "smss.exe", "csrss.exe", "wininit.exe",
    "services.exe", "lsass.exe", "svchost.exe", "winlogon.exe",
    "dwm.exe", "audiodg.exe", "memory compression", "idle",
    "taskmgr.exe", "python.exe", "pythonw.exe"
}


def is_admin() -> bool:
    try:
        return bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception:
        return False


def set_windows_timer_resolution(period_ms: int = 1):
    """Tightens Windows thread scheduler quantum to 1ms without touching CPU clocks."""
    winmm.timeBeginPeriod(period_ms)


def restore_windows_timer_resolution(period_ms: int = 1):
    winmm.timeEndPeriod(period_ms)


class MultiCoreRouterEngine:
    def __init__(self, reserved_physical_cores: int = 4):
        self.logical_cores = psutil.cpu_count(logical=True) or 4
        self.physical_cores = psutil.cpu_count(logical=False) or max(1, self.logical_cores // 2)
        self.smt_ratio = max(1, self.logical_cores // self.physical_cores)

        # Build physical-core-only mask (skips hyperthreads to avoid execution unit contention)
        all_physical_indices = [i * self.smt_ratio for i in range(self.physical_cores)]

        # Ensure at least 1 core remains for OS offload
        split_idx = min(reserved_physical_cores, max(1, len(all_physical_indices) - 1))

        self.game_cores = all_physical_indices[:split_idx]
        game_core_set = set(self.game_cores)
        self.offload_cores = [c for c in range(self.logical_cores) if c not in game_core_set]

        self.target_game_name = ""
        self.running = False
        self.stats = {
            "game_pids": [],
            "offloaded_count": 0,
            "skipped_count": 0,
            "per_core_load": [0.0] * self.logical_cores,
            "last_action": "Idle - Waiting to engage"
        }

    def update_partition_split(self, reserved_physical_cores: int):
        all_physical_indices = [i * self.smt_ratio for i in range(self.physical_cores)]
        split_idx = min(reserved_physical_cores, max(1, len(all_physical_indices) - 1))
        self.game_cores = all_physical_indices[:split_idx]
        game_core_set = set(self.game_cores)
        self.offload_cores = [c for c in range(self.logical_cores) if c not in game_core_set]

    def route_all_processes(self):
        target = self.target_game_name.strip().lower()
        game_pids = []
        offloaded = 0
        skipped = 0

        for proc in psutil.process_iter(["pid", "name"]):
            try:
                pid = proc.info["pid"]
                name = (proc.info["name"] or "").lower()

                if pid <= 4 or name in PROTECTED_PROCESSES:
                    skipped += 1
                    continue

                # Match target game executable
                if target and (name == target or target in name):
                    game_pids.append(pid)
                    current_aff = proc.cpu_affinity()
                    if set(current_aff) != set(self.game_cores):
                        proc.cpu_affinity(self.game_cores)
                    if proc.nice() != psutil.HIGH_PRIORITY_CLASS:
                        proc.nice(psutil.HIGH_PRIORITY_CLASS)

                    # Distribute individual heavy game threads across the isolated physical cores
                    threads = proc.threads()
                    for idx, t in enumerate(threads):
                        assigned_core = self.game_cores[idx % len(self.game_cores)]
                        self._pin_thread_ideal_processor(t.id, assigned_core)

                else:
                    # Offload background & OS tasks onto the remaining server cores
                    current_aff = proc.cpu_affinity()
                    if set(current_aff) != set(self.offload_cores):
                        proc.cpu_affinity(self.offload_cores)
                    offloaded += 1

            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                skipped += 1

        self.stats["game_pids"] = game_pids
        self.stats["offloaded_count"] = offloaded
        self.stats["skipped_count"] = skipped
        self.stats["per_core_load"] = psutil.cpu_percent(interval=None, percpu=True)

        if target:
            if game_pids:
                self.stats["last_action"] = (
                    f"Locked {target} (PIDs: {game_pids}) -> Cores {self.game_cores} | "
                    f"Offloaded {offloaded} tasks -> {len(self.offload_cores)} cores"
                )
            else:
                self.stats["last_action"] = (
                    f"Waiting for '{target}' to launch... ({offloaded} background tasks isolated)"
                )
        else:
            self.stats["last_action"] = f"Background offload active across {len(self.offload_cores)} cores"

    def _pin_thread_ideal_processor(self, thread_id: int, core_index: int):
        """Sets Windows IdealProcessor hint so threads spread evenly without bouncing."""
        THREAD_SET_INFORMATION = 0x0020
        h_thread = kernel32.OpenThread(THREAD_SET_INFORMATION, False, thread_id)
        if h_thread:
            kernel32.SetThreadIdealProcessor(h_thread, core_index)
            kernel32.CloseHandle(h_thread)

    def reset_all_affinities(self):
        """Restores default Windows all-core affinity to every accessible process."""
        all_cores = list(range(self.logical_cores))
        restored = 0
        for proc in psutil.process_iter(["pid", "name"]):
            try:
                if proc.info["pid"] <= 4:
                    continue
                proc.cpu_affinity(all_cores)
                if proc.nice() == psutil.HIGH_PRIORITY_CLASS:
                    proc.nice(psutil.NORMAL_PRIORITY_CLASS)
                restored += 1
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                pass
        self.stats["last_action"] = f"Restored default all-core scheduling ({restored} processes)"
class BeastCoreRouterGUI:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("BEAST MODE // Multi-Core Server Affinity & Process Router")
        self.root.geometry("860x620")
        self.root.configure(bg="#11141a")

        self.engine = MultiCoreRouterEngine(reserved_physical_cores=4)
        self.worker_thread = None

        self._build_ui()
        self._refresh_process_dropdown()
        self._update_telemetry_loop()

    def _build_ui(self):
        style = ttk.Style()
        style.theme_use("clam")
        style.configure("TFrame", background="#11141a")
        style.configure("TLabel", background="#11141a", foreground="#e2e8f0", font=("Consolas", 10))
        style.configure("Header.TLabel", font=("Consolas", 13, "bold"), foreground="#38bdf8")
        style.configure("TButton", font=("Consolas", 10, "bold"), padding=6)

        main = ttk.Frame(self.root, padding=14)
        main.pack(fill=tk.BOTH, expand=True)

        # Header
        admin_tag = "ADMIN ACTIVE" if is_admin() else "NON-ADMIN (Run as Admin for full control)"
        ttk.Label(
            main,
            text=f"BEAST MODE CORE ROUTER  |  {self.engine.physical_cores} Physical / {self.engine.logical_cores} Logical Threads  |  {admin_tag}",
            style="Header.TLabel"
        ).pack(anchor="w", pady=(0, 10))

        # Control Panel
        ctrl_frame = ttk.Frame(main)
        ctrl_frame.pack(fill=tk.X, pady=6)

        ttk.Label(ctrl_frame, text="Target Game Executable:").grid(row=0, column=0, sticky="w", padx=(0, 8))
        self.game_combo = ttk.Combobox(ctrl_frame, width=32, font=("Consolas", 10))
        self.game_combo.grid(row=0, column=1, sticky="w", padx=(0, 8))
        self.game_combo.set("cs2.exe")

        ttk.Button(ctrl_frame, text="Refresh List", command=self._refresh_process_dropdown).grid(row=0, column=2, padx=4)

        ttk.Label(ctrl_frame, text="Dedicated Physical Cores:").grid(row=1, column=0, sticky="w", pady=(8, 0))
        self.core_spin = tk.Spinbox(
            ctrl_frame,
            from_=1,
            to=max(1, self.engine.physical_cores - 1),
            width=6,
            font=("Consolas", 10),
            command=self._on_core_count_change
        )
        self.core_spin.delete(0, "end")
        self.core_spin.insert(0, str(min(4, max(1, self.engine.physical_cores - 1))))
        self.core_spin.grid(row=1, column=1, sticky="w", pady=(8, 0))

        self.partition_label = ttk.Label(
            ctrl_frame,
            text=f"Game Zone: {self.engine.game_cores}  |  OS Offload Pool: {len(self.engine.offload_cores)} threads"
        )
        self.partition_label.grid(row=1, column=2, columnspan=2, sticky="w", padx=8, pady=(8, 0))

        # Action Buttons
        btn_frame = ttk.Frame(main)
        btn_frame.pack(fill=tk.X, pady=10)

        self.start_btn = tk.Button(
            btn_frame,
            text="ENGAGE CORE ISOLATION",
            bg="#16a34a",
            fg="white",
            font=("Consolas", 10, "bold"),
            relief="flat",
            padx=14,
            pady=6,
            command=self.start_routing
        )
        self.start_btn.pack(side=tk.LEFT, padx=(0, 10))

        self.stop_btn = tk.Button(
            btn_frame,
            text="STOP & RESTORE DEFAULT CORES",
            bg="#dc2626",
            fg="white",
            font=("Consolas", 10, "bold"),
            relief="flat",
            padx=14,
            pady=6,
            state=tk.DISABLED,
            command=self.stop_routing
        )
        self.stop_btn.pack(side=tk.LEFT)

        # Status Banner
        self.status_var = tk.StringVar(value="Status: Ready")
        ttk.Label(main, textvariable=self.status_var, foreground="#facc15").pack(anchor="w", pady=(4, 10))

        # Live Per-Core Load Grid
        ttk.Label(main, text="LIVE SERVER CORE UTILIZATION (GREEN = GAME ZONE | BLUE = OS DATA OFFLOAD):").pack(anchor="w")

        self.canvas = tk.Canvas(main, bg="#181c24", height=360, highlightthickness=1, highlightbackground="#2d3748")
        self.canvas.pack(fill=tk.BOTH, expand=True, pady=(6, 0))

    def _on_core_count_change(self):
        try:
            val = int(self.core_spin.get())
            self.engine.update_partition_split(val)
            self.partition_label.config(
                text=f"Game Zone: {self.engine.game_cores}  |  OS Offload Pool: {len(self.engine.offload_cores)} threads"
            )
        except ValueError:
            pass

    def _refresh_process_dropdown(self):
        names = set()
        for p in psutil.process_iter(["name"]):
            try:
                n = p.info["name"]
                if n and n.lower() not in PROTECTED_PROCESSES and n.lower().endswith(".exe"):
                    names.add(n)
            except (psutil.NoSuchProcess, psutil.AccessDenied):
                pass
        sorted_names = sorted(names, key=str.lower)
        self.game_combo["values"] = sorted_names

    def start_routing(self):
        self._on_core_count_change()
        self.engine.target_game_name = self.game_combo.get().strip()
        self.engine.running = True
        set_windows_timer_resolution(1)

        self.start_btn.config(state=tk.DISABLED)
        self.stop_btn.config(state=tk.NORMAL)

        self.worker_thread = threading.Thread(target=self._routing_loop, daemon=True)
        self.worker_thread.start()

    def stop_routing(self):
        self.engine.running = False
        restore_windows_timer_resolution(1)
        self.engine.reset_all_affinities()
        self.start_btn.config(state=tk.NORMAL)
        self.stop_btn.config(state=tk.DISABLED)
        self.status_var.set(f"Status: {self.engine.stats['last_action']}")

    def _routing_loop(self):
        while self.engine.running:
            self.engine.route_all_processes()
            time.sleep(1.5)

    def _update_telemetry_loop(self):
        if self.engine.running:
            self.status_var.set(f"Status: {self.engine.stats['last_action']}")
        self._draw_core_bars()
        self.root.after(750, self._update_telemetry_loop)

    def _draw_core_bars(self):
        self.canvas.delete("all")
        loads = psutil.cpu_percent(interval=None, percpu=True)
        if not loads:
            return

        w = max(400, self.canvas.winfo_width())
        h = max(250, self.canvas.winfo_height())

        cols = 4 if len(loads) <= 16 else 8
        rows = (len(loads) + cols - 1) // cols

        cell_w = w / cols
        cell_h = h / rows
        game_set = set(self.engine.game_cores)

        for idx, load in enumerate(loads):
            r = idx // cols
            c = idx % cols
            x0 = c * cell_w + 8
            y0 = r * cell_h + 8
            x1 = (c + 1) * cell_w - 8
            y1 = (r + 1) * cell_h - 8

            is_game_core = idx in game_set
            bar_color = "#22c55e" if is_game_core else "#3b82f6"
            zone_tag = "GAME" if is_game_core else "POOL"

            self.canvas.create_rectangle(x0, y0, x1, y1, outline="#334155", fill="#0f172a")

            bar_top = y0 + 22
            bar_bottom = y1 - 6
            bar_width = (x1 - x0 - 12) * (min(100.0, load) / 100.0)
            self.canvas.create_rectangle(
                x0 + 6, bar_top, x0 + 6 + bar_width, bar_bottom,
                fill=bar_color, outline=""
            )

            self.canvas.create_text(
                x0 + 8, y0 + 11,
                anchor="w",
                fill="#f8fafc",
                font=("Consolas", 9, "bold"),
                text=f"C{idx:02d} [{zone_tag}] {load:4.1f}%"
            )


if __name__ == "__main__":
    if os.name != "nt":
        print("This Windows kernel affinity router requires Windows OS.")
        sys.exit(1)

    root = tk.Tk()
    app = BeastCoreRouterGUI(root)

    def on_close():
        if app.engine.running:
            app.stop_routing()
        root.destroy()

    root.protocol("WM_DELETE_WINDOW", on_close)
    root.mainloop()