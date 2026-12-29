"""
Windows Control Plane — Copilot Cache & System Control Center
Python 3.10+ | Windows 10/11 | Standard library only

Safety model:
- Requests UAC elevation on Windows startup, retaining the original behavior.
- Destructive actions are explicit, confirmed, and logged.
- Does not disable Defender, Firewall, UAC, updates, or security services.
- Process termination and lock-release kills are blocked for protected core processes.
- Service actions are restricted to an allowlist of common, non-security services.
- Repair commands run in the background and never force a reboot.
"""

import ctypes
import csv
import io
import os
import re
import shutil
import stat
import subprocess
import sys
import threading
import time
import tkinter as tk
from datetime import datetime
from pathlib import Path
from tkinter import filedialog, messagebox, scrolledtext, ttk

APP_NAME = "Windows Control Plane"
MOVEFILE_DELAY_UNTIL_REBOOT = 0x00000004
PROCESS_QUERY_LIMITED_INFORMATION = 0x1000
PROCESS_TERMINATE = 0x0001

PROTECTED_NAMES = {
    "system", "system idle process", "idle", "smss.exe", "csrss.exe",
    "wininit.exe", "services.exe", "lsass.exe", "winlogon.exe", "dwm.exe",
    "fontdrvhost.exe", "registry", "secure system", "svchost.exe",
    "sihost.exe", "explorer.exe", "audiodg.exe",
}

# Deliberately excludes security, firewall, update, identity and core OS services.
SERVICE_ALLOWLIST = {
    "Spooler": "Print Spooler",
    "WSearch": "Windows Search",
    "SysMain": "SysMain (Superfetch)",
    "BITS": "Background Intelligent Transfer Service",
    "Dnscache": "DNS Client",
    "Themes": "Themes",
    "TabletInputService": "Touch Keyboard and Handwriting Panel",
}

CREATE_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)


def run_command(args, timeout=None, check=False):
    return subprocess.run(
        args, capture_output=True, text=True, errors="replace",
        timeout=timeout, check=check, creationflags=CREATE_NO_WINDOW
    )


def ensure_admin():
    if sys.platform != "win32":
        return
    try:
        if not ctypes.windll.shell32.IsUserAnAdmin():
            script = os.path.abspath(sys.argv[0])
            result = ctypes.windll.shell32.ShellExecuteW(
                None, "runas", sys.executable,
                subprocess.list2cmdline([script] + sys.argv[1:]), None, 1
            )
            if result <= 32:
                raise OSError(f"ShellExecuteW returned code {result}")
            sys.exit(0)
    except SystemExit:
        raise
    except Exception as exc:
        print(f"[Windows Control Plane] Elevation failed: {exc}")
        sys.exit(1)


def is_admin():
    if sys.platform != "win32":
        return False
    try:
        return bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception:
        return False


def is_protected_pid(name, pid):
    return pid <= 4 or (name or "").strip().lower() in PROTECTED_NAMES


def format_bytes(num_bytes):
    value = float(max(0, num_bytes))
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if value < 1024 or unit == "TB":
            return f"{int(value)} B" if unit == "B" else f"{value:.1f} {unit}"
        value /= 1024
    return f"{value:.1f} TB"


def folder_size_bytes(path):
    total = 0
    try:
        for root, _, files in os.walk(path):
            for name in files:
                try:
                    total += (Path(root) / name).stat().st_size
                except OSError:
                    pass
    except OSError:
        pass
    return total


def candidate_cache_dirs():
    local = Path(os.environ.get("LOCALAPPDATA", ""))
    if not str(local):
        return []
    candidates = [
        local / "Microsoft" / "Copilot",
        local / "Microsoft" / "Edge" / "User Data" / "Default" / "Code Cache",
    ]
    packages = local / "Packages"
    if packages.exists():
        try:
            for pkg in packages.glob("*Copilot*"):
                candidates.extend([pkg / "LocalCache", pkg / "AC" / "Temp"])
        except OSError:
            pass
    result, seen = [], set()
    for path in candidates:
        try:
            key = str(path.resolve()).lower()
            if path.exists() and key not in seen:
                result.append(path)
                seen.add(key)
        except OSError:
            continue
    return result


def schedule_delete_on_reboot(target):
    if sys.platform != "win32":
        return False, "Reboot deletion is only supported on Windows"
    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel32.MoveFileExW.argtypes = [ctypes.c_wchar_p, ctypes.c_wchar_p, ctypes.c_uint]
    kernel32.MoveFileExW.restype = ctypes.c_int
    ok = bool(kernel32.MoveFileExW(str(target), None, MOVEFILE_DELAY_UNTIL_REBOOT))
    return (True, "Scheduled for deletion on next reboot") if ok else (
        False, f"MoveFileExW failed (WinError {ctypes.get_last_error()})"
    )


def _nt_process_control(pid, fn_name, label):
    ntdll = ctypes.WinDLL("ntdll.dll", use_last_error=True)
    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    access = 0x0800  # PROCESS_SUSPEND_RESUME
    kernel32.OpenProcess.argtypes = [ctypes.c_ulong, ctypes.c_int, ctypes.c_ulong]
    kernel32.OpenProcess.restype = ctypes.c_void_p
    handle = kernel32.OpenProcess(access, False, pid)
    if not handle:
        return False, f"OpenProcess failed (WinError {ctypes.get_last_error()})"
    try:
        fn = getattr(ntdll, fn_name)
        status = fn(ctypes.c_void_p(handle))
        return (True, label) if status == 0 else (False, f"{fn_name} NTSTATUS 0x{status & 0xFFFFFFFF:08X}")
    finally:
        kernel32.CloseHandle(ctypes.c_void_p(handle))


def suspend_pid(pid):
    return _nt_process_control(pid, "NtSuspendProcess", "Suspended")


def resume_pid(pid):
    return _nt_process_control(pid, "NtResumeProcess", "Resumed")


def find_locking_pids(target_dir):
    # Windows Restart Manager via a short PowerShell helper.
    path = str(target_dir).replace("'", "''")
    script = rf"""
$ErrorActionPreference = 'SilentlyContinue'
$p = '{path}'
$files = @(Get-ChildItem -LiteralPath $p -File -Recurse -Force |
    Select-Object -First 80 -ExpandProperty FullName)
if (-not $files) {{ $files = @($p) }}
$code = @'
using System;
using System.Runtime.InteropServices;
using System.Collections.Generic;
public class RmProbe {{
 [DllImport("rstrtmgr.dll", CharSet=CharSet.Unicode)] static extern int RmStartSession(out uint h,int f,string k);
 [DllImport("rstrtmgr.dll")] static extern int RmEndSession(uint h);
 [DllImport("rstrtmgr.dll",CharSet=CharSet.Unicode)] static extern int RmRegisterResources(uint h,uint n,string[] f,uint a,IntPtr ap,uint s,string[] sn);
 [DllImport("rstrtmgr.dll")] static extern int RmGetList(uint h,out uint need,ref uint count,[In,Out] INFO[] info,ref uint reasons);
 [StructLayout(LayoutKind.Sequential)] struct FT {{ public uint lo,hi; }}
 [StructLayout(LayoutKind.Sequential,CharSet=CharSet.Unicode)] struct INFO {{
  public int pid; [MarshalAs(UnmanagedType.ByValTStr,SizeConst=256)] public string app;
  [MarshalAs(UnmanagedType.ByValTStr,SizeConst=64)] public string svc;
  public int type; public uint status,session; [MarshalAs(UnmanagedType.Bool)] public bool restart;
  public FT start,frame;
 }}
 public static string[] Get(string[] files) {{
  var output=new List<string>(); uint h;
  if(RmStartSession(out h,0,Guid.NewGuid().ToString())!=0) return output.ToArray();
  try {{
   if(RmRegisterResources(h,(uint)files.Length,files,0,IntPtr.Zero,0,null)!=0) return output.ToArray();
   uint need=0,count=0,reasons=0; RmGetList(h,out need,ref count,null,ref reasons);
   if(need==0) return output.ToArray();
   var info=new INFO[need]; count=need;
   if(RmGetList(h,out need,ref count,info,ref reasons)==0)
    for(int i=0;i<count;i++) output.Add(info[i].app+"|"+info[i].pid);
  }} finally {{ RmEndSession(h); }}
  return output.ToArray();
 }}
}}
'@
Add-Type -TypeDefinition $code -ErrorAction SilentlyContinue
[RmProbe]::Get($files)
"""
    try:
        res = run_command(
            ["powershell", "-NoProfile", "-NonInteractive", "-ExecutionPolicy",
             "Bypass", "-Command", script], timeout=25
        )
        found, seen = [], set()
        for line in (res.stdout or "").splitlines():
            if "|" not in line:
                continue
            name, raw_pid = line.rsplit("|", 1)
            if raw_pid.strip().isdigit() and int(raw_pid) not in seen:
                seen.add(int(raw_pid))
                found.append((name.strip() or "Unknown", int(raw_pid)))
        return found
    except Exception:
        return []


def _remove_readonly(func, path, exc_info):
    try:
        os.chmod(path, stat.S_IWRITE)
        func(path)
    except Exception:
        pass


def remove_tree_best_effort(target, defer_reboot, log_fn):
    removed = locked = deferred = 0
    for root, dirs, files in os.walk(target, topdown=False):
        root_path = Path(root)
        for name in files:
            fp = root_path / name
            try:
                os.chmod(fp, stat.S_IWRITE)
                fp.unlink()
                removed += 1
            except OSError as exc:
                locked += 1
                if defer_reboot:
                    ok, msg = schedule_delete_on_reboot(fp)
                    if ok:
                        deferred += 1
                        log_fn(f"    Reboot-delete queued: {fp.name}")
                    elif locked <= 5:
                        log_fn(f"    Locked: {fp.name} ({exc}; {msg})")
                elif locked <= 5:
                    log_fn(f"    Locked: {fp.name} ({exc})")
        for name in dirs:
            dp = root_path / name
            try:
                dp.rmdir()
            except OSError:
                if defer_reboot:
                    ok, _ = schedule_delete_on_reboot(dp)
                    deferred += int(ok)
    try:
        shutil.rmtree(target, onerror=_remove_readonly)
    except OSError:
        if defer_reboot:
            ok, _ = schedule_delete_on_reboot(target)
            deferred += int(ok)
    log_fn(f"  Partial clear: removed {removed}, locked {locked}, reboot-queued {deferred}.")
    return removed, locked, deferred


class ControlPlaneGUI:
    def __init__(self, root):
        self.root = root
        self.root.title(f"{APP_NAME} {'[Administrator]' if is_admin() else '[Standard User]'}")
        self.root.geometry("1160x800")
        self.root.minsize(860, 600)
        self.root.configure(bg="#101722")
        self.busy = False
        self.last_backup_dir = None
        self.reboot_queued_count = 0
        self.targets = []
        self.process_rows = []
        self.service_rows = []
        self.lock_rows = []  # (target, proc_name, pid, status)

        self.pause_resume_var = tk.BooleanVar(value=False)
        self.stop_procs_var = tk.BooleanVar(value=True)
        self.kill_webview_var = tk.BooleanVar(value=True)
        self.backup_var = tk.BooleanVar(value=True)
        self.partial_clear_var = tk.BooleanVar(value=True)
        self.defer_reboot_var = tk.BooleanVar(value=False)
        self.flush_dns_var = tk.BooleanVar(value=False)
        self.status_var = tk.StringVar(value="Ready")
        self.search_process_var = tk.StringVar()
        self.lock_target_var = tk.StringVar()
        self.service_var = tk.StringVar(value="WSearch")

        self._style()
        self._build_ui()
        self.scan_targets()
        self.refresh_dashboard()

    def _style(self):
        style = ttk.Style()
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure(".", font=("Segoe UI", 9))
        style.configure("TFrame", background="#101722")
        style.configure("TLabelframe", background="#101722", foreground="#e8eef7")
        style.configure("TLabelframe.Label", background="#101722", foreground="#9fc5ef")
        style.configure("TLabel", background="#101722", foreground="#dce6f2")
        style.configure("TCheckbutton", background="#101722", foreground="#dce6f2")
        style.configure("TNotebook", background="#101722", borderwidth=0)
        style.configure("TNotebook.Tab", padding=(14, 8), background="#1a2736", foreground="#dce6f2")
        style.map("TNotebook.Tab", background=[("selected", "#24517a")])
        style.configure("Treeview", background="#172332", fieldbackground="#172332",
                        foreground="#e6edf5", rowheight=25)
        style.configure("Treeview.Heading", background="#263b52", foreground="#ffffff")
        style.configure("TButton", padding=(9, 6))
        style.configure("Horizontal.TProgressbar", troughcolor="#1a2736", background="#3c9be8")

    def _build_ui(self):
        header = ttk.Frame(self.root, padding=(14, 10))
        header.pack(fill="x")
        ttk.Label(header, text="WINDOWS CONTROL PLANE", font=("Segoe UI Semibold", 17)).pack(side="left")
        ttk.Label(header, text=f"  {'ADMINISTRATOR' if is_admin() else 'STANDARD USER'}",
                  foreground="#78c6a3").pack(side="left", padx=12)
        ttk.Button(header, text="Scan & Unlock Locks", command=self.open_locks_and_scan).pack(side="right", padx=(6, 0))
        ttk.Button(header, text="Refresh All", command=self.refresh_all).pack(side="right")

        self.notebook = ttk.Notebook(self.root)
        self.notebook.pack(fill="both", expand=True, padx=12, pady=(0, 8))

        self.dashboard_tab = ttk.Frame(self.notebook, padding=12)
        self.cache_tab = ttk.Frame(self.notebook, padding=12)
        self.locks_tab = ttk.Frame(self.notebook, padding=12)
        self.process_tab = ttk.Frame(self.notebook, padding=12)
        self.service_tab = ttk.Frame(self.notebook, padding=12)
        self.maintenance_tab = ttk.Frame(self.notebook, padding=12)
        self.log_tab = ttk.Frame(self.notebook, padding=8)

        for tab, label in [
            (self.dashboard_tab, "Overview"),
            (self.cache_tab, "Copilot Cache"),
            (self.locks_tab, "File Locks"),
            (self.process_tab, "Processes"),
            (self.service_tab, "Services"),
            (self.maintenance_tab, "Maintenance"),
            (self.log_tab, "Activity Log"),
        ]:
            self.notebook.add(tab, text=label)

        self._build_dashboard()
        self._build_cache()
        self._build_locks()
        self._build_processes()
        self._build_services()
        self._build_maintenance()

        log_bar = ttk.Frame(self.log_tab)
        log_bar.pack(fill="x", pady=(0, 6))
        ttk.Button(log_bar, text="Export Log", command=self.export_log).pack(side="left")
        ttk.Button(log_bar, text="Clear Log", command=lambda: self.log_box.delete("1.0", "end")).pack(side="left", padx=6)

        self.log_box = scrolledtext.ScrolledText(
            self.log_tab, wrap="word", font=("Consolas", 9),
            bg="#0b1119", fg="#cfe0f1", insertbackground="white",
            relief="flat", padx=8, pady=8
        )
        self.log_box.pack(fill="both", expand=True)

        bottom = ttk.Frame(self.root, padding=(12, 4))
        bottom.pack(fill="x", side="bottom")
        self.progress = ttk.Progressbar(bottom, mode="determinate", maximum=100)
        self.progress.pack(fill="x", pady=(0, 4))
        ttk.Label(bottom, textvariable=self.status_var, relief="sunken", anchor="w").pack(fill="x")

    def _build_dashboard(self):
        ttk.Label(self.dashboard_tab, text="Live system snapshot",
                  font=("Segoe UI Semibold", 14)).pack(anchor="w", pady=(0, 8))
        self.dashboard_text = scrolledtext.ScrolledText(
            self.dashboard_tab, height=13, wrap="word", font=("Consolas", 10),
            bg="#0b1119", fg="#d6e6f6", relief="flat"
        )
        self.dashboard_text.pack(fill="both", expand=True)
        actions = ttk.LabelFrame(self.dashboard_tab, text="Immediate controls", padding=10)
        actions.pack(fill="x", pady=10)
        buttons = [
            ("Flush DNS", self.flush_dns),
            ("Restart Explorer", self.restart_explorer),
            ("Scan & Unlock Locks", self.open_locks_and_scan),
            ("Restart Print Spooler", lambda: self.service_action("Spooler", "restart")),
            ("Restart Windows Search", lambda: self.service_action("WSearch", "restart")),
            ("Open Task Manager", lambda: self.open_target("taskmgr.exe")),
        ]
        for i, (label, command) in enumerate(buttons):
            ttk.Button(actions, text=label, command=command).grid(
                row=i // 3, column=i % 3, sticky="ew", padx=4, pady=4
            )
        for col in range(3):
            actions.columnconfigure(col, weight=1)
        ttk.Label(self.dashboard_tab,
                  text="Controls run in the current Windows session. Kernel locks on protected system PIDs cannot be removed in user mode.",
                  foreground="#9fb4c9", wraplength=980).pack(anchor="w")

    def _build_cache(self):
        opts = ttk.LabelFrame(self.cache_tab, text="Cache cleanup options", padding=8)
        opts.pack(fill="x")
        options = [
            ("Back up targeted folders to %TEMP% before clearing", self.backup_var),
            ("Stop Copilot / Widgets / SearchHost before clearing", self.stop_procs_var),
            ("Also stop msedgewebview2.exe", self.kill_webview_var),
            ("Partial-clear fallback for files that are not locked", self.partial_clear_var),
            ("Queue locked files for deletion on next reboot (OFF by default)", self.defer_reboot_var),
            ("Pause locking processes before delete (advanced; OFF by default)", self.pause_resume_var),
            ("Flush Windows DNS cache after cleanup", self.flush_dns_var),
        ]
        for i, (label, var) in enumerate(options):
            ttk.Checkbutton(opts, text=label, variable=var).grid(
                row=i // 2, column=i % 2, sticky="w", padx=8, pady=3
            )
        frame = ttk.LabelFrame(self.cache_tab, text="Detected cache directories", padding=8)
        frame.pack(fill="both", expand=True, pady=8)
        self.targets_list = tk.Listbox(frame, height=6, bg="#172332", fg="#e6edf5",
                                       selectbackground="#24517a", relief="flat")
        self.targets_list.pack(fill="both", expand=True)
        buttons = ttk.Frame(self.cache_tab)
        buttons.pack(fill="x")
        ttk.Button(buttons, text="Rescan", command=self.scan_targets).pack(side="left")
        ttk.Button(buttons, text="Scan & Unlock Locks", command=self.open_locks_and_scan).pack(side="left", padx=6)
        ttk.Button(buttons, text="Dry Run", command=lambda: self.start_cache_job(False)).pack(side="left")
        ttk.Button(buttons, text="Backup & Clear", command=lambda: self.start_cache_job(True)).pack(side="left", padx=6)
        ttk.Button(buttons, text="Open Last Backup", command=self.open_last_backup).pack(side="left")

    def _build_locks(self):
        ttk.Label(self.locks_tab, text="PID lock scanner & selective/bulk unlocker",
                  font=("Segoe UI Semibold", 13)).pack(anchor="w", pady=(0, 6))

        top = ttk.Frame(self.locks_tab)
        top.pack(fill="x", pady=(0, 8))
        ttk.Label(top, text="Extra path:").pack(side="left")
        entry = ttk.Entry(top, textvariable=self.lock_target_var, width=54)
        entry.pack(side="left", padx=6)
        ttk.Button(top, text="Browse...", command=self.browse_lock_target).pack(side="left")
        ttk.Button(top, text="Scan Locks", command=self.scan_all_locks).pack(side="left", padx=6)

        self.locks_tree = ttk.Treeview(
            self.locks_tab,
            columns=("target", "process", "pid", "guard", "status"),
            show="headings",
            selectmode="extended",
            height=15,
        )
        specs = [
            ("target", "Target Path", 360),
            ("process", "Process", 220),
            ("pid", "PID", 85),
            ("guard", "Safety", 120),
            ("status", "Status", 180),
        ]
        for col, label, width in specs:
            self.locks_tree.heading(col, text=label)
            self.locks_tree.column(col, width=width, anchor="w")
        self.locks_tree.pack(fill="both", expand=True)

        actions = ttk.Frame(self.locks_tab)
        actions.pack(fill="x", pady=(8, 0))
        ttk.Button(actions, text="Select All", command=self.select_all_locks).pack(side="left")
        ttk.Button(actions, text="Clear Selection", command=lambda: self.locks_tree.selection_remove(*self.locks_tree.selection())).pack(side="left", padx=6)
        ttk.Button(actions, text="Unlock Selected", command=lambda: self.unlock_locks(mode="selected")).pack(side="left", padx=6)
        ttk.Button(actions, text="Unlock All (Safe)", command=lambda: self.unlock_locks(mode="all")).pack(side="left")

        ttk.Label(
            self.locks_tab,
            text="Note: Windows does not support detaching file handles from arbitrary PIDs safely in user mode. Unlocking releases locks by terminating non-protected locking PIDs after confirmation.",
            foreground="#9fb4c9",
            wraplength=980,
        ).pack(anchor="w", pady=6)

    def _build_processes(self):
        top = ttk.Frame(self.process_tab)
        top.pack(fill="x", pady=(0, 8))
        ttk.Label(top, text="Filter:").pack(side="left")
        search = ttk.Entry(top, textvariable=self.search_process_var, width=28)
        search.pack(side="left", padx=6)
        search.bind("<KeyRelease>", lambda _e: self.filter_processes())
        ttk.Button(top, text="Refresh", command=self.refresh_processes).pack(side="left")
        ttk.Button(top, text="End Selected Process", command=self.end_selected_process).pack(side="left", padx=6)
        self.process_tree = ttk.Treeview(
            self.process_tab, columns=("pid", "name", "memory"), show="headings", height=18
        )
        for col, label, width in [("pid", "PID", 90), ("name", "Process", 430), ("memory", "Memory", 130)]:
            self.process_tree.heading(col, text=label)
            self.process_tree.column(col, width=width, anchor="w")
        self.process_tree.pack(fill="both", expand=True)
        ttk.Label(self.process_tab,
                  text="Protected Windows core processes cannot be ended here. Ending an application can still cause unsaved work to be lost.",
                  foreground="#9fb4c9", wraplength=950).pack(anchor="w", pady=6)

    def _build_services(self):
        ttk.Label(self.service_tab, text="Managed service controls",
                  font=("Segoe UI Semibold", 13)).pack(anchor="w", pady=(0, 8))
        ttk.Label(self.service_tab, text="Only the allowlisted services below can be controlled from this panel.").pack(anchor="w")
        self.service_tree = ttk.Treeview(
            self.service_tab, columns=("name", "display", "state"), show="headings", height=10
        )
        for col, label, width in [("name", "Service name", 190), ("display", "Description", 470), ("state", "State", 130)]:
            self.service_tree.heading(col, text=label)
            self.service_tree.column(col, width=width, anchor="w")
        self.service_tree.pack(fill="both", expand=True, pady=8)
        controls = ttk.Frame(self.service_tab)
        controls.pack(fill="x")
        ttk.Label(controls, text="Selected service:").pack(side="left")
        self.service_entry = ttk.Combobox(
            controls, textvariable=self.service_var,
            values=list(SERVICE_ALLOWLIST), state="readonly", width=24
        )
        self.service_entry.pack(side="left", padx=6)
        ttk.Button(controls, text="Refresh", command=self.refresh_services).pack(side="left")
        ttk.Button(controls, text="Start", command=lambda: self.service_action(self.service_var.get(), "start")).pack(side="left", padx=5)
        ttk.Button(controls, text="Stop", command=lambda: self.service_action(self.service_var.get(), "stop")).pack(side="left", padx=5)
        ttk.Button(controls, text="Restart", command=lambda: self.service_action(self.service_var.get(), "restart")).pack(side="left", padx=5)
        self.service_tree.bind("<<TreeviewSelect>>", self.on_service_select)
        ttk.Label(self.service_tab,
                  text="Security-critical services (Defender, Firewall, Windows Update, RPC, LSASS and UAC components) are intentionally not exposed.",
                  foreground="#9fb4c9", wraplength=950).pack(anchor="w", pady=8)

    def _build_maintenance(self):
        ttk.Label(self.maintenance_tab, text="Windows maintenance and repair",
                  font=("Segoe UI Semibold", 14)).pack(anchor="w", pady=(0, 10))
        cards = [
            ("System File Checker", "Runs sfc /scannow to scan and repair protected Windows files.", self.run_sfc),
            ("DISM health repair", "Runs DISM /Online /Cleanup-Image /RestoreHealth. May take a while.", self.run_dism),
            ("Clean current-user TEMP", "Removes old temporary files from your user TEMP folder; skips locked files.", self.clean_user_temp),
            ("Open Services console", "Opens the native Windows Services management console.", lambda: self.open_target("services.msc")),
            ("Open Device Manager", "Opens Windows Device Manager.", lambda: self.open_target("devmgmt.msc")),
            ("Open Resource Monitor", "Opens the Windows Resource Monitor.", lambda: self.open_target("resmon.exe")),
        ]
        for title, desc, command in cards:
            card = ttk.LabelFrame(self.maintenance_tab, text=title, padding=8)
            card.pack(fill="x", pady=5)
            ttk.Label(card, text=desc, wraplength=800).pack(side="left", fill="x", expand=True)
            ttk.Button(card, text="Run / Open", command=command).pack(side="right", padx=5)

    def log(self, message):
        stamp = datetime.now().strftime("%H:%M:%S")
        def write():
            self.log_box.insert("end", f"[{stamp}] {message}\n")
            self.log_box.see("end")
        self.root.after(0, write)

    def export_log(self):
        content = self.log_box.get("1.0", "end").strip()
        if not content:
            messagebox.showinfo(APP_NAME, "Activity log is empty.")
            return
        dest = filedialog.asksaveasfilename(
            defaultextension=".txt",
            initialfile=f"control_plane_log_{datetime.now().strftime('%Y%m%d_%H%M%S')}.txt",
            filetypes=[("Text files", "*.txt"), ("All files", "*.*")],
        )
        if dest:
            Path(dest).write_text(content + "\n", encoding="utf-8")
            self.log(f"Exported log to {dest}")

    def set_status(self, message):
        self.root.after(0, lambda: self.status_var.set(message))

    def set_progress(self, value):
        self.root.after(0, lambda: self.progress.configure(value=max(0, min(100, value))))

    def set_busy(self, value, message):
        self.busy = value
        self.set_status(message)
        if not value:
            self.set_progress(0)

    def run_background(self, label, func):
        if self.busy:
            messagebox.showinfo(APP_NAME, "Another operation is already running.")
            return
        self.set_busy(True, label)
        self.set_progress(5)
        def worker():
            try:
                func()
            except Exception as exc:
                self.log(f"ERROR: {exc}")
            finally:
                self.root.after(0, lambda: self.set_busy(False, "Ready"))
        threading.Thread(target=worker, daemon=True).start()

    def refresh_all(self):
        self.refresh_dashboard()
        self.scan_targets()
        self.refresh_processes()
        self.refresh_services()

    def refresh_dashboard(self):
        def worker():
            try:
                host = os.environ.get("COMPUTERNAME", "Unknown")
                os_info = sys.getwindowsversion() if hasattr(sys, "getwindowsversion") else None
                version = f"Windows {os_info.major}.{os_info.minor} build {os_info.build}" if os_info else sys.platform
                disk = shutil.disk_usage(Path.home().anchor or "C:\\")
                lines = [
                    f"Computer:       {host}",
                    f"Operating OS:   {version}",
                    f"Privilege:      {'Administrator' if is_admin() else 'Standard user'}",
                    f"Python:         {sys.version.split()[0]}",
                    f"System drive:   {format_bytes(disk.free)} free / {format_bytes(disk.total)} total",
                    f"Local time:     {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}",
                    "",
                    "Control plane status:",
                    "  • Lock scanner: Restart Manager (selective & bulk safe unlock)",
                    "  • Process inventory: available",
                    "  • Service controls: allowlisted services only",
                    "  • Cache cleanup: backup + dry-run + partial clear",
                    "  • Windows repair: SFC / DISM available",
                ]
                text = "\n".join(lines)
            except Exception as exc:
                text = f"Dashboard query failed: {exc}"
            def update():
                self.dashboard_text.delete("1.0", "end")
                self.dashboard_text.insert("end", text)
            self.root.after(0, update)
        threading.Thread(target=worker, daemon=True).start()

    def scan_targets(self):
        self.targets = candidate_cache_dirs()
        self.targets_list.delete(0, "end")
        if not self.targets:
            self.targets_list.insert("end", "No matching Copilot cache directories found.")
            self.status_var.set("No cache targets found.")
            return
        total = 0
        for path in self.targets:
            size = folder_size_bytes(path)
            total += size
            self.targets_list.insert("end", f"[{format_bytes(size)}]  {path}")
        self.status_var.set(f"{len(self.targets)} cache target(s), {format_bytes(total)} total.")

    def open_locks_and_scan(self):
        self.notebook.select(self.locks_tab)
        self.scan_all_locks()

    def browse_lock_target(self):
        selected = filedialog.askdirectory(title="Select folder to scan for PID locks")
        if selected:
            self.lock_target_var.set(selected)

    def scan_all_locks(self):
        extra = self.lock_target_var.get().strip()
        targets = list(candidate_cache_dirs())
        if extra:
            p = Path(extra)
            if p.exists() and str(p.resolve()).lower() not in {str(t.resolve()).lower() for t in targets}:
                targets.append(p)

        def work():
            self.log("Scanning Windows Restart Manager locks across targets...")
            rows = []
            total = max(1, len(targets))
            for idx, path in enumerate(targets, 1):
                self.set_status(f"Scanning locks ({idx}/{len(targets)}): {path.name}")
                locks = find_locking_pids(path)
                if locks:
                    self.log(f"LOCKED {path}: " + ", ".join(f"{n} (PID {p})" for n, p in locks))
                    for proc_name, pid in locks:
                        guard = "PROTECTED" if is_protected_pid(proc_name, pid) else "Unlockable"
                        rows.append((str(path), proc_name, pid, guard, "Locked"))
                else:
                    self.log(f"No lock reported for {path}")
                self.set_progress((idx / total) * 100)

            self.lock_rows = rows
            def update_tree():
                self.locks_tree.delete(*self.locks_tree.get_children())
                for target, proc_name, pid, guard, status in rows:
                    self.locks_tree.insert("", "end", values=(target, proc_name, pid, guard, status))
            self.root.after(0, update_tree)
            self.log(f"Lock scan complete: {len(rows)} PID lock entry(ies) found.")

        self.run_background("Scanning PID locks...", work)

    def select_all_locks(self):
        all_ids = self.locks_tree.get_children()
        if all_ids:
            self.locks_tree.selection_set(all_ids)

    def unlock_locks(self, mode="selected"):
        if mode == "selected":
            item_ids = self.locks_tree.selection()
            if not item_ids:
                messagebox.showinfo(APP_NAME, "Select one or more lock rows first.")
                return
        else:
            item_ids = self.locks_tree.get_children()
            if not item_ids:
                messagebox.showinfo(APP_NAME, "No lock entries to unlock. Run Scan Locks first.")
                return

        candidates = []
        skipped_protected = []
        seen_pids = set()
        for iid in item_ids:
            target, proc_name, raw_pid, _guard, _status = self.locks_tree.item(iid, "values")
            pid = int(raw_pid)
            if is_protected_pid(proc_name, pid):
                skipped_protected.append((proc_name, pid))
                continue
            if pid not in seen_pids:
                seen_pids.add(pid)
                candidates.append((iid, target, proc_name, pid))

        if not candidates:
            messagebox.showwarning(
                APP_NAME,
                "All selected/scanned PIDs are protected core processes and cannot be unlocked here."
            )
            return

        summary = "\n".join(f"• {name} (PID {pid})" for _, _, name, pid in candidates[:15])
        if len(candidates) > 15:
            summary += f"\n• ...and {len(candidates) - 15} more"
        prompt = (
            f"Unlock {len(candidates)} PID(s) by terminating those locking processes?\n\n"
            f"{summary}\n\nUnsaved work in those apps may be lost."
        )
        if skipped_protected:
            prompt += f"\n\nSkipping {len(skipped_protected)} protected PID(s)."
        if not messagebox.askyesno("Confirm Unlock", prompt):
            return

        def work():
            unlocked = failed = 0
            total = max(1, len(candidates))
            for idx, (iid, _target, name, pid) in enumerate(candidates, 1):
                res = run_command(["taskkill", "/PID", str(pid), "/F", "/T"], timeout=15)
                ok = res.returncode == 0
                status = "Unlocked" if ok else "Failed"
                if ok:
                    unlocked += 1
                else:
                    failed += 1
                msg = (res.stdout or res.stderr or "").strip() or f"exit {res.returncode}"
                self.log(f"Unlock {name} (PID {pid}): {status} ({msg})")
                def update_row(row_id=iid, st=status):
                    if self.locks_tree.exists(row_id):
                        vals = list(self.locks_tree.item(row_id, "values"))
                        vals[4] = st
                        self.locks_tree.item(row_id, values=vals)
                self.root.after(0, update_row)
                self.set_progress((idx / total) * 100)
            self.log(f"Unlock summary: {unlocked} unlocked, {failed} failed, {len(skipped_protected)} protected skipped.")
            self.root.after(0, self.scan_targets)

        self.run_background("Unlocking PIDs...", work)

    def start_cache_job(self, apply):
        if apply and not messagebox.askyesno(
            "Confirm cache cleanup",
            "This will back up selected cache folders (if enabled) and delete their contents.\n\nContinue?"
        ):
            return
        opts = {
            "stop_procs": self.stop_procs_var.get(),
            "kill_webview": self.kill_webview_var.get(),
            "backup": self.backup_var.get(),
            "partial": self.partial_clear_var.get(),
            "defer": self.defer_reboot_var.get(),
            "pause": self.pause_resume_var.get(),
            "dns": self.flush_dns_var.get(),
        }
        self.reboot_queued_count = 0
        def work():
            dry = not apply
            stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
            backup_root = Path(os.environ.get("TEMP", ".")) / f"copilot_cache_backup_{stamp}"
            made_backup = False
            self.log(f"=== {'DRY RUN' if dry else 'CACHE CLEANUP'} | Admin={is_admin()} ===")
            processes = []
            if opts["stop_procs"]:
                processes += ["Copilot.exe", "Widgets.exe", "SearchHost.exe"]
            if opts["kill_webview"]:
                processes += ["msedgewebview2.exe"]
            if dry:
                for proc in processes:
                    self.log(f"[DRY RUN] Would stop {proc}")
            else:
                for proc in processes:
                    res = run_command(["taskkill", "/IM", proc, "/F", "/T"], timeout=15)
                    if res.returncode == 0:
                        self.log(f"Stopped {proc}")
            targets = candidate_cache_dirs()
            total = max(1, len(targets))
            for idx, path in enumerate(targets, 1):
                size = folder_size_bytes(path)
                if dry:
                    self.log(f"[DRY RUN] Would clear {format_bytes(size)}: {path}")
                    self.set_progress((idx / total) * 100)
                    continue
                if opts["backup"]:
                    try:
                        dest = backup_root / f"{idx}_{path.name}"
                        dest.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copytree(path, dest, dirs_exist_ok=True, ignore_dangling_symlinks=True)
                        made_backup = True
                        self.log(f"Backup created: {dest}")
                    except Exception as exc:
                        self.log(f"Backup warning for {path}: {exc}")
                suspended = []
                try:
                    if opts["pause"]:
                        for proc_name, pid in find_locking_pids(path):
                            if is_protected_pid(proc_name, pid):
                                self.log(f"Skipping protected locking process: {proc_name} (PID {pid})")
                                continue
                            ok, reason = suspend_pid(pid)
                            self.log(f"Suspend {proc_name} (PID {pid}): {reason}")
                            if ok:
                                suspended.append((proc_name, pid))
                    try:
                        shutil.rmtree(path, onerror=_remove_readonly)
                    except OSError as exc:
                        self.log(f"Primary removal incomplete: {exc}")
                    if path.exists() and opts["partial"]:
                        _, _, queued = remove_tree_best_effort(path, opts["defer"], self.log)
                        self.reboot_queued_count += queued
                    elif path.exists():
                        self.log(f"Some content remains locked: {path}")
                    else:
                        self.log(f"Cleared {format_bytes(size)}: {path}")
                finally:
                    for proc_name, pid in reversed(suspended):
                        ok, reason = resume_pid(pid)
                        self.log(f"Resume {proc_name} (PID {pid}): {reason}")
                self.set_progress((idx / total) * 100)
            if opts["dns"]:
                if dry:
                    self.log("[DRY RUN] Would flush DNS")
                else:
                    res = run_command(["ipconfig", "/flushdns"], timeout=30)
                    self.log("DNS flush: " + (res.stdout or res.stderr or f"exit {res.returncode}").strip())
            if made_backup:
                self.last_backup_dir = backup_root
            self.log(f"=== Finished. Reboot-queued items: {self.reboot_queued_count} ===")
            self.root.after(0, self.scan_targets)
        self.run_background("Running cache dry run..." if not apply else "Clearing Copilot cache...", work)

    def open_last_backup(self):
        if self.last_backup_dir and self.last_backup_dir.exists():
            os.startfile(str(self.last_backup_dir))
        else:
            messagebox.showinfo(APP_NAME, "No backup folder is available in this session.")

    def refresh_processes(self):
        def worker():
            try:
                res = run_command(["tasklist", "/FO", "CSV", "/NH"], timeout=20)
                rows = []
                for row in csv.reader(io.StringIO(res.stdout or "")):
                    if len(row) >= 5 and row[1].isdigit():
                        rows.append((int(row[1]), row[0], row[4]))
                self.process_rows = rows
                self.root.after(0, self.filter_processes)
                self.log(f"Process inventory refreshed: {len(rows)} entries.")
            except Exception as exc:
                self.log(f"Process inventory failed: {exc}")
        threading.Thread(target=worker, daemon=True).start()

    def filter_processes(self):
        if not hasattr(self, "process_tree"):
            return
        query = self.search_process_var.get().lower().strip()
        self.process_tree.delete(*self.process_tree.get_children())
        for pid, name, memory in self.process_rows:
            if query in name.lower() or query in str(pid):
                self.process_tree.insert("", "end", values=(pid, name, memory))

    def end_selected_process(self):
        selected = self.process_tree.selection()
        if not selected:
            messagebox.showinfo(APP_NAME, "Select a process first.")
            return
        values = self.process_tree.item(selected[0], "values")
        pid, name = int(values[0]), str(values[1])
        if is_protected_pid(name, pid):
            messagebox.showerror(APP_NAME, "This Windows core process is protected.")
            return
        if not messagebox.askyesno(
            "End process?",
            f"End {name} (PID {pid})?\n\nUnsaved work in this process may be lost."
        ):
            return
        def work():
            res = run_command(["taskkill", "/PID", str(pid), "/F"], timeout=15)
            self.log(f"End process {name} PID {pid}: {(res.stdout or res.stderr).strip() or 'completed'}")
            self.refresh_processes()
        self.run_background(f"Ending {name}...", work)

    def refresh_services(self):
        def worker():
            results = []
            for name, display in SERVICE_ALLOWLIST.items():
                try:
                    res = run_command(["sc.exe", "query", name], timeout=10)
                    match = re.search(r"STATE\s*:\s*\d+\s+(\w+)", res.stdout or "", re.I)
                    state = match.group(1) if match else ("NOT FOUND" if res.returncode else "UNKNOWN")
                except Exception:
                    state = "QUERY ERROR"
                results.append((name, display, state))
            self.service_rows = results
            def update():
                self.service_tree.delete(*self.service_tree.get_children())
                for row in results:
                    self.service_tree.insert("", "end", values=row)
            self.root.after(0, update)
        threading.Thread(target=worker, daemon=True).start()

    def on_service_select(self, _event=None):
        selected = self.service_tree.selection()
        if selected:
            self.service_var.set(self.service_tree.item(selected[0], "values")[0])

    def service_action(self, name, action):
        if name not in SERVICE_ALLOWLIST:
            messagebox.showerror(APP_NAME, "That service is not in the permitted service list.")
            return
        if action not in {"start", "stop", "restart"}:
            return
        if action in {"stop", "restart"} and not messagebox.askyesno(
            f"{action.title()} service",
            f"{action.title()} {SERVICE_ALLOWLIST[name]} ({name})?\n\nApps depending on it may be temporarily affected."
        ):
            return
        def work():
            commands = [["sc.exe", "stop", name]] if action == "stop" else (
                [["sc.exe", "start", name]] if action == "start" else
                [["sc.exe", "stop", name], ["sc.exe", "start", name]]
            )
            for cmd in commands:
                res = run_command(cmd, timeout=25)
                output = (res.stdout or res.stderr or "").strip()
                self.log(f"{' '.join(cmd)} -> {output or f'exit {res.returncode}'}")
                if res.returncode and action == "restart" and cmd[1] == "stop":
                    self.log("Stop did not complete cleanly; start will still be attempted.")
                if cmd[1] == "stop":
                    time.sleep(1.5)
            self.refresh_services()
        self.run_background(f"{action.title()}ing {name}...", work)

    def flush_dns(self):
        if not messagebox.askyesno(APP_NAME, "Flush the Windows DNS resolver cache now?"):
            return
        def work():
            res = run_command(["ipconfig", "/flushdns"], timeout=30)
            self.log("DNS flush: " + (res.stdout or res.stderr or f"exit {res.returncode}").strip())
        self.run_background("Flushing DNS...", work)

    def restart_explorer(self):
        if not messagebox.askyesno(
            "Restart Windows Explorer",
            "Restart Explorer? The taskbar and desktop may disappear briefly; open File Explorer windows may close."
        ):
            return
        def work():
            run_command(["taskkill", "/IM", "explorer.exe", "/F"], timeout=15)
            time.sleep(1)
            subprocess.Popen(["explorer.exe"], creationflags=CREATE_NO_WINDOW)
            self.log("Explorer restart requested.")
        self.run_background("Restarting Explorer...", work)

    def open_target(self, target):
        try:
            if target.startswith("ms-settings:"):
                os.startfile(target)
            else:
                subprocess.Popen([target], creationflags=CREATE_NO_WINDOW)
            self.log(f"Opened {target}")
        except Exception as exc:
            messagebox.showerror(APP_NAME, str(exc))

    def run_repair(self, command, label):
        if not messagebox.askyesno(
            label, f"Run {command}?\n\nThis can take several minutes. It will not force a reboot."
        ):
            return
        def work():
            self.log(f"=== {command} started ===")
            proc = subprocess.Popen(
                command.split(), stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, errors="replace", creationflags=CREATE_NO_WINDOW
            )
            for line in iter(proc.stdout.readline, ""):
                if line.strip():
                    self.log(line.rstrip())
            proc.wait()
            self.log(f"=== {command} finished with exit code {proc.returncode} ===")
        self.run_background(f"Running {label}...", work)

    def run_sfc(self):
        self.run_repair("sfc /scannow", "System File Checker")

    def run_dism(self):
        self.run_repair("DISM /Online /Cleanup-Image /RestoreHealth", "DISM image repair")

    def clean_user_temp(self):
        temp = Path(os.environ.get("TEMP", ""))
        if not str(temp) or not temp.exists():
            messagebox.showerror(APP_NAME, "The current-user TEMP directory could not be found.")
            return
        if not messagebox.askyesno(
            "Clean user TEMP",
            f"Delete contents of this current-user temporary folder?\n\n{temp}\n\nLocked files will be skipped."
        ):
            return
        def work():
            removed = skipped = 0
            cutoff = time.time() - (24 * 3600)
            items = list(temp.iterdir())
            total = max(1, len(items))
            for idx, item in enumerate(items, 1):
                try:
                    # Leave items modified in the last 24 hours alone.
                    if item.stat().st_mtime > cutoff:
                        skipped += 1
                        continue
                    if item.is_dir():
                        shutil.rmtree(item, onerror=_remove_readonly)
                    else:
                        item.unlink()
                    removed += 1
                except OSError:
                    skipped += 1
                self.set_progress((idx / total) * 100)
            self.log(f"TEMP cleanup complete: removed {removed}, skipped/recent {skipped}.")
        self.run_background("Cleaning current-user TEMP...", work)


def main():
    if sys.platform != "win32":
        print("Windows Control Plane requires Windows 10 or Windows 11.")
        return
    ensure_admin()
    root = tk.Tk()
    ControlPlaneGUI(root)
    root.mainloop()


if __name__ == "__main__":
    main()