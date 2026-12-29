import ctypes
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
from tkinter import messagebox, scrolledtext, ttk


# === AUTO-ELEVATION CHECK ===
def ensure_admin() -> None:
    if sys.platform != "win32":
        return
    try:
        # If not running as admin, relaunch with elevation
        if not ctypes.windll.shell32.IsUserAnAdmin():
            script = os.path.abspath(sys.argv[0])
            params = " ".join([f'"{arg}"' for arg in sys.argv[1:]])
            result = ctypes.windll.shell32.ShellExecuteW(
                None,
                "runas",
                sys.executable,
                f'"{script}" {params}'.strip(),
                None,
                1,
            )
            if result <= 32:
                raise OSError(f"ShellExecuteW returned code {result}")
            sys.exit(0)
    except Exception as exc:
        print(f"[Codex Sentinel] Elevation failed: {exc}")
        sys.exit(1)


ensure_admin()

ntdll = ctypes.WinDLL("ntdll.dll")
kernel32 = ctypes.WinDLL("kernel32.dll")

PROCESS_SUSPEND_RESUME = 0x0800
MOVEFILE_DELAY_UNTIL_REBOOT = 0x00000004
PROTECTED_NAMES = {
    "system",
    "idle",
    "smss.exe",
    "csrss.exe",
    "wininit.exe",
    "services.exe",
    "lsass.exe",
    "winlogon.exe",
    "dwm.exe",
    "fontdrvhost.exe",
}


def is_admin() -> bool:
    if sys.platform != "win32":
        return False
    try:
        return bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception:
        return False


def schedule_delete_on_reboot(target: Path) -> tuple[bool, str]:
    ok = bool(kernel32.MoveFileExW(str(target), None, MOVEFILE_DELAY_UNTIL_REBOOT))
    if ok:
        return True, "Scheduled for deletion on next reboot"
    return False, f"MoveFileExW failed (WinError {ctypes.GetLastError()})"


def suspend_pid(pid: int) -> tuple[bool, str]:
    handle = kernel32.OpenProcess(PROCESS_SUSPEND_RESUME, False, pid)
    if not handle:
        return False, f"OpenProcess failed (WinError {ctypes.GetLastError()})"
    try:
        status = ntdll.NtSuspendProcess(handle)
        if status != 0:
            return False, f"NtSuspendProcess NTSTATUS 0x{status & 0xFFFFFFFF:08X}"
        return True, "Suspended"
    finally:
        kernel32.CloseHandle(handle)


def resume_pid(pid: int) -> tuple[bool, str]:
    handle = kernel32.OpenProcess(PROCESS_SUSPEND_RESUME, False, pid)
    if not handle:
        return False, f"OpenProcess failed (WinError {ctypes.GetLastError()})"
    try:
        status = ntdll.NtResumeProcess(handle)
        if status != 0:
            return False, f"NtResumeProcess NTSTATUS 0x{status & 0xFFFFFFFF:08X}"
        return True, "Resumed"
    finally:
        kernel32.CloseHandle(handle)


def candidate_cache_dirs() -> list[Path]:
    local_app_data = Path(os.environ.get("LOCALAPPDATA", ""))
    if not local_app_data:
        return []

    candidates = [
        local_app_data / "Microsoft" / "Copilot",
        local_app_data / "Microsoft" / "Edge" / "User Data" / "Default" / "Code Cache",
    ]

    packages_dir = local_app_data / "Packages"
    if packages_dir.exists():
        for pkg in packages_dir.glob("*Copilot*"):
            candidates.append(pkg / "LocalCache")
            candidates.append(pkg / "AC" / "Temp")

    seen: set[Path] = set()
    result: list[Path] = []
    for path in candidates:
        if path.exists() and path not in seen:
            seen.add(path)
            result.append(path)
    return result


def folder_size_bytes(path: Path) -> int:
    total = 0
    try:
        for root, _, files in os.walk(path):
            for name in files:
                fp = Path(root) / name
                try:
                    total += fp.stat().st_size
                except OSError:
                    continue
    except OSError:
        pass
    return total


def format_bytes(num_bytes: int) -> str:
    units = ["B", "KB", "MB", "GB"]
    value = float(num_bytes)
    for unit in units:
        if value < 1024 or unit == units[-1]:
            return f"{value:.1f} {unit}" if unit != "B" else f"{int(value)} B"
        value /= 1024
    return f"{value:.1f} GB"


def find_locking_pids(target_dir: Path) -> list[tuple[str, int]]:
    ps_script = f"""
$path = '{str(target_dir).replace("'", "''")}'
$code = @'
using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;

public class RmHelper {{
    [DllImport("rstrtmgr.dll", CharSet = CharSet.Unicode)]
    static extern int RmStartSession(out uint pSessionHandle, int dwSessionFlags, string strSessionKey);
    [DllImport("rstrtmgr.dll")]
    static extern int RmEndSession(uint pSessionHandle);
    [DllImport("rstrtmgr.dll", CharSet = CharSet.Unicode)]
    static extern int RmRegisterResources(uint pSessionHandle, uint nFiles, string[] rgsFilenames,
        uint nApplications, IntPtr rgApplications, uint nServices, string[] rgsServiceNames);
    [DllImport("rstrtmgr.dll")]
    static extern int RmGetList(uint dwSessionHandle, out uint pnProcInfoNeeded, ref uint pnProcInfo,
        [In, Out] RM_PROCESS_INFO[] rgAffectedApps, ref uint lpdwRebootReasons);

    [StructLayout(LayoutKind.Sequential)]
    struct FILETIME {{ public uint dwLowDateTime; public uint dwHighDateTime; }}
    [StructLayout(LayoutKind.Sequential, CharSet = CharSet.Unicode)]
    struct RM_PROCESS_INFO {{
        public int ProcessId;
        [MarshalAs(UnmanagedType.ByValTStr, SizeConst = 256)]
        public string strAppName;
        [MarshalAs(UnmanagedType.ByValTStr, SizeConst = 64)]
        public string strServiceShortName;
        public int ApplicationType;
        public uint AppStatus;
        public uint TSSessionId;
        [MarshalAs(UnmanagedType.Bool)]
        public bool bRestartable;
        public FILETIME StartTime;
        public FILETIME FrameTime;
    }}

    public static List<string> WhoLocks(string[] paths) {{
        var res = new List<string>();
        uint handle;
        if (RmStartSession(out handle, 0, Guid.NewGuid().ToString()) != 0) return res;
        try {{
            if (RmRegisterResources(handle, (uint)paths.Length, paths, 0, IntPtr.Zero, 0, null) != 0) return res;
            uint needed = 0, count = 0, reasons = 0;
            RmGetList(handle, out needed, ref count, null, ref reasons);
            if (needed == 0) return res;
            var list = new RM_PROCESS_INFO[needed];
            count = needed;
            if (RmGetList(handle, out needed, ref count, list, ref reasons) == 0) {{
                for (int i = 0; i < count; i++)
                    res.Add(list[i].strAppName + "|" + list[i].ProcessId);
            }}
        }} finally {{
            RmEndSession(handle);
        }}
        return res;
    }}
}}
'@
try {{
    Add-Type -TypeDefinition $code -ErrorAction SilentlyContinue
    $dbFiles = Get-ChildItem -Path $path -Include "cache.db*","journal.bag" -File -Recurse -ErrorAction SilentlyContinue | Select-Object -ExpandProperty FullName
    $otherFiles = Get-ChildItem -Path $path -File -Recurse -ErrorAction SilentlyContinue | Select-Object -First 40 -ExpandProperty FullName
    $files = @($dbFiles + $otherFiles) | Select-Object -Unique
    if (-not $files) {{ $files = @($path) }}
    [RmHelper]::WhoLocks($files) | Sort-Object -Unique
}} catch {{}}
"""
    try:
        res = subprocess.run(
            ["powershell", "-NoProfile", "-NonInteractive", "-ExecutionPolicy", "Bypass", "-Command", ps_script],
            capture_output=True,
            text=True,
            timeout=20,
            check=False,
        )
        found: list[tuple[str, int]] = []
        seen: set[int] = set()
        for line in (res.stdout or "").splitlines():
            line = line.strip()
            if "|" not in line:
                continue
            name, pid_str = line.rsplit("|", 1)
            if re.fullmatch(r"\d+", pid_str):
                pid = int(pid_str)
                if pid not in seen:
                    seen.add(pid)
                    found.append((name.strip(), pid))
        return found
    except Exception:
        return []


def _handle_remove_readonly(func, path, exc_info):
    try:
        os.chmod(path, stat.S_IWRITE)
        func(path)
    except Exception:
        pass


def remove_tree_best_effort(target: Path, defer_reboot: bool, log_fn) -> tuple[int, int, int]:
    removed = 0
    locked = 0
    deferred = 0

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
                        if deferred <= 10:
                            log_fn(f"    Reboot-delete queued: {fp.name}")
                    elif locked <= 5:
                        log_fn(f"    Locked: {fp.name} ({exc} | {msg})")
                elif locked <= 5:
                    log_fn(f"    Locked: {fp.name} ({exc})")

        for name in dirs:
            dp = root_path / name
            try:
                dp.rmdir()
            except OSError:
                if defer_reboot:
                    schedule_delete_on_reboot(dp)

    try:
        shutil.rmtree(target, onerror=_handle_remove_readonly)
    except OSError:
        if defer_reboot:
            schedule_delete_on_reboot(target)

    log_fn(
        f"  Partial clear in {target}: removed {removed}, locked {locked}, reboot-queued {deferred}."
    )
    return removed, locked, deferred


class CopilotCacheGUI:
    def __init__(self, root: tk.Tk) -> None:
        self.root = root
        admin_tag = " [Administrator]" if is_admin() else " [Standard User]"
        self.root.title(f"Windows Copilot Cache Reset{admin_tag}")
        self.root.geometry("900x640")
        self.root.minsize(740, 500)

        self.pause_resume_var = tk.BooleanVar(value=True)
        self.stop_procs_var = tk.BooleanVar(value=True)
        self.kill_webview_var = tk.BooleanVar(value=True)
        self.backup_var = tk.BooleanVar(value=True)
        self.partial_clear_var = tk.BooleanVar(value=True)
        self.defer_reboot_var = tk.BooleanVar(value=True)
        self.flush_dns_var = tk.BooleanVar(value=False)
        self.status_var = tk.StringVar(value="Ready")
        self.last_backup_dir: Path | None = None
        self.reboot_queued_count = 0

        self._build_ui()
        self.scan_targets()

    def _build_ui(self) -> None:
        pad = {"padx": 10, "pady": 5}

        options_frame = ttk.LabelFrame(self.root, text="Options & Lock Handling")
        options_frame.pack(fill="x", **pad)

        ttk.Checkbutton(
            options_frame,
            text="Back up targeted folders to %TEMP% before removing (recommended)",
            variable=self.backup_var,
        ).pack(anchor="w", padx=10, pady=2)
        ttk.Checkbutton(
            options_frame,
            text="Defer locked files (like journal.bag / cache.db) for deletion on next reboot",
            variable=self.defer_reboot_var,
        ).pack(anchor="w", padx=10, pady=2)
        ttk.Checkbutton(
            options_frame,
            text="Pause locking PIDs before delete, then resume them afterward",
            variable=self.pause_resume_var,
        ).pack(anchor="w", padx=10, pady=2)
        ttk.Checkbutton(
            options_frame,
            text="Stop Copilot / Widgets / SearchHost processes before clearing",
            variable=self.stop_procs_var,
        ).pack(anchor="w", padx=10, pady=2)
        ttk.Checkbutton(
            options_frame,
            text="Also stop msedgewebview2.exe",
            variable=self.kill_webview_var,
        ).pack(anchor="w", padx=10, pady=2)
        ttk.Checkbutton(
            options_frame,
            text="Partial-clear fallback (delete unlocked files even if some remain locked)",
            variable=self.partial_clear_var,
        ).pack(anchor="w", padx=10, pady=2)
        ttk.Checkbutton(
            options_frame,
            text="Flush Windows DNS cache (ipconfig /flushdns)",
            variable=self.flush_dns_var,
        ).pack(anchor="w", padx=10, pady=2)

        targets_frame = ttk.LabelFrame(self.root, text="Detected Cache Directories")
        targets_frame.pack(fill="both", expand=False, **pad)

        self.targets_list = tk.Listbox(targets_frame, height=5, selectmode=tk.NONE)
        self.targets_list.pack(fill="x", padx=8, pady=5)

        btn_frame = ttk.Frame(self.root)
        btn_frame.pack(fill="x", padx=10, pady=4)

        self.scan_btn = ttk.Button(btn_frame, text="Rescan", command=self.scan_targets)
        self.scan_btn.pack(side="left")

        self.who_locks_btn = ttk.Button(btn_frame, text="Check Locks", command=self.start_lock_check)
        self.who_locks_btn.pack(side="left", padx=(8, 0))

        self.dry_run_btn = ttk.Button(
            btn_frame, text="Dry Run", command=lambda: self.start_job(apply=False)
        )
        self.dry_run_btn.pack(side="left", padx=(8, 0))

        self.apply_btn = ttk.Button(
            btn_frame, text="Backup, Clear & Queue Reboot", command=lambda: self.start_job(apply=True)
        )
        self.apply_btn.pack(side="left", padx=(8, 0))

        self.open_backup_btn = ttk.Button(
            btn_frame, text="Open Last Backup", command=self.open_last_backup, state="disabled"
        )
        self.open_backup_btn.pack(side="left", padx=(8, 0))

        self.reboot_btn = ttk.Button(
            btn_frame, text="Reboot Now", command=self.reboot_now, state="disabled"
        )
        self.reboot_btn.pack(side="left", padx=(8, 0))

        self.clear_log_btn = ttk.Button(btn_frame, text="Clear Log", command=self.clear_log)
        self.clear_log_btn.pack(side="right")

        log_frame = ttk.LabelFrame(self.root, text="Activity Log")
        log_frame.pack(fill="both", expand=True, **pad)

        self.log_box = scrolledtext.ScrolledText(
            log_frame, state="disabled", wrap="word", font=("Consolas", 9)
        )
        self.log_box.pack(fill="both", expand=True, padx=8, pady=5)

        progress_frame = ttk.Frame(self.root)
        progress_frame.pack(fill="x", padx=10, pady=(0, 4))
        self.progress = ttk.Progressbar(progress_frame, mode="determinate")
        self.progress.pack(fill="x")

        status_bar = ttk.Label(self.root, textvariable=self.status_var, relief="sunken", anchor="w")
        status_bar.pack(fill="x", side="bottom", ipady=3)

    def append_log(self, message: str) -> None:
        def _write() -> None:
            self.log_box.configure(state="normal")
            self.log_box.insert("end", message + "\n")
            self.log_box.see("end")
            self.log_box.configure(state="disabled")

        self.root.after(0, _write)

    def clear_log(self) -> None:
        self.log_box.configure(state="normal")
        self.log_box.delete("1.0", "end")
        self.log_box.configure(state="disabled")

    def set_progress(self, current: int, total: int) -> None:
        def _update() -> None:
            self.progress["maximum"] = max(total, 1)
            self.progress["value"] = current

        self.root.after(0, _update)

    def set_busy(self, busy: bool, status_text: str) -> None:
        def _apply() -> None:
            state = "disabled" if busy else "normal"
            for btn in (
                self.scan_btn,
                self.who_locks_btn,
                self.dry_run_btn,
                self.apply_btn,
                self.clear_log_btn,
            ):
                btn.configure(state=state)
            if not busy and self.last_backup_dir and self.last_backup_dir.exists():
                self.open_backup_btn.configure(state="normal")
            if not busy and self.reboot_queued_count > 0:
                self.reboot_btn.configure(state="normal")
            self.status_var.set(status_text)

        self.root.after(0, _apply)

    def open_last_backup(self) -> None:
        if self.last_backup_dir and self.last_backup_dir.exists():
            os.startfile(str(self.last_backup_dir))  # type: ignore[attr-defined]

    def reboot_now(self) -> None:
        if not messagebox.askyesno(
            "Reboot Windows",
            f"{self.reboot_queued_count} locked item(s) are queued for deletion on reboot.\n\nRestart Windows now?",
        ):
            return
        subprocess.run(["shutdown", "/r", "/t", "5", "/c", "Copilot cache cleanup reboot"], check=False)

    def scan_targets(self) -> None:
        dirs = candidate_cache_dirs()
        self.targets_list.delete(0, "end")
        if not dirs:
            self.targets_list.insert("end", "No matching Copilot cache directories found.")
            self.status_var.set("Found 0 target folder(s).")
            return

        total_bytes = 0
        for path in dirs:
            size = folder_size_bytes(path)
            total_bytes += size
            self.targets_list.insert("end", f"[{format_bytes(size)}]  {path}")
        self.status_var.set(f"Found {len(dirs)} target folder(s) ({format_bytes(total_bytes)} total).")

    def start_lock_check(self) -> None:
        self.set_busy(True, "Checking locking PIDs...")
        threading.Thread(target=self._lock_check_worker, daemon=True).start()

    def _lock_check_worker(self) -> None:
        dirs = candidate_cache_dirs()
        self.append_log("=== Checking Restart Manager locks ===")
        for d in dirs:
            lockers = find_locking_pids(d)
            if lockers:
                formatted = ", ".join(f"{name} (PID {pid})" for name, pid in lockers)
                self.append_log(f"LOCKED: {d} -> {formatted}")
            else:
                self.append_log(f"No Restart Manager locks reported for: {d}")
        self.set_busy(False, "Lock check complete.")

    def start_job(self, apply: bool) -> None:
        if apply and not messagebox.askyesno(
            "Confirm Backup & Reboot Queue",
            "This will back up detected folders (if checked), clear unlocked files, and queue locked files for reboot deletion.\n\nContinue?",
        ):
            return

        opts = {
            "pause_resume": self.pause_resume_var.get(),
            "stop_procs": self.stop_procs_var.get(),
            "kill_webview": self.kill_webview_var.get(),
            "make_backup": self.backup_var.get(),
            "partial_clear": self.partial_clear_var.get(),
            "defer_reboot": self.defer_reboot_var.get(),
            "flush_dns": self.flush_dns_var.get(),
        }

        self.reboot_queued_count = 0
        self.set_progress(0, 1)
        self.set_busy(True, "Running dry run..." if not apply else "Backing up & clearing...")
        threading.Thread(target=self._run_worker, args=(apply, opts), daemon=True).start()

    def _kill_process(self, proc_name: str, dry_run: bool) -> None:
        if dry_run:
            self.append_log(f"[DRY-RUN] Would stop: {proc_name}")
            return
        res = subprocess.run(
            ["taskkill", "/IM", proc_name, "/F", "/T"],
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode == 0:
            self.append_log(f"Stopped {proc_name}.")

    def _run_worker(self, apply: bool, opts: dict) -> None:
        dry_run = not apply
        mode = "DRY-RUN" if dry_run else "APPLY"
        timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
        backup_root = Path(os.environ.get("TEMP", ".")) / f"copilot_cache_backup_{timestamp}"
        created_any_backup = False
        suspended_pids: list[tuple[str, int]] = []

        self.append_log(f"=== Starting {mode} ({timestamp}) | Admin={is_admin()} ===")

        procs: list[str] = []
        if opts["stop_procs"]:
            procs.extend(["Copilot.exe", "Widgets.exe", "SearchHost.exe"])
        if opts["kill_webview"]:
            procs.append("msedgewebview2.exe")

        for proc in procs:
            self._kill_process(proc, dry_run=dry_run)

        if not dry_run and procs:
            time.sleep(0.8)

        dirs = candidate_cache_dirs()
        total_steps = max(len(dirs) + (1 if opts["flush_dns"] else 0), 1)
        step = 0

        try:
            for idx, path in enumerate(dirs, start=1):
                size_str = format_bytes(folder_size_bytes(path))
                if dry_run:
                    self.append_log(f"[DRY-RUN] Would clear ({size_str}): {path}")
                    step += 1
                    self.set_progress(step, total_steps)
                    continue

                if opts["make_backup"]:
                    try:
                        backup_dest = backup_root / f"{idx}_{path.name}"
                        backup_dest.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copytree(path, backup_dest, dirs_exist_ok=True, ignore_dangling_symlinks=True)
                        created_any_backup = True
                        self.append_log(f"Backed up {path} -> {backup_dest}")
                    except Exception as exc:
                        self.append_log(f"Backup warning for {path}: {exc}")

                path_suspended: list[tuple[str, int]] = []
                if opts["pause_resume"]:
                    lockers = find_locking_pids(path)
                    for name, pid in lockers:
                        if name.lower() in PROTECTED_NAMES or pid <= 4:
                            self.append_log(f"  Skipping suspend for protected process: {name} (PID {pid})")
                            continue
                        ok, reason = suspend_pid(pid)
                        self.append_log(f"  Suspend {name} (PID {pid}): {reason}")
                        if ok:
                            path_suspended.append((name, pid))
                            suspended_pids.append((name, pid))

                try:
                    shutil.rmtree(path, onerror=_handle_remove_readonly)
                    if path.exists():
                        if opts["partial_clear"] or opts["defer_reboot"]:
                            _, _, deferred = remove_tree_best_effort(
                                path,
                                defer_reboot=opts["defer_reboot"],
                                log_fn=self.append_log,
                            )
                            self.reboot_queued_count += deferred
                        else:
                            self.append_log(f"Skipped (still locked): {path}")
                    else:
                        self.append_log(f"Cleared ({size_str}): {path}")
                finally:
                    for name, pid in reversed(path_suspended):
                        ok, reason = resume_pid(pid)
                        self.append_log(f"  Resume {name} (PID {pid}): {reason}")
                        if ok and (name, pid) in suspended_pids:
                            suspended_pids.remove((name, pid))

                step += 1
                self.set_progress(step, total_steps)

            if opts["flush_dns"]:
                if dry_run:
                    self.append_log("[DRY-RUN] Would run: ipconfig /flushdns")
                else:
                    res = subprocess.run(["ipconfig", "/flushdns"], capture_output=True, text=True, check=False)
                    output = (res.stdout or res.stderr or "").strip().replace("\r\n", " | ")
                    self.append_log(f"DNS flush: {output or 'Completed.'}")
                step += 1
                self.set_progress(step, total_steps)
        finally:
            for name, pid in reversed(suspended_pids):
                ok, reason = resume_pid(pid)
                self.append_log(f"  Cleanup resume {name} (PID {pid}): {reason}")

        if created_any_backup:
            self.last_backup_dir = backup_root

        self.append_log(f"=== Finished {mode} (reboot-queued: {self.reboot_queued_count}) ===")
        self.root.after(0, self.scan_targets)
        self.set_busy(False, "Done.")


def main() -> None:
    root = tk.Tk()
    CopilotCacheGUI(root)
    root.mainloop()


if __name__ == "__main__":
    main()