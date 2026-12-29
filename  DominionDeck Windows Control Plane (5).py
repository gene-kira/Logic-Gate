"""DominionDeck Windows Control Plane - standard library, Windows 10/11."""
import os, sys, json, time, shutil, ctypes, queue, threading, subprocess, tempfile
from pathlib import Path
from datetime import datetime
import tkinter as tk
from tkinter import ttk, messagebox, filedialog, scrolledtext

WIN = sys.platform == 'win32'
if WIN:
    import winreg
HOME = Path.home() / 'DominionDeck_ControlPlane'
HOME.mkdir(parents=True, exist_ok=True)
JOURNAL = HOME / 'changes.jsonl'

# Explicit allowlist: these are optional user settings, not universal 'repairs'.
SETTINGS = [
 ('Explorer','Show file extensions','HKCU',r'Software\Microsoft\Windows\CurrentVersion\Explorer\Advanced','HideFileExt',0,1,'Shows known file extensions in Explorer.','Explorer restart may be required.'),
 ('Explorer','Show hidden files','HKCU',r'Software\Microsoft\Windows\CurrentVersion\Explorer\Advanced','Hidden',1,2,'Shows hidden files in Explorer.','Explorer restart may be required.'),
 ('Explorer','Show protected OS files','HKCU',r'Software\Microsoft\Windows\CurrentVersion\Explorer\Advanced','ShowSuperHidden',1,0,'Shows protected operating system files. Handle with care.','High visibility risk; Explorer restart may be required.'),
 ('Explorer','Show full path in title bar','HKCU',r'Software\Microsoft\Windows\CurrentVersion\Explorer\CabinetState','FullPath',1,0,'Displays full folder paths where supported.','Explorer restart may be required.'),
 ('Desktop','Disable window minimize animations','HKCU',r'Control Panel\Desktop\WindowMetrics','MinAnimate','0','1','Reduces minimize and restore animations.','Sign out may be required.'),
 ('Desktop','Enable window minimize animations','HKCU',r'Control Panel\Desktop\WindowMetrics','MinAnimate','1','0','Restores minimize and restore animations.','Sign out may be required.'),
 ('Privacy','Disable advertising identifier','HKCU',r'Software\Microsoft\Windows\CurrentVersion\AdvertisingInfo','Enabled',0,1,'Turns off the per-user advertising identifier where supported.','Policy and Windows version can override this.'),
 ('Privacy','Disable tailored experiences','HKCU',r'Software\Microsoft\Windows\CurrentVersion\Privacy','TailoredExperiencesWithDiagnosticDataEnabled',0,1,'Disables tailored experiences using diagnostic data where supported.','Windows version and policies may override this.'),
 ('Accessibility','Disable keyboard shortcut sticky keys prompt','HKCU',r'Control Panel\Accessibility\StickyKeys','Flags','506','510','Changes Sticky Keys shortcut behavior for this user.','Accessibility preferences may be affected.'),
]
REPAIRS = [
 ('DISM image health check',['DISM','/Online','/Cleanup-Image','/CheckHealth'],False),
 ('DISM image scan',['DISM','/Online','/Cleanup-Image','/ScanHealth'],False),
 ('DISM image restore',['DISM','/Online','/Cleanup-Image','/RestoreHealth'],True),
 ('System file verification',['sfc','/verifyonly'],False),
 ('System file repair',['sfc','/scannow'],True),
 ('DNS cache flush',['ipconfig','/flushdns'],True),
 ('Network configuration',['ipconfig','/all'],False),
 ('Windows IP routing',['route','print'],False),
 ('Disk free space',['cmd','/c','fsutil volume diskfree %SystemDrive%'],False),
]

def admin():
    if not WIN: return False
    try: return bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception: return False

def get_value(s):
    hive = winreg.HKEY_CURRENT_USER if s[2]=='HKCU' else winreg.HKEY_LOCAL_MACHINE
    try:
        with winreg.OpenKey(hive,s[3],0,winreg.KEY_READ) as key:
            v,t=winreg.QueryValueEx(key,s[4]); return {'exists':True,'value':v,'type':t}
    except FileNotFoundError: return {'exists':False,'value':None,'type':None}

def set_value(s,value):
    hive = winreg.HKEY_CURRENT_USER if s[2]=='HKCU' else winreg.HKEY_LOCAL_MACHINE
    with winreg.CreateKeyEx(hive,s[3],0,winreg.KEY_SET_VALUE) as key:
        winreg.SetValueEx(key,s[4],0,winreg.REG_SZ if isinstance(value,str) else winreg.REG_DWORD,value)

def restore_value(s,old):
    hive = winreg.HKEY_CURRENT_USER if s[2]=='HKCU' else winreg.HKEY_LOCAL_MACHINE
    if old['exists']:
        with winreg.CreateKeyEx(hive,s[3],0,winreg.KEY_SET_VALUE) as key: winreg.SetValueEx(key,s[4],0,old['type'],old['value'])
    else:
        try:
            with winreg.OpenKey(hive,s[3],0,winreg.KEY_SET_VALUE) as key: winreg.DeleteValue(key,s[4])
        except FileNotFoundError: pass

def cache_targets():
    base=os.environ.get('LOCALAPPDATA')
    if not base: return []
    p=Path(base); result=[p/'Microsoft'/'Copilot',p/'Microsoft'/'Edge'/'User Data'/'Default'/'Code Cache']
    packages=p/'Packages'
    if packages.exists():
        for pkg in packages.glob('*Copilot*'): result += [pkg/'LocalCache',pkg/'AC'/'Temp']
    return [x for x in dict.fromkeys(result) if x.is_dir() and not x.is_symlink()]

class App:
    def __init__(self,root):
        self.root=root; self.root.title('DominionDeck | Windows Control Plane'); self.root.geometry('1130x750'); self.root.minsize(800,540)
        self.events=queue.Queue(); self.busy=False; self.current=None
        self.status=tk.StringVar(value='Ready | '+('Administrator' if admin() else 'Standard user'))
        self.search=tk.StringVar(); self.search.trace_add('write',lambda *_:self.populate())
        self.build(); self.root.after(100,self.poll); self.populate()
    def build(self):
        sty=ttk.Style(); sty.theme_use('clam')
        sty.configure('TNotebook.Tab',padding=(16,9)); sty.configure('Treeview',rowheight=28)
        bar=ttk.Frame(self.root,padding=12); bar.pack(fill='x')
        ttk.Label(bar,text='DOMINIONDECK  /  WINDOWS CONTROL PLANE',font=('Segoe UI',16,'bold')).pack(side='left')
        ttk.Button(bar,text='Open Windows Settings',command=lambda:self.open_uri('ms-settings:')).pack(side='right',padx=5)
        ttk.Button(bar,text='Open Backup Folder',command=lambda:os.startfile(HOME) if WIN else None).pack(side='right')
        self.tabs=ttk.Notebook(self.root); self.tabs.pack(fill='both',expand=True,padx=12,pady=5)
        self.settings=ttk.Frame(self.tabs); self.repair=ttk.Frame(self.tabs); self.cache=ttk.Frame(self.tabs); self.history=ttk.Frame(self.tabs)
        for frame,name in [(self.settings,'CONTROL MATRIX'),(self.repair,'REPAIR LAB'),(self.cache,'CACHE VAULT'),(self.history,'ROLLBACK / AUDIT')]: self.tabs.add(frame,text=name)
        head=ttk.Frame(self.settings,padding=8); head.pack(fill='x')
        ttk.Label(head,text='Search settings:').pack(side='left'); ttk.Entry(head,textvariable=self.search).pack(side='left',fill='x',expand=True,padx=10)
        self.tree=ttk.Treeview(self.settings,columns=('group','name','current','target'),show='headings',selectmode='browse')
        for col,width in [('group',110),('name',310),('current',150),('target',130)]: self.tree.heading(col,text=col.upper()); self.tree.column(col,width=width)
        self.tree.pack(fill='both',expand=True,padx=8); self.tree.bind('<<TreeviewSelect>>',self.select)
        self.info=tk.StringVar(value='Select a setting to inspect it.'); ttk.Label(self.settings,textvariable=self.info,wraplength=950,justify='left',padding=10).pack(fill='x')
        actions=ttk.Frame(self.settings,padding=8); actions.pack(fill='x')
        ttk.Button(actions,text='Preview Change',command=self.preview).pack(side='left',padx=4)
        ttk.Button(actions,text='Apply Selected',command=self.apply).pack(side='left',padx=4)
        ttk.Button(actions,text='Refresh Values',command=self.populate).pack(side='left',padx=4)
        ttk.Label(self.repair,text='Official Windows diagnostics and repair commands | Only one job runs at a time.',padding=12).pack(anchor='w')
        self.repairlist=tk.Listbox(self.repair,height=12,exportselection=False)
        for name,_,mut in REPAIRS:self.repairlist.insert('end',name+('  [REPAIR]' if mut else '  [CHECK]'))
        self.repairlist.pack(fill='x',padx=12)
        rf=ttk.Frame(self.repair,padding=12); rf.pack(fill='x')
        ttk.Button(rf,text='Preview Command',command=self.preview_repair).pack(side='left',padx=4)
        ttk.Button(rf,text='Run Selected Command',command=self.run_repair).pack(side='left',padx=4)
        ttk.Button(rf,text='Cancel Running Command',command=self.cancel).pack(side='left',padx=4)
        ttk.Label(self.cache,text='Copilot / Edge cache targets. Backup and verify before any deletion.',padding=12).pack(anchor='w')
        self.cachelist=tk.Listbox(self.cache,height=10,selectmode='extended'); self.cachelist.pack(fill='both',expand=True,padx=12)
        cf=ttk.Frame(self.cache,padding=12); cf.pack(fill='x')
        ttk.Button(cf,text='Discover Cache',command=self.scan_cache).pack(side='left',padx=4)
        ttk.Button(cf,text='Preview Selected',command=self.preview_cache).pack(side='left',padx=4)
        ttk.Button(cf,text='Backup + Clear Selected',command=self.clear_cache).pack(side='left',padx=4)
        ttk.Label(self.cache,text='Safety: no forced process termination, suspension, or reboot deletion. Locked files are reported, not forced.',padding=12).pack(anchor='w')
        hf=ttk.Frame(self.history,padding=10); hf.pack(fill='x')
        ttk.Button(hf,text='Reload History',command=self.load_history).pack(side='left',padx=4)
        ttk.Button(hf,text='Rollback Selected Registry Change',command=self.rollback).pack(side='left',padx=4)
        self.hist=tk.Listbox(self.history,exportselection=False); self.hist.pack(fill='both',expand=True,padx=12,pady=8)
        logframe=ttk.LabelFrame(self.root,text='Live Event Bus / Execution Evidence',padding=5); logframe.pack(fill='both',expand=False,padx=12,pady=5)
        self.log=scrolledtext.ScrolledText(logframe,height=9,state='disabled',font=('Consolas',9)); self.log.pack(fill='both',expand=True)
        ttk.Label(self.root,textvariable=self.status,relief='sunken',anchor='w',padding=5).pack(fill='x')
        self.scan_cache(); self.load_history()
    def emit(self,msg): self.events.put(('log',str(msg)))
    def poll(self):
        try:
            while True:
                kind,data=self.events.get_nowait()
                if kind=='log':
                    self.log.config(state='normal'); self.log.insert('end',f'{datetime.now():%H:%M:%S}  {data}\n'); self.log.see('end'); self.log.config(state='disabled')
                elif kind=='done': self.busy=False; self.current=None; self.status.set(data); self.populate(); self.scan_cache(); self.load_history()
        except queue.Empty: pass
        self.root.after(100,self.poll)
    def work(self,fn,label):
        if self.busy: messagebox.showwarning('Busy','Another operation is running.'); return
        self.busy=True; self.status.set(label)
        def wrapper():
            try: fn(); msg='Finished: '+label
            except Exception as e: self.emit('ERROR: '+repr(e)); msg='Failed: '+label
            self.events.put(('done',msg))
        threading.Thread(target=wrapper,daemon=True).start()
    def populate(self):
        selected=self.tree.selection(); chosen=selected[0] if selected else None
        self.tree.delete(*self.tree.get_children())
        for i,s in enumerate(SETTINGS):
            if self.search.get().lower() not in (' '.join(map(str,s))).lower():continue
            try: old=get_value(s) if WIN else {'exists':False}; val=str(old['value']) if old['exists'] else '(not set)'
            except Exception as e:val='Error: '+str(e)
            self.tree.insert('', 'end',iid=str(i),values=(s[0],s[1],val,str(s[5])))
        if chosen and self.tree.exists(chosen):self.tree.selection_set(chosen)
    def chosen(self):
        ids=self.tree.selection(); return SETTINGS[int(ids[0])] if ids else None
    def select(self,_=None):
        s=self.chosen()
        if s:self.info.set(f'{s[6]}  |  Note: {s[7]}  |  Registry: {s[2]}\\{s[3]}\\{s[4]}')
    def preview(self):
        s=self.chosen()
        if s: messagebox.showinfo('Change preview',f'{s[1]}\nCurrent: {get_value(s) if WIN else "Windows only"}\nProposed: {s[5]}\n\n{s[6]}\n{s[7]}')
    def record(self,data):
        with JOURNAL.open('a',encoding='utf-8') as f:f.write(json.dumps({'time':datetime.now().isoformat(),**data},default=str)+'\n')
    def apply(self):
        s=self.chosen()
        if not s or not WIN:return
        old=get_value(s)
        if not messagebox.askyesno('Apply with rollback',f'{s[1]}\n\nBefore: {old}\nAfter: {s[5]}\n\n{s[7]}\n\nApply?'):return
        try:
            set_value(s,s[5]); actual=get_value(s)
            if actual['value']!=s[5]:raise RuntimeError('Readback mismatch')
            self.record({'kind':'registry','index':SETTINGS.index(s),'old':old,'new':actual,'result':'verified'})
            self.emit('Verified registry change: '+s[1]);self.populate();self.load_history()
        except Exception as e:messagebox.showerror('Change failed',str(e))
    def preview_repair(self):
        ids=self.repairlist.curselection()
        if ids:
            name,cmd,mut=REPAIRS[ids[0]];messagebox.showinfo('Command preview',f'{name}\n\n{ " ".join(cmd)}\n\n'+('May modify Windows.' if mut else 'Diagnostic command.'))
    def run_repair(self):
        ids=self.repairlist.curselection()
        if not ids or not WIN:return
        name,cmd,mut=REPAIRS[ids[0]]
        if not admin() and (mut or cmd[0].lower() in ('sfc','dism')):
            messagebox.showwarning('Administrator required','Relaunch the application as Administrator to run this command.');return
        if not messagebox.askyesno('Run Windows command',f'{name}\n\n{" ".join(cmd)}\n\nProceed?'):return
        def job():
            self.emit('START '+name)
            flags=getattr(subprocess,'CREATE_NO_WINDOW',0)
            command=[os.path.expandvars(x) for x in cmd]
            with subprocess.Popen(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,errors='replace',creationflags=flags) as p:
                self.current=p
                for line in p.stdout:self.emit(line.rstrip())
                rc=p.wait()
            self.emit(f'EXIT {name}: {rc}')
            self.record({'kind':'command','name':name,'command':command,'returncode':rc})
        self.work(job,name)
    def cancel(self):
        if self.current and self.current.poll() is None and messagebox.askyesno('Cancel','Terminate the active command?'):
            self.current.terminate();self.emit('Cancellation requested. Partial changes may remain.')
    def scan_cache(self):
        self.targets=cache_targets();self.cachelist.delete(0,'end')
        for p in self.targets:self.cachelist.insert('end',str(p))
    def selected_targets(self):return [self.targets[i] for i in self.cachelist.curselection()]
    def preview_cache(self):
        ps=self.selected_targets()
        messagebox.showinfo('Cache preview','\n'.join(map(str,ps)) if ps else 'Select one or more cache folders.')
    def clear_cache(self):
        ps=self.selected_targets()
        if not ps or not WIN:return
        if not messagebox.askyesno('Backup and clear',f'Back up and then delete contents of {len(ps)} selected cache folders?\n\nClose Copilot / Edge first. No locked files will be forcibly removed.'):return
        def job():
            dest=HOME/'CacheBackups'/datetime.now().strftime('%Y%m%d_%H%M%S_%f');dest.mkdir(parents=True)
            for i,p in enumerate(ps):
                if not p.is_dir() or p.is_symlink():continue
                backup=dest/f'{i}_{p.name}'
                try:
                    shutil.copytree(p,backup,symlinks=True)
                    self.emit('Backup completed: '+str(backup))
                except Exception as e:self.emit(f'Backup FAILED, skipping deletion of {p}: {e}');continue
                try:
                    shutil.rmtree(p)
                    self.emit('Cleared: '+str(p))
                    self.record({'kind':'cache','original':str(p),'backup':str(backup),'result':'cleared'})
                except Exception as e:self.emit(f'Cache clear incomplete: {p}: {e}')
            self.emit('Backup folder: '+str(dest))
        self.work(job,'Cache backup and clear')
    def load_history(self):
        self.records=[];self.hist.delete(0,'end')
        if JOURNAL.exists():
            for line in JOURNAL.read_text(encoding='utf-8').splitlines():
                try:self.records.append(json.loads(line))
                except json.JSONDecodeError:pass
        for r in reversed(self.records):self.hist.insert('end',f'{r.get("time", "?")} | {r.get("kind")} | {r.get("name",r.get("index",r.get("original", "")))} | {r.get("result",r.get("returncode", ""))}')
    def rollback(self):
        ids=self.hist.curselection()
        if not ids or not WIN:return
        r=list(reversed(self.records))[ids[0]]
        if r.get('kind')!='registry':messagebox.showinfo('Rollback','Only registry entries have automatic rollback. Cache backups are available in the backup folder.');return
        s=SETTINGS[r['index']]
        if not messagebox.askyesno('Rollback',f'Restore the original value for {s[1]}?\n\nThis may overwrite subsequent changes to that setting.'):return
        try:
            before=get_value(s);restore_value(s,r['old']);after=get_value(s)
            if after!=r['old']:raise RuntimeError('Rollback readback mismatch')
            self.record({'kind':'rollback','index':r['index'],'old':before,'new':after,'result':'verified'})
            self.emit('Rollback verified: '+s[1]);self.populate();self.load_history()
        except Exception as e:messagebox.showerror('Rollback failed',str(e))
    def open_uri(self,uri):
        if WIN:os.startfile(uri)


# Digital Twin V2: snapshot and rule-based risk inference. No remote model or cloud dependency.
import importlib.util
import platform
import hashlib

SNAPSHOTS = HOME / 'Snapshots'
SNAPSHOTS.mkdir(exist_ok=True)

def powershell_json(script, timeout=35):
    result=subprocess.run(['powershell.exe','-NoProfile','-NonInteractive','-Command',
        '$ErrorActionPreference="SilentlyContinue"; '+script],capture_output=True,text=True,
        errors='replace',timeout=timeout,creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0))
    if result.returncode != 0:
        raise RuntimeError(result.stderr.strip() or f'PowerShell exit {result.returncode}')
    raw=result.stdout.strip()
    if not raw:return []
    return json.loads(raw)

def collect_twin():
    data={'created':datetime.now().isoformat(),'computer':os.environ.get('COMPUTERNAME','unknown'),
          'os':platform.platform(),'admin':admin(),'settings':{},'errors':{},'events':[],
          'services':[],'disk':{},'minidumps':[],'memory':{},'drivers':[]}
    for i,s in enumerate(SETTINGS):
        try:data['settings'][str(i)]=get_value(s)
        except Exception as e:data['errors']['registry_'+str(i)]=str(e)
    drive=Path(os.environ.get('SystemDrive','C:')+'\\')
    try:
        usage=shutil.disk_usage(drive)
        data['disk']={'total':usage.total,'free':usage.free,'free_percent':round(100*usage.free/max(usage.total,1),2)}
    except Exception as e:data['errors']['disk']=str(e)
    dump=Path(os.environ.get('SystemRoot',r'C:\Windows'))/'Minidump'
    try:data['minidumps']=[{'name':p.name,'modified':datetime.fromtimestamp(p.stat().st_mtime).isoformat()} for p in sorted(dump.glob('*.dmp'),key=lambda p:p.stat().st_mtime,reverse=True)[:20]]
    except Exception as e:data['errors']['dumps']=str(e)
    queries={
       'events':"Get-WinEvent -FilterHashtable @{LogName='System';Id=41,1001,6008,7,51,55;StartTime=(Get-Date).AddDays(-14)} -MaxEvents 80 | Select-Object TimeCreated,Id,ProviderName,LevelDisplayName,Message | ConvertTo-Json -Depth 3 -Compress",
       'services':"Get-Service | Where-Object {$_.Name -in @('WinDefend','wuauserv','BITS','EventLog','Winmgmt','wscsvc')} | Select-Object Name,Status,StartType | ConvertTo-Json -Compress",
       'drivers':"Get-CimInstance Win32_PnPSignedDriver | Where-Object {$_.DeviceName -and $_.DriverVersion} | Select-Object -First 100 DeviceName,DriverVersion,DriverDate,Manufacturer | ConvertTo-Json -Compress"
    }
    for key,script in queries.items():
        try:
            obj=powershell_json(script)
            data[key]=obj if isinstance(obj,list) else ([obj] if obj else [])
        except Exception as e:data['errors'][key]=str(e)
    try:
        if importlib.util.find_spec('psutil'):
            import psutil
            mem=psutil.virtual_memory()
            data['memory']={'total':mem.total,'available':mem.available,'percent':mem.percent}
    except Exception as e:data['errors']['memory']=str(e)
    return data

def infer_risks(twin):
    findings=[]
    def add(severity,topic,evidence,action):findings.append({'severity':severity,'topic':topic,'evidence':evidence,'suggestion':action})
    free=twin.get('disk',{}).get('free_percent')
    if free is not None and free<15:
        add('HIGH' if free<10 else 'MEDIUM','Low system drive free space',f'{free}% free','Review storage usage; avoid blind deletion. Back up files before cleanup.')
    events=twin.get('events',[])
    for eventid,label in [(1001,'Bugcheck report'),(41,'Unexpected restart / power loss'),(6008,'Unexpected shutdown'),(7,'Disk error')]:
        matching=[e for e in events if e.get('Id')==eventid]
        if matching:
            add('HIGH' if eventid in (1001,7) else 'MEDIUM',label,
                f'{len(matching)} matching event(s) in collected window',
                'Inspect event details and timestamps; correlate with drivers, power, and hardware. An event alone does not prove root cause.')
    if twin.get('minidumps'):
        add('MEDIUM','Crash dump evidence',f'{len(twin["minidumps"])} recent dump file(s) listed',
            'Analyze dump files with WinDbg before replacing drivers. This tool does not parse dumps.')
    statuses={s.get('Name','').lower():str(s.get('Status','')).lower() for s in twin.get('services',[])}
    for key in ('windefend','eventlog','wscsvc'):
        if key in statuses and statuses[key] not in ('running','4'):
            add('HIGH','Security / logging service status',f'{key}: {statuses[key]}',
                'Inspect Windows Security and service configuration. Do not blindly force-start protected services.')
    if twin.get('errors'):
        add('INFO','Incomplete snapshot',', '.join(twin['errors'].keys()),'Re-run with sufficient permissions and verify the missing evidence.')
    if not findings:add('INFO','No matching rules triggered','Collected indicators did not cross configured thresholds.','This does not certify Windows stability or predict future crashes.')
    return findings

def build_plan(twin, desired):
    changes=[]; conflicts=[]
    for index,value in desired.items():
        s=SETTINGS[int(index)]
        old=twin.get('settings',{}).get(str(index))
        if old is None:conflicts.append('Missing baseline for '+s[1]);continue
        if old.get('exists') and old.get('value')==value:continue
        changes.append({'index':int(index),'name':s[1],'before':old,'after':value,'note':s[7]})
    if any(x['index']==4 for x in changes) and any(x['index']==5 for x in changes):
        conflicts.append('Opposing animation controls are both staged.')
    if twin.get('errors'):conflicts.append('Snapshot is incomplete; review collection errors.')
    return {'created':datetime.now().isoformat(),'baseline':twin.get('created'),
            'changes':changes,'conflicts':conflicts,
            'recovery':['Export the snapshot and plan.','Create a restore point if System Protection permits.',
                        'Apply one change at a time after confirmation.','Verify registry readback and test affected feature.',
                        'Use the Audit tab to reverse registry changes; System Restore is a separate Windows operation.']}

class DigitalTwinApp(App):
    def build(self):
        super().build()
        self.twin_tab=ttk.Frame(self.tabs);self.tabs.insert(0,self.twin_tab,text='DIGITAL TWIN + AI')
        self.tabs.select(self.twin_tab)
        self.twin=None;self.staged={};self.last_plan=None
        top=ttk.Frame(self.twin_tab,padding=10);top.pack(fill='x')
        ttk.Button(top,text='Capture Live Twin',command=self.capture).pack(side='left',padx=3)
        ttk.Button(top,text='Load Snapshot',command=self.load_twin).pack(side='left',padx=3)
        ttk.Button(top,text='Analyze Risks',command=self.analyze).pack(side='left',padx=3)
        ttk.Button(top,text='Build Recovery Plan',command=self.plan).pack(side='left',padx=3)
        ttk.Button(top,text='Create Restore Point',command=self.restore_point).pack(side='left',padx=3)
        mid=ttk.Frame(self.twin_tab,padding=8);mid.pack(fill='x')
        ttk.Label(mid,text='Stage setting:').pack(side='left')
        self.stage_index=tk.StringVar(value='0')
        self.stage_combo=ttk.Combobox(mid,state='readonly',width=46,values=[f'{i}: {s[1]}' for i,s in enumerate(SETTINGS)])
        self.stage_combo.current(0);self.stage_combo.pack(side='left',padx=5)
        ttk.Button(mid,text='Stage Target',command=self.stage).pack(side='left',padx=4)
        ttk.Button(mid,text='Clear Staging',command=self.clear_stage).pack(side='left',padx=4)
        ttk.Button(mid,text='Apply Reviewed Plan',command=self.apply_plan).pack(side='left',padx=4)
        controls=ttk.Frame(self.twin_tab,padding=8);controls.pack(fill='x')
        ttk.Button(controls,text='Dependency Autoloader',command=self.autoload).pack(side='left',padx=4)
        ttk.Button(controls,text='Start Safe Monitor',command=self.start_monitor).pack(side='left',padx=4)
        ttk.Button(controls,text='Stop Monitor',command=self.stop_monitor).pack(side='left',padx=4)
        self.monitor_enabled=False
        ttk.Label(self.twin_tab,text='Local evidence-based AI advisor (rule engine, not a trained model). No silent system changes. No BSOD prevention guarantee.',padding=6).pack(anchor='w')
        self.twintext=scrolledtext.ScrolledText(self.twin_tab,wrap='word',font=('Consolas',10))
        self.twintext.pack(fill='both',expand=True,padx=10,pady=6)
        self.show_twin('Capture a snapshot to inspect Windows health.\nStaged changes remain inert until you approve an explicit plan.')
    def show_twin(self,text):
        self.twintext.delete('1.0','end');self.twintext.insert('end',text)
    def capture(self):
        def job():
            t=collect_twin();p=SNAPSHOTS/(datetime.now().strftime('twin_%Y%m%d_%H%M%S_%f')+'.json')
            p.write_text(json.dumps(t,indent=2,default=str),encoding='utf-8')
            self.events.put(('twin',t));self.emit('Digital Twin saved: '+str(p))
        self.work(job,'Capture system snapshot')
    def poll(self):
        try:
            while True:
                kind,data=self.events.get_nowait()
                if kind=='twin':
                    self.twin=data;self.last_plan=None
                    self.show_twin(json.dumps({'snapshot':data['created'],'os':data['os'],'disk':data['disk'],
                        'events':len(data['events']),'drivers':len(data['drivers']),
                        'minidumps':data['minidumps'],'errors':data['errors']},indent=2))
                elif kind=='report':self.show_twin(data)
                elif kind=='log':
                    self.log.config(state='normal');self.log.insert('end',f'{datetime.now():%H:%M:%S}  {data}\n');self.log.see('end');self.log.config(state='disabled')
                elif kind=='done':self.busy=False;self.current=None;self.status.set(data);self.populate();self.scan_cache();self.load_history()
        except queue.Empty:pass
        self.root.after(100,self.poll)
    def load_twin(self):
        p=filedialog.askopenfilename(initialdir=SNAPSHOTS,filetypes=[('JSON','*.json')])
        if not p:return
        try:
            data=json.loads(Path(p).read_text(encoding='utf-8'))
            if not isinstance(data.get('settings'),dict) or not isinstance(data.get('created'),str):raise ValueError('Invalid snapshot')
            self.twin=data;self.last_plan=None;self.show_twin('Loaded snapshot: '+data['created']+'\n'+json.dumps(data.get('errors',{}),indent=2))
        except Exception as e:messagebox.showerror('Load failed',str(e))
    def analyze(self):
        if not self.twin:messagebox.showwarning('No twin','Capture or load a snapshot first.');return
        findings=infer_risks(self.twin)
        lines=['LOCAL AI ADVISOR | Evidence-based rules, not failure prediction','']
        for f in findings:lines += [f'[{f["severity"]}] {f["topic"]}', 'Evidence: '+f['evidence'],'Suggestion: '+f['suggestion'],'']
        self.show_twin('\n'.join(lines))
    def stage(self):
        i=self.stage_combo.current()
        if i<0:return
        self.staged[str(i)]=SETTINGS[i][5];self.last_plan=None
        self.show_twin('Staged targets (NOT applied):\n'+json.dumps({SETTINGS[int(k)][1]:v for k,v in self.staged.items()},indent=2))
    def clear_stage(self):self.staged.clear();self.last_plan=None;self.show_twin('Staging cleared. No settings modified.')
    def plan(self):
        if not self.twin:messagebox.showwarning('No twin','Capture or load a snapshot first.');return
        self.last_plan=build_plan(self.twin,self.staged)
        p=SNAPSHOTS/(datetime.now().strftime('plan_%Y%m%d_%H%M%S_%f')+'.json')
        p.write_text(json.dumps(self.last_plan,indent=2),encoding='utf-8')
        self.show_twin(json.dumps(self.last_plan,indent=2));self.emit('Plan exported: '+str(p))
    def apply_plan(self):
        p=self.last_plan
        if not p or not p['changes']:messagebox.showwarning('No plan','Build a plan with staged changes first.');return
        if p['conflicts']:messagebox.showwarning('Blocked','Resolve plan conflicts first:\n'+'\n'.join(p['conflicts']));return
        if not self.twin or self.twin.get('computer')!=os.environ.get('COMPUTERNAME','unknown'):
            messagebox.showerror('Wrong machine','Snapshot must match this computer.');return
        if not messagebox.askyesno('Apply with verification',f'Apply {len(p["changes"])} reviewed registry change(s)?\n\nExisting values will be checked again before every write.'):return
        applied=[]
        try:
            for c in p['changes']:
                s=SETTINGS[c['index']];before=get_value(s)
                if before!=c['before']:raise RuntimeError('Baseline drift: '+s[1])
                set_value(s,c['after']);after=get_value(s)
                if after['value']!=c['after']:raise RuntimeError('Verification failed: '+s[1])
                self.record({'kind':'registry','index':c['index'],'old':before,'new':after,'result':'verified'})
                applied.append((s,before));self.emit('Twin verified: '+s[1])
            self.staged.clear();self.last_plan=None;self.populate();self.load_history()
            messagebox.showinfo('Applied','Registry readback verified. Check affected Windows features manually.')
        except Exception as e:
            errors=[]
            for s,old in reversed(applied):
                try:restore_value(s,old);self.record({'kind':'auto_rollback','index':SETTINGS.index(s),'result':'restored'})
                except Exception as ex:errors.append(str(ex))
            messagebox.showerror('Plan stopped',str(e)+'\nRollback errors: '+str(errors))
    def restore_point(self):
        if not admin():messagebox.showwarning('Elevation required','Run as Administrator.');return
        if not messagebox.askyesno('Restore point','Request a Windows System Restore checkpoint?\n\nSystem Protection must be enabled; Windows can refuse frequent checkpoints.'):return
        def job():
            command=['powershell.exe','-NoProfile','-NonInteractive','-Command',
                     '$ErrorActionPreference="Stop"; Checkpoint-Computer -Description "DominionDeck Digital Twin" -RestorePointType MODIFY_SETTINGS']
            r=subprocess.run(command,capture_output=True,text=True,timeout=120,creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0))
            self.emit('Restore point exit '+str(r.returncode)+' '+(r.stdout+r.stderr).strip())
            self.record({'kind':'restore_point','returncode':r.returncode,'output':(r.stdout+r.stderr)[-2000:]})
        self.work(job,'Create restore point')
    def autoload(self):
        missing=[m for m in ('psutil',) if importlib.util.find_spec(m) is None]
        if not missing:messagebox.showinfo('Dependencies','All optional libraries are available. Core GUI uses Python standard library.');return
        if not messagebox.askyesno('Optional autoloader','Optional library: '+', '.join(missing)+'\n\nInstall into this Python environment using pip? Internet access may be required. The GUI works without it.') :return
        def job():
            r=subprocess.run([sys.executable,'-m','pip','install',*missing],capture_output=True,text=True,timeout=180)
            self.emit('Autoloader exit '+str(r.returncode)+'\n'+(r.stdout+r.stderr)[-3000:])
        self.work(job,'Optional dependency installation')
    def start_monitor(self):
        if self.monitor_enabled:return
        self.monitor_enabled=True;self.emit('Safe monitor enabled: read-only disk and crash-dump checks every 60 seconds.')
        self.root.after(1000,self.monitor_tick)
    def stop_monitor(self):self.monitor_enabled=False;self.emit('Safe monitor stopped.')
    def monitor_tick(self):
        if not self.monitor_enabled:return
        try:
            drive=Path(os.environ.get('SystemDrive','C:')+'\\');usage=shutil.disk_usage(drive)
            free=100*usage.free/max(usage.total,1)
            if free<15:self.emit(f'ADVISORY: System drive free space {free:.1f}%; inspect storage.')
            dump=Path(os.environ.get('SystemRoot',r'C:\Windows'))/'Minidump'
            latest=max((p.stat().st_mtime for p in dump.glob('*.dmp')),default=0)
            if latest and latest>getattr(self,'last_dump_seen',0):
                self.emit('ADVISORY: New or existing minidump detected; investigate with WinDbg.')
                self.last_dump_seen=latest
        except Exception as e:self.emit('Monitor collection warning: '+str(e))
        self.root.after(60000,self.monitor_tick)


# === BLACK NIGHT PROTOCOLS ===
# Startup elevation, baseline capture, change detection, recovery advisor.
# Does not claim to intercept kernel crashes or run while Windows is unbootable.
BLACKNIGHT_CONFIG = HOME / 'black_night.json'

def ensure_admin():
    if not WIN:return False
    if admin():return True
    try:
        script=os.path.abspath(sys.argv[0])
        params=subprocess.list2cmdline([script,*sys.argv[1:]])
        result=ctypes.windll.shell32.ShellExecuteW(None,'runas',sys.executable,params,None,1)
        if result<=32:raise OSError(f'ShellExecuteW error {result}')
        sys.exit(0)
    except Exception as exc:
        print('[Black Night] Elevation failed:',exc)
        sys.exit(1)

def bn_load():
    defaults={'enabled':False,'auto_registry_rollback':False,'baseline':None,'last_event_time':None}
    try:
        obj=json.loads(BLACKNIGHT_CONFIG.read_text(encoding='utf-8'))
        if isinstance(obj,dict):defaults.update({k:v for k,v in obj.items() if k in defaults})
    except (OSError,ValueError):pass
    return defaults

def bn_save(config):
    tmp=BLACKNIGHT_CONFIG.with_suffix('.tmp')
    tmp.write_text(json.dumps(config,indent=2),encoding='utf-8');tmp.replace(BLACKNIGHT_CONFIG)

def bn_crashes_since(timestamp):
    # Query actual Windows bugcheck events, not all Event ID 1001 records.
    try:
        script="Get-WinEvent -FilterHashtable @{LogName='System';Id=1001;StartTime=(Get-Date).AddDays(-30)} -MaxEvents 60 | Where-Object {$_.Message -match 'bugcheck'} | Select-Object @{Name='TimeCreated';Expression={$_.TimeCreated.ToString('yyyy-MM-ddTHH:mm:ss')}},Id,ProviderName,Message | ConvertTo-Json -Compress"
        obj=powershell_json(script,timeout=35)
        entries=obj if isinstance(obj,list) else ([obj] if obj else [])
        return [e for e in entries if str(e.get('TimeCreated','')) > timestamp] if timestamp else entries
    except Exception as exc:raise RuntimeError('Crash log query failed: '+str(exc)) from exc

def bn_restore_own_changes(since):
    # Only changes logged by this app, and only if their current value still matches.
    if not JOURNAL.exists():return []
    records=[]
    for line in JOURNAL.read_text(encoding='utf-8').splitlines():
        try:
            r=json.loads(line)
            if r.get('kind')=='registry' and r.get('time','')>=since:records.append(r)
        except (ValueError,KeyError):continue
    outcomes=[];seen=set()
    for r in reversed(records):
        idx=r.get('index')
        if not isinstance(idx,int) or not 0<=idx<len(SETTINGS) or idx in seen:continue
        seen.add(idx);s=SETTINGS[idx]
        try:
            current=get_value(s)
            if current!=r.get('new'):
                outcomes.append(s[1]+': skipped, value changed externally');continue
            restore_value(s,r['old'])
            if get_value(s)!=r['old']:raise RuntimeError('readback failed')
            outcomes.append(s[1]+': restored original value')
            with JOURNAL.open('a',encoding='utf-8') as f:
                f.write(json.dumps({'time':datetime.now().isoformat(),'kind':'black_night_rollback','index':idx,'result':'verified'})+'\n')
        except Exception as e:outcomes.append(s[1]+': ERROR '+str(e))
    return outcomes

class BlackNightApp(DigitalTwinApp):
    def build(self):
        super().build()
        self.bn=bn_load();self.bn_tab=ttk.Frame(self.tabs)
        self.tabs.insert(1,self.bn_tab,text='BLACK NIGHT PROTOCOLS')
        ttk.Label(self.bn_tab,text='BLACK NIGHT | LAST KNOWN GOOD',font=('Segoe UI',15,'bold'),padding=12).pack(anchor='w')
        ttk.Label(self.bn_tab,text='Crash-aware recovery assistant. Collects evidence and prepares a reversible response after Windows starts.\nIt cannot prevent every BSOD or execute Python while Windows is frozen or unbootable.',padding=10).pack(anchor='w')
        self.bn_enabled=tk.BooleanVar(value=self.bn['enabled'])
        self.bn_auto=tk.BooleanVar(value=self.bn['auto_registry_rollback'])
        ttk.Checkbutton(self.bn_tab,text='Enable Black Night crash checks at application startup',variable=self.bn_enabled,command=self.bn_options).pack(anchor='w',padx=14,pady=5)
        ttk.Checkbutton(self.bn_tab,text='Automatically reverse ONLY DominionDeck registry changes after a detected bugcheck (advanced)',variable=self.bn_auto,command=self.bn_options).pack(anchor='w',padx=14,pady=5)
        row=ttk.Frame(self.bn_tab,padding=10);row.pack(fill='x')
        for label,fn in [('Mark System Healthy',self.bn_mark),('Check for Crashes',self.bn_check),('Show Restore Points',self.bn_points),('Open Windows Recovery',self.bn_recovery),('Open Device Manager',lambda:subprocess.Popen(['mmc.exe','devmgmt.msc']))]:
            ttk.Button(row,text=label,command=fn).pack(side='left',padx=3)
        self.bn_text=scrolledtext.ScrolledText(self.bn_tab,font=('Consolas',10),wrap='word');self.bn_text.pack(fill='both',expand=True,padx=12,pady=8)
        self.bn_write('Black Night is ready. Mark a healthy baseline before driver or Windows updates.\nAutomatic rollback is limited to registry changes made by DominionDeck itself.\nWindows System Restore is never initiated without user confirmation.')
        self.root.after(2500,self.bn_startup)
    def bn_write(self,text):
        self.bn_text.delete('1.0','end');self.bn_text.insert('end',text)
    def bn_options(self):
        if self.bn_auto.get() and not self.bn['auto_registry_rollback']:
            if not messagebox.askyesno('Advanced recovery',"Allow automatic reversal of this app\'s own registry changes after a detected bugcheck?\n\nNo drivers, updates, or Windows restore points will be automatically reverted."):
                self.bn_auto.set(False)
        self.bn['enabled']=self.bn_enabled.get();self.bn['auto_registry_rollback']=self.bn_auto.get();bn_save(self.bn)
    def bn_mark(self):
        if not messagebox.askyesno('Healthy baseline','Mark the current running system as healthy?\n\nThis captures evidence and updates the crash comparison timestamp.'):return
        def job():
            t=collect_twin();p=SNAPSHOTS/(datetime.now().strftime('blacknight_good_%Y%m%d_%H%M%S_%f')+'.json')
            p.write_text(json.dumps(t,indent=2,default=str),encoding='utf-8')
            self.bn['baseline']=t['created'];bn_save(self.bn)
            self.events.put(('bnreport','Healthy baseline recorded: '+t['created']+'\nSnapshot: '+str(p)+'\n\nFor full OS recovery, separately create a Windows System Restore point.'))
        self.work(job,'Black Night baseline capture')
    def bn_startup(self):
        if self.bn['enabled'] and self.bn['baseline']:self.bn_check()
    def bn_check(self):
        if not self.bn['baseline']:
            self.bn_write('No healthy baseline. Use Mark System Healthy first.');return
        def job():
            try:events=bn_crashes_since(self.bn['baseline'])
            except Exception as exc:
                self.events.put(('bnreport','Crash detection unavailable: '+str(exc)+'\nNo rollback performed.'));return
            lines=['BLACK NIGHT CRASH ASSESSMENT','Baseline: '+self.bn['baseline'],f'Bugcheck reports since baseline: {len(events)}']
            if events:
                lines+=['','WARNING: A bugcheck report was found. A driver/update is a possibility, not a confirmed cause.',
                        'Recommended: inspect dump with WinDbg, check update history, review driver changes, and compare restore points.',
                        'No automatic driver uninstall or full system restore is attempted.']
                if self.bn['auto_registry_rollback']:
                    lines+=['','Automatic rollback of DominionDeck-owned registry changes:']
                    lines+=bn_restore_own_changes(self.bn['baseline']) or ['No eligible changes.']
                else:lines+=['','Automatic registry rollback is disabled.']
            else:lines+=['','No matching bugcheck reports found in the collected log window. This does not prove crash-free operation.']
            self.events.put(('bnreport','\n'.join(lines)))
        self.work(job,'Black Night crash assessment')
    def bn_points(self):
        def job():
            try:
                obj=powershell_json('Get-ComputerRestorePoint | Select-Object SequenceNumber,Description,CreationTime | ConvertTo-Json -Compress',timeout=30)
                self.events.put(('bnreport','Available Windows System Restore points:\n'+json.dumps(obj,indent=2)))
            except Exception as e:self.events.put(('bnreport','Could not list restore points: '+str(e)))
        self.work(job,'Restore point inventory')
    def bn_recovery(self):
        if messagebox.askyesno('Windows Recovery','Open the built-in Windows System Restore interface?\n\nThis does not start a restore automatically.'):
            subprocess.Popen(['rstrui.exe'])
    def poll(self):
        # Handle subclass-specific event without duplicating parent event loop.
        try:
            items=[]
            while True:
                kind,data=self.events.get_nowait()
                if kind=='bnreport':self.bn_write(data)
                else:items.append((kind,data))
        except queue.Empty:pass
        for item in items:self.events.put(item)
        super().poll()


# Independent recovery media exporter. Runs under WinRE Command Prompt, no Python required.
OFFLINE_RECOVERY_CMD = '@echo off\nsetlocal EnableExtensions DisableDelayedExpansion\ncolor 0B\ntitle BLACK NIGHT - OFFLINE WINDOWS RECOVERY\ncls\necho ==============================================================\necho BLACK NIGHT PROTOCOLS - INDEPENDENT OFFLINE RECOVERY\n echo ==============================================================\necho Run this from Windows Recovery Environment Command Prompt.\necho No operation will select or delete a driver automatically.\necho Removing boot-critical drivers can make Windows unbootable.\necho.\nset "TARGET="\n:choose\nset /p "DRIVE=Offline Windows drive letter (example D): "\nif not defined DRIVE goto choose\nif not "%DRIVE:~1%"=="" goto invalid\necho(%DRIVE%| findstr /R /I "^[A-Z]$" >nul\nif errorlevel 1 goto invalid\nset "TARGET=%DRIVE%:\\"\nif not exist "%TARGET%Windows\\System32\\config\\SYSTEM" goto invalid\nif not exist "%TARGET%Windows\\System32\\config\\SOFTWARE" goto invalid\necho Found offline Windows at %TARGET%\necho Verify this is the correct installation before proceeding.\nset /p "YES=Type YES to continue: "\nif /I not "%YES%"=="YES" goto end\n:menu\ncls\necho BLACK NIGHT OFFLINE RECOVERY  -  %TARGET%\necho 1. List third-party drivers (read only)\necho 2. List Windows update packages (read only)\necho 3. Inspect one driver (read only)\necho 8. DRY RUN - Preview driver removal without changes\necho 4. Remove one selected third-party driver (confirmation)\necho 5. Remove one selected update package (confirmation)\necho 6. Check offline Windows image health (read only)\necho 7. Exit\necho.\nset /p "CHOICE=Select 1-7: "\nif "%CHOICE%"=="1" goto drivers\nif "%CHOICE%"=="2" goto packages\nif "%CHOICE%"=="3" goto inspect\nif "%CHOICE%"=="8" goto dryrun\nif "%CHOICE%"=="4" goto removedriver\nif "%CHOICE%"=="5" goto removepackage\nif "%CHOICE%"=="6" goto health\nif "%CHOICE%"=="7" goto end\ngoto menu\n:drivers\ndism /Image:%TARGET% /Get-Drivers /Format:Table\npause\ngoto menu\n:packages\ndism /Image:%TARGET% /Get-Packages /Format:Table\npause\ngoto menu\n:inspect\nset "INF="\nset /p "INF=Published driver name (example oem42.inf): "\necho(%INF%| findstr /R /I "^oem[0-9][0-9]*\\.inf$" >nul\nif errorlevel 1 goto badinf\ndism /Image:%TARGET% /Get-DriverInfo /Driver:%INF%\npause\ngoto menu\n:dryrun\nset "INF="\nset /p "INF=Published driver name to PREVIEW (example oem42.inf): "\necho(%INF%| findstr /R /I "^oem[0-9][0-9]*\\.inf$" >nul\nif errorlevel 1 goto badinf\necho [DRY RUN] Checking offline driver information...\ndism /Image:%TARGET% /Get-DriverInfo /Driver:%INF%\necho [DRY RUN] Would execute: dism /Image:%TARGET% /Remove-Driver /Driver:%INF%\necho [DRY RUN] No driver was removed. Boot dependency safety is NOT verified.\npause\ngoto menu\n:removedriver\nset "INF="\nset /p "INF=Published driver name (example oem42.inf): "\necho(%INF%| findstr /R /I "^oem[0-9][0-9]*\\.inf$" >nul\nif errorlevel 1 goto badinf\ndism /Image:%TARGET% /Get-DriverInfo /Driver:%INF%\necho.\necho WARNING: A storage, chipset, or boot-critical driver may be required to start Windows.\nset /p "YES=Type REMOVE to delete %INF% from the offline Windows image: "\nif not "%YES%"=="REMOVE" goto menu\ndism /Image:%TARGET% /Remove-Driver /Driver:%INF%\necho DISM returned exit code %ERRORLEVEL%\npause\ngoto menu\n:removepackage\nset "PKG="\nset /p "PKG=Exact Package Identity from the package list: "\nif not defined PKG goto menu\necho(%PKG%| findstr /R "^[A-Za-z0-9_.~\\-][A-Za-z0-9_.~\\-]*$" >nul\nif errorlevel 1 goto badpkg\ndism /Image:%TARGET% /Get-PackageInfo /PackageName:%PKG%\necho.\necho WARNING: Package removal can fail or affect boot and servicing dependencies.\nset /p "YES=Type REMOVE to remove this exact package: "\nif not "%YES%"=="REMOVE" goto menu\ndism /Image:%TARGET% /Remove-Package /PackageName:%PKG% /NoRestart\necho DISM returned exit code %ERRORLEVEL%\npause\ngoto menu\n:health\ndism /Image:%TARGET% /Cleanup-Image /CheckHealth\npause\ngoto menu\n:badinf\necho Invalid driver name. Only published OEM INF names are accepted.\npause\ngoto menu\n:badpkg\necho Invalid package identity. Use the exact identity from DISM output.\npause\ngoto menu\n:invalid\necho No valid offline Windows installation detected at that drive.\ngoto choose\n:end\necho No further actions taken.\nendlocal\n'

class IndependentRecoveryApp(BlackNightApp):
    def build(self):
        super().build()
        self.offline_tab=ttk.Frame(self.tabs)
        self.tabs.insert(2,self.offline_tab,text='OFFLINE RESCUE')
        ttk.Label(self.offline_tab,text='BLACK NIGHT | INDEPENDENT RESCUE',font=('Segoe UI',15,'bold'),padding=12).pack(anchor='w')
        ttk.Label(self.offline_tab,text='Export a standalone CMD recovery wizard to a USB drive BEFORE a failure.\nIt uses Windows Recovery Environment and DISM. The Python GUI is not needed to run it.',padding=12).pack(anchor='w')
        row=ttk.Frame(self.offline_tab,padding=10);row.pack(fill='x')
        ttk.Button(row,text='Export Offline Rescue Kit',command=self.export_rescue).pack(side='left',padx=4)
        ttk.Button(row,text='Capture Driver + Update Inventory',command=self.capture_inventory).pack(side='left',padx=4)
        ttk.Button(row,text='View Recovery Instructions',command=self.show_recovery_help).pack(side='left',padx=4)
        self.offline_text=scrolledtext.ScrolledText(self.offline_tab,wrap='word',font=('Consolas',10))
        self.offline_text.pack(fill='both',expand=True,padx=12,pady=8)
        self.offline_show('Rescue kit is not a bootable USB by itself.\nCreate official Windows recovery media separately.\nThe offline CMD wizard requires you to choose the Windows installation and confirm removals.\nAutonomous behavior is limited to safe diagnostics and approved DominionDeck registry rollback.')
    def offline_show(self,text):
        self.offline_text.delete('1.0','end');self.offline_text.insert('end',text)
    def export_rescue(self):
        folder=filedialog.askdirectory(title='Select USB or rescue folder')
        if not folder:return
        dest=Path(folder)
        try:
            script=dest/'BLACK_NIGHT_OFFLINE_RESCUE.cmd'
            script.write_text(OFFLINE_RECOVERY_CMD,encoding='ascii',errors='replace')
            instructions=dest/'BLACK_NIGHT_README.txt'
            instructions.write_text(
                'BLACK NIGHT INDEPENDENT RESCUE\n\n'
                '1. Create official Windows recovery media separately.\n'
                '2. Boot into Windows Recovery Environment.\n'
                '3. Open Troubleshoot > Advanced options > Command Prompt.\n'
                '4. Locate the USB drive letter (letters may change in WinRE).\n'
                '5. Run BLACK_NIGHT_OFFLINE_RESCUE.cmd from that drive.\n'
                '6. Select the offline Windows volume and inspect driver/update lists.\n'
                '7. Only remove a verified suspect after checking dependencies and recovery options.\n'
                'Never remove storage, boot, or chipset drivers without expert validation.\n'
                'BitLocker-protected volumes must be unlocked with their recovery key.\n'
                'This kit is not an autonomous bootloader or guaranteed recovery mechanism.\n',encoding='utf-8')
            self.offline_show('Export complete:\n'+str(script)+'\n'+str(instructions))
            self.emit('Independent recovery kit exported: '+str(script))
        except Exception as e:messagebox.showerror('Export failed',str(e))
    def capture_inventory(self):
        def job():
            out={'created':datetime.now().isoformat(),'drivers':None,'packages':None,'errors':{}}
            for name,command in [('drivers',['dism','/Online','/Get-Drivers','/Format:Table']),
                                 ('packages',['dism','/Online','/Get-Packages','/Format:Table'])]:
                try:
                    r=subprocess.run(command,capture_output=True,text=True,errors='replace',timeout=120,
                        creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0))
                    out[name]={'exit_code':r.returncode,'output':r.stdout[-60000:],'stderr':r.stderr[-3000:]}
                except Exception as e:out['errors'][name]=str(e)
            dest=SNAPSHOTS/(datetime.now().strftime('driver_update_inventory_%Y%m%d_%H%M%S')+'.json')
            dest.write_text(json.dumps(out,indent=2),encoding='utf-8')
            self.events.put(('offreport','Inventory saved: '+str(dest)+'\n\nUse it to compare before and after driver/update changes.'))
        self.work(job,'Capture driver/update inventory')
    def show_recovery_help(self):
        self.offline_show('BLACK NIGHT RECOVERY PLAYBOOK\n\n'
          'Before an update: Mark System Healthy, capture driver/update inventory, request a Windows restore point, export rescue kit.\n\n'
          'After an update: review crash logs, inspect minidumps, compare inventories, identify a specific suspect.\n\n'
          'If Windows boots: use Device Manager rollback or Windows uninstall update / System Restore.\n\n'
          'If Windows does not boot: use WinRE Startup Repair or Uninstall Updates first. If necessary, use the offline rescue CMD wizard to inspect packages and drivers.\n\n'
          'No automatic offline removal is performed because incorrect driver removal can prevent startup.')
    def poll(self):
        try:
            items=[]
            while True:
                kind,data=self.events.get_nowait()
                if kind=='offreport':self.offline_show(data)
                else:items.append((kind,data))
        except queue.Empty:pass
        for item in items:self.events.put(item)
        super().poll()


# === BLACK NIGHT V5: STARTUP PRE-FLIGHT / HARDWARE READINESS ===
PREFLIGHT_FILE=HOME/'preflight_limits.json'

def read_limits():
    default={'min_free_percent':15.0,'max_cpu_temp_c':90.0,'max_gpu_temp_c':90.0,'min_fan_rpm':350}
    try:
        d=json.loads(PREFLIGHT_FILE.read_text(encoding='utf-8'))
        for k in default:
            if isinstance(d.get(k),(int,float)) and 0<float(d[k])<10000:default[k]=float(d[k])
    except (OSError,ValueError,TypeError):pass
    return default

def collect_preflight(limits):
    result={'time':datetime.now().isoformat(),'checks':[],'raw':{},'errors':{}}
    def check(name,state,detail):result['checks'].append({'name':name,'status':state,'detail':str(detail)})
    try:
        disk=shutil.disk_usage(Path(os.environ.get('SystemDrive','C:')+'\\'))
        pct=100*disk.free/max(1,disk.total)
        check('System drive free space','PASS' if pct>=limits['min_free_percent'] else 'WARN',f'{pct:.1f}% free, minimum {limits["min_free_percent"]}%')
    except Exception as e:check('System drive free space','UNKNOWN',e)
    try:
        physical=powershell_json("Get-PhysicalDisk | Select-Object FriendlyName,HealthStatus,OperationalStatus,MediaType | ConvertTo-Json -Compress",timeout=25)
        disks=physical if isinstance(physical,list) else ([physical] if physical else [])
        result['raw']['physical_disks']=disks
        if not disks:check('Physical disk health','UNKNOWN','No physical disk status returned')
        for d in disks:
            status=str(d.get('HealthStatus','Unknown'))
            check('Disk: '+str(d.get('FriendlyName','Unknown')),'PASS' if status.lower() in ('healthy','0') else 'WARN',f'HealthStatus={status}; OperationalStatus={d.get("OperationalStatus")}')
    except Exception as e:check('Physical disk health','UNKNOWN',e)
    try:
        services=powershell_json("Get-Service -Name WinDefend,EventLog,Winmgmt,wscsvc -ErrorAction SilentlyContinue | Select-Object Name,Status | ConvertTo-Json -Compress",timeout=20)
        services=services if isinstance(services,list) else ([services] if services else [])
        result['raw']['services']=services
        if not services:check('Critical services','UNKNOWN','No service status returned')
        for svc in services:
            st=str(svc.get('Status','Unknown'))
            check('Service: '+str(svc.get('Name')),'PASS' if st.lower() in ('running','4') else 'WARN',st)
    except Exception as e:check('Critical services','UNKNOWN',e)
    try:
        fans=powershell_json("Get-CimInstance Win32_Fan | Select-Object Name,Status,DesiredSpeed | ConvertTo-Json -Compress",timeout=20)
        fans=fans if isinstance(fans,list) else ([fans] if fans else [])
        result['raw']['fans']=fans
        if not fans:check('Fan telemetry','UNKNOWN','No supported fan sensor returned; RPM not verified')
        for fan in fans:
            rpm=fan.get('DesiredSpeed')
            check('Fan: '+str(fan.get('Name','Unknown')),'UNKNOWN',f'DesiredSpeed={rpm}; actual RPM unavailable. Not a measured fan speed.')
    except Exception as e:check('Fan telemetry','UNKNOWN',e)
    try:
        import importlib.util
        if importlib.util.find_spec('psutil'):
            import psutil
            result['raw']['memory_percent']=psutil.virtual_memory().percent
            check('Memory utilization','PASS' if psutil.virtual_memory().percent<90 else 'WARN',f'{psutil.virtual_memory().percent:.1f}% used')
            temps=psutil.sensors_temperatures() if hasattr(psutil,'sensors_temperatures') else {}
            count=0
            for sensor,entries in (temps or {}).items():
                for entry in entries:
                    temp=getattr(entry,'current',None)
                    if not isinstance(temp,(float,int)):continue
                    count+=1;limit=limits['max_gpu_temp_c'] if 'gpu' in sensor.lower() else limits['max_cpu_temp_c']
                    check('Temperature: '+sensor+' '+str(getattr(entry,'label','')),'PASS' if temp<=limit else 'WARN',f'{temp:.1f} C; configured advisory limit {limit} C')
            if not count:check('CPU/GPU temperatures','UNKNOWN','No verified temperature sensors exposed; install vendor telemetry if needed')
        else:
            check('Memory utilization','UNKNOWN','Optional psutil unavailable')
            check('CPU/GPU temperatures','UNKNOWN','Optional psutil unavailable; temperature not verified')
    except Exception as e:check('CPU/GPU temperatures','UNKNOWN',e)
    try:
        dump=Path(os.environ.get('SystemRoot',r'C:\Windows'))/'Minidump'
        recent=[f for f in dump.glob('*.dmp') if time.time()-f.stat().st_mtime<7*86400]
        check('Recent crash dumps','WARN' if recent else 'PASS',f'{len(recent)} dump(s) modified in last 7 days')
    except Exception as e:check('Recent crash dumps','UNKNOWN',e)
    return result

class PreflightApp(IndependentRecoveryApp):
    def build(self):
        super().build()
        self.preflight_tab=ttk.Frame(self.tabs)
        self.tabs.insert(0,self.preflight_tab,text='PRE-FLIGHT CHECKLIST')
        self.tabs.select(self.preflight_tab)
        ttk.Label(self.preflight_tab,text='BLACK NIGHT | STARTUP PRE-FLIGHT',font=('Segoe UI',15,'bold'),padding=12).pack(anchor='w')
        ttk.Label(self.preflight_tab,text='Read-only readiness checks. PASS / WARN / UNKNOWN are evidence states, not a guarantee of stability.',padding=8).pack(anchor='w')
        limits=read_limits();self.limit_vars={}
        lf=ttk.LabelFrame(self.preflight_tab,text='Configurable advisory limits',padding=8);lf.pack(fill='x',padx=10)
        for key,label in [('min_free_percent','Min disk free %'),('max_cpu_temp_c','CPU temp advisory C'),('max_gpu_temp_c','GPU temp advisory C'),('min_fan_rpm','Fan RPM advisory (requires real sensor)')]:
            f=ttk.Frame(lf);f.pack(side='left',padx=6)
            ttk.Label(f,text=label).pack(anchor='w');v=tk.StringVar(value=str(limits[key]));self.limit_vars[key]=v
            ttk.Entry(f,textvariable=v,width=12).pack(anchor='w')
        buttons=ttk.Frame(self.preflight_tab,padding=10);buttons.pack(fill='x')
        ttk.Button(buttons,text='Run Pre-flight Now',command=self.preflight).pack(side='left',padx=4)
        ttk.Button(buttons,text='Save Limits',command=self.save_limits).pack(side='left',padx=4)
        ttk.Button(buttons,text='Open Report Folder',command=lambda:os.startfile(HOME)).pack(side='left',padx=4)
        self.preflight_text=scrolledtext.ScrolledText(self.preflight_tab,font=('Consolas',10),wrap='word')
        self.preflight_text.pack(fill='both',expand=True,padx=10,pady=8)
        self.preflight_text.insert('end','Pre-flight will run automatically after the GUI starts.\nUnknown sensor readings will never be reported as healthy.')
        self.root.after(1800,self.preflight)
    def save_limits(self):
        try:
            data={}
            for k,v in self.limit_vars.items():
                n=float(v.get())
                if not 0<n<10000:raise ValueError(k+' out of range')
                data[k]=n
            if data['min_free_percent']>100:raise ValueError('Disk free percentage must be <= 100')
            PREFLIGHT_FILE.write_text(json.dumps(data,indent=2),encoding='utf-8')
            self.emit('Pre-flight limits saved.')
        except Exception as e:messagebox.showerror('Invalid limits',str(e))
    def preflight(self):
        if self.busy:
            self.root.after(5000,self.preflight_retry)
            return
        limits=read_limits()
        def job():
            report=collect_preflight(limits)
            dest=HOME/('preflight_'+datetime.now().strftime('%Y%m%d_%H%M%S_%f')+'.json')
            dest.write_text(json.dumps(report,indent=2,default=str),encoding='utf-8')
            lines=['BLACK NIGHT STARTUP PRE-FLIGHT',report['time'],'Report: '+str(dest),'']
            for c in report['checks']:lines.append(f'[{c["status"]}] {c["name"]}: {c["detail"]}')
            lines+=['','UNKNOWN means not measurable with available sensors. No automatic driver deletion is performed.']
            self.events.put(('preflightreport','\n'.join(lines)))
        self.work(job,'Startup pre-flight')
    def preflight_retry(self):
        if self.busy:self.root.after(5000,self.preflight_retry)
        else:self.preflight()
    def poll(self):
        try:
            items=[]
            while True:
                kind,data=self.events.get_nowait()
                if kind=='preflightreport':
                    self.preflight_text.delete('1.0','end');self.preflight_text.insert('end',data)
                else:items.append((kind,data))
        except queue.Empty:pass
        for item in items:self.events.put(item)
        super().poll()

if __name__=='__main__':
    if not WIN:
        print('Black Night requires Windows 10 or 11.');sys.exit(1)
    ensure_admin()
    root=tk.Tk();PreflightApp(root);root.mainloop()
