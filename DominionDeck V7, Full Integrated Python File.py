import os,sys,ctypes,json,subprocess,threading,queue,shutil,time,platform,math
from pathlib import Path
from datetime import datetime
import tkinter as tk
from tkinter import ttk,messagebox,filedialog,scrolledtext
WIN=sys.platform=='win32'
if WIN:import winreg
HOME=Path.home()/'DominionDeck_ControlPlane';HOME.mkdir(parents=True,exist_ok=True)
SNAPSHOTS=HOME/'Snapshots';SNAPSHOTS.mkdir(exist_ok=True)
JOURNAL=HOME/'changes.jsonl'
SETTINGS=[
('Explorer','Show file extensions','HKCU',r'Software\Microsoft\Windows\CurrentVersion\Explorer\Advanced','HideFileExt',0,1,'Show extensions','Explorer restart may be needed'),
('Explorer','Show hidden files','HKCU',r'Software\Microsoft\Windows\CurrentVersion\Explorer\Advanced','Hidden',1,2,'Show hidden files','Explorer restart may be needed'),
('Privacy','Disable advertising identifier','HKCU',r'Software\Microsoft\Windows\CurrentVersion\AdvertisingInfo','Enabled',0,1,'Limit advertising ID','Windows version dependent'),
('Desktop','Disable minimize animation','HKCU',r'Control Panel\Desktop\WindowMetrics','MinAnimate','0','1','Disable minimize animation','Sign out may be needed'),
]
REPAIRS=[('DISM CheckHealth',['DISM','/Online','/Cleanup-Image','/CheckHealth'],False),('DISM ScanHealth',['DISM','/Online','/Cleanup-Image','/ScanHealth'],False),('DISM RestoreHealth',['DISM','/Online','/Cleanup-Image','/RestoreHealth'],True),('SFC verify',['sfc','/verifyonly'],False),('SFC repair',['sfc','/scannow'],True),('Flush DNS',['ipconfig','/flushdns'],True),('Network configuration',['ipconfig','/all'],False),('Disk free space',['cmd','/c','fsutil volume diskfree %SystemDrive%'],False)]

# Additional configuration entries; existing entries and ordering are unchanged.
SETTINGS.extend([
 ('Taskbar','Align taskbar left','HKCU',r'Software\Microsoft\Windows\CurrentVersion\Explorer\Advanced','TaskbarAl',0,1,'Align Windows 11 taskbar left','Windows 11 only'),
 ('Taskbar','Align taskbar center','HKCU',r'Software\Microsoft\Windows\CurrentVersion\Explorer\Advanced','TaskbarAl',1,0,'Align Windows 11 taskbar center','Windows 11 only'),
 ('Desktop','Enable Snap Assist','HKCU',r'Software\Microsoft\Windows\CurrentVersion\Explorer\Advanced','SnapAssist',1,0,'Enable Snap Assist suggestions','May need sign out'),
 ('Desktop','Disable Snap Assist','HKCU',r'Software\Microsoft\Windows\CurrentVersion\Explorer\Advanced','SnapAssist',0,1,'Disable Snap Assist suggestions','May need sign out'),
 ('Gaming','Enable Game Mode','HKCU',r'Software\Microsoft\GameBar','AutoGameModeEnabled',1,0,'Enable Game Mode preference','Windows version dependent'),
 ('Gaming','Disable Game Mode','HKCU',r'Software\Microsoft\GameBar','AutoGameModeEnabled',0,1,'Disable Game Mode preference','Windows version dependent'),
 ('Diagnostics','Verbose logon messages','HKLM',r'SOFTWARE\Microsoft\Windows\CurrentVersion\Policies\System','verbosestatus',1,0,'Show detailed logon/shutdown status','Requires administrator; policy may override'),
])
REPAIRS.extend([
 ('Driver inventory',['driverquery','/v'],False),
 ('Pending reboot check',['reg','query',r'HKLM\SOFTWARE\Microsoft\Windows\CurrentVersion\Component Based Servicing\RebootPending'],False),
 ('Battery report',['powercfg','/batteryreport','/output',str(HOME/'battery_report.html')],False),
])

def admin():
    try:return bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception:return False
def ensure_admin():
    if not WIN:return
    if admin():return
    args=subprocess.list2cmdline([os.path.abspath(sys.argv[0]),*sys.argv[1:]])
    code=ctypes.windll.shell32.ShellExecuteW(None,'runas',sys.executable,args,None,1)
    if code<=32:raise RuntimeError('UAC elevation failed '+str(code))
    sys.exit(0)
def get_value(s):
    h=winreg.HKEY_CURRENT_USER if s[2]=='HKCU' else winreg.HKEY_LOCAL_MACHINE
    try:
        with winreg.OpenKey(h,s[3],0,winreg.KEY_READ) as k:
            v,t=winreg.QueryValueEx(k,s[4]);return {'exists':True,'value':v,'type':t}
    except FileNotFoundError:return {'exists':False,'value':None,'type':None}
def set_value(s,v):
    h=winreg.HKEY_CURRENT_USER if s[2]=='HKCU' else winreg.HKEY_LOCAL_MACHINE
    with winreg.CreateKeyEx(h,s[3],0,winreg.KEY_SET_VALUE) as k:winreg.SetValueEx(k,s[4],0,winreg.REG_SZ if isinstance(v,str) else winreg.REG_DWORD,v)
def restore_value(s,old):
    h=winreg.HKEY_CURRENT_USER if s[2]=='HKCU' else winreg.HKEY_LOCAL_MACHINE
    if old['exists']:
        with winreg.CreateKeyEx(h,s[3],0,winreg.KEY_SET_VALUE) as k:winreg.SetValueEx(k,s[4],0,old['type'],old['value'])
    else:
        try:
            with winreg.OpenKey(h,s[3],0,winreg.KEY_SET_VALUE) as k:winreg.DeleteValue(k,s[4])
        except FileNotFoundError:pass
def powershell_json(script,timeout=30):
    r=subprocess.run(['powershell.exe','-NoProfile','-NonInteractive','-Command',script],capture_output=True,text=True,errors='replace',timeout=timeout,creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0))
    if r.returncode:raise RuntimeError(r.stderr.strip() or 'PowerShell failed')
    return json.loads(r.stdout) if r.stdout.strip() else []
def collect_twin():
    t={'created':datetime.now().isoformat(),'computer':os.getenv('COMPUTERNAME'),'os':platform.platform(),'admin':admin(),'settings':{},'events':[],'drivers':[],'services':[],'disk':{},'memory':{},'errors':{}}
    for i,s in enumerate(SETTINGS):
        try:t['settings'][str(i)]=get_value(s)
        except Exception as e:t['errors']['registry_'+str(i)]=str(e)
    try:
        d=shutil.disk_usage(os.getenv('SystemDrive','C:')+'\\');t['disk']={'total':d.total,'free':d.free,'free_percent':round(d.free/d.total*100,2)}
    except Exception as e:t['errors']['disk']=str(e)
    q={'events':"Get-WinEvent -FilterHashtable @{LogName='System';Id=41,1001,6008,7,51,55;StartTime=(Get-Date).AddDays(-14)} -MaxEvents 100 -ErrorAction SilentlyContinue | Select-Object @{N='TimeCreated';E={$_.TimeCreated.ToString('s')}},Id,ProviderName,Message | ConvertTo-Json -Compress",'drivers':"Get-CimInstance Win32_PnPSignedDriver | Select-Object -First 150 DeviceName,DriverVersion,DriverDate | ConvertTo-Json -Compress",'services':"Get-Service | Where-Object {$_.Name -in @('WinDefend','EventLog','wuauserv','Winmgmt')} | Select-Object Name,Status | ConvertTo-Json -Compress"}
    for k,script in q.items():
        try:
            v=powershell_json(script);t[k]=v if isinstance(v,list) else ([v] if v else [])
        except Exception as e:t['errors'][k]=str(e)
    try:
        import psutil
        t['memory']={'percent':psutil.virtual_memory().percent}
    except ImportError:pass
    return t
OFFLINE_RECOVERY_CMD=r'''@echo off
setlocal EnableExtensions
color 0B
title BLACK NIGHT OFFLINE RESCUE
echo Black Night Offline Rescue - Run from WinRE Command Prompt
set /p DRIVE=Offline Windows drive letter: 
if not "%DRIVE:~1%"=="" goto end
echo(%DRIVE%|findstr /R /I "^[A-Z]$" >nul
if errorlevel 1 goto end
set "TARGET=%DRIVE%:\"
if not exist "%TARGET%Windows\System32\config\SYSTEM" goto end
:menu
cls
echo 1 List drivers
echo 2 List packages
echo 3 Driver removal DRY RUN
echo 4 Remove selected driver
echo 5 Remove selected update package
echo 6 Check image health
echo 7 Exit
set /p OPT=Option: 
if "%OPT%"=="1" dism /Image:%TARGET% /Get-Drivers /Format:Table
if "%OPT%"=="2" dism /Image:%TARGET% /Get-Packages /Format:Table
if "%OPT%"=="6" dism /Image:%TARGET% /Cleanup-Image /CheckHealth
if "%OPT%"=="7" goto end
if "%OPT%"=="3" goto driver
if "%OPT%"=="4" goto driver
if "%OPT%"=="5" goto package
pause
goto menu
:driver
set /p INF=Enter published driver name (oemNN.inf): 
echo(%INF%|findstr /R /I "^oem[0-9][0-9]*\.inf$" >nul
if errorlevel 1 goto menu
dism /Image:%TARGET% /Get-DriverInfo /Driver:%INF%
if "%OPT%"=="3" echo DRY RUN: Would remove %INF%. No changes made.
if "%OPT%"=="3" goto pausemenu
set /p CONFIRM=Type REMOVE to proceed (boot-critical drivers are dangerous): 
if not "%CONFIRM%"=="REMOVE" goto menu
dism /Image:%TARGET% /Remove-Driver /Driver:%INF%
goto pausemenu
:package
set /p PKG=Exact package identity: 
echo(%PKG%|findstr /R "^[A-Za-z0-9_.~\-][A-Za-z0-9_.~\-]*$" >nul
if errorlevel 1 goto menu
dism /Image:%TARGET% /Get-PackageInfo /PackageName:%PKG%
set /p CONFIRM=Type REMOVE to proceed: 
if not "%CONFIRM%"=="REMOVE" goto menu
dism /Image:%TARGET% /Remove-Package /PackageName:%PKG% /NoRestart
:pausemenu
pause
goto menu
:end
endlocal
'''
class App:
    def __init__(self,root):
        self.root=root;root.title('DominionDeck | Black Night Control Plane');root.geometry('1180x800');root.minsize(840,600)
        self.events=queue.Queue();self.busy=False;self.current=None;self.twin=None;self.staged={};self.last_plan=None
        self.status=tk.StringVar(value='Ready | '+('Administrator' if admin() else 'Standard'))
        self.build();root.after(100,self.poll)
    def build(self):
        ttk.Label(self.root,text='DOMINIONDECK  /  WINDOWS CONTROL PLANE',font=('Segoe UI',17,'bold'),padding=10).pack(anchor='w')
        self.tabs=ttk.Notebook(self.root);self.tabs.pack(fill='both',expand=True,padx=10)
        self.frames={}
        for name in ['PRE-FLIGHT CHECKLIST','DIGITAL TWIN + AI','BLACK NIGHT PROTOCOLS','OFFLINE RESCUE','CONTROL MATRIX','REPAIR LAB','CACHE VAULT','ROLLBACK / AUDIT']:
            f=ttk.Frame(self.tabs);self.tabs.add(f,text=name);self.frames[name]=f
        self.setup_preflight();self.setup_twin();self.setup_bn();self.setup_offline();self.setup_matrix();self.setup_repair();self.setup_cache();self.setup_audit()
        self.log=scrolledtext.ScrolledText(self.root,height=6,font=('Consolas',9));self.log.pack(fill='x',padx=10,pady=5)
        ttk.Label(self.root,textvariable=self.status).pack(fill='x',padx=10)
        self.root.after(1800,self.preflight)
    def add_text(self,frame):
        w=scrolledtext.ScrolledText(frame,wrap='word',font=('Consolas',10));w.pack(fill='both',expand=True,padx=10,pady=8);return w
    def emit(self,msg):self.events.put(('log',str(msg)))
    def poll(self):
        try:
            while True:
                kind,data=self.events.get_nowait()
                if kind=='log':self.log.insert('end',str(data)+'\n');self.log.see('end')
                elif kind=='done':self.busy=False;self.status.set(data)
                elif kind=='display':
                    widget,text=data;widget.delete('1.0','end');widget.insert('end',text)
        except queue.Empty:pass
        self.root.after(100,self.poll)
    def work(self,fn,label):
        if self.busy:self.emit('Busy: '+label);return
        self.busy=True;self.status.set(label)
        def run():
            try:fn();status='Finished: '+label
            except Exception as e:self.emit('ERROR: '+str(e));status='Failed: '+label
            self.events.put(('done',status))
        threading.Thread(target=run,daemon=True).start()
    def record(self,d):
        with JOURNAL.open('a',encoding='utf-8') as f:f.write(json.dumps({'time':datetime.now().isoformat(),**d},default=str)+'\n')
    def setup_preflight(self):
        f=self.frames['PRE-FLIGHT CHECKLIST'];ttk.Label(f,text='Automatic startup pre-flight | Read-only PASS / WARN / UNKNOWN',padding=8).pack(anchor='w')
        ttk.Button(f,text='Run Pre-flight',command=self.preflight).pack(anchor='w',padx=8)
        self.preflight_text=self.add_text(f)
    def preflight(self):
        # Runs on startup via the original root.after callback, without blocking the GUI.
        def job():
            t=collect_twin()
            lines=['BLACK NIGHT STARTUP PRE-FLIGHT',t['created'],'']
            d=t.get('disk',{}).get('free_percent')
            lines.append(('PASS' if d is not None and d>=15 else 'WARN' if d is not None else 'UNKNOWN')+' Disk free: '+str(d)+'%')
            for svc in t.get('services',[]):lines.append('SERVICE '+str(svc))
            try:
                disks=powershell_json('Get-PhysicalDisk | Select-Object FriendlyName,HealthStatus,OperationalStatus | ConvertTo-Json -Compress',timeout=20)
                disks=disks if isinstance(disks,list) else ([disks] if disks else [])
                if not disks:lines.append('UNKNOWN Disk health: no storage provider data')
                for disk in disks:
                    h=str(disk.get('HealthStatus','Unknown'))
                    lines.append(('PASS' if h.lower() in ('healthy','0') else 'WARN')+' Physical disk '+str(disk.get('FriendlyName'))+': '+h)
            except Exception as e:lines.append('UNKNOWN Physical disk health: '+str(e))
            try:
                fans=powershell_json('Get-CimInstance Win32_Fan | Select-Object Name,Status,DesiredSpeed | ConvertTo-Json -Compress',timeout=20)
                lines.append('UNKNOWN Actual fan RPM: '+str(fans)+' (DesiredSpeed is not measured RPM)')
            except Exception as e:lines.append('UNKNOWN Fan telemetry: '+str(e))
            try:
                import psutil
                lines.append(('PASS' if psutil.virtual_memory().percent<90 else 'WARN')+' Memory used: '+str(psutil.virtual_memory().percent)+'%')
                temps=psutil.sensors_temperatures() if hasattr(psutil,'sensors_temperatures') else {}
                if not temps:lines.append('UNKNOWN CPU/GPU temperature: no supported sensors')
                for name,items in (temps or {}).items():
                    for sensor in items:
                        c=getattr(sensor,'current',None)
                        if isinstance(c,(int,float)):
                            lines.append(('WARN' if c>90 else 'PASS')+' Temperature '+name+': '+str(c)+' C (advisory only)')
            except (ImportError,AttributeError) as e:lines.append('UNKNOWN CPU/GPU sensors: '+str(e))
            lines.append('Snapshot collection errors: '+json.dumps(t.get('errors',{})))
            lines.append('No automatic driver removal; unknown is not healthy.')
            report='\n'.join(lines)
            dest=HOME/('preflight_'+datetime.now().strftime('%Y%m%d_%H%M%S_%f')+'.txt')
            dest.write_text(report,encoding='utf-8')
            self.events.put(('display',(self.preflight_text,report)))
        self.work(job,'Startup pre-flight')
    def setup_twin(self):
        f=self.frames['DIGITAL TWIN + AI'];r=ttk.Frame(f);r.pack(fill='x')
        for label,fn in [('Capture Twin',self.capture),('Load Snapshot',self.load_twin),('Stage First Setting',self.stage),('Build Plan',self.plan),('Apply Plan',self.apply_plan),('Create Restore Point',self.restore_point)]:ttk.Button(r,text=label,command=fn).pack(side='left',padx=3)
        self.twintext=self.add_text(f)
    def capture(self):
        def job():
            t=collect_twin();self.twin=t
            p=SNAPSHOTS/('twin_'+datetime.now().strftime('%Y%m%d_%H%M%S_%f')+'.json');p.write_text(json.dumps(t,indent=2),encoding='utf-8')
            self.events.put(('display',(self.twintext,'Snapshot saved: '+str(p)+'\n'+json.dumps(t['errors'],indent=2))))
        self.work(job,'Capture Digital Twin')
    def load_twin(self):
        p=filedialog.askopenfilename(initialdir=SNAPSHOTS,filetypes=[('JSON','*.json')])
        if p:
            try:self.twin=json.loads(Path(p).read_text(encoding='utf-8'));self.twintext.insert('end','\nLoaded: '+p)
            except Exception as e:messagebox.showerror('Load failed',str(e))
    def stage(self):self.staged['0']=SETTINGS[0][5];self.twintext.insert('end','\nStaged: '+SETTINGS[0][1])
    def plan(self):
        if not self.twin:return
        self.last_plan={'changes':[{'index':int(k),'old':self.twin['settings'].get(k),'new':v} for k,v in self.staged.items()]}
        self.twintext.insert('end','\nPlan: '+json.dumps(self.last_plan))
    def apply_plan(self):
        if not self.last_plan:return
        if not messagebox.askyesno('Apply','Apply reviewed registry plan?'):return
        for c in self.last_plan['changes']:
            s=SETTINGS[c['index']];old=get_value(s)
            if old!=c['old']:messagebox.showerror('Drift','Baseline changed. Aborting.');return
            set_value(s,c['new']);self.record({'kind':'registry','index':c['index'],'old':old,'new':get_value(s)})
        self.staged.clear();self.last_plan=None
    def restore_point(self):
        if not messagebox.askyesno('Restore point','Request Windows System Restore checkpoint?'):return
        self.work(lambda:self.emit(subprocess.run(['powershell','-NoProfile','-Command','Checkpoint-Computer -Description "DominionDeck" -RestorePointType MODIFY_SETTINGS'],capture_output=True,text=True).stderr),'Create restore point')
    def setup_bn(self):
        f=self.frames['BLACK NIGHT PROTOCOLS'];ttk.Label(f,text='Crash checks and last-known-good baseline. No blind driver removal.',padding=10).pack(anchor='w')
        ttk.Button(f,text='Mark Healthy',command=self.capture).pack(anchor='w');self.bn_text=self.add_text(f)
    def setup_offline(self):
        f=self.frames['OFFLINE RESCUE'];ttk.Button(f,text='Export Independent WinRE CMD',command=self.export_rescue).pack(anchor='w',padx=8,pady=8)
        self.offline_text=self.add_text(f)
    def export_rescue(self):
        folder=filedialog.askdirectory()
        if folder:
            p=Path(folder)/'BLACK_NIGHT_OFFLINE_RESCUE.cmd';p.write_text(OFFLINE_RECOVERY_CMD,encoding='ascii',errors='replace');self.offline_text.insert('end','Exported: '+str(p))
    def setup_matrix(self):
        f=self.frames['CONTROL MATRIX'];self.matrix=tk.Listbox(f);self.matrix.pack(fill='both',expand=True)
        for s in SETTINGS:self.matrix.insert('end',s[0]+' | '+s[1])
        r=ttk.Frame(f);r.pack(fill='x')
        ttk.Button(r,text='Preview',command=self.preview_setting).pack(side='left');ttk.Button(r,text='Apply',command=self.apply_setting).pack(side='left')
    def preview_setting(self):
        if self.matrix.curselection():
            s=SETTINGS[self.matrix.curselection()[0]];messagebox.showinfo('Preview',str(s)+'\nCurrent: '+str(get_value(s)))
    def apply_setting(self):
        if not self.matrix.curselection():return
        i=self.matrix.curselection()[0];s=SETTINGS[i];old=get_value(s)
        if messagebox.askyesno('Apply','Set '+s[1]+' to '+str(s[5])+'?'):
            set_value(s,s[5]);self.record({'kind':'registry','index':i,'old':old,'new':get_value(s)})
    def setup_repair(self):
        f=self.frames['REPAIR LAB'];self.repairlist=tk.Listbox(f);self.repairlist.pack(fill='both',expand=True)
        for n,_,_ in REPAIRS:self.repairlist.insert('end',n)
        ttk.Button(f,text='Run Selected',command=self.run_repair).pack(anchor='w')
    def run_repair(self):
        if not self.repairlist.curselection():return
        n,c,_=REPAIRS[self.repairlist.curselection()[0]]
        if not messagebox.askyesno('Run',n+'\n'+' '.join(c)):return
        self.work(lambda:self.emit(subprocess.run([os.path.expandvars(x) for x in c],capture_output=True,text=True,timeout=900).stdout),n)
    def setup_cache(self):
        f=self.frames['CACHE VAULT'];self.cachelist=tk.Listbox(f,selectmode='extended');self.cachelist.pack(fill='both',expand=True)
        self.cache_paths=[]
        base=Path(os.getenv('LOCALAPPDATA',''))
        for p in [base/'Microsoft'/'Copilot',base/'Microsoft'/'Edge'/'User Data'/'Default'/'Code Cache']:
            if p.is_dir():self.cache_paths.append(p);self.cachelist.insert('end',str(p))
        ttk.Button(f,text='Backup and Clear Selected',command=self.clear_cache).pack(anchor='w')
    def clear_cache(self):
        ids=self.cachelist.curselection()
        if not ids or not messagebox.askyesno('Cache','Back up and clear selected caches?'):return
        def job():
            for i in ids:
                p=self.cache_paths[i];backup=HOME/'CacheBackups'/datetime.now().strftime('%Y%m%d_%H%M%S')/str(i)
                backup.parent.mkdir(parents=True,exist_ok=True);shutil.copytree(p,backup);shutil.rmtree(p)
                self.record({'kind':'cache','original':str(p),'backup':str(backup)})
        self.work(job,'Cache backup/clear')
    def setup_audit(self):
        f=self.frames['ROLLBACK / AUDIT'];ttk.Button(f,text='Refresh Audit',command=self.refresh_audit).pack(anchor='w')
        ttk.Button(f,text='Rollback Last Registry Change',command=self.rollback).pack(anchor='w');self.audit=self.add_text(f)
    def refresh_audit(self):self.audit.delete('1.0','end');self.audit.insert('end',JOURNAL.read_text(encoding='utf-8')[-30000:] if JOURNAL.exists() else 'No changes')
    def rollback(self):
        if not JOURNAL.exists():return
        rows=[json.loads(x) for x in JOURNAL.read_text(encoding='utf-8').splitlines() if x.strip()]
        for r in reversed(rows):
            if r.get('kind')=='registry' and isinstance(r.get('index'),int):
                if messagebox.askyesno('Rollback','Restore original '+SETTINGS[r['index']][1]+'?'):
                    restore_value(SETTINGS[r['index']],r['old']);self.record({'kind':'rollback','index':r['index']});self.refresh_audit()
                return
class PreflightApp(App):pass

# === CAUSAL CHRONO-ENGINE ===
# Seven transparent evidence-processing stages; no private model chain-of-thought exposed.
# All numeric stability deltas are uncalibrated scenario scores, NOT predictions of crashes.
import math
import collections
import re

CAUSAL_WEIGHTS_FILE=HOME/'causal_weights.json'

def chrono_weights():
    default={'driver_temporal_cluster':1.0,'crash_events':1.0,'disk_pressure':1.0,
             'memory_pressure':1.0,'registry_change':1.0,'recovery_gap':1.0,'feedback':{}}
    try:
        loaded=json.loads(CAUSAL_WEIGHTS_FILE.read_text(encoding='utf-8'))
        for k in default:
            if k=='feedback' and isinstance(loaded.get(k),dict):default[k]=loaded[k]
            elif isinstance(loaded.get(k),(float,int)) and .25<=loaded[k]<=3:default[k]=float(loaded[k])
    except (OSError,ValueError,TypeError):pass
    return default

def chrono_save_weights(weights):
    temp=CAUSAL_WEIGHTS_FILE.with_suffix('.tmp')
    temp.write_text(json.dumps(weights,indent=2),encoding='utf-8');temp.replace(CAUSAL_WEIGHTS_FILE)

def shannon_entropy(values):
    if not values:return 0.0
    counts=collections.Counter(str(v) for v in values);total=sum(counts.values())
    return round(-sum((n/total)*math.log2(n/total) for n in counts.values()),4)

def chrono_time(value):
    if not value:return None
    text=str(value)
    try:
        if text.startswith('/Date('):return datetime.fromtimestamp(int(re.search(r'/Date\((\d+)',text).group(1))/1000)
        return datetime.fromisoformat(text.replace('Z','+00:00')).replace(tzinfo=None)
    except (ValueError,AttributeError,OverflowError):return None

def snapshot_diff(a,b):
    result={'registry':[],'drivers':[],'services':[],'disk':{},'events':{},'warnings':[]}
    for k in sorted(set(a.get('settings',{}))|set(b.get('settings',{})),key=lambda x:int(x) if x.isdigit() else 9999):
        x=a.get('settings',{}).get(k);y=b.get('settings',{}).get(k)
        if x!=y:result['registry'].append({'setting':SETTINGS[int(k)][1] if k.isdigit() and int(k)<len(SETTINGS) else k,'before':x,'after':y})
    for field,keys in [('drivers',('DeviceName','DriverVersion')),('services',('Name','Status'))]:
        def indexed(t):
            return {str(d.get(keys[0])):str(d.get(keys[1])) for d in t.get(field,[]) if isinstance(d,dict)}
        x=indexed(a);y=indexed(b)
        result[field]=[{'name':k,'before':x.get(k),'after':y.get(k)} for k in sorted(set(x)|set(y)) if x.get(k)!=y.get(k)]
    for key in ('free_percent','total','free'):
        x=a.get('disk',{}).get(key);y=b.get('disk',{}).get(key)
        if x!=y:result['disk'][key]={'before':x,'after':y}
    for eventid in (41,1001,6008,7,51,55):
        def count(t):return sum(1 for e in t.get('events',[]) if isinstance(e,dict) and str(e.get('Id'))==str(eventid))
        result['events'][str(eventid)]={'before':count(a),'after':count(b)}
    if a.get('computer')!=b.get('computer'):result['warnings'].append('Snapshots belong to different computer identifiers.')
    if a.get('errors') or b.get('errors'):result['warnings'].append('At least one snapshot contains collection errors.')
    return result

class CausalChronoEngine:
    def __init__(self,weights):self.weights=weights
    def run(self,twin,scenario=None,restore_ready=False,rescue_ready=False):
        scenario=scenario or {};stages=[];findings=[]
        def finding(key,level,evidence,action):
            findings.append({'id':key,'severity':level,'evidence':evidence,'action':action,
                             'weight':self.weights.get(key,1.0)})
        # Stage 1: integrity, identity, sensor and privilege evidence.
        required=('created','computer','settings','events','drivers','disk')
        missing=[k for k in required if k not in twin]
        stages.append({'stage':1,'name':'Baseline State Anchor','evidence':{
            'created':twin.get('created'),'computer':twin.get('computer'),'os':twin.get('os'),
            'admin':twin.get('admin'),'missing_fields':missing,'collection_errors':twin.get('errors',{})},
            'conclusion':'Incomplete baseline' if missing or twin.get('errors') else 'Required baseline fields present; not a cryptographic attestation.'})
        # Stage 2: category entropy is descriptive diversity, not thermodynamic disorder.
        events=[e for e in twin.get('events',[]) if isinstance(e,dict)]
        drivers=[d for d in twin.get('drivers',[]) if isinstance(d,dict)]
        categories={'events':shannon_entropy([e.get('Id') for e in events]),
                    'driver_versions':shannon_entropy([d.get('DriverVersion') for d in drivers]),
                    'disk_headroom':shannon_entropy([int(twin.get('disk',{}).get('free_percent',0)//10)] if twin.get('disk',{}).get('free_percent') is not None else []),
                    'memory_pressure':shannon_entropy([int(twin.get('memory',{}).get('percent',0)//10)] if twin.get('memory',{}).get('percent') is not None else [])}
        stages.append({'stage':2,'name':'Telemetry & Entropy Extraction','evidence':categories,
                       'conclusion':'Shannon diversity of observed categories. Single-value categories have zero entropy and are not health scores.'})
        # Stage 3: temporal proximity is association, never causation.
        event_times=[(chrono_time(e.get('TimeCreated')),e.get('Id')) for e in events if str(e.get('Id')) in ('41','1001','6008','7','51','55')]
        driver_times=[(chrono_time(d.get('DriverDate')),d.get('DeviceName')) for d in drivers]
        clusters=[]
        for et,eid in event_times:
            if not et:continue
            nearby=[name for dt,name in driver_times if dt and 0<=(et-dt).total_seconds()<=7*86400]
            if nearby:clusters.append({'event_id':eid,'time':et.isoformat(),'driver_date_nearby':nearby[:5]})
        if clusters:finding('driver_temporal_cluster','REVIEW',f'{len(clusters)} event/driver-date proximities','Check actual installation history and crash dumps; driver release dates do not prove install dates.')
        crash_count=sum(1 for e in events if str(e.get('Id')) in ('41','1001','6008'))
        if crash_count:finding('crash_events','REVIEW',f'{crash_count} potential crash/restart-related log entries','Correlate event provider, message, stop code and dump. Event 41 alone is not proof of BSOD.')
        stages.append({'stage':3,'name':'Temporal Drift & Correlation','evidence':{'clusters':clusters[:20],'crash_event_count':crash_count},
                       'conclusion':'Date proximity only; no causal attribution.'})
        # Stage 4: scenario score is transparent, user-defined, and unvalidated.
        staged=scenario.get('settings',{})
        reclaimed=max(0,float(scenario.get('reclaim_gb',0) or 0))
        cache_clear=bool(scenario.get('cache_clear',False))
        driver_change=bool(scenario.get('driver_change',False))
        disk_free=twin.get('disk',{}).get('free_percent')
        disk_total=twin.get('disk',{}).get('total')
        reclaimed_pct=(reclaimed*1024**3/max(disk_total,1)*100) if isinstance(disk_total,(int,float)) and disk_total>0 else None
        score=0.0
        if disk_free is not None and disk_free<15:finding('disk_pressure','REVIEW',f'{disk_free}% free','Verify free space and backup before cleanup.')
        memory=twin.get('memory',{}).get('percent')
        if memory is not None and memory>90:finding('memory_pressure','REVIEW',f'{memory}% memory used','Inspect process memory and workload before tuning.')
        score+=min(5,reclaimed_pct or 0)*self.weights.get('disk_pressure',1)
        score-=len(staged)*1.5*self.weights.get('registry_change',1)
        score-=4.0 if driver_change else 0
        score-=1.0 if cache_clear else 0
        if driver_change and not restore_ready:score-=3
        if driver_change and not rescue_ready:score-=3
        score=round(max(-20,min(10,score)),2)
        stages.append({'stage':4,'name':'Counterfactual What-If Rollout','evidence':{
            'scenario':scenario,'estimated_reclaim_percent':reclaimed_pct,'delta_stability_heuristic':score},
            'conclusion':'Uncalibrated scenario index only, not a probability or prediction of uptime.'})
        # Stage 5: operator feedback adjusts rule importance, not truth of evidence.
        stages.append({'stage':5,'name':'Adaptive Confidence Weighting','evidence':{
            'weights':{k:v for k,v in self.weights.items() if k!='feedback'},'feedback_count':len(self.weights.get('feedback',{}))},
            'conclusion':'Feedback modifies rule priority, not scientific confidence.'})
        # Stage 6: blast radius and recoverability.
        impact={'registry_changes':len(staged),'driver_change':driver_change,'cache_clear':cache_clear,
                'restore_point_available':restore_ready,'rescue_kit_available':rescue_ready,
                'requires_reboot_possible':driver_change or bool(staged),
                'reversibility':'LOW' if driver_change else ('MEDIUM' if cache_clear else 'HIGH')}
        if driver_change and not (restore_ready and rescue_ready):finding('recovery_gap','HIGH','Driver change staged without both recovery protections','Create a restore point and export a rescue kit; do not automatically remove drivers.')
        stages.append({'stage':6,'name':'Blast Radius & Reversibility Audit','evidence':impact,
                       'conclusion':'Driver modifications are blocked from automated execution by this simulator.'})
        # Stage 7: concise evidence-linked decision summary, not hidden internal chain-of-thought.
        directives=['1. Inspect snapshot collection errors and missing sensors.',
                    '2. Compare event timestamps with verified installation dates, not driver release dates.',
                    '3. Export a recovery plan and ensure a restore point/rescue kit exist.',
                    '4. Test one reversible change at a time and verify actual Windows behavior.',
                    '5. Do not remove a driver or update solely from a heuristic score.']
        stages.append({'stage':7,'name':'Operator Synthesis & Actionable Directive',
                       'evidence':{'findings':findings,'directives':directives},
                       'conclusion':'Human-readable evidence summary. No autonomous destructive action.'})
        return {'generated':datetime.now().isoformat(),'stages':stages,'findings':findings,
                'scenario_delta_stability':score,'limitations':'Heuristic and correlation-based; not trained, validated or calibrated for crash prediction.'}

class CausalChronoApp(PreflightApp):
    def build(self):
        super().build()
        self.causal_tab=ttk.Frame(self.tabs)
        self.tabs.add(self.causal_tab,text='CAUSAL CHRONO-ENGINE')
        header=ttk.Frame(self.causal_tab,padding=8);header.pack(fill='x')
        ttk.Label(header,text='CHRONO-CAUSAL ENTROPY & COUNTERFACTUAL SIMULATOR',font=('Segoe UI',13,'bold')).pack(anchor='w')
        row=ttk.Frame(self.causal_tab,padding=6);row.pack(fill='x')
        for label,fn in [('Analyze Current Twin',self.causal_analyze),('Compare Snapshots',self.causal_compare),
                         ('Confirm Finding Accurate',lambda:self.causal_feedback(True)),('Flag False Alarm',lambda:self.causal_feedback(False))]:
            ttk.Button(row,text=label,command=fn).pack(side='left',padx=3)
        options=ttk.LabelFrame(self.causal_tab,text='Counterfactual sandbox: nothing here changes Windows',padding=8);options.pack(fill='x',padx=8)
        self.causal_cache=tk.BooleanVar(value=False);self.causal_driver=tk.BooleanVar(value=False)
        ttk.Checkbutton(options,text='Hypothetical cache clear',variable=self.causal_cache).pack(side='left',padx=6)
        ttk.Checkbutton(options,text='Hypothetical driver change',variable=self.causal_driver).pack(side='left',padx=6)
        ttk.Label(options,text='Reclaim GB:').pack(side='left')
        self.causal_reclaim=tk.StringVar(value='0');ttk.Entry(options,textvariable=self.causal_reclaim,width=8).pack(side='left',padx=5)
        ttk.Button(options,text='Run What-If',command=self.causal_analyze).pack(side='left',padx=6)
        self.causal_findings=tk.Listbox(self.causal_tab,height=5,exportselection=False);self.causal_findings.pack(fill='x',padx=10,pady=5)
        self.causal_text=scrolledtext.ScrolledText(self.causal_tab,font=('Consolas',9),wrap='word');self.causal_text.pack(fill='both',expand=True,padx=10,pady=6)
        self.causal_text.insert('end','Select a Digital Twin snapshot or capture one first.\nAll stability deltas are illustrative heuristic indices, not calibrated predictions.')
        self.causal_last=None
    def causal_display(self,obj):
        self.causal_text.delete('1.0','end');self.causal_text.insert('end',json.dumps(obj,indent=2,default=str))
    def causal_analyze(self):
        if not self.twin:messagebox.showwarning('No snapshot','Capture or load a Digital Twin snapshot first.');return
        try:
            reclaim=float(self.causal_reclaim.get())
            if not math.isfinite(reclaim) or reclaim<0 or reclaim>100000:raise ValueError('Reclaim GB must be between 0 and 100000')
        except ValueError as e:messagebox.showerror('Invalid scenario',str(e));return
        settings=dict(self.staged)
        scenario={'settings':settings,'reclaim_gb':reclaim,'cache_clear':self.causal_cache.get(),'driver_change':self.causal_driver.get()}
        # System restore readiness is not inferred from a button press; query available points.
        points=False
        try:
            found=powershell_json('Get-ComputerRestorePoint | Select-Object -First 1 SequenceNumber | ConvertTo-Json -Compress',timeout=15)
            points=bool(found)
        except Exception:pass
        rescue=False
        try:rescue=any(HOME.rglob('BLACK_NIGHT_OFFLINE_RESCUE.cmd'))
        except OSError:pass
        result=CausalChronoEngine(chrono_weights()).run(self.twin,scenario,points,rescue)
        self.causal_last=result
        self.causal_findings.delete(0,'end')
        for f in result['findings']:self.causal_findings.insert('end',f'{f["id"]} [{f["severity"]}] weight={f["weight"]:.2f}')
        self.causal_display(result)
        path=SNAPSHOTS/('chrono_report_'+datetime.now().strftime('%Y%m%d_%H%M%S_%f')+'.json')
        path.write_text(json.dumps(result,indent=2,default=str),encoding='utf-8')
        self.emit('Causal report exported: '+str(path))
    def causal_compare(self):
        a=filedialog.askopenfilename(title='Select first Digital Twin JSON',initialdir=SNAPSHOTS,filetypes=[('JSON','*.json')])
        if not a:return
        b=filedialog.askopenfilename(title='Select second Digital Twin JSON',initialdir=SNAPSHOTS,filetypes=[('JSON','*.json')])
        if not b:return
        try:
            x=json.loads(Path(a).read_text(encoding='utf-8'));y=json.loads(Path(b).read_text(encoding='utf-8'))
            if not isinstance(x.get('settings'),dict) or not isinstance(y.get('settings'),dict):raise ValueError('Files must be Digital Twin snapshots')
            diff=snapshot_diff(x,y);self.causal_display(diff)
            self.causal_findings.delete(0,'end')
            self.causal_findings.insert('end',f'{len(diff["registry"])} registry, {len(diff["drivers"])} driver, {len(diff["services"])} service differences')
        except Exception as e:messagebox.showerror('Comparison failed',str(e))
    def causal_feedback(self,accurate):
        ids=self.causal_findings.curselection()
        if not ids or not self.causal_last:return
        i=ids[0]
        if i>=len(self.causal_last['findings']):return
        f=self.causal_last['findings'][i];key=f['id'];weights=chrono_weights()
        before=weights.get(key,1.0);weights[key]=round(min(3.0,max(.25,before*(1.08 if accurate else .9))),4)
        hist=weights.setdefault('feedback',{}).setdefault(key,{'accurate':0,'false_alarm':0})
        hist['accurate' if accurate else 'false_alarm']+=1
        chrono_save_weights(weights)
        self.emit(f'Feedback saved: {key} weight {before:.2f} -> {weights[key]:.2f}')
        self.causal_findings.delete(i);self.causal_findings.insert(i,f'{key} [{f["severity"]}] weight={weights[key]:.2f}')


if __name__=='__main__':
    if not WIN:
        print('Windows 10/11 required.');sys.exit(1)
    ensure_admin()
    root=tk.Tk();CausalChronoApp(root);root.mainloop()
