"""Export named results with their proof dependencies, then check the NDJSON.
Run from the project root after a clean build. No network operations.
All intermediate files remain in the project's .build directory.
"""
import argparse, hashlib, json, os, re, subprocess, sys, time
from pathlib import Path
root=Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--objects',type=Path,required=True)
p.add_argument('--name',default="checked")
p.add_argument('--reuse',action="store_true")
p.add_argument('--only',nargs='+',choices=['leanchecker','leanchecker-paranoid','lean4lean','nanoda_bin','con-ron','con-leche'])
p.add_argument('--timeout',type=int,default=2400)
p.add_argument('--log',type=Path,required=True)
a=p.parse_args()
if not re.fullmatch(r'[A-Za-z0-9_-]+',a.name):sys.exit('bad label')
if not a.objects.resolve().is_relative_to(root):sys.exit('Project-local objects required')
out=root/'.build'/('proof-'+a.name)
out.mkdir(exist_ok=True,parents=True)
data=out/'results.ndjson'
toolchain=(root/'lean/lean-toolchain').read_text().strip().replace('/','--').replace(':','---')
binpath=Path(os.environ.get('N19_BIN',Path.home()/'.elan/toolchains'/toolchain/'bin'))
env=dict(os.environ, LEAN_NUM_THREADS='2', LEAN_ABORT_ON_PANIC='1', RAYON_NUM_THREADS='2', OMP_NUM_THREADS='1')
libs=[a.objects.resolve()]
prj=Path(os.environ.get('N19_PROJECT',root/'lean'))
for pkg in json.loads((root/'lean/lake-manifest.json').read_text(encoding='utf8'))['packages']:
    d=prj/'.lake/packages'/pkg['name']/'.lake/build/lib/lean'
    if d.is_dir(): libs.append(d.resolve())
env['LEAN_PATH']=os.pathsep.join(map(str,libs))
def exe(name):
    f=binpath/(name+('.exe' if os.name=='nt' else ''))
    if not f.is_file(): raise FileNotFoundError(name)
    return str(f)
def sha(f):
    with f.open('rb') as b: return hashlib.file_digest(b,'sha256').hexdigest()
kw=dict(env=env,timeout=a.timeout,cwd=root,
        creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name=='nt' else 0)
a.log.parent.mkdir(parents=True,exist_ok=True)
a.log.write_text('',encoding='utf8')
def emit(s):
    print(s,flush=True)
    with a.log.open('a',encoding='utf8') as b:b.write(s.rstrip()+'\n')
modules=['MainAudit','Audit','Examples']
goals=[n for f in sorted((root/'lean').glob('*.lean')) for n in
       re.findall(r'^#print axioms (\S+)',f.read_text(encoding='utf8'),re.M)]
if len(goals)!=84 or len(set(goals))!=84: raise RuntimeError('Unexpected export list')
for mod in modules:
    f=a.objects/(mod+'.olean')
    if not f.is_file(): raise FileNotFoundError(mod)
emit("Export roots: "+' '.join(modules))
emit("Explicit targets ("+str(len(goals))+"): "+' '.join(goals))
emit("Allowed axioms in project and NanoDa: propext, Classical.choice, Quot.sound.")
if not a.reuse:
    t=time.monotonic()
    with data.open('wb') as b:
        r=subprocess.run([exe('leanexport'),*modules,'--',*goals],stdout=b,stderr=subprocess.PIPE,**kw)
    if r.returncode or r.stderr: raise RuntimeError((r.returncode,r.stderr[:1200]))
    emit(f"PASS leanexport after {time.monotonic()-t:.2f} s")
with data.open('rb') as b:
    head=json.loads(b.readline())
    if head['meta']['lean']['githash']!='611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9': raise ValueError(head)
emit(f"Export format {head['meta']['format']['version']}. {data.stat().st_size} bytes. SHA256 {sha(data)}")
config=out/'nanoda.json'
config.write_text(json.dumps({'use_stdin':False,'export_file_path':str(data),
    'permitted_axioms':['propext','Classical.choice','Quot.sound'],
    'unpermitted_axiom_hard_error':True,'num_threads':2,'nat_extension':True,'string_extension':True}),encoding='utf8')
commands={'leanchecker':['--from-export',data],'nanoda_bin':[config],'lean4lean':['--import',data],
          'leanchecker-paranoid':['--from-export',data],'con-ron':[data],'con-leche':[data]}
fail=[]
for name in a.only or commands:
    t=time.monotonic()
    emit(f'Checking {name}')
    try:
        r=subprocess.run([exe(name),*map(str,commands[name])],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,**kw)
        s=r.stdout.decode('utf-8',errors='replace')
        (out/(name+'.txt')).write_text(s,encoding='utf8')
        safe=s.replace(str(root),'.').replace(str(root).replace('\\','/'),'.')
        emit((safe[:680]+(' ... '+safe[-410:] if len(safe)>680 else '')).rstrip())
        if r.returncode!=0 or re.search(r'(?i)(?:rejects the solution|panicked at|^error:|^fatal error:|found a problem)',s,re.M):
            raise RuntimeError(f'Exit {r.returncode}')
    except (FileNotFoundError,RuntimeError,subprocess.TimeoutExpired) as ex:
        fail.append(name)
        emit(f'INCOMPLETE {name} after {time.monotonic()-t:.2f} s ({type(ex).__name__})')
    else: emit(f'PASS {name} after {time.monotonic()-t:.2f} s')
if fail: sys.exit('Incomplete checks: '+', '.join(fail))
emit('PASS all requested checkers on the named export.')
