"""Validate exported roots and prove that the checkers notice an ill-typed proof.
Only a disposable second copy of the NDJSON file is changed.
"""
from pathlib import Path
import argparse, json, os, re, subprocess, hashlib, time
ROOT=Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--name',default='checked')
p.add_argument('--positive-log',type=Path,required=True)
p.add_argument('--log',type=Path,required=True)
p.add_argument('--timeout',type=int,default=600)
p.add_argument('--inspect-only',action='store_true')
args=p.parse_args()
if not re.fullmatch('[a-zA-Z0-9_-]+',args.name): raise ValueError('Bad label')
work=ROOT/'.build'/('proof-'+args.name)
orig=work/'results.ndjson'
bad=work/'NEGATIVE-CONTROL-ONLY.ndjson'
def digest(f):
    with f.open('rb') as fp:return hashlib.file_digest(fp,'sha256').hexdigest()
log=args.positive_log.read_text(encoding='utf8')
expected=set(re.search(r'^Explicit targets \(\d+\): (.*)$',log,re.M).group(1).split())
args.log.write_text('',encoding='utf8')
def say(s):
    print(s,flush=True)
    with args.log.open('a',encoding='utf8') as f:f.write(s.rstrip()+'\n')
hash0=digest(orig)
if hash0 not in log or not expected: raise RuntimeError('Wrong log or export')
names={0:''}
axioms=set()
found=set()
mutations=0
target='Nathanson19.seven_classification'
with orig.open('rb') as f, bad.open('wb') as out:
    for row in f:
        if row.startswith((b'{"in":',b'{"thm":',b'{"axiom":')):
            val=json.loads(row)
            if 'in' in val:
                s=val.get('str') or val.get('num')
                if s is None: raise ValueError(row[:110])
                prefix=names[s['pre']]
                names[val['in']]=prefix+('.' if prefix else '')+str(s['str'] if 'str' in s else s.get('num'))
            elif 'axiom' in val:
                axioms.add(names[val['axiom']['name']])
            elif 'thm' in val:
                d=val['thm']
                name=names[d['name']]
                if name in expected:
                    if name in found: raise ValueError('Duplicate declaration '+name)
                    found.add(name)
                if name==target:
                    if d['value']==d['type']:raise ValueError('Already corrupted')
                    d['value']=d['type']
                    row=json.dumps(val,separators=(',',':')).encode()+b'\n'
                    mutations+=1
        out.write(row)
if mutations!=1 or found!=expected:raise ValueError((expected-found,mutations))
if not {'propext','Classical.choice','Quot.sound'}>=axioms:raise ValueError(axioms)
say(f"PASS all {len(found)} requested theorems exist exactly once in the original export.")
say('Axiom declarations in closure: '+', '.join(sorted(axioms)))
say('Unchanged positive export SHA256 '+hash0)
say('Control: only the proof of '+target+' replaced by its type (not a proof) in the second copy.')
if args.inspect_only:raise SystemExit(0)
tc=(ROOT/'lean/lean-toolchain').read_text().strip().replace('/','--').replace(':','---')
binpath=Path(os.getenv('N19_BIN',Path.home()/'.elan/toolchains'/tc/'bin'))
cfg=work/'control-config.json'
nv=json.loads((work/'nanoda.json').read_text(encoding='utf8'))
nv['export_file_path']=str(bad)
cfg.write_text(json.dumps(nv),encoding='utf8')
commands={'leanchecker':['--from-export',bad],'nanoda_bin':[cfg],'lean4lean':['--import',bad],
          'leanchecker-paranoid':['--from-export',bad],'con-ron':[bad],'con-leche':[bad]}
env=dict(os.environ,LEAN_NUM_THREADS='2',RAYON_NUM_THREADS='2',OMP_NUM_THREADS='1')
for name,par in commands.items():
    if not re.search('PASS '+re.escape(name)+' after',log): raise ValueError('No positive run of '+name)
    exe=binpath/(name+('.exe' if os.name=='nt' else ''))
    t=time.monotonic()
    r=subprocess.run([str(exe),*map(str,par)],env=env,cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                     timeout=args.timeout,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name=='nt' else 0)
    buf=r.stdout.decode('utf8',errors='replace')
    (work/(name+'-rejection.txt')).write_text(buf,encoding='utf8')
    msg=buf.replace(str(ROOT),'.').replace('\r',' ').replace('\n',' ')
    good = ("assertion failed: self.def_eq(u, v)" in msg if name=="nanoda_bin" else
            "type mismatch" in msg and target in msg)
    if not r.returncode or not good:
        raise ValueError((name,r.returncode,msg[:400]))
    say(f"PASS negative control rejected by {name}, exit {r.returncode}, {time.monotonic()-t:.2f} s")
    key = "assertion failed: self.def_eq(u, v)" if name=="nanoda_bin" else "type mismatch"
    where = msg.find(key)
    say(msg[max(where-56,0):where+170].strip())
if digest(orig)!=hash0:raise RuntimeError('Positive export changed')
say('PASS original export unchanged.')
