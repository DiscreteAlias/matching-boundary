"""Use the supplied stream checks and local checker driver. All writes are local."""
import sys, subprocess as sp, json, shutil, os, lzma
from pathlib import Path
from inspect_stream import require, digest, inspect, reject
key=sys.argv[1]
out=Path(sys.argv[2])
out.mkdir(exist_ok=True,parents=True)
roots=Path('tools/'+key+'.roots').read_text().split()
pins=json.loads(Path('tools/pins.json').read_text())['binaries']
for name,sha in pins.items():require(digest(shutil.which(name))==sha,name)
def put(s,data): (out/(key+s)).write_text(json.dumps(data,indent=2)+'\n')
valid=out/(key+'.ndjson')
bad=out/(key+'-invalid.ndjson')
if '--reuse' in sys.argv:
    with lzma.open('exports/'+key+'.ndjson.xz','rb') as a,valid.open('xb') as b: shutil.copyfileobj(a,b)
else:
    test=out/(key+'Report.lean')
    test.write_text('import '+key+'\n' + ''.join('#check '+t+'\n#print axioms '+t+'\n' for t in roots))
    with (out/(key+'-types.txt')).open('xb') as f: sp.run(['lean',test],check=True,stdout=f)
    with valid.open('xb') as f: sp.run(['leanexport',key,'--',*roots],check=True,stdout=f)
print('Inspect',valid.stat().st_size,flush=True)
record=inspect(valid,roots,bad,roots[0])
put('-export.json',record)
hist=Path('audit/'+key+'-export.json')
if hist.exists():require(json.loads(hist.read_text())==record,'source export differs')
print('PASS',key,record['sha256'],flush=True)
if '--compare' in sys.argv:sys.exit()
log=out/(key+'-valid.json')
sp.run([sys.executable,'-B','tools/replay.py',valid,log],check=True)
rr=json.loads(log.read_text())['runs']
require({x['command'][0]:x['binary_sha256'] for x in rr}==pins and len(rr)==6 and all(x['status']==0 for x in rr),'invalid replay')
expected=digest(bad)
rr=[]
for name,flags in [('leanchecker',['--from-export']),('leanchecker-paranoid',['--from-export']),('con-leche',[]),('con-ron',[])]:
    print('Corrupt proof control',name,flush=True)
    require(digest(shutil.which(name))==pins[name],'Checker changed '+name)
    p=sp.run([name,*flags,str(bad)],stdout=sp.PIPE,stderr=sp.STDOUT,text=True,timeout=1200)
    line=reject(name,p.returncode,p.stdout,roots[0])
    rr.append(dict(name=name,status=p.returncode,diagnostic=line))
require(digest(bad)==expected,'Mutated file changed')
put('-negative.json',dict(target=roots[0],sha256=expected,runs=rr))
print('PASS four named type errors at',roots[0])
