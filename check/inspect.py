"""Audit saved evidence without running any compiler or kernel."""
from pathlib import Path
import json, hashlib,gzip
from tempfile import TemporaryDirectory
from export import inspect
if not __debug__: raise SystemExit('Enable Python assertions')
a=Path('audit')
def read(name): return json.loads((a/(name+'.json')).read_text())
roots=Path('check/roots.txt').read_text().split()
for name,cmd in [('axioms','#print axioms '),('statements','#check ')]:
    assert Path('check/'+name+'.lean').read_text().splitlines()==['import Boundary']+[cmd+r for r in roots]
ax=(a/'axioms.txt').read_text().splitlines()
assert [s.split("'")[1] for s in ax]==roots
assert all(set(s.split('[')[-1].rstrip(']').split(', '))<=set(['Classical.choice','propext','Quot.sound']) for s in ax)
assert [s.split()[0] for s in (a/'statements.txt').read_text().splitlines() if s.startswith('Boundary.')] == roots
with TemporaryDirectory() as tmp:
    mut=Path(tmp)/'invalid.ndjson'
    evidence=inspect('exports/sharp.ndjson.gz',mut)
    assert evidence==read('export')
    with mut.open('rb') as f: bad=hashlib.file_digest(f,'sha256').hexdigest()
assert evidence['sha256']!=bad
tools=read('instruments')
for name in ['valid','rebuilt','negative']:
    data=read(name)
    fail=name=='negative'
    assert data['sha256']==(bad if fail else evidence['sha256'])
    assert [x['command'][0] for x in data['runs']]==list(tools['binaries'])
    for record in data['runs']:
        assert (record['status']!=0)==fail
        assert record['binary_sha256']==tools['binaries'][record['command'][0]]
for name in ['leanchecker','leanchecker-paranoid']:
    msg=(a/(name+'-explicit.txt')).read_text()
    assert 'sharp_constant' in msg and 'mismatch' in msg
print('Saved evidence checked. 35 roots, axiom reports, unmodified and damaged digests, two positive runs and one negative run per binary.')
print('No proof checker ran in this step.')
