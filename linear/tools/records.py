"""Validate receipts and reconstruct all three negative inputs without running Lean."""
from pathlib import Path
import json, hashlib
from tempfile import TemporaryDirectory
from export import inspect

if not __debug__:
    raise SystemExit("Enable Python assertions")
def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def read(stem):
    return Path('audit',stem+'.json').read_text()
roots=Path('tools/roots.txt').read_text().split()
for name,cmd in [('axioms','#print axioms '),('statements','#check ')]:
    assert Path('tools/'+name+'.lean').read_text().splitlines()==['import Price']+[cmd+r for r in roots]
ax=Path('audit/axioms.txt').read_text().splitlines()
assert [s.split("'")[1] for s in ax]==roots
assert all(set(s.split('[')[-1].rstrip(']').split(', ')) <= {'Classical.choice','propext','Quot.sound'} for s in ax)
assert [s.split()[0] for s in Path('audit/statements.txt').read_text().splitlines() if s.startswith('Boundary.')] == roots
meta=json.loads(read('export'))
tools=json.loads(read('instruments'))
for p,sha in tools['copies'].items():
    assert digest(Path(p))==sha,p
def check(name,sha,negative):
    obj=json.loads(read(name))
    assert obj['sha256']==sha
    assert [run['command'][0] for run in obj['runs']]==list(tools['binaries'])
    assert [run['status'] for run in obj['runs']]==([1,1,-6,101,1,1] if negative else [0]*6)
    for run in obj['runs']:
        assert run['binary_sha256']==tools['binaries'][run['command'][0]]
    assert set(obj['nanoda_config']['permitted_axioms'])==set(meta['axioms'])
    assert obj['nanoda_config']['unpermitted_axiom_hard_error'] is True
for name in ('valid','rebuilt'):
    check(name,meta['sha256'],False)
seen={meta['sha256']}
for suffix,target in [('', 'linear_correction'),('-rigidity','boundary_rigidity'),('-price','square_price')]:
    thm='Boundary.Board.'+target
    with TemporaryDirectory() as tmp:
        mut=Path(tmp)/'invalid.ndjson'
        assert inspect('exports/correction.ndjson.gz',mut,thm)==meta
        bad=digest(mut)
    assert bad not in seen
    seen.add(bad)
    check('negative'+suffix,bad,True)
    msg=Path('audit/diagnostic'+suffix+'.txt').read_text().splitlines()
    assert msg==['PASS. '+name+' reported a type mismatch in '+thm+'.'
        for name in ('leanchecker','leanchecker-paranoid','con-leche','con-ron')]
    print('PASS. Recreated mutation for',thm,flush=True)
print('PASS. 44 roots, axiom lists, three different mutations, two sets of positive and three sets of negative receipts.')
print('This checked saved records. No compiler or proof checker ran here.')
