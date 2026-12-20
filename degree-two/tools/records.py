"""Audit metadata, integrity and receipt consistency. Does not run a proof checker."""
from pathlib import Path
import hashlib
import json
import shutil
import sys
import tomllib
import re
from export import inspect

def file_hash(file):
    with open(file,'rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def record(name):
    return json.loads(Path('audit',name+'.json').read_text())

instruments=record('instruments')
pins=instruments['binaries']
assert list(pins)==['leanchecker','leanchecker-paranoid','lean4lean','nanoda_bin','con-leche','con-ron']
if sys.argv[1:]==['--binaries']:
    for name,sha in pins.items():
        binary=shutil.which(name)
        if not binary or file_hash(binary)!=sha:
            sys.exit('Missing or unpinned checker '+name)
    print('PASS. Six binary hashes match.')
    sys.exit(0)

assert not sys.argv[1:]
for f,s in instruments['copies'].items():
    assert file_hash(f)==s,f
mods=Path('tools/modules.txt').read_text().split()
lake=tomllib.loads(Path('lakefile.toml').read_text())
assert mods==lake['lean_lib'][0]['roots']==lake['lean_lib'][0]['globs']
assert len(mods)==len(set(mods))==37
assert set(mods)=={q.stem for q in Path('proof').glob('*.lean')}
for f in Path('proof').glob('*.lean'):
    assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b',f.read_text()),f
assert Path('lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc2'
meta=inspect('exports/degree-two.ndjson.gz')
assert meta==record('export')
roots=Path('tools/roots.txt').read_text().splitlines()
assert Path('tools/axioms.lean').read_text().splitlines()==['import Strict']+['#print axioms '+r for r in roots]
assert Path('tools/statements.lean').read_text().splitlines()==['import Strict']+['#check '+r for r in roots]
assert Path('audit/axioms.txt').read_text().splitlines()==[
    "'"+r+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for r in roots]
assert [line.split()[0] for line in Path('audit/statements.txt').read_text().splitlines()
        if line.startswith('Two.')]==roots
for name in ('valid','rebuilt'):
    a=record(name)
    assert a['sha256']==meta['sha256']
    assert [r['command'][0] for r in a['runs']]==list(pins)
    assert a['nanoda_config']['unpermitted_axiom_hard_error'] is True
    assert sorted(a['nanoda_config']['permitted_axioms'])==meta['axioms']
    for r in a['runs']:
        assert r['binary_sha256']==pins[r['command'][0]] and r['status']==0
bad=set()
for suffix,target in [('', 'Two.graph_formula'),('-clock','Two.graphClock'),
                      ('-bridge','Two.interpretation'),('-strict','Two.strictThreshold')]:
    c='negative'+suffix
    t=record(c)
    assert t['target']==target and t['sha256']!=meta['sha256'] and len(t['sha256'])==64
    bad.add(t['sha256'])
    assert Path('audit',c+'.txt').read_text().splitlines()==[
        f'PASS. {x} reported a type mismatch in {target}.' for x in
        ('leanchecker','leanchecker-paranoid','con-leche','con-ron')]
assert len(bad)==4
print('PASS. 37 modules, 27 roots, three axioms, two six-checker receipts and four mutation records.')
print('This checks records only. Use make replay or make cached to check the proofs.')
