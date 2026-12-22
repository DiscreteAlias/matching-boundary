from pathlib import Path
import graphlib,re,shutil,sys
target=Path(sys.argv[1])
target.mkdir(exist_ok=True,parents=True)
mods={}
for path in sorted(Path('upstream/proof').glob('*.lean')):
    name='TwoPeriod' if path.stem=='Period' else path.stem
    s=path.read_text().replace('public import Period\n','public import TwoPeriod\n')
    (target/(name+'.lean')).write_text(s)
    mods[name]=[m for m in re.findall(r'^public import (\w+)$',s,re.M) if m not in ('Mathlib','Init')]
for path in sorted(Path('proof').glob('*.lean')):
    assert path.stem not in mods
    shutil.copyfile(path,target/path.name)
    mods[path.stem]=[m for m in re.findall(r'^public import (\w+)$',path.read_text(),re.M) if m not in ('Mathlib','Init')]
order=list(graphlib.TopologicalSorter(mods).static_order())
assert set(order)==set(mods)
print(' '.join(order))
