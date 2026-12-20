"""Use a local Lake checkout with the same dependencies. No downloads."""
from pathlib import Path
import json,os,sys
root=Path(__file__).resolve().parents[1]
os.chdir(root)
other=Path(sys.argv[1]).resolve()
def pins(p):
    data=json.loads((p/'lake-manifest.json').read_text())
    return {d['name']:(d['url'],d['rev']) for d in data['packages']}
p=pins(root)
if p!=pins(other) or (root/'lean-toolchain').read_bytes()!=(other/'lean-toolchain').read_bytes():
    sys.exit('Toolchain or package revisions differ')
paths=[other/'.lake/packages'/name/'.lake/build/lib/lean' for name in reversed(p)]
if not (paths[-1]/"Mathlib").is_dir():
    sys.exit("Incomplete dependency cache. Use the normal Mathlib build.")
print('Matched',len(p),'package pins. Checking the cached objects by rebuilding the project.',flush=True)
os.environ['LEAN_PATH']=os.pathsep.join(map(str,paths))
os.execvp('bash',['bash','tools/run.sh','source'])
