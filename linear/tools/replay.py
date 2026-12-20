"""Replay a locally generated Lean export. Run inside your own isolated environment."""
if not __debug__:
    raise SystemExit("Run with Python assertions enabled")
from pathlib import Path
import os, tempfile
os.environ['LEAN_ABORT_ON_PANIC']='1'
import sys, subprocess, json, hashlib, shutil, time
file = Path(sys.argv[1]).resolve(strict=True)
log = Path(sys.argv[2])
commands = [
 ["leanchecker","--silent","--from-export"],
 ["leanchecker-paranoid","--silent","--from-export"],
 ["lean4lean","--import"], ["nanoda_bin"], ["con-leche"], ["con-ron"]]
def digest(p):
 with open(p,"rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
d={"export":file.name,"sha256":digest(file),"runs":[]}
for cmd in commands:
 t=time.monotonic()
 print("start",cmd[0],flush=True)
 with tempfile.TemporaryDirectory() as td:
  target=file
  if cmd[0]=='nanoda_bin':
   target=Path(td)/"nanoda.json"
   cfg=dict(use_stdin=False, export_file_path=str(file),
            permitted_axioms=["propext","Classical.choice","Quot.sound"],
            unpermitted_axiom_hard_error=True, num_threads=3, nat_extension=True, string_extension=True)
   target.write_text(json.dumps(cfg))
   d['nanoda_config']=dict(cfg,export_file_path=file.name)
  p=subprocess.run(cmd+[str(target)],capture_output=True,text=True,timeout=1800)
 r=dict(command=cmd+[target.name],binary_sha256=digest(shutil.which(cmd[0])),seconds=round(time.monotonic()-t,2),
        status=p.returncode,stdout=p.stdout.replace(str(file),file.name)[-2500:],stderr=p.stderr.replace(str(file),file.name)[-2500:])
 d["runs"].append(r)
 log.write_text(json.dumps(d,indent=2)+"\n")
 print(cmd[0],p.returncode, r["seconds"],(p.stderr or p.stdout)[-175:],flush=True)
assert digest(file)==d['sha256']
if sys.argv[3:]==["--expect-rejection"]:
 assert file.name=="invalid.ndjson" and all(r['status']!=0 for r in d['runs'])
else:
 assert not sys.argv[3:] and all(r['status']==0 for r in d['runs'])
