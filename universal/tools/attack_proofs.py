"""Attack each obligation separately, under its own name, using the complete stream."""
from pathlib import Path as P
import json, sys, subprocess as sp, shutil
from inspect_stream import digest, require, inspect, reject
def main():
    src=P(sys.argv[1])
    dest=P(sys.argv[2])
    dest.mkdir(exist_ok=True,parents=True)
    roots=P('tools/FullPeriod.roots').read_text().split()
    record=json.loads(P('audit/FullPeriod-export.json').read_text())
    checker='con-ron'
    sha=json.loads(P('tools/pins.json').read_text())['binaries'][checker]
    require(digest(src)==record['sha256'],'wrong FullPeriod export')
    for th in ('universal_exclusion','universal_attainment','localLower','localWitness'):
        target='Universal.'+th
        bad=dest/(th+'-invalid.ndjson')
        require(inspect(src,roots,bad,target)==record,'unexpected source record')
        h=digest(bad)
        require(digest(shutil.which(checker))==sha,'checker pin')
        print('Testing',target,flush=True)
        p=sp.run([checker,str(bad)],stdout=sp.PIPE,stderr=sp.STDOUT,text=True,timeout=1800)
        diagnostic=reject(checker,p.returncode,p.stdout,target)
        require(digest(bad)==h and digest(shutil.which(checker))==sha,'test inputs changed')
        row=dict(original=record['sha256'],target=target,mutation='replace theorem proof with its type',
                 sha256=h,name=checker,binary_sha256=sha,status=p.returncode,diagnostic=diagnostic)
        (dest/(th+'-attack.json')).write_text(json.dumps(row,indent=2)+'\n')
        print('PASS',diagnostic,flush=True)
        bad.unlink()
    require(digest(src)==record['sha256'],'source changed')
if __name__=='__main__':main()
