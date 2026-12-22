"""Check the declaration set of an export and optionally replace one proof.
Adapted from the degree-three project's tools/export.py.
"""
import contextlib, gzip, hashlib, json
from pathlib import Path
AXIOMS = {'propext','Classical.choice','Quot.sound'}
BLOCK = {'sorryAx','Lean.ofReduceBool','Lean.ofReduceNat'}
COMMIT='97c12b4b3a30da846df0acb6ea9bedffa21428ea'
VERSION='4.37.0-rc2'

def require(test, why):
    if not test: raise ValueError(why)

def digest(file):
    with open(file,'rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()

def inspect(file,roots,bad=None,target=None):
    require(bool(roots) and len(roots)==len(set(roots)), 'Empty or repeated roots')
    require((target is None and bad is None) or (bad is not None and target in roots),
            'Wrong mutation target')
    seen, axioms, names = [], [], {0:''}
    changed=0
    h=hashlib.sha256()
    op=gzip.open if str(file).endswith('.gz') else open
    with op(file,'rb') as f,(open(bad,'xb') if bad else contextlib.nullcontext()) as out:
        for i,line in enumerate(f,1):
            h.update(line)
            z=json.loads(line)
            if i==1:
                m=z['meta']
                require(m['lean']['githash']==COMMIT and m['lean']['version']==VERSION and
                        m['format']['version']=='3.1.0','Wrong compiler or export format')
            if 'in' in z:
                a=z.get('str',z.get('num'))
                prefix=names[a['pre']]
                name=(prefix+'.' if prefix else '')+str(a.get('str',a.get('i')))
                require(name not in BLOCK,'Forbidden dependency '+name)
                names[z['in']]=name
            if 'axiom' in z:
                axioms.append(names[z['axiom']['name']])
            if 'thm' in z:
                t=z['thm']
                name=names[t['name']]
                if name in roots:seen.append(name)
                if name==target:
                    require(t['type']!=t['value'],'Already corrupted value')
                    t['value']=t['type']
                    changed+=1
                    line=(json.dumps(z,separators=(',',':'))+'\n').encode()
            if out:out.write(line)
    require(sorted(seen)==sorted(roots),'Wrong root declarations')
    require(set(axioms)<=AXIOMS,'Unexpected axiom '+str(set(axioms)-AXIOMS))
    require(changed==int(bad is not None),'Expected exactly one mutation')
    return dict(sha256=h.hexdigest(),metadata=m,records=i,axioms=sorted(axioms),roots=seen)

def reject(name,returncode,output,target):
    matches=[s for s in output.splitlines() if 'type mismatch' in s and target in s]
    require(returncode==1 and matches,
            f'{name} did not report the expected named type error. Status {returncode}\n{output[-1200:]}')
    return matches[0].strip()
