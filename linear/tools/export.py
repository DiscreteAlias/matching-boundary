"""Check lean4export names, declarations and axioms. With a second argument
generate one deliberately ill-typed proof. Adapted from the MUB7 assay."""
import sys, json, contextlib, hashlib, gzip
from pathlib import Path
if not __debug__:
    raise SystemExit("Enable Python assertions")

def inspect(src, bad=None, target='Boundary.Board.linear_correction'):
    roots=Path(__file__).with_name('roots.txt').read_text().split()
    assert len(set(roots))==len(roots)==44
    names={0:''}
    seen=[]
    axioms=[]
    changes=0
    digest=hashlib.sha256()
    op=gzip.open if str(src).endswith('.gz') else open
    with op(src,'rb') as f,(open(bad,'xb') if bad else contextlib.nullcontext()) as o:
        for lineno,line in enumerate(f,1):
            digest.update(line)
            z=json.loads(line)
            if lineno==1:
                meta=z['meta']
                assert meta['lean']['version']=='4.37.0-rc2' and meta['format']['version']=='3.1.0'
            if 'in' in z:
                p=z.get('str',z.get('num'))
                prefix=names[p['pre']]
                names[z['in']]=(prefix+'.' if prefix else '')+str(p.get('str',p.get('i')))
            if 'axiom' in z:
                axioms.append(names[z['axiom']['name']])
            if 'thm' in z:
                t=z['thm']
                name=names[t['name']]
                if name in roots:
                    seen.append(name)
                if bad and name==target:
                    assert t['type']!=t['value']
                    t['value']=t['type']
                    changes+=1
                    line=(json.dumps(z,separators=(',',':'))+'\n').encode()
            if o: o.write(line)
    assert set(axioms)=={'propext','Classical.choice','Quot.sound'}
    assert sorted(roots)==sorted(seen)
    assert not set(names.values()) & {'sorryAx','Lean.ofReduceBool','Lean.ofReduceNat'}
    assert changes==int(bad is not None)
    return dict(sha256=digest.hexdigest(),metadata=meta,records=lineno,
                axioms=sorted(axioms),roots=seen)
if __name__=='__main__':
    print(json.dumps(inspect(*sys.argv[1:]),indent=2))
