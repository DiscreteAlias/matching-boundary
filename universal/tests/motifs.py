"""Enumerate all possible nonempty selected supports through weighted order 7.
The rows contain both possible defects. A selected leaf must be a defect.
We permit any degrees at least two, enlarging the inventory for small d.
"""
from itertools import combinations,product
from collections import Counter
from math import prod,comb
if not __debug__:raise RuntimeError('Run with Python assertions enabled')

def inventory():
    counts=Counter()
    for e in range(1,8):
        # Each column costs >=2 edges. Each row costs >=2 units including its leaf charge.
        for nr in range(1,4):
            for nc in range(1,1+e//2):
                for E in combinations(product(range(nr),range(nc)),e):
                    A=[{j for i,j in E if i==u} for u in range(nr)]
                    B=[{i for i,j in E if j==v} for v in range(nc)]
                    leaves=sum(len(a)==1 for a in A)
                    if not all(A) or any(len(b)<2 for b in B) or leaves>2 or e+leaves>7:continue
                    # Iterate component closure without relying on an isomorphism package.
                    hit={0}
                    while True:
                        new=set().union(*(B[v] for i in hit for v in A[i]))
                        if hit==new:break
                        hit=new
                    assert len(hit)==nr
                    squares=sum(comb(len(a&b),2) for a,b in combinations(A,2))
                    w=prod(1-len(s) for s in A+B)
                    if leaves==0:
                        item=(e,sorted([nr,nc]),squares,w)
                        assert item in [(4,[2,2],1,1),(6,[3,3],0,1),(6,[2,3],3,-4),(7,[3,3],2,4)],item
                        kind={4:'square',6:'six-cycle' if not squares else 'K23',7:'K33 minus two independent edges'}[e]
                    elif squares:kind='touching square'
                    else:
                        assert leaves==2 and e in (2,4)
                        assert nr+nc==e+1 and max(map(len,A+B))<=2
                        kind='defect path'
                    if e+leaves<=5:assert kind=='square' or (kind=='defect path' and e==2)
                    counts[(e+leaves,kind)]+=1
    assert counts[(4,'defect path')]==1
    assert counts[(6,'six-cycle')]==6 and counts[(6,'K23')]==2 and counts[(7,'K33 minus two independent edges')]==18
    for k,v in sorted(counts.items()):print(*k,v)
    print('PASS',sum(counts.values()),'labelled supports on their active row and column sets through weighted order seven.')
    print('A seventh selected edge on a square-free six-cycle cannot survive. All 18 seven-edge cores contain two squares.')
    for d in range(2,50):
        q=d-1
        six=6*comb(d,3)**2
        k23=2*comb(d,2)*comb(d,3)
        seven=18*comb(d,3)**2
        assert 6*(six-4*k23)==d*d*q*q*(q-1)*(q-5)
        assert 4*seven==2*d*d*q*q*(q-1)**2
    assert 4*(18*comb(3,3)**2)!=3**2*2**2 # dropping the factor of two
    print('PASS complete-block frequencies for d=2..49. Halving the seventh coefficient fails at d=3.')
if __name__=='__main__':inventory()
