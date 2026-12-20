"""A finite obstruction to the bare quadratic cutoff. No series or root bounds."""
from itertools import combinations
from math import comb
if not __debug__: raise SystemExit('Enable assertions')
d,k,n=2,8,20
squares=[(4*a+i,4*a+(i+1)%4) for a in range(5) for i in range(4)]
path=[(i,i+1) for i in range(n)]
def count(E):
    assert len(E)==n and all((x-y)%2 for x,y in E)
    return sum(len({v for e in M for v in e})==2*k for M in combinations(E,k))
r,g=count(squares),count(path)
assert 4*n>(d-1)*k*k
assert g==comb(n+1-k,k)==1287<1360==r==comb(5,4)*2**4+comb(5,3)*2**3*4**2
print('k=8 cap=2 edges=20 > 16. Five squares 1360, path 1287. Bare quadratic cutoff fails.')
