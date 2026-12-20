"""Optional cross-check with the published one-switch-rigidity checkout.
Pass the local checkout as argv[1]. Reads its public Python routines only.
"""
from fractions import Fraction as F
from functools import reduce
from pathlib import Path
import sys
from replay import mul, extremal
if not __debug__:
    raise SystemExit("Assertions must be enabled.")
tree=Path(sys.argv[1]).resolve()
sys.path[:0]=[str(tree/'five'),str(tree/'six')]
from finite import rook
import sixteen
assert Path(sixteen.__file__).resolve()==tree/'six'/'sixteen.py'
# The original program initializes its list at 16. Enlarge the list too.
sixteen.K=7
sixteen.TYPES=sorted([(n,'P') for n in range(1,33)]+[(n,'C') for n in range(4,33,2)])
a,b=extremal(32,7)
for n in range(14,33,2):
    ns=0
    high,low=-1,10**18
    for graph in sixteen.graphs(n):
        ns+=1
        m=sixteen.coefficients(graph)[7]
        if all(t=='C' for _,t in graph):
            high=max(high,m)
        else:
            low=min(low,m)
    assert (high,low)==(a[n][0],b[n][0])
    print(n,ns,high,low)
assert ns==28947

def log_derivative(P):
    q=[]
    for i in range(7):
        q.append((i+1)*P[i+1]-sum(P[i-j]*q[j] for j in range(i)))
    return q

def blocks(d,size):
    # Pack equal blocks and absorb any remainder into the last one.
    count,extra=divmod(32,size)
    sizes=[size]*(count-1)+[size+extra]
    assert sum(sizes)==32
    return [[{(i+r)%n for r in range(d)} for i in range(n)] for n in sizes]

def polynomial(parts):
    return reduce(mul,[rook(rows,7) for rows in parts])

for d in range(2,9):
    R=blocks(d,d)
    G=blocks(d,d+1)
    # Split off one edge at the first left vertex.
    G[0][0].remove(0)
    G[0].append({0})
    P,Q=map(polynomial,(R,G))
    assert P[1]==Q[1]==32*d and P[7]<Q[7] and Q[2]-P[2]==d-1
    u,v=map(log_derivative,(P,Q))
    for s in map(F,[0,'1/4','1/2','3/4',1]):
        a=[F(1)]
        for j in range(1,8):
            a.append(sum(a[j-1-i]*((1-s)*u[i]+s*v[i]) for i in range(j))/j)
        if s==0:assert tuple(a)==P
        if s==1:assert tuple(a)==Q
        derivative=sum(a[6-i]*(v[i]-u[i])/(i+1) for i in range(7))
        assert derivative>0
        assert derivative>=F(571859,315)*a[5]*(d-1)/F(588288,5)
    print("k=7 cap",d,"edges",P[1],"regular",P[7],"split",Q[7],"passed at 5 interpolation points")
