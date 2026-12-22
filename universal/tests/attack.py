"""Exact adversarial controls, Python 3 standard library. No onset is assumed."""
from fractions import Fraction as F
from itertools import combinations,product
from math import factorial,comb
from random import Random
from collections import Counter
from functools import lru_cache
if not __debug__:raise RuntimeError('Use normal Python execution')
rand=Random(93817)
def L(d,k):return F((d-1)*k*k+(21-9*d)*k,4)
def C(d):
    q=d-1
    return F(73*q*q-90*q+32,6*q)
def T(d):return d*d*(4 if d%2==0 else 1)
def residual(d,k,cost,c=None,nonstrict=False):
    X=L(d,k)+(C(d) if c is None else c)
    b=1+X//d
    for j in range(b,b-d-2,-1):
        n=j*d
        if n+cost[j%d]<X or nonstrict and n+cost[j%d]==X:
            return n-L(d,k)
    raise RuntimeError()
def least(xs):
    return next(h for h in range(1,len(xs)+1) if len(xs)%h==0 and xs==xs[h:]+xs[:h])
def arithmetic():
    num=0
    for d in range(2,24):
        for z in (F(-3,2),C(d),F(0),F(1051,37)):
            # Deliberately arbitrary admissible prices including equality at the lock.
            prices=[0]+[d+F(rand.randrange(0,4*d*d),rand.randrange(1,d+2)) for i in range(1,d)]
            if z==0:prices=[0]+[d]*(d-1)
            t=T(d)
            x=[residual(d,k,prices,z) for k in range(2*t)]
            assert x[t:]==x[:t] and least(x[:t])==t
            num+=1
    print('PASS all shorter shifts excluded in',num,'exact model tables, including negative constants')
    for d in (2,3,4,5,6,7):
        x=[residual(d,k,[0]*d) for k in range(T(d))]
        assert least(x)==T(d)//d
    print('PASS deleting the gap admits shorter periods for d=2 through 7')
    assert C(5)==35
    for k in range(10,2511,25):
        z=L(5,k)+C(5)
        assert z%25==0
        assert residual(5,k,[0,25,25,25,25],nonstrict=True)==35
        assert residual(5,k,[0,25,25,25,25])==10
    print('PASS a weak cutoff changes 101 degree-five grid ties. First k=10, X=75.')
    # Exact input to the rounding rule in degree two, the asserted answer 12 uses the public degree-two theorem.
    assert L(2,6)+C(2)==16 and residual(2,6,[0,4])+L(2,6)==12
    assert residual(2,6,[0,4],nonstrict=True)+L(2,6)==16
    print('PASS strict convention returns 12 in degree two at k=6. Weak cutoff returns 16.')
def switches(d,n,it):
    rows=[{(i+j)%n for j in range(d)} for i in range(n)]
    for _ in range(it):
        i,j=rand.sample(range(n),2)
        a,b=rows[i],rows[j]
        if a==b:continue
        x=rand.choice(sorted(a-b));y=rand.choice(sorted(b-a))
        a.remove(x);a.add(y);b.remove(y);b.add(x)
    return rows
def spectral():
    ncases=0
    for d in range(2,22):
        q=d-1
        for n in range(d,3*d+1):
            A=switches(d,n,5*n)
            pairs=[len(a&b) for a,b in combinations(A,2)]
            squares=sum(comb(t,2) for t in pairs)
            trace2=n*d*d+2*sum(t*t for t in pairs)
            defect=n*d*q*q-4*squares
            assert n*d**3-trace2==defect==2*sum(t*(d-t) for t in pairs)
            r=n%d
            assert defect>=d*d*r*(d-r)
            if r:assert defect>q*q*d
            ncases+=1
    print('PASS',ncases,'regular boards. Three exact defect calculations agree and satisfy the residue bound.')
def dp(cols,k):
    x={0:1}
    for s in cols:
        y=x.copy()
        for mask,z in x.items():
            if mask.bit_count()==k:continue
            for i in s:
                bit=1<<i
                if not bit&mask:y[bit|mask]=y.get(bit|mask,0)+z
        x=y
    r=[0]*(k+1)
    for mask,z in x.items():r[mask.bit_count()]+=z
    return r
def multiply(a,b,k):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(k+1)]
def tie75():
    k=10
    G=[{(i+j)%15 for j in [0,1,3,7,11]} for i in range(15)]
    # y=0 has u=0, v=1. z=8 has u but not v. Remove zu,yv, add xu,zv.
    assert 0 in G[8] and 1 not in G[8]
    G[8].remove(0);G[0].remove(1);G.append({0});G[8].add(1)
    cols=[{i for i,row in enumerate(G) if j in row} for j in range(15)]
    assert list(map(len,G))==[4]+[5]*14+[1] and set(map(len,cols))=={5}
    assert G[0]&G[-1]=={0}
    R=[set(range(i//5*5,i//5*5+5)) for i in range(15)]
    a=dp(G,k);b=dp(R,k)
    block=[comb(5,i)**2*factorial(i) for i in range(k+1)]
    assert b==multiply(multiply(block,block,k),block,k)
    assert a==dp(cols,k) and a[k]>b[k]
    # Independent count by supposing selected columns lie in S. The inclusion-exclusion projection
    # forces the k selected rows to hit exactly k distinct columns.
    def ie(A):
        ans=0
        rows=[sum(1<<j for j in r) for r in A]
        for mask in range(1<<15):
            s=mask.bit_count()
            if s>k:continue
            u=[1]+[0]*k
            for r in rows:
                z=(mask&r).bit_count()
                for i in range(k,0,-1):u[i]+=u[i-1]*z
            ans+=(-1)**(k-s)*comb(15-s,k-s)*u[k]
        return ans
    assert ie(G)==a[k]
    print('PASS actual degree-five pair, k=10, edges=75. Row DP, column DP, inclusion-exclusion and block formula.')
    print('m10(G)',a[k],'m10(R)',b[k],'difference',a[k]-b[k])
    print('This checks one pair only. It does not exclude any other competitor at 75.')
if __name__=='__main__':
    arithmetic();spectral();tie75()
