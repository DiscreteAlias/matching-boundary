"""Differentiate no interpolant. Check exact truncated series on actual boards."""
from fractions import Fraction as F
from math import comb, factorial
from itertools import combinations
from attack import dp, switches, multiply
from collections import Counter
if not __debug__:raise RuntimeError('Use normal Python execution')

def transform(A,q,k):
    # [t^i] (1+qt)(1-qt)^(2k-1) Z(t/(1-qt)^2).
    def binom(n,r):
        if r<0:return 0
        return (-1)**r if n==-1 else comb(n,r)
    def coef(i,j):
        m=2*(k-j)-1
        return (-q)**(i-j)*(binom(m,i-j)-binom(m,i-j-1))
    return [sum(A[j]*coef(i,j) for j in range(i+1)) for i in range(k+1)]

def quotient(U,W,k):
    h=[F(1)]
    for i in range(1,k+1):
        h.append(U[i]-sum(W[j]*h[i-j] for j in range(1,i+1)))
    assert multiply(h,W,k)==U
    return h
def log(A,k):
    x=[F(0)]
    for i in range(1,k+1):
        x.append((i*F(A[i])-sum(j*x[j]*A[i-j] for j in range(1,i)))/i)
    return x
def exp(A,k):
    h=[F(1)]+[F(0)]*k
    y=h.copy()
    for i in range(1,k+1):
        h=multiply(h,A,k)
        y=[e+j/factorial(i) for e,j in zip(y,h)]
    return y
def series(d,R,G,k):
    q=d-1;n=len(R)*d
    A,B=dp(G,k),dp(R,k)
    U,W=transform(A,q,k),transform(B,q,k)
    assert U[k]==A[k] and W[k]==B[k]
    V=quotient(U,W,k)
    delta=log(V,k)
    assert exp(delta,k)==V
    assert A[k]-B[k]==sum(V[j]*W[k-j] for j in range(2,k+1))
    def square(H):return sum(comb(len(a&b),2) for a,b in combinations(H,2))
    leaf=G[-1]
    assert len(leaf)==1 and len(G[0])==q
    chi=int(bool(G[0]&leaf))
    hit=sum(comb(len(G[0]&r),2) for r in G[1:])
    excess=square(G)+q*(1-chi)
    alpha=F(q*q,4)
    assert delta[1:6]==[0,q,q*(q-1),F(q*q*(2*q-3),2)+excess-square(R),
                        F(q**5-(q-1)**5-1,5)-chi*q*(q-1)+2*hit]
    P=[F(0)]*(k+1)
    P[2],P[3],P[4]=F(q),F(q*(q-1)),-alpha*n
    err=[v-(i==0)-y-z/2 for i,(v,y,z) in enumerate(zip(V,delta,multiply(P,P,k)))]
    assert err[4]==0 and V[4]-delta[4]==F(q*q,2)
    # t is chosen so the finite lemma applies. We never infer it holds at a larger t.
    t=F(1,4*d*k)
    def norm(H):return sum(abs(v)*t**j for j,v in enumerate(H))
    eps=norm([x-y for x,y in zip(delta,P)])
    D=max(norm(delta)/t**2,norm(P)/t**2,eps/t**4)
    while D*t**2>F(1,2):
        t/=2
        D=max(norm(delta)/t**2,norm(P)/t**2,eps/t**4)
    a=max(abs(W[k-j])*t**(4-j) for j in range(k+1))
    assert abs(multiply(err,W,k)[k]) <= a*(2*D**3+2*D**2)*t**2
    return chi

def direct():
    ct=Counter()
    for d in range(2,9):
        for n in range(max(6,d+1),12):
            R=switches(d,n,8*n)
            G=switches(d,n,10*n)
            z=min(G[0]);G[0].remove(z);G.append({z})
            ct[series(d,R,G,min(n,10))]+=1
            # Flip one entry into the fresh leaf, preserving every margin.
            for i in range(1,n):
                common=G[i]&G[0]
                if common and z not in G[i]:
                    w=min(common)
                    G[i].remove(w);G[i].add(z);G[-1]={w}
                    ct[series(d,R,G,min(n,10))]+=1
                    break
    assert min(ct[0],ct[1])>0
    print('PASS exact transfer, log, exponential, difference and weighted remainder on',sum(ct.values()),'pairs.')
    print('Shared',ct[1],'disjoint',ct[0],'Omitting the quadratic term changes every fourth coefficient.')
    # The algebra here is independent of the graph checks. An upper bound on both power series cannot be
    # replaced by a bound on f alone without controlling the chosen surrogate g.
    for q in range(3,81):
        p=F(q,4); a=q*p; b=3-9*p
        def l(j):return b-1+j*p
        def c(j):return (b-l(j)-l(j+1))/p**2
        z=q*q*(q-1)/p-q*a*c(4)-q*(q-1)*a/p**2+a*a/2/p*(c(4)+c(6))
        assert z==-2*q*q
        for cost in (0,F(3,7),q*q):
            s=F(73*q*q-90*q+32,6*q)-cost
            j0=F(129*q**3-6*q*q*s-455*q*q+18*q*s+456*q-112,6)
            assert j0+z==F(28*q**3-79*q*q+77*q-8,3)+cost*q*(q-3)>=F(268,3)
            assert j0!=j0+z
    print('PASS direct tie correction on 234 exact inputs. Dropping the quadratic contribution changes every coefficient.')
if __name__=='__main__':direct()
