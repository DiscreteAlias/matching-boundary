"""Adapted from prior/raw.py. Extended arithmetic check. Work in z on the regular side and expand Z_G/Z_R.
All operations use rational numbers. These are formal model comparisons.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial

if not __debug__:
    raise SystemExit("Use Python without -O")


def multiply(x, y, hi):
    z = {}
    for i, a in x.items():
        for j, b in y.items():
            if i+j <= hi:
                z[i+j] = z.get(i+j, 0)+a*b
    return {j: b for j,b in z.items() if b}


def add(x, y):
    z = x.copy()
    for j, b in y.items():
        z[j] = z.get(j, 0)+b
    return {j: b for j,b in z.items() if b}


def scale(x, a):
    return {j: a*b for j,b in x.items() if a*b}


def inverse(x, hi):
    z = {0: 1/F(x[0])}
    for i in range(1,hi+1):
        z[i] = -sum(x.get(j,0)*z[i-j] for j in range(1,i+1))/F(x[0])
    return z


def direct(q, D, s, E, zeta, cycles, changed=False):
    # u=1/k. n is Laurent in u. The inverse t(z) obeys t=z(1-qt)^2.
    n = {-2:F(q,4), -1:F(12-9*q,4), 0:s}
    # Log series of the actual K_{d,d} polynomial per edge, to index 7.
    d=q+1
    K=[comb(d,j)**2 * factorial(j) for j in range(8)]
    logK=[0]
    for i in range(1,8):
        logK.append(F(i*K[i],d*d)-sum(logK[j]*K[i-j] for j in range(1,i)))
    # j[z^j]log Z_R = n logK[j] up to bounded errors. No errors below 4.
    # d_r = u^2 (k-r) [z^(k-r)]Z_R/[z^(k-r-1)]Z_R
    @lru_cache(None)
    def dbar(r,h):
        w=multiply({2:1},n,h)
        out=w.copy()
        for j in range(2,h+2):
            step=scale(w,logK[j])
            for e in range(1,j):
                step=multiply(step,ratio(r+e,h-j+1),h)
            out=add(out,step)
        return out

    @lru_cache(None)
    def ratio(r,h):
        # a_(k-r-1)/a_(k-r), up to u^(h+1)
        return multiply({1:1,2:-r},inverse(dbar(r,h),h),h+1)

    # Lagrange inversion [z^i] t^j
    def ti(i,j):
        return F(j,i)*comb(2*i,i-j)*(-q)**(i-j) if i>=j else F(0)

    # log Z_G from tree and overlapping pins in t, then substituted into z.
    # Unspecified O(1) terms at orders 6+ have no influence at this precision.
    def log_diff(i):
        tree=sum(ti(i,j)*F(2*q**j+(q-1)*(-1)**j,j*d) for j in range(1,i+1))
        extra=sum(ti(i,j)*F(q**j-(q-1)**j+(-1)**j,j) for j in range(1,i+1))
        if i>=4:
            extra+=(D-q+E)*ti(i,4)
        if i>=5:
            extra+=(zeta-q*(q-1))*ti(i,5)
        if i>=6:
            tree+=cycles*ti(i,6)
        if changed and i==7:
            tree+=1
        delta=add(scale(n,tree-logK[i]/i),{0:extra})
        if i in (2,3):assert set(delta)<={0}
        return delta

    delta={i:log_diff(i) for i in range(2,8)}
    # exp(Delta)-1. Degree j costs u^(j-4) in the normalized difference.
    # One factor costs at least u^2 before normalization. Three factors
    # cannot contribute through u^1. Two factors need only i+j<=9.
    change=delta.copy()
    for i,vi in delta.items():
        for j,vj in delta.items():
            if i+j<=9:
                change[i+j]=add(change.get(i+j,{}),scale(multiply(vi,vj,0),F(1,2)))
    total={}
    for j,vj in change.items():
        term=vj
        if j<4:
            for r in range(j,4):
                forward=multiply(dbar(r,3),inverse({0:1,1:-r},3),3)
                term=multiply(term,multiply(forward,{-1:1},2),3)
        else:
            for r in range(4,j):
                term=multiply(term,ratio(r,3),1)
        total=add(total,term)
    assert all(i>=0 for i in total),total
    return total.get(0,0),total.get(1,0)


def main():
    from random import Random
    rng=Random(348)
    cases=0
    for q in range(3,16):
        for _ in range(9):
            D=F(rng.randrange(38),4)
            E=F(rng.randrange(9))
            zeta=F(rng.randrange(12))
            lam=F(rng.randrange(22),13)
            s=F(73*q*q-90*q+32,6*q)-4*D/(q*q)+F(rng.randrange(-4,5),2)
            c,j=direct(q,D,s,E,zeta,lam)
            p=F(q,4);b=3-9*p
            lead=p*q*(s-F(73*q*q-90*q+32,6*q))+D+E+lam/p
            midpoint=F(129*q**3-6*q*q*s-467*q*q+18*q*s+456*q-112,6)
            pair=(-b+2-9*p)/p**2
            nxt=midpoint+zeta/p+lam*pair-32*lead
            assert (c,j)==(lead,nxt),(q,c,j,lead,nxt)
            cases+=1
    print('PASS independent raw-variable expansion in',cases,'formal parameter cases, with squares, fifth term, sixth-cycle density and denominator correction.')
if __name__=='__main__':main()
