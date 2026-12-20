"""Evaluate an upper bound on the RHS of Lelarge's fixed-size lower bound.
See docs/prior-art.md. Exact rational arithmetic, no entropy solver.
"""
from fractions import Fraction as F
from math import comb
if not __debug__: raise SystemExit("Use Python with assertions")
for n,k in [(328,7),(2140,32)]:
    assert n%4==0 and 4*n>=(k-2)*(k-3)+256*(k-2)
    nu=n//2
    z=F(k*(n-k),(n-2*k)**2)
    # Path with n edges
    q=[1,1+z]
    for i in range(2,n+1): q.append(q[-1]+z*q[-2])
    assert q[n]==sum(comb(n+1-j,j)*z**j for j in range(nu+1))
    path=comb(n+1-k,k)
    a=n//4
    squares=sum(comb(a,j)*2**j*comb(a-j,k-2*j)*4**(k-2*j) for j in range(k//2+1))
    p=F(k,nu)
    ceiling=comb(nu,k)*p**k*(1-p)**(nu-k)*q[n]/z**k
    rounded=-(-ceiling.numerator//ceiling.denominator)
    print('n',n,'k',k,'z',z,'ceil(bound cap)',rounded,'squares',squares,'path',path)
    assert rounded<squares<path
