"""Evaluate an upper bound on the RHS of Lelarge's fixed-size lower bound.
See docs/prior-art.md. Exact rational arithmetic, no entropy solver.
"""
from fractions import Fraction as F
from math import comb
if not __debug__: raise SystemExit("Use Python with assertions")
for k in (32,64,128):
    n=k*(k+3)//4+8
    assert n%4==0
    nu=n//2
    z=F(k*(n-k),(n-2*k)**2)
    # Path with n edges
    # Integer-scaled recurrence at rational activity.
    a,b=z.numerator,z.denominator
    x,y=1,a+b
    for _ in range(2,n+1): x,y=y,b*y+a*b*x
    q=F(y,b**n)
    if k==32: assert q==sum(comb(n+1-j,j)*z**j for j in range(nu+1))
    path=comb(n+1-k,k)
    a=n//4
    squares=sum(comb(a,j)*2**j*comb(a-j,k-2*j)*4**(k-2*j) for j in range(k//2+1))
    p=F(k,nu)
    ceiling=comb(nu,k)*p**k*(1-p)**(nu-k)*q/z**k
    rounded=-(-ceiling.numerator//ceiling.denominator)
    print('n',n,'k',k,'z',z,'ceil(bound cap)',rounded,'squares',squares,'path',path)
    assert rounded<squares<path
