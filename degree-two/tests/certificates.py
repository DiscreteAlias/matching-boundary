"""Check signs by Newton differences, independently of the generated Lean identities.

Every polynomial evaluated below has degree at most 16 in each variable.
A nonnegative Newton expansion is enough on nonnegative integer inputs.
The extra rows verify vanishing high differences as a consistency test.
"""
from fractions import Fraction as F
from math import prod, comb
if not __debug__:
    raise SystemExit("Enable assertions")

def terms(k,n):
    q=(n-8)*(k-2)*(k-3)
    d=(n-4)*(n-k-3)*(n-k-4)
    u=prod(k-j for j in range(4,8))
    v=(n-k-8)**4
    a=(n-8)*prod(n-k-j for j in range(5,9))
    b=(n-16)*u
    return q,d,u,v,a,b

def choose2(x):
    return x*(x-1)*F(1,2)

def upper(k,n,t):
    q,d,u,v,_,_=terms(k,n)
    if k<8:
        return (d-t*q,)
    return v-t*u, (d-t*q)*(v-t*u)-choose2(t)*q*u

def lower(k,n):
    q,d,u,_,a,b=terms(k,n)
    t=n*F(1,4)
    return q*(t*a+choose2(t)*b)-d*a

def transform(row):
    out=[]
    while row:
        out.append(row[0])
        row=[b-a for a,b in zip(row,row[1:])]
    assert not any(out[17:])
    return out

def certify(f):
    w=[transform([f(i,j) for j in range(20)]) for i in range(20)]
    z=[transform(col) for col in zip(*w)]
    assert z[0][0]>0 and min(map(min,z))>=0
    return sum(c>0 for col in z for c in col)

def kernel(k,n,j):
    if j>k:
        return 0
    if j==k:
        return 1
    return F((n-2*j)*comb(n-k-j,k-j),n-k-j)

def local(k,n):
    # Direct binomial coefficients, not the Lean recursion.
    t=n//4
    b=1 if n%4 else 0
    w=lambda j: F(kernel(k,n,j),kernel(k,n,2))
    z=F(prod(k-j for j in range(4,8)),(n-k-8)**4) if k>=8 else F(0)
    assert t*z<1
    return (t-b)*w(4)+b*w(6)+choose2(t)*w(8)/(1-t*z)

def main():
    for mod,base,c in [(0,8,10),(2,16,2)]:
        def side(x,y):
            k=x+base
            n=F(k*(k+3)+c+y,4)
            return upper(k,n,(n-mod)/4)
        sizes=[certify(lambda x,y:side(x,y)[i]) for i in range(2)]
        print('Upper certificates, n mod 4 =',mod,'positive Newton coefficients',*sizes)
    for c in range(-6,9,2):
        base=40 if c==8 else 14 if c==6 else 8
        def witness(x,_):
            k=x+base
            return lower(k,F(k*(k+3)+c,4))
        print('Lower certificate, c =',c,'from',base,'positive Newton coefficients',certify(witness))
    ends=dict(enumerate([10,12,16,20,24,30,36,42,48,54,62,70],4))
    finite={4:8,5:10,6:12,7:16,8:20,9:28,10:32,11:36,12:44,13:52,14:60,15:68,21:124,24:160,37:368}
    rights=[]
    for k,n in finite.items():
        if k in ends:
            for i in range(1 if k<8 else 2):
                certify(lambda x,_:upper(k,x+ends[k],F(x+ends[k],4))[i])
        for m in range(n+2,ends.get(k,n+6),2):
            assert local(k,m)<1
            rights.append((k,m))
        u=lambda j: F(kernel(k,n,j),kernel(k,n,2))
        if k==5:
            assert u(4)+u(6)+u(10)==1
        else:
            score=n//4*u(4)+comb(n//4,2)*u(8)
            assert score>=1 and (score>1)==(k>=6)
    assert len(rights)==13
    assert [k for k in range(16,40) if (k*(k+3)+8)%16==0]==[21,24,37]
    # Negative controls. Extending the lower sign one exception too far
    # fails exactly where the tie-breaking branch matters.
    assert lower(37,F(372))<0 and lower(40,F(432))>0
    print('Local exclusions',rights)
    print('PASS. Newton signs, finite upper bounds, strict witnesses and last exception.')
if __name__=='__main__':
    main()
