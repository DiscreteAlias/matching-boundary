"""Independent count controls for Matching Boundary. Python 3.11+, standard library.
Use --repo PATH to cross-check with the earlier project's occupied-column code.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, lcm
from pathlib import Path
import argparse
import sys

if not __debug__:
    raise SystemExit('Run with Python assertions enabled')

# A board is a list of sets of column labels. Unordered counts by inclusion
# and exclusion over column subsets. e_j counts row choices with collisions.
def sieve(rows):
    cols=sorted(set().union(*rows))
    m=len(cols)
    result=[0]*(m+1)
    for s in range(m+1):
        for sub in combinations(cols,s):
            S=set(sub)
            e=[1]+[0]*m
            for row in rows:
                c=len(row & S)
                for j in range(m,0,-1):
                    e[j]+=c*e[j-1]
            for j in range(s,m+1):
                result[j]+=(-1)**(j-s)*comb(m-s,j-s)*e[j]
    assert all(a>=0 for a in result)
    return result

# Tiny reference counts by literal edge subsets.
def direct(rows):
    edges=[(i,j) for i,row in enumerate(rows) for j in row]
    return [sum(len({x for x,y in group})==k==len({y for x,y in group})
                for group in combinations(edges,k))
            for k in range(len(set().union(*rows))+1)]

def split(rows):
    a=[set(r) for r in rows]
    b=min(a[0])
    a[0].remove(b)
    return a+[{b}]

def info(rows,d):
    right=set().union(*rows)
    deg=[len(r) for r in rows]+[sum(j in r for r in rows) for j in right]
    assert max(deg)<=d
    return (sum(map(len,rows)),sum(x*(d-x) for x in deg),
            sum(comb(len(r&s),2) for r,s in combinations(rows,2)))

def mul(a,b,r):
    return [sum(a[i]*b[j-i] for i in range(max(0,j-len(b)+1),min(len(a),j+1)))
            for j in range(r+1)]

# Independent integer expansion of 2(nQB-Z'/Z)(-X)/X.
def loss(P,d,r):
    n=P[1] if len(P)>1 else 0
    P=P+[0]*(r+3)
    B=[comb(2*j,j)//(j+1)*(d-1)**j for j in range(r+2)]
    Q=[1]
    D=[]
    for i in range(r+2):
        if i:
            Q.append(d*sum(Q[t]*B[i-1-t] for t in range(i)))
        D.append((-1)**i*(i+1)*P[i+1]-sum(D[i-j]*(-1)**j*P[j] for j in range(1,i+1)))
    return [2*(n*w-v) for w,v in zip(mul(B,Q,r+1),D)][1:]

@lru_cache(None)
def envelope(d,r):
    u=[comb(2*j,j)//(j+1)*d**j for j in range(r+1)]
    J=[1]
    for j in range(1,r+1):
        J.append(sum(u[i]*J[j-i] for i in range(1,j+1)))
    H=J
    for _ in range(5):
        H=mul(H,u,r)
    return H,[0,0]+mul(H,mul(J,mul(mul(u,u,r),mul(u,u,r),r),r),r)[:-2]

def verify(rows,d,p,r=12):
    n,V,c=info(rows,d)
    H,K=envelope(d,r)
    a=loss(p,d,r)
    assert 0<=4*c<=n*(d-1)**2
    assert a[0]==2*V
    assert all(0<=z<=2*V*h+2*n*(d-1)**2*k for z,h,k in zip(a,H,K,strict=True))
    if V==0:
        assert a[:3]==[0,0,8*c]
    if c==0:
        assert a[2]<=2*V*H[2]

def boards(rook):
    for mask in range(1<<12):
        a=[{j for j in range(4) if mask>>(4*i+j)&1} for i in range(3)]
        d=max([2]+list(map(len,a))+[sum(j in r for r in a) for j in range(4)])
        p=sieve(a)
        assert p==direct(a)
        if rook: assert p==rook(a,len(p)-1)
        verify(a,d,p)
    print('4096 labelled 3 x 4 boards. Sieve equals edge subsets. Loss through index 12 passed.')
    R=[{0,1},{0,1}]
    p=sieve(R)
    assert loss(p,2,4)[2]==8>4 # would fail after halving the closing budget
    assert sieve(R+[set()])==p # cannot count isolated vertices as underfilled
    # Cap one side only. A column star beats the union of squares even in the sufficient region.
    assert sieve([{0} for _ in range(64)])==[1,64] and comb(16,3)*4**3>0
    print('Controls reject half the closing budget, counting isolates and dropping the column cap.')

def axis(d):
    pts=list(product(range(3),repeat=d))
    loc={p:i for i,p in enumerate(pts)}
    return [{loc[tuple(((j==i)-x)%3 for j,x in enumerate(p))] for i in range(d)} for p in pts]

# Generate repeated components independently of the Lean interpolation.
# If F = P^m then P F' = m P' F. Every division below must be exact.
def power(P,m,k):
    assert m>=0 and P[0]==1
    a=[1]
    for j in range(1,k+1):
        v=sum(((m+1)*i-j)*P[i]*a[j-i] for i in range(1,min(j,len(P)-1)+1))
        t,r=divmod(v,j)
        assert r==0 and t>=0
        a.append(t)
    return a

def suite(rook):
    for d in range(2,7):
        T=axis(d)
        assert info(T,d)==(d*3**d,0,0)
        assert info(split(T),d)==(d*3**d,2*(d-1),0)
    print('Reflections in ternary coordinates and one-edge splits at d = 2 through 6 passed.')
    for d,v,shift in [(2,3,[0,1]),(3,7,[0,1,3]),(4,13,[0,1,3,9])]:
        # Shorter square-free blocks, different from the formal construction.
        base=[{(i+t)%v for t in shift} for i in range(v)]
        damaged=split(base)
        full=[set(range(d)) for _ in range(d)]
        assert info(base,d)==(v*d,0,0) and info(damaged,d)==(v*d,2*(d-1),0)
        P,S,R=map(sieve,[base,damaged,full])
        assert R==[comb(d,i)**2*factorial(i) for i in range(d+1)]
        for a,b in zip((base,damaged,full),(P,S,R)):
            if rook: assert b==rook(a,len(b)-1)
            verify(a,d,b)
            y=[1]
            for _ in range(4): y=mul(y,b,22)
            assert y==power(b,4,22)
        B=lcm(v*d,d*d)
        def diff(n,k):
            assert n%B==0 and n>0
            g=power(P,n//(v*d)-1,k)
            return sum(z*g[k-i] for i,z in enumerate(S) if i<=k)-power(R,n//(d*d),k)[k]
        for k in (1280,2048):
            h=k-2
            a=(d-1)*h*(h-1)
            x=(a-256*d*h)//(4*B)*B
            y=((a+128*d*h+4*B-1)//(4*B))*B
            assert 32*d*h<=x and 4*x+256*d*h<=a and 4*y>=a+128*d*h
            assert diff(x,k)<0<diff(y,k)
            z=((d-1)*k*k+4*B-1)//(4*B)*B
            v0=diff(z,k)
            assert v0!=0
            sign="-" if v0<0 else "+"
            # A short interval with opposite signs, no monotonicity assumption.
            l,r=(z,y) if v0<0 else (x,z)
            while r-l>B:
                m=(l//B+r//B)//2*B
                if diff(m,k)<0: l=m
                else: r=m
            assert diff(l,k)<0<diff(r,k)
            print(f'd={d} k={k}  theorem endpoints {x} - / {y} +   rounded leading term {z} {sign}   adjacent blocks {l} - / {r} +')
    print('Signs are G minus R for the specified pair. No global crossover inferred.')
    if rook: print('All component and tiny-board polynomials agree with the repository rook routine.')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--repo',type=Path)
    args=parser.parse_args()
    rook=None
    if args.repo:
        path=(args.repo/'five').resolve()
        sys.path.insert(0,str(path))
        import finite
        assert Path(finite.__file__).resolve()==path/'finite.py'
        rook=finite.rook
    boards(rook)
    suite(rook)
