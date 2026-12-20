"""Exact checks for the linear correction and rigidity. No floating point."""
from itertools import combinations
from math import comb, factorial, lcm
from collections import Counter
from attack import direct, info, loss, power, sieve, split
from finite import rook, bcount
from endpoints import power_end

if not __debug__:
    raise SystemExit('Enable Python assertions.')

def opposite(rows):
    return [{i for i, r in enumerate(rows) if j in r} for j in sorted(set().union(*rows))]

def errors(rows):
    cols=opposite(rows)
    assert set().union(*rows)==set(range(len(cols)))
    return sum(any(rows[c]!=row for c in cols[b]) or
               any(cols[e]!=cols[b] for e in row)
               for row in rows for b in row)

def exhaustive():
    totals=Counter()
    for mask in range(1<<16):
        raw=[{j for j in range(4) if mask>>(4*i+j)&1} for i in range(4)]
        # Relabel active rows and columns.
        col=opposite([r for r in raw if r])
        row=opposite(col)
        p=sieve(row)
        assert p==rook(row,len(col))
        if mask<4096:
            assert p==direct(row)
        n=mask.bit_count()
        if not n:
            continue
        ds=[len(r) for r in row+col]
        sq=bcount(row)
        for d in range(max(2,max(ds)),5):
            totals['caps']+=1
            D=d-1
            V=sum(s*(d-s) for s in ds)
            a=loss(p,d,3)
            assert a[0]==2*V and a[2]>=8*sq and min(a)>=0
            if not V:
                totals['full']+=1
                ex=2*errors(row)
                gap=2*n*D*D-8*sq
                assert ex<=gap<=D*D*ex
                assert a==[0,0,8*sq,80*D*sq]
                if gap: totals['imperfect']+=1
                continue
            if n%d:
                if V==2*D:
                    assert any(len(r)<d for r in row) and any(len(r)<d for r in col)
                    totals['opposite sides without divisibility']+=1
                continue
            assert V>=2*D
            if V!=2*D:
                continue
            totals['pins']+=1
            x=[[r for r in side if len(r)<d] for side in [row,col]]
            assert sorted(map(len,x))==[0,2]
            u,v=sorted(x[0]+x[1],key=len)
            assert (len(u),len(v))==(1,D)
            if u&v: totals['overlap']+=1
            assert a[1]==6*D*(3*d-2)
    assert min(totals.values())>0 and len(totals)==6
    print('PASS. 65536 labelled 4 by 4 boards, inclusion-exclusion vs occupied columns.')
    print('Direct subsets for 4096 of them. Counts exclude empty boards in cap statistics.')
    print(dict(totals))

def poly(rows):
    p=sieve(rows)
    assert p==rook(rows,len(p)-1)
    return p

def coeff(p,m,q,k):
    # m identical components and one exceptional component
    a=power_end(p,m,k,len(q))
    if k<=1024:
        assert a==power(p,m,k)[::-1][:len(q)]
    return sum(u*v for u,v in zip(a,q,strict=True))

def sign(x):
    return (x>0)-(x<0)

def families():
    for d,v,off in [(2,3,(0,1)),(3,7,(0,1,3)),(4,13,(0,1,3,9))]:
        base=[{(j+i)%v for i in off} for j in range(v)]
        bad=split(base)
        full=[set(range(d)) for _ in range(d)]
        assert info(base,d)==(v*d,0,0) and info(bad,d)==(v*d,2*(d-1),0)
        P,S,R=map(poly,(base,bad,full))
        assert R==[comb(d,i)**2*factorial(i) for i in range(d+1)]
        step=lcm(v*d,d*d)
        def compare(n,k):
            assert n%(v*d)==n%(d*d)==0
            return sign(coeff(P,n//(v*d)-1,S,k)-coeff(R,n//(d*d),[1],k))
        for k in (512,1024,2048,4096):
            t=(d-1)*k*k+(21-9*d)*k
            n=t//(4*step)*step
            lo,hi=n-2*step,n+3*step
            assert compare(lo,k)==-1 and compare(hi,k)==1
            mid=((d-1)*k*k+4*step-1)//(4*step)*step
            bare=compare(mid,k)
            assert bare==(-1 if d==2 else 1)
            print(f'd={d} k={k} G-R at {lo} negative, at {hi} positive, rounded bare {mid} sign {bare}')
        if d!=3:
            continue
        # Leaf overlaps its companion. G has squares and R has a non-block component.
        U=[{0},{0,1},{0,2,3},{1,2,3},{1,2,3}]
        V=[set(range(4))-{i} for i in range(4)]
        assert info(U,3)==(12,4,5) and U[0]&U[1]
        assert info(V,3)==(12,0,6) and errors(V)==12
        A,B=poly(U),poly(V)
        assert loss(A,3,3)[1]==84
        assert loss(B,3,3)==[0,0,48,960]
        print('Mixed pair. 5 squares on G, a shared neighbor and 12 edges outside complete blocks on R.')
        for k in (512,1024,2048,4096):
            t=k*(k-3)//2
            w=(t-12)//63
            def mixed(i):
                return sign(coeff(P,3*i,A,k)-coeff(R,7*i,B,k))
            l,r=w-2,w+2
            assert mixed(l)==-1 and mixed(r)==1
            print(f'k={k} center {t} n={12+63*l} negative, n={12+63*r} positive')
        # A second split puts four deficient vertices on G. Test below the line.
        for k in (512,1024,2048,4096):
            n=(k*(k-3)//2//63-2)*63
            both=[0]*(len(S)*2-1)
            for i,x in enumerate(S):
                for j,y in enumerate(S): both[i+j]+=x*y
            assert compare(n,k)==-1
            assert coeff(P,n//21-2,both,k)>coeff(R,n//9,[1],k)
            print(f'k={k} d=3 n={n} one split negative, two splits positive')
    print('PASS. Pair signs only. No global conclusion follows from these examples.')

if __name__=='__main__':
    exhaustive()
    families()
