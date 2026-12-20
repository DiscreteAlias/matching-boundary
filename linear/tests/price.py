"""Move a linear number of four-cycles between the two sides. Exact integers."""
from math import lcm
from attack import split, info, mul, power
from stress import poly, sign

if not __debug__:
    raise SystemExit('Enable Python assertions.')

def product_tail(P,p,R,r,k,width):
    # F=P^p R^r, so (PR)F' = (pP'R + rPR')F
    assert p>=0 and r>=0 and P[0]==R[0]==1
    length=len(P)+len(R)-1
    A=mul(P,R,length-1)
    der=lambda f: [j*x for j,x in enumerate(f)][1:]
    U,V=mul(der(P),R,length-2),mul(P,der(R),length-2)
    weights=[(a,p*u+r*v+i*a) for i,(a,u,v) in enumerate(zip(A[1:],U,V,strict=True),1)]
    buf=[1]+[0]*max(width,length)
    for j in range(1,k+1):
        t=sum((b-j*a)*q for (a,b),q in zip(weights,buf))
        v,e=divmod(t,j)
        assert e==0 and v>=0
        buf=[v]+buf[:-1]
    return buf[:width]

def check(d,v,offsets,ks):
    rows=[{(j+t)%v for t in offsets} for j in range(v)]
    full=[set(range(d)) for _ in range(d)]
    P,S,R=map(poly,(rows,split(rows),full))
    assert info(rows,d)==(v*d,0,0) and info(split(rows),d)==(v*d,2*(d-1),0)
    assert 4*info(full,d)[2]==d*d*(d-1)**2
    m=lcm(P[1],R[1])
    for p,r in [(0,0),(1,2),(4,1),(4,5)]:
        direct=mul(power(P,p,60),power(R,r,60),60)
        assert product_tail(P,p,R,r,60,61)==direct[::-1]
    print('d',d,'block size',m,'squares per dense block',m*(d-1)**2//4)
    for k in ks:
        center4=(d-1)*k*k+(21-9*d)*k
        n=((center4-4*k)//(4*m))*m
        q=(center4-4*n)//(4*m)
        assert q>1
        for i in (q-1,q+2):
            want=-1 if i==q-1 else 1
            vals=[]
            for j in (0,i//2,i):
                # G: j dense blocks. R: i-j sparse blocks.
                assert n>m*i
                p=(n-j*m)//(d*v)-1
                r=j*m//(d*d)
                s=(i-j)*m//(d*v)
                t=(n-(i-j)*m)//(d*d)
                g=sum(a*b for a,b in zip(S,product_tail(P,p,R,r,k,len(S)),strict=True))
                reg=product_tail(P,s,R,t,k,1)[0]
                assert sign(g-reg)==want
                vals.append(g-reg)
            assert len(set(vals))>=2
            assert center4%4==0
            print('k',k,'n',n,'defect',i*m*(d-1)**2//4,'corrected minus center',n+i*m-center4//4,
                  'signs',*(sign(z) for z in vals))
    print('PASS. Missing on R, mixed, extra on G. Exact differences need not coincide.')

if __name__=='__main__':
    check(2,3,(0,1),(512,1024,2048))
    check(3,7,(0,1,3),(512,1024,2048,4096))
    check(4,13,(0,1,3,9),(1024,2048,4096))
