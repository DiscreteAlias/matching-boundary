"""Independent exact counts from ordinary matching polynomials.
Run with Python 3.11+ and assertions enabled. All sizes count edges.
The sieve and subset routines and the coefficient recurrence come from
matching-boundary/linear/tests. No inputs from Lean or its proof export.
"""
from itertools import combinations
from math import comb
from collections import Counter
if not __debug__:
    raise SystemExit("Enable assertions")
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

def path(s,j):
    return comb(s+1-j,j) if 0<=2*j<=s+1 else 0

def cycle(s,j):
    return s*comb(s-j,j)//(s-j) if 0<=2*j<=s else 0

def product(a,b,d):
    return tuple(sum(a[i]*b[t-i] for i in range(t+1)) for t in range(d+1))

def boards():
    # Confront the decomposition with labelled graphs including isolates.
    counts=Counter()
    for m in range(1<<16):
        rows=[{j for j in range(4) if m>>(i*4+j)&1} for i in range(4)]
        nb={i:set() for i in range(8)}
        for i,r in enumerate(rows):
            for j in r:
                nb[i].add(4+j)
                nb[4+j].add(i)
        if max(map(len,nb.values()))>2:
            continue
        a=direct(rows)
        assert a==sieve(rows)
        seen=set()
        v=(1,0,0,0,0)
        paths=0
        for i in nb:
            if i in seen or not nb[i]:
                continue
            block={i}
            stack=[i]
            while stack:
                for j in nb[stack.pop()]-block:
                    stack.append(j)
                    block.add(j)
            seen.update(block)
            s=sum(len(nb[j]) for j in block)//2
            assert len(block) in (s,s+1)
            if s==len(block):
                assert s>=4 and s%2==0
                f=cycle
            else:
                paths+=1
                f=path
            v=product(v,tuple(f(s,j) for j in range(5)),4)
        assert v==tuple(a+[0]*(5-len(a)))
        assert bool(paths)==any(len(l)==1 for l in nb.values())
        counts['valid']+=1
        counts['multipath']+=paths>=2
        counts['isolates']+=len(seen)<8
    print('Labelled 4 x 4, 65536 scanned. Direct subsets, column sieve, decomposition agree.',dict(counts))

def census(limit,d):
    # Iterate all multisets. No hypothesis about minimizers is used in the search.
    pieces=sorted([(s,False,tuple(path(s,j) for j in range(d+1))) for s in range(1,limit+1)]
                + [(s,True,tuple(cycle(s,j) for j in range(d+1))) for s in range(4,limit+1,2)])
    count=Counter()
    hi,lo={},{}
    def visit(n,start,reg,v):
        count[n]+=1
        out=hi if reg else lo
        op=max if reg else min
        out[n]=tuple(map(op,v,out[n])) if n in out else v
        for i in range(start,len(pieces)):
            s,c,w=pieces[i]
            if n+s>limit:
                break
            visit(n+s,i,reg and c,product(v,w,d))
    visit(0,0,True,(1,)+(0,)*d)
    print('All nonempty component multisets through',limit,'edges',sum(count.values())-1)
    return hi,lo

def outcome(n,k):
    # Coefficient of (1+4x+2x^2)^a with optional final C6.
    # P*(P^a)' = a P' P^a gives an exact recurrence.
    assert n>=6 and n%2==0
    a=n//4 if n%4==0 else (n-6)//4
    v=[1]
    for j in range(1,k+1):
        b,r=divmod(4*(a+1-j)*v[-1]+(2*(2*a+2-j)*v[-2] if j>1 else 0),j)
        assert r==0 and b>=0
        v.append(b)
    h=(1,) if n%4==0 else (1,6,9,2)
    reg=sum(x*y for x,y in zip(reversed(v),h))
    if k<=70:
        def sq(j):
            return sum(comb(a,j-u)*comb(j-u,u)*4**(j-2*u)*2**u for u in range(j//2+1))
        assert reg==sum(x*sq(k-i) for i,x in enumerate(h) if i<=k)
    return reg,cycle(n-2,k)+2*cycle(n-2,k-1)

def grid(k):
    return 4*((k*k+3*k+8)//16)

EXCEPT={2:0,5:10,8:20,11:36,21:124,24:160,37:368}
def last(k):
    return EXCEPT.get(k,grid(k))

def cases():
    hi,lo=census(32,10)
    for n in range(6,33,2):
        for k in range(2,11):
            assert (hi[n][k],lo[n][k])==outcome(n,k)
    for k in range(2,11):
        b=max([0]+[n for n in range(4,33,2) if hi[n][k]>=lo[n][k]])
        assert b==last(k)
        strict=max([0]+[n for n in range(4,33,2) if hi[n][k]>lo[n][k]])
        assert strict==(b if k>=6 else 0)
    for k in (3,4,5):
        n=last(k)
        assert hi[n][k]==lo[n][k]
        print('Tie at',k,n,'counts',hi[n][k],lo[n][k])
    assert [lo[n][9]-hi[n][9] for n in (26,28,30)]==[218,-824,20148]
    print('Nonmonotone G_min - R_max at k=9 and n=26,28,30.',218,-824,20148)
    disagreements=[]
    pairs=0
    for k in range(4,1025):
        n=last(k)
        for off in (0,2,4,6):
            r,g=outcome(n+off,k)
            assert (r>=g)==(off==0) and (r>g)==(off==0 and k>=6),(k,n,off)
            if n+off==grid(k) and r<g:
                disagreements.append(k)
            pairs+=1
        if k in (37,40):
            r,g=outcome(grid(k),k)
            ppb=(10**9*(r-g))//g
            assert ppb=={37:-955,40:201}[k]
            print('At rounded value k',k,'n',grid(k),'R - G',r-g,'floor of relative gap in parts per billion',ppb)
    assert disagreements==[5,8,11,21,24,37]
    print('Specified pairs only, k=4..1024, at last + {0,2,4,6}.',pairs,'signs checked.')
    print('Failed rounding at k>=4 in these tests',disagreements)
    def e(k):
        return 4*last(k)-k*(k+3)
    assert e(37)==-8 and e(53)==8
    assert {e(k) for k in range(38,54)}==set(range(-6,9,2))
    for p in range(1,257):
        assert all(e(i)==e(i+p) for i in range(38,54))==(p%16==0)
        assert any(e(i)!=e(i+p) for i in range(37,54))
    print('4 times the residual, starting at 38',*[e(i) for i in range(38,54)])
    print('PASS. The finite controls are separate from the universal proof.')

if __name__=='__main__':
    boards()
    cases()
