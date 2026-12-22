"""Independent exact tests. Only the Python standard library is required.
No Lean code or saved inputs are used to compute these values.
"""
from math import factorial,comb,prod
from itertools import combinations,product
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
from random import Random
from attack import dp
if not __debug__: raise RuntimeError('Enable Python assertions')
rng=Random(129984)

def square(rows):
    return sum(comb(len(x&y),2) for x,y in combinations(rows,2))
def graph(rows):
    n=len(rows)
    m=1+max(x for xs in rows for x in xs)
    return ([[n+y for y in sorted(xs)] for xs in rows]+
      [[x for x,xs in enumerate(rows) if y in xs] for y in range(m)])
def motions(A,j):
    # Resolvent of the tree of simple paths. Count rooted closed excursions.
    n=len(A)
    def walk(v,seen,m):
        if m==0:return [1]
        sums=[0]*m
        for w in A[v]:
            if w in seen: continue
            if m==1:sums[0]+=1
            else:
                seen.add(w)
                t=walk(w,seen,m-1)
                seen.remove(w)
                for i,x in enumerate(t):sums[i]+=x
        r=[1]
        for i in range(m):
            r.append(sum(sums[t]*r[i-t] for t in range(i+1)))
        return r
    return [sum(s) for s in zip(*(walk(v,{v},j) for v in range(n)))]
def powers(count,j):
    # -2 x Z'/Z with signs alternating, from unordered matching counts.
    p=[0]
    for i in range(1,j+1):
        e=count[i] if i<len(count) else 0
        p.append((-1)**(i+1)*i*e - sum((-1)**t*count[t]*p[i-t]
                                for t in range(1,min(i,len(count)))))
    return [2*x for x in p]
def tree(d,j):
    q=d-1
    B=[comb(2*i,i)*q**i//(i+1) for i in range(j+1)]
    Q=[1]
    for i in range(1,j+1):Q.append(d*sum(Q[t]*B[i-1-t] for t in range(i)))
    return [sum(Q[t]*B[i-t] for t in range(i+1)) for i in range(j)]
def loss(d,n,z):
    return [2*n*a-b for a,b in zip(tree(d,len(z)-1),z[1:])][1:]
def c4(q):return 72*q**3+36*q*q
def c5(q):return 280*q**4+170*q**3-10*q*q
def pins(rows,d,compare=False):
    m=len(rows)-1
    assert list(map(len,rows))==[1,d-1]+[d]*(m-1)
    assert Counter(x for xs in rows for x in xs)==Counter({j:d for j in range(m)})
    q=d-1
    A=dp(rows,7)
    z=powers(A,7)
    if compare:
        w=motions(graph(rows),5)
        assert z[1:6]==w[1:6]
    v=loss(d,m*d,z)
    loops=8*square(rows)
    dis=int(not rows[0]&rows[1])
    assert min(v)>=0
    assert v[:3]==[4*q,6*q*(3*q+1),c4(q)+loops+8*q*dis]
    b=c5(q)+(70*q*q+10*q)*dis+(10*d-8)*loops
    assert v[3]<=b
    return dis,b-v[3],v
def gen(d,m):
    # Generate regular boards from cyclic rows plus legal edge switches.
    def move(rows):
        for _ in range(5*m):
            a,b=rng.sample(rows,2)
            if a<=b or b<=a: continue
            i=rng.choice(sorted(a-b));j=rng.choice(sorted(b-a))
            a.remove(i);b.remove(j);a.add(j);b.add(i)
    for trial in range(32):
        rows=[{(i+j)%m for i in range(d)} for j in range(m)]
        move(rows)
        j=min(rows[0])
        rows[0].remove(j)
        rows.insert(0,{j})
        yield [s.copy() for s in rows]
        move(rows)
        yield rows
def stress():
    ct=Counter();cross=0
    for d in range(4,10):
        for m in range(d,d+3):
            for i,rows in enumerate(gen(d,m)):
                extra=i<2 and d<=6
                a,b,z=pins(rows,d,extra)
                ct[a]+=1;cross+=extra
                if a:assert z[2]>c4(d-1)+8*square(rows)
    assert min(ct[0],ct[1])>0
    print('PASS',sum(ct.values()),'pins at d=4..9. Overlap',ct[0],'disjoint',ct[1],
          'omitting the disjoint term fails on all disjoint cases.')
    print('PASS matching DP and rooted excursions through order five agree on',cross,'of these boards.')
    for d in range(2,81):
        q=d-1
        k=[comb(d,i)**2*factorial(i) for i in range(8)]
        z=loss(d,d*d,powers(k,7))
        assert z[2:]==[2*q*q*d*d,20*q**3*d*d,(134*q**4-12*q**3+10*q*q)*d*d,
                         (756*q**5-196*q**4+196*q**3-28*q*q)*d*d]
    print('PASS complete bipartite block moments 4..7 at all d=2..80 by Newton recurrence.')
def cage(d,p):
    # Points (x,y,z), lines (a,b,c). xa=y+b and x²a=z+c. Keep x+a in [0,d).
    rows=[]
    for x,y,z in product(range(p),repeat=3):
        rows.append({p*p*a+p*((x*a-y)%p)+(x*x*a-z)%p for a in range(p) if (a+x)%p<d})
    return rows
def simple_paths(A):
    # In a bipartite graph, a repeated endpoint in a breadth first exploration
    # through radius 3 detects a square or hexagon.
    for v in range(len(A)):
        seen={v}
        layer=[(-1,v)]
        for depth in range(3):
            l=[]
            for w,x in layer:
                for y in A[x]:
                    if w==y:continue
                    if y in seen:return False
                    seen.add(y);l.append((x,y))
            layer=l
    return True
def seed(rows):
    A=graph(rows)
    z=0;u=A[z][0];y=next(a for a in A[u] if a!=z)
    v=next(x for x in A[y] if x!=u)
    u-=len(rows);v-=len(rows)
    assert v not in rows[z]
    r=[a.copy() for a in rows]
    r[z].remove(u);r[y].remove(v);r[z].add(v)
    return [{u},r[y]]+[a for i,a in enumerate(r) if i!=y]
def testseed():
    for d,p in [(4,5),(4,7),(5,5),(5,7),(6,7),(7,7)]:
        R=cage(d,p)
        A=graph(R)
        assert len(A)==2*p**3 and all(len(a)==d for a in A)
        assert simple_paths(A)
        G=seed(R)
        assert len(G)==p**3+1 and len(G[0]&G[1])==1 and square(G)==0
        assert list(map(len,graph(G)))==[1,d-1]+[d]*(2*p**3-1)
        if (d,p)==(4,5):
            v=loss(d,d*p**3,motions(graph(G),6))
            z=loss(d,d*p**3,motions(A,6))
            assert z==[0]*5 and v[2]==c4(d-1) and v[3]<=c5(d-1) and v[4]>0
            print('PASS d=4 p=5. Regular losses through order 6',z,'seed',v)
            # Split a single edge instead. This meets the same degrees but loses the shared neighbour.
            bad=[s.copy() for s in R]
            bad.append({bad[0].pop()})
            assert square(bad)==0
            assert loss(d,d*p**3,motions(graph(bad),4))[2]==c4(d-1)+8*(d-1)
    print('PASS six regular padding graphs and modified seeds. A disjoint split loses exactly 24 at d=4.')
    # A 4-regular projective incidence board has no squares but has hexagons.
    # Cyclic difference set {0,1,3,9} over 13 points.
    A=[{(x+i)%13 for i in (0,1,3,9)} for x in range(13)]
    assert square(A)==0 and not simple_paths(graph(A))
    z=loss(4,52,powers(dp(A,6),6))
    assert z[2:4]==[0,0] and z[4]>0
    print('PASS deleting the no-six-cycle condition fails at d=4. Sixth deficit',z[4])
    a,b=5**3,7**3
    for n in range(a+a*b,a+a*b+2*a*b):
        i=(n-a)*pow(b,-1,a)%a
        j=(n-a-i*b)//a
        assert j>=0 and n==a+i*b+j*a
    assert all((a+i*a+j*a)%a!=1 for i in range(a) for j in range(a))
    print('PASS',2*a*b,'consecutive padding sizes. Equal blocks miss residue 1.')
if __name__=='__main__':
    stress();testseed()
