"""Checks for 'Beyond the sixth matching'. Python 3.10+ with no dependencies.
This checks exact identities on finite instances and scalar arithmetic.
It does not establish the universal graph theorem. Lengths are edge counts.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb
from random import Random
if not __debug__: raise SystemExit("Please run without -O")

# The first routine evaluates Z by ordinary deletion of a vertex and
# separately sums the simple paths. We multiply the formal identity by Z.
def product7(a,b):
    return tuple(sum(a[i]*b[j-i] for i in range(j+1)) for j in range(7))

one=(1,0,0,0,0,0,0)
def messages(d):
    B=[1]
    for i in range(1,7):
        B.append(-(d-1)*sum(x*y for x,y in zip(B,reversed(B))))
    Q=[1]
    for i in range(1,7):
        Q.append(-d*sum(x*y for x,y in zip(Q,reversed(B[:i]))))
    powers=[one]
    for _ in range(7): powers.append(product7(B,powers[-1]))
    return [product7(Q,t) for t in powers]

def path_test(L,R,edges,d,perturb=False):
    n=len(edges)
    nbr=[set() for i in range(L+R)]
    for i,j in edges:
        nbr[i].add(j+L)
        nbr[j+L].add(i)
    assert sum(map(len,nbr))==2*n
    lam=[d-len(s) for s in nbr]
    assert min(lam)>=0
    V=sum(len(v)*w for v,w in zip(nbr,lam))
    @lru_cache(None)
    def matching(mask):
        if not mask: return (1,)+(0,)*7
        v=(mask&-mask).bit_length()-1
        mask^=1<<v
        a=list(matching(mask))
        for w in nbr[v]:
            if mask>>w&1:
                b=matching(mask^(1<<w))
                for j in range(7):a[j+1]+=b[j]
        return tuple(a)
    full=(1<<(L+R))-1
    Z=matching(full)
    fb=messages(d)
    lhs=tuple(2*(i+1)*Z[i+1] for i in range(7))
    rhs=[2*n*v for v in product7(fb[1],Z)]
    def dfs(path,mask):
        l=len(path)-1
        v=path[-1]
        if l:
            b=sum(i in nbr[v] for i in path[:-2])
            if perturb:b=0  # adversarial control, dropping all closing edges
            wt=(-1)**(l-1)*(lam[v]+b)
            p=matching(mask)
            if l==1:
                r=product7(fb[1],p)
                for i in range(6):rhs[i+1]+=lam[path[0]]*r[i]
            if wt:
                r=product7(fb[l+1],p)
                for i in range(7-l):rhs[i+l]+=wt*r[i]
        if l<6:
            for w in nbr[v]:
                if mask>>w&1:dfs(path+(w,),mask^(1<<w))
    for i in range(L+R):dfs((i,),full^(1<<i))
    assert n*(n-2*d+1)+V==2*Z[2]
    return lhs==tuple(rhs)

def path_suite():
    cells=list(product(range(3),range(4)))
    for i in range(1<<12):
        assert path_test(3,4,[p for j,p in enumerate(cells) if i>>j&1],4)
    rng=Random(20261219)
    for i in range(120):
        n=rng.randrange(4,9)
        bd=list(product(range(n),repeat=2))
        rng.shuffle(bd)
        sample=bd[:rng.randrange(n,3*n+1)]
        d=max(max(sum(e[j]==v for e in sample) for v in range(n)) for j in [0,1])
        assert path_test(n,n,sample,max(d,2))
    sq=list(product(range(2),repeat=2))
    assert path_test(2,2,sq,2) and not path_test(2,2,sq,2,True)
    print("Path identity through degree 6 after multiplying by 2Z: 4096 boards (3 by 4), 120 seeded boards, square mutation rejected.")

# Exact cap-two program. A state is indexed by total edges and whether
# it contains a path. At each stage only the allowed component types so
# far may occur. Discard coefficientwise dominated vectors in the same
# state: every future multiplication preserves the comparison.
def poly(m,cycle,k):
    p=[comb(m-j+1,j) if 0<=2*j<=m+1 else 0 for j in range(k+1)]
    if cycle:
        for j in range(2,k+1):
            if m-j-1>=j-2: p[j]-=comb(m-j-1,j-2)
    return p

def mul(a,b):
    return tuple(sum(a[i]*b[j-i] for i in range(j+1)) for j in range(len(a)))

def extremal(n0,k):
    def solve(maximize):
        f=[[{},{}] for i in range(n0+1)]
        f[0][0][(1,)+(0,)*k]=()
        def dominates(a,b):
            return all(x>=y for x,y in zip(a,b)) if maximize else all(x<=y for x,y in zip(a,b))
        for s in range(1,n0+1):
            for cycle in (True,False):
                if cycle and (s<4 or s%2):continue
                if maximize and not cycle:continue
                q=poly(s,cycle,k)
                for n in range(s,n0+1):
                    for flag in (0,1):
                        dst=f[n][flag or not cycle]
                        for a,types in f[n-s][flag].items():
                            b=mul(a,q)
                            if any(dominates(c,b) for c in dst):continue
                            for c in [c for c in dst if dominates(b,c)]:del dst[c]
                            dst[b]=types+((s,'C' if cycle else 'P'),)
        return [((max if maximize else min)((b[k],m) for b,m in D[int(not maximize)].items()) if D[int(not maximize)] else None) for D in f]
    return solve(True), solve(False)

def alltypes(bound,k):
    # Independent path recurrence, cycle by including or excluding an edge.
    z=(1,)+(0,)*k
    paths=[z,(1,1)+(0,)*(k-1)]
    for m in range(2,bound+1):
        paths.append(tuple(a+b for a,b in zip(paths[-1],(0,)+paths[-2])))
    types=[(m,False,paths[m]) for m in range(1,bound+1)]
    for m in range(4,bound+1,2):
        types.append((m,True,tuple(a+b for a,b in zip(paths[m-1],(0,)+paths[m-3]))))
    types.sort()
    counts=[0]*(bound+1)
    upper=[-1]*(bound+1)
    lower=[10**18]*(bound+1)
    def enum(m,i,p,reg):
        counts[m]+=1
        if reg: upper[m]=max(upper[m],p[k])
        else: lower[m]=min(lower[m],p[k])
        for j in range(i,len(types)):
            r,c,v=types[j]
            if m+r>bound:break
            enum(m+r,j,mul(p,v),reg and c)
    enum(0,0,z,True)
    return counts,upper,lower

def degree_suite():
    a,b=extremal(64,7)
    counts,r,g=alltypes(32,7)
    assert counts[32]==28947
    for n in range(4,33,2):
        assert (r[n],g[n])==(a[n][0],b[n][0])
    assert (r[16],g[16],r[18],g[18])==(128,100,696,736)
    assert all(a[n][0]<b[n][0] for n in range(18,65,2))
    print('Cap two at seven. Direct component enumeration agrees with dominance pruning through 32 edges.')
    print('Even n, regular max, minimum with a leaf')
    for n in range(14,65,2):print(n,a[n][0],b[n][0])

def scalar_suite():
    # Positive Taylor coefficients imply (H(u)-1)/u is increasing.
    u=F(5,128)
    assert F(1,29)*F(21,20)**2<F(1,20)
    assert F(32,29)*F(21,20)**2<F(5,4)
    assert (1+u)**5/(1-u)<1+7*u and (1+u)**9/(1-u)**2<1+14*u
    # L variables in scaled units n/32.
    c=[F(1)]
    for i in range(1,6):
        c.append(F(32,i)*(c[-1]-sum(F(comb(2*j+2,j+1),j+2)*c[i-1-j] for j in range(1,i,2))))
    assert c==[1,32,480,F(13312,3),F(83120,3),F(588288,5)]
    for l in range(1,7):
        for i in range(6-l):
            j=6-l-i
            assert F((2*l+3+i)*(l+i+1),l+i+2)<c[j]/c[j-1]
    assert c[4]/c[3]>F(9,2) and c[3]/c[2]>9
    assert F(25,4)-F(123,5*9)>F(7,2)
    gap=c[5]-F(10,3)*c[4]-F(9,2)*c[3]-F(33,5)*c[2]-F(32,3)*c[1]-F(65,7)*c[0]
    assert gap==F(571859,315)
    print("Scalar checks passed. Seventh normalized margin at the lower-ratio vector:",gap)

def pair(n,k):
    assert n%4==0 and n>=2*k
    a=n//4
    # Path on n edges versus a disjoint union of n/4 squares.
    return comb(n+1-k,k)-sum(comb(a,j)*2**j*comb(a-j,k-2*j)*4**(k-2*j) for j in range(k//2+1))

def pair_suite():
    for k,n in [(20,112),(40,428),(80,1656),(160,6516),(320,25836),(640,102876),(1024,262908)]:
        assert pair(n,k)<0<pair(n+4,k)
        print('Two specified graphs only. k =',k,'reversal at',n,'separation at',n+4)
    # Explicit test inside the asymptotic lower region and the upper region.
    k=1024
    h=k-2
    for n in [130000,328000]:
        S=F(h*(h-1),4)
        if n==130000:assert 64*h<=n<=S-128*h and pair(n,k)<0
        else:assert n>=S+64*h and pair(n,k)>0

if __name__=='__main__':
    scalar_suite()
    degree_suite()
    path_suite()
    pair_suite()
