"""Finite research controls. Run with Python 3.11+ and assertions enabled.

Degree two: enclose all graphs by coefficientwise bounds, exhibit the last
failure, and use the published all_k theorem for the infinite tail.
Degree five: signs for ONE PAIR FAMILY ONLY. This cannot establish the
last failure or imply monotonicity. All graph sizes count edges.
No external packages, files or network connections are required.
"""
if not __debug__:
    raise SystemExit("Use Python without -O. Assertions are required.")
from collections import Counter
from functools import lru_cache
from math import comb, factorial, lcm

@lru_cache(None)
def expand(hist):
    # Coefficients of product (1+r*x)^hist[r]. Zero counts contribute 1.
    p = [1]
    for r, count in enumerate(hist):
        if r:
            for _ in range(count):
                p = [a+r*b for a,b in zip(p+[0],[0]+p)]
    return p

def polynomials(d, offsets):
    # A cyclic difference set and a copy with one row split into 1 and d-1.
    v = d*d-d+1
    assert len(offsets)==d and offsets[0]==0
    assert {(x-y)%v for x in offsets for y in offsets if x!=y}==set(range(1,v))
    masks=[sum(1<<((i+t)%v) for t in offsets) for i in range(v)]
    groups=[Counter(), Counter()]
    # For a column set S, group rows according to |N(row) intersect S|.
    # Two graphs differ only in the first row.
    first=masks[0]
    tail=masks[1:]
    for s in range(1<<v):
        size = s.bit_count()
        hist = [0]*(d+1)
        for m in tail:
            hist[(m&s).bit_count()]+=1
        a = (first&s).bit_count()
        b = s & 1
        hist[a]+=1
        groups[0][size,tuple(hist)]+=1
        hist[a]-=1
        hist[b]+=1
        hist[a-b]+=1
        groups[1][size,tuple(hist)]+=1
    # Inclusion-exclusion on the image of a choice of j rows. Cancel all
    # choices with a repeated column. Groups can have multiplicity > 1.
    out=[]
    for counts in groups:
        p=[0]*(v+1)
        for (size,hist),weight in counts.items():
            for j,a in enumerate(expand(hist)[:v+1]):
                if j>=size:
                    p[j]+=weight*a*(-1)**(j-size)*comb(v-size,j-size)
        assert p[0]==1 and p[1]==v*d and min(p)>=0
        out.append(p)
    regular=[comb(d,i)**2*factorial(i) for i in range(d+1)]
    p,s=out
    assert s[2]-p[2]==d-1 and s[3]-p[3]==(d-1)*(v*d-3*d+2)
    return p,s,regular

def power_end(p,m,k,width):
    # P*(P^m)' = m P' P^m. Keep a sliding window.
    assert p[0]==1 and m>=0
    r=len(p)-1
    buf=[1]+[0]*max(r,width)
    weights=[(p[i],(m+1)*i) for i in range(1,r+1)]
    for j in range(1,k+1):
        val=sum((b-j)*a*y for (a,b),y in zip(weights,buf))
        c,remainder=divmod(val,j)
        assert c>=0 and remainder==0
        buf=[c]+buf[:-1]
    return buf[:width]

def compare(n,k,polys):
    P,S,R=polys
    assert n%P[1]==n%R[1]==0 and n>=P[1]
    g=sum(u*v for u,v in zip(S,power_end(P,n//P[1]-1,k,len(S))))
    r=power_end(R,n//R[1],k,1)[0]
    return (g>r)-(g<r)



def cycle(n,k):
    return 0 if k<0 or 2*k>n else n*comb(n-k,k)//(n-k)
def extrema(n,k):
    assert n>=6 and n%2==0
    a,f=(n//4,[1]) if n%4==0 else ((n-6)//4,[1,6,9,2])
    r=sum(x*y for x,y in zip(power_end([1,4,2],a,k,len(f)),f))
    g=cycle(n-2,k)+2*cycle(n-2,k-1)
    return r,g

K = 9
ONE = (1,) + (0,) * K


def multiply(a, b):
    return tuple(sum(a[j] * b[i-j] for j in range(i+1)) for i in range(K+1))


def attach(previous, earlier):
    # Do not take the selected edge, or take it and discard its neighbors.
    return (1,) + tuple(previous[i] + earlier[i-1] for i in range(1, K+1))


def envelope(op, candidates):
    return tuple(map(op, zip(*candidates)))


def bounds(limit):
    # P_s = P_{s-1} + x P_{s-2}, C_s = P_{s-1} + x P_{s-3}.
    paths = [ONE, (1, 1) + (0,) * (K-1)]
    for s in range(2, limit+1):
        paths.append(attach(paths[-1], paths[-2]))
    cycles = {s: attach(paths[s-1], paths[s-3]) for s in range(4, limit+1, 2)}
    upper_regular = {0: ONE}
    lower_any = [ONE]
    lower_leaf = {}
    for n in range(1, limit+1):
        # Select one path component. The remaining components are unrestricted.
        lower_leaf[n] = envelope(min, [
            multiply(paths[s], lower_any[n-s]) for s in range(1, n+1)
        ])
        # Unrestricted graphs can instead start with a cycle.
        lower_any.append(envelope(min, [lower_leaf[n]] + [
            multiply(cycles[s], lower_any[n-s]) for s in range(4, n+1, 2)
        ]))
        if n >= 4 and n % 2 == 0:
            upper_regular[n] = envelope(max, [
                multiply(cycles[s], upper_regular[n-s])
                for s in range(4, n+1, 2) if n-s in upper_regular
            ])
    return upper_regular, lower_leaf


def component_census(limit):
    # Independent direct enumeration of component multisets with no pruning.
    parts = [(s,False,tuple(comb(s+1-j,j) if 2*j <= s+1 else 0
                            for j in range(K+1))) for s in range(1,limit+1)]
    parts += [(s,True,tuple(cycle(s,j) for j in range(K+1)))
              for s in range(4,limit+1,2)]
    parts.sort()
    count=Counter()
    high, low={},{}
    def visit(n,start,poly,regular):
        count[n]+=1
        if regular:
            high[n]=max(high.get(n,-1),poly[K])
        else:
            low[n]=min(low.get(n,poly[K]),poly[K])
        for i in range(start,len(parts)):
            s,c,p=parts[i]
            if n+s>limit:
                break
            visit(n+s,i,multiply(poly,p),regular and c)
    visit(0,0,ONE,True)
    return count,high,low


def cap_two():
    # One nontrivial path is necessary and sufficient for an active
    # vertex below the cap. Regular comparators have only even cycles.
    # No monotonicity premise is used. For the infinite tail see
    # https://github.com/DiscreteAlias/matching-boundary/blob/main/proof/Boundary.lean
    upper,lower=bounds(458)
    count,r,g=component_census(32)
    for n in range(6,33,2):
        assert (r[n],g[n])==extrema(n,9)==(upper[n][9],lower[n][9])
    print('Nine-matchings. Positive difference means strict separation.')
    for n in (24,26,28,30,32):
        print(n, 'types',count[n], 'regular max',r[n], 'leaf min',g[n], 'difference',g[n]-r[n])
    assert g[26]>r[26] and g[28]<r[28] and g[30]>r[30]
    for k,last in [(7,16),(8,20),(9,28)]:
        # Lower witness from squares (possibly with one hexagon) versus
        # a cycle and a two-edge path. The pairs need not be unique.
        x,y=extrema(last,k)
        assert y<=x
        tail=((k-2)*(k-3)+3)//4 + 64*(k-2)
        for n in range(last+2,tail,2):
            assert upper[n][k]<lower[n][k], (k,n)
        print('k',k,'witness at',last,'R',x,'G',y,'strict above it up to Lean tail at',tail)


def cap_five():
    offsets=(0,1,4,14,16)
    # Negative control. A non-difference set breaks the square-free check.
    try:
        polynomials(5,(0,1,2,14,16))
    except AssertionError:
        pass
    else:
        raise AssertionError("Bad shifts accepted")
    polys=polynomials(5,offsets)
    B=lcm(polys[0][1],polys[2][1])
    assert B==525
    print('Degree five. Each sign is for the specified pair only.')
    for k in (1024,2048,4096,8192):
        x=k*k-6*k
        lo=x//B*B
        hi=lo+B
        a,b=compare(lo,k,polys),compare(hi,k,polys)
        print('k',k,'quadratic plus linear',x,'lower',lo,a,'upper',hi,b)
        assert a<0<b


if __name__=='__main__':
    cap_two()
    cap_five()
