"""Exact finite controls, standard library only. Run python3 -B five/finite.py."""
from itertools import combinations
from math import comb, factorial
from random import Random

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def constants(n, d):
    w = n * (d-1)**2
    a = n+3-4*d
    l = a * (a+1-2*d)
    c = n+4-8*d
    h = (n+3-6*d)*(n+4-6*d) - 6*a*(d-1)
    t4 = (n+3-6*d)*((n+2-4*d)*n*(n+1-2*d)+2*w)+6*a*w
    t5 = c*t4 + 12*w*(l+(4*d-6)*(d-1))
    return t4, t5, c*h-12*(d-1)*l, 12*w*(4*d-6)*(d-1)


def predict(n, d, b):
    t4, t5, _, _ = constants(n, d)
    assert t4 % 24 == t5 % 120 == 0
    return t4//24+b, t5//120+(n-8*(d-1))*b


def bcount(rows):
    return sum(comb(len(x & y), 2) for x, y in combinations(rows, 2))


def rook(rows, k=6):
    """Count unordered matchings by processing rows and occupied column sets."""
    counts = {0: 1}
    for r in rows:
        nxt = counts.copy()
        for mask, ways in counts.items():
            if mask.bit_count() >= k:
                continue
            for col in r:
                bit = 1 << col
                if mask & bit == 0:
                    nxt[mask | bit] = nxt.get(mask | bit, 0) + ways
        counts = nxt
    result = [0]*(k+1)
    for mask, ways in counts.items():
        result[mask.bit_count()] += ways
    return result


def boards(s, degree):
    """Enumerate labelled regular boards once each by their rows."""
    options = [set(row) for row in combinations(range(s), degree)]

    def add(rows, budgets):
        if len(rows) == s:
            yield rows
            return
        for row in options:
            left = [z - (i in row) for i, z in enumerate(budgets)]
            if min(left) >= 0 and max(left) <= s-len(rows)-1:
                yield from add(rows + [row], left)
    yield from add([], [degree]*s)


def small():
    tallies = []
    for d in range(1, 6):
        count = 0
        for rows in boards(5, d):
            count += 1
            assert tuple(rook(rows)[4:6]) == predict(5*d, d, bcount(rows))
        tallies.append(count)
    assert tallies == [120, 2040, 2040, 120, 1]
    print("PASS. All", sum(tallies), "positive-degree regular labelled 5 by 5 boards.", tallies)

    def cycles(parts):
        out = []
        for s in parts:
            offset = len(out)
            out.extend({offset+i, offset+(i+1) % s} for i in range(s))
        return out
    # Distinguish normalizations with the same ten edges and d=2.
    g, h = cycles([5]), cycles([2,3])
    assert (bcount(g), bcount(h)) == (0, 1)
    assert (rook(g)[5], rook(h)[5]) == (2, 4)
    # Rectangle data alone no longer suffice at six on arbitrary regular graphs.
    g, h = cycles([6]), cycles([3,3])
    assert bcount(g) == bcount(h) == 0
    assert rook(g)[:6] == rook(h)[:6] and (rook(g)[6], rook(h)[6]) == (2, 4)
    print("PASS. C12 and two C6 components agree through size five. Size six gives 2 and 4.")


def columns(rows):
    cols = [set() for _ in range(1+max(j for r in rows for j in r))]
    for i, r in enumerate(rows):
        for j in r:
            cols[j].add(i)
    return cols


def corner_sums(rows):
    """Sum ordered 0-, 1- and 2-matchings after deleting each corner.
    Precompute sums of squared surviving degrees after deleting a pair on
    one side. For each corner subtract the two unwanted opposite labels.
    """
    cols = columns(rows)

    def after_delete(side, opposite):
        return {(u,v): sum((len(r)-(u in r)-(v in r))**2 for r in opposite)
                for u in range(len(side)) for v in range(u+1, len(side))}

    rr = after_delete(cols, rows)
    cc = after_delete(rows, cols)
    n = sum(map(len, rows))
    s0 = s1 = s2 = 0
    for i, ri in enumerate(rows):
        for y in ri:
            for x in ri-{y}:
                for j in cols[y]-{i}:
                    t = int(x in rows[j])
                    m = n-len(ri)-len(rows[j])-len(cols[x])-len(cols[y])+3+t
                    r2 = rr[min(x,y),max(x,y)]-(len(ri)-2)**2-(len(rows[j])-1-t)**2
                    c2 = cc[min(i,j),max(i,j)]-(len(cols[y])-2)**2-(len(cols[x])-1-t)**2
                    s0 += 1
                    s1 += m
                    s2 += m*(m+1)-r2-c2
    return s0, s1, s2


def irregular():
    rng = Random(19122026)
    for _ in range(140):
        r, c = rng.randint(5, 9), rng.randint(5, 9)
        cells = rng.sample(range(r*c), rng.randint(5, r*c-1))
        rows = [set() for _ in range(r)]
        for e in cells:
            rows[e//c].add(e % c)
        cols = columns(rows)
        d = max(map(len, rows+cols))
        n = len(cells)
        m = rook(rows, 5)
        # Sum endpoint deficits times four-matchings containing that edge.
        cost = 0
        for i, row in enumerate(rows):
            for x in row:
                residual = [s-{x} for j, s in enumerate(rows) if i != j]
                cost += (2*d-len(row)-len(cols[x]))*rook(residual, 3)[3]
        s0, s1, s2 = corner_sums(rows)
        assert s0 == sum((len(row)-1)*(len(cols[x])-1) for row in rows for x in row)
        assert 120*m[5] == (n+4-8*d)*24*m[4]+24*cost+12*s2
    print("PASS. 140 seeded boards of varying sizes check the extension identity with deficits.")


def plane(q):
    # Prime q only. Affine lines, directions, then line at infinity.
    assert q > 1 and all(q % i for i in range(2, q))
    rows = [{q*x+(s*x+t)%q for x in range(q)} | {q*q+s}
            for s in range(q) for t in range(q)]
    rows += [{q*x+y for y in range(q)} | {q*q+q} for x in range(q)]
    return rows+[set(range(q*q,q*q+q+1))]


def test_plane(q):
    d = q+1
    n = d*(q*q+q+1)
    p = plane(q)
    b = [row.copy() for row in p]
    b[0] ^= {0,1}
    b[1] ^= {0,1}
    result = []
    for rows in (p,b):
        assert all(len(r)==d for r in rows + columns(rows))
        s0, s1, s2 = corner_sums(rows)
        m2 = n*(n+1-2*d)
        m3 = (n+2-4*d)*m2+2*s0
        m4 = (n+3-6*d)*m3+6*s1
        m5 = (n+4-8*d)*m4+12*s2
        assert m4 % 24 == m5 % 120 == 0
        assert (m4//24, m5//120) == predict(n, d, bcount(rows))
        result.append(m5//120)
    assert bcount(p) == 0 and bcount(b) == 2*(q-1)
    assert result[1]-result[0] == 2*(q-1)*(n-8*(d-1))
    print("PASS. q =",q,"corner sums give",*result,"gap",result[1]-result[0])


def block_check(q):
    """Real q-parameter graphs using full blocks and a missing diagonal.
    Count by polynomial multiplication and inclusion-exclusion.
    """
    d = q+1
    n = d*(q*q+q+1)
    def poly(a,b,k):
        return comb(a,k)*comb(b,k)*factorial(k) if k>=0 else 0
    def mult(x,y):
        return [sum(x[i]*y[t-i] for i in range(t+1)) for t in range(6)]
    full = [poly(d,d,j) for j in range(6)]
    split = [full[j]+(d-1)*poly(d-1,d-2,j-2) for j in range(6)]
    s = d+1
    crown = [sum((-1)**i*comb(s,i)*poly(s-i,s-i,j-i) for i in range(j+1))
             for j in range(6)]
    for _ in range(q-2):
        crown = mult(crown, full)
    reg, irr = mult(crown,full), mult(crown,split)
    rectangles = (q-1)*comb(d,2)**2+comb(s,2)*comb(s-2,2)
    assert tuple(reg[4:6]) == predict(n,d,rectangles)
    _, base, k, loss = constants(n,d)
    v = 2*(d-1)
    assert 120*irr[5] >= base+k*v-loss
    assert irr[5] > reg[5] > predict(n,d,2*(q-1))[1]
    print("PASS. q =",q,"disjoint blocks, then one split row.",reg[5],irr[5])


if __name__ == "__main__":
    small()
    irregular()
    for q in (2,3,5,13):
        test_plane(q)
    for q in (12,13,16,25):
        block_check(q)
