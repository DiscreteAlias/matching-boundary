"""Optional higher-memory cross-check of the 21-column examples."""
from endpoints import polynomials
from finite import rook, bcount
from attack import power

if not __debug__:
    raise SystemExit('Enable Python assertions.')
offsets=(0,1,4,14,16)
P,S,R=polynomials(5,offsets)
base=[{(j+x)%21 for x in offsets} for j in range(21)]
other=[set(row) for row in base]
other[0].remove(0)
other.append({0})
for rows,poly in [(base,P),(other,S),([set(range(5)) for _ in range(5)],R)]:
    assert rook(rows,len(poly)-1)==poly
    print('PASS. Full polynomial with',len(rows),'rows and',bcount(rows),'squares.')
for k in (1024,2048,4096,8192):
    lo=(k*k-6*k)//525*525
    for n,sign in [(lo,-1),(lo+525,1)]:
        a=power(P,n//105-1,k)
        diff=sum(y*a[k-j] for j,y in enumerate(S))-power(R,n//25,k)[k]
        assert (diff>0)-(diff<0)==sign
    print('PASS. Full-vector recurrence at k',k,'lower',lo,'upper',lo+525)
