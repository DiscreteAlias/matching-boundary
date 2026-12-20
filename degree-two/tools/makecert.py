"""Optional independent discovery of positive polynomial identities.
Only Lean's ring and positivity proofs are relied on by the export."""
import sympy as s
from pathlib import Path
x,y=s.symbols("x y")
def pol(k,n):
    den=(n-4)*(n-k-3)*(n-k-4)
    num=(n-8)*(k-2)*(k-3)
    u=s.prod(k-i for i in range(4,8))
    v=(n-k-8)**4
    p=(n-8)*s.prod(n-k-i for i in range(5,9))
    l=u*(n-16)
    return den,num,u,v,p,l
def theorem(name,v,expression,expanded):
    poly=s.Poly(expanded,*v,domain=s.QQ)
    den,int_poly=poly.clear_denoms(convert=True)
    assert min(int_poly.coeffs())>0 and int_poly.TC()>0
    rhs=str(int_poly.as_expr()).replace('**','^')
    ins=' '.join('(h%s : 0 ≤ %s)'%(i,i) for i in v)
    return f"""theorem {name} ({' '.join(map(str,v))} : ℝ) {ins} :
    0 < {expression} := by
  rw [show {expression} = ({rhs}) / {den} by unfold {unfold}; ring]
  positivity
"""
def head():
    return """module
public import Cut
@[expose] public section
noncomputable section
namespace Two
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

"""
def tail(name,vs,k,n,a,kt,nt,at,small=False):
    global unfold
    D,Q,U,V,A,B=pol(k,n)
    if small:
        unfold='D Q'
        return theorem(name,vs,f'D {kt} {nt} - {at} * Q {kt} {nt}',D-a*Q)
    unfold='V U'
    o=theorem(name+'V',vs,f'V {kt} {nt} - {at} * U {kt}',V-a*U)
    unfold='cut D Q V U pair'
    return o+theorem(name+'C',vs,f'cut {kt} {nt} {at}',(D-a*Q)*(V-a*U)-a*(a-1)*Q*U/2)
for b in range(2):
    t=8 if b==0 else 16
    k=x+t
    n=(k*k+3*k+10-8*b+y)/4
    kt=f'(x+{t})';nt=f'(({kt}^2+3*{kt}+{10-8*b}+y)/4)';at='(('+nt+'-'+str(2*b)+')/4)'
    code=head()+tail('above'+str(b),(x,y),k,n,(n-2*b)/4,kt,nt,at)
    Path(f'proof/Top{b}.lean').write_text(code)
code=head()
for i,j in enumerate([10,12,16,20,24,30,36,42,48,54,62,70],4):
    code+=tail('end'+str(i),(x,),i,x+j,(x+j)/4,str(i),f'(x+{j})',f'((x+{j})/4)',i<8)
Path('proof/Low.lean').write_text(code)
code=head()
for c in range(-10,10,2):
    t=40 if c==8 else 14 if c==6 else 8
    k=x+t; n=(k*k+3*k+c)/4
    a=n/4;D,Q,U,V,A,B=pol(k,n)
    kt=f'(x+{t})'; nt=f'(({kt}^2+3*{kt}+({c}))/4)'
    unfold='lowerMargin Q A pair B D U'
    code+=theorem('cross'+str(c+10),(x,),f'lowerMargin {kt} {nt}',Q*(a*A+a*(a-1)*B/2)-D*A)
Path('proof/Touch.lean').write_text(code)
