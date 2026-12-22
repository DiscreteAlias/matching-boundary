module
public import Jets
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
open Boundary Boundary.Board
namespace Universal.Bridge
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {d : ℕ} {M : ℝ}
namespace Test
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable (z : Test d M)

def main := qd d*(z.H 0*z.H 1-z.m)+z.x*(-a1 (qd d)*z.H 1+8*qd d^2*z.rpair 1) +
    z.x^2*((cFour (qd d)+z.D)/8-c6 (qd d)*z.rtriple 1) +
    z.x^3*((-qd d*z.D-cFive (qd d)/10)*z.r 2+c7 (qd d)*z.rtriple 1*z.r 4)
def value := head0 (qd d) z.s z.D
def next := head1 (qd d) z.s z.D z.θ
lemma nextFormula :
    z.next = p d*correction (qd d) z.s z.θ-8*qd d*z.value := by
  unfold next value head0 head1 p correction;ring
def prodErr := z.f4 0+z.f4 1+z.f2 0*z.f2 1+L d 0*z.f3 1+L d 1*z.f3 0
lemma prod4 :
    z.H 0*z.H 1 = 1+z.x*(L d 0+L d 1)+z.x^2*(z.m2 0+z.m2 1+L d 0*L d 1)+
      z.x^3*(z.m3 0+z.m3 1+L d 0*z.m2 1+L d 1*z.m2 0)+z.x^4*z.prodErr := by
  unfold prodErr
  rw [z.hStep 0,z.hStep 1,z.hs2 0,z.hs2 1,z.hs3 0,z.hs3 1,z.hs4 0,z.hs4 1]
  ring
def coreErr := qd d*z.prodErr - a1 (qd d)*z.f3 1+8*qd d^2*z.aStep3 1 -
    c6 (qd d)*z.bStep2 1 + (-qd d*z.D-cFive (qd d)/10)*z.z1 2+
    c7 (qd d)*(z.bStep 1*z.r 4+z.z1 4)
lemma dBd : Bd (fun z : Test d M => z.D) := Bd.use fun z => z.bd
lemma coreBound : Bd (fun z : Test d M => z.coreErr) := by
  have t := dBd (d:=d) (M:=M)
  unfold coreErr prodErr
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdf4;omega | apply bdf2;omega | apply bdf3;omega | apply bdaStep3;omega | apply bdbStep2;omega | apply bdz1;omega | apply bdbStep;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma nextBound : Bd (fun z : Test d M => z.next) := by
  have t := dBd (d:=d) (M:=M)
  unfold next head1
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg

lemma cancellations :
    qd d*(L d 0+L d 1-b d)-a1 (qd d)+8*qd d^2 = 0 ∧
    qd d*(z.m2 0+z.m2 1+L d 0*L d 1-p d*z.s)-a1 (qd d)*L d 1+
    8*qd d^2*(b d-L d 2)+(cFour (qd d)+z.D)/8-c6 (qd d) = z.value ∧
    qd d*(z.m3 0+z.m3 1+L d 0*z.m2 1+L d 1*z.m2 0)-a1 (qd d)*z.m2 1+
    8*qd d^2*(p d*z.s-b d*L d 2+z.inv2 2)-
    c6 (qd d)*(b d-L d 2-L d 3) -qd d*z.D-cFive (qd d)/10+c7 (qd d) = z.next := by
  simp only [value,next,head0,head1,cFour,cFive,m3,inv2,m2,L,c,b,p,t2,t3,w4,t4,c6,c7,a1,
    Nat.cast_add,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem mainOrder :
    z.main = z.x^2*(z.value+z.x*z.next+z.x^2*z.coreErr) := by
  have A : z.H 1=1+z.x*L d 1+z.x^2*z.m2 1+z.x^3*z.f3 1 := by
    rw [z.hStep,z.hs2,z.hs3];ring
  have B : z.rpair 1=1+z.x*(b d-L d 2)+z.x^2*(p d*z.s-b d*L d 2+z.inv2 2)+z.x^3*z.aStep3 1 := by
    rw [z.ar1,z.ar2,z.ar3];norm_num;ring
  have C : z.rtriple 1=1+z.x*(b d-L d 2-L d 3)+z.x^2*z.bStep2 1 := by
    rw [z.tr1,z.tr2];norm_num;ring
  have D : z.rtriple 1*z.r 4=1+z.x*(z.bStep 1*z.r 4+z.z1 4) := by
    linear_combination z.r 4*z.tr1 1+z.ir1 4
  rw [main,coreErr,z.prod4,z.mx,A,B,mul_assoc (c7 _) (z.rtriple 1),D,C,z.ir1 2]
  obtain ⟨l,m,n⟩ := z.cancellations
  linear_combination z.x*l+z.x^2*m+z.x^3*n

