module
public import RatioError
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
variable (z : Test d M)
def L (d j : ℕ) := b d+c d j-t2 (qd d)
def m2 (j : ℕ) := c d j*L d j-t2 (qd d)*(b d-L d (j+1))+p d*z.s+t3 (qd d)
def inv2 (j : ℕ) := L d j ^2-z.m2 j
def m3 (j : ℕ) := c d j*z.m2 j-t2 (qd d)*(p d*z.s-b d*L d (j+1)+z.inv2 (j+1))+t3 (qd d)*(b d-L d (j+1)-L d (j+2))+2*qd d*p d*z.θ-w4 (qd d) z.θ
def f1 (j : ℕ) := b d+c d j*z.H j-t2 (qd d)*z.rpair j+z.x*(p d*z.s+t3 (qd d)*z.rtriple j)+z.x^2*z.g j+z.x^3*z.tail j
def z1 (j : ℕ) := -(z.f1 j*z.r j)
def aStep (j : ℕ) := b d+p d*z.s*z.x+z.m*z.z1 (j+1)
def bStep (j : ℕ) := z.aStep j*z.r (j+2)+z.z1 (j+2)
def f2 (j : ℕ) := c d j*z.f1 j-t2 (qd d)*z.aStep j+p d*z.s+t3 (qd d)*z.rtriple j+z.x*z.g j+z.x^2*z.tail j
def z2 (j : ℕ) := -(z.f2 j*z.r j)-L d j*z.z1 j
def aStep2 (j : ℕ) := p d*z.s+(b d+p d*z.s*z.x)*z.z1 (j+1)+z.z2 (j+1)
def bStep2 (j : ℕ) := z.aStep2 j*z.r (j+2)+(b d-L d (j+1))*z.z1 (j+2)+z.z2 (j+2)
def f3 (j : ℕ) := c d j*z.f2 j-t2 (qd d)*z.aStep2 j+t3 (qd d)*z.bStep j+z.g j+z.x*z.tail j
def z3 (j : ℕ) := -(z.f3 j*z.r j)-z.m2 j*z.z1 j-L d j*z.z2 j
def aStep3 (j : ℕ) := p d*z.s*z.z1 (j+1)+b d*z.z2 (j+1)+z.z3 (j+1)
def f4 (j : ℕ) := c d j*z.f3 j-t2 (qd d)*z.aStep3 j+t3 (qd d)*z.bStep2 j+2*qd d*p d*z.θ*z.z1 (j+1)-w4 (qd d) z.θ*(z.bStep j*z.r (j+3)+z.z1 (j+3))+z.tail j

lemma hStep (j : ℕ) : z.H j = 1+z.x*z.f1 j := z.expandH j
lemma ir1 (j : ℕ) : z.r j = 1+z.x*z.z1 j := by
  unfold z1;linear_combination z.Hr j - z.r j*z.hStep j
lemma ar1 (j : ℕ) : z.rpair j = 1+z.x*z.aStep j := by
  unfold rpair aStep;linear_combination z.m*z.ir1 (j+1)+z.mx
lemma tr1 (j : ℕ) : z.rtriple j = 1+z.x*z.bStep j := by
  unfold rtriple bStep;linear_combination z.r (j+2)*z.ar1 j+z.ir1 (j+2)
lemma hs2 (j : ℕ) : z.f1 j = L d j + z.x*z.f2 j := by
  conv_lhs => rw [f1]
  rw [f2,L]
  linear_combination c d j*z.hStep j-t2 (qd d)*z.ar1 j
lemma ir2 (j : ℕ) : z.z1 j = -L d j+z.x*z.z2 j := by
  conv_lhs => rw [z1]
  rw [z2]
  linear_combination -z.r j*z.hs2 j-L d j*z.ir1 j
lemma ar2 (j : ℕ) : z.aStep j = b d-L d (j+1)+z.x*z.aStep2 j := by
  rw [aStep,aStep2]
  linear_combination z.ir2 (j+1)+z.z1 (j+1)*z.mx
lemma tr2 (j : ℕ) : z.bStep j = b d-L d (j+1)-L d (j+2)+z.x*z.bStep2 j := by
  rw [bStep,bStep2]
  linear_combination z.r (j+2)*z.ar2 j+(b d-L d (j+1))*z.ir1 (j+2)+z.ir2 (j+2)
lemma hs3 (j : ℕ) : z.f2 j = z.m2 j+z.x*z.f3 j := by
  conv_lhs => rw [f2]
  rw [f3,m2]
  linear_combination c d j*z.hs2 j-t2 (qd d)*z.ar2 j+t3 (qd d)*z.tr1 j
lemma ir3 (j : ℕ) : z.z2 j = z.inv2 j+z.x*z.z3 j := by
  conv_lhs => rw [z2]
  rw [z3,inv2]
  linear_combination -z.r j*z.hs3 j-z.m2 j*z.ir1 j-L d j*z.ir2 j
lemma ar3 (j : ℕ) : z.aStep2 j = p d*z.s-b d*L d (j+1)+z.inv2 (j+1)+z.x*z.aStep3 j := by
  rw [aStep2,aStep3]
  linear_combination b d*z.ir2 (j+1)+z.ir3 (j+1)
lemma hs4 (j : ℕ) : z.f3 j = z.m3 j+z.x*z.f4 j := by
  conv_lhs => rw [f3]
  rw [f4,m3,g]
  linear_combination c d j*z.hs3 j-t2 (qd d)*z.ar3 j+t3 (qd d)*z.tr2 j+
    2*qd d*p d*z.θ*z.ir1 (j+1)-w4 (qd d) z.θ*(z.r (j+3)*z.tr1 j+z.ir1 (j+3))
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
lemma bdrpair (j : ℕ) (hj : j ≤ 8) : Bd (fun z : Test d M => z.rpair j) := by
  unfold rpair
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdrtriple (j : ℕ) (hj : j ≤ 7) : Bd (fun z : Test d M => z.rtriple j) := by
  unfold rtriple
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdrpair;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdg (j : ℕ) (hj : j ≤ 6) : Bd (fun z : Test d M => z.g j) := by
  unfold g w4
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdrtriple;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdm2 (j : ℕ) (hj : j ≤ 8) : Bd (fun z : Test d M => z.m2 j) := by
  unfold m2
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdinv2 (j : ℕ) (hj : j ≤ 8) : Bd (fun z : Test d M => z.inv2 j) := by
  unfold inv2
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdm2;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdm3 (j : ℕ) (hj : j ≤ 6) : Bd (fun z : Test d M => z.m3 j) := by
  unfold m3 w4
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdm2;omega | apply bdinv2;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdf1 (j : ℕ) (hj : j ≤ 6) : Bd (fun z : Test d M => z.f1 j) := by
  unfold f1
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdrpair;omega | apply bdrtriple;omega | apply bdg;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdz1 (j : ℕ) (hj : j ≤ 6) : Bd (fun z : Test d M => z.z1 j) := by
  unfold z1
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdf1;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdaStep (j : ℕ) (hj : j ≤ 5) : Bd (fun z : Test d M => z.aStep j) := by
  unfold aStep
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdz1;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdbStep (j : ℕ) (hj : j ≤ 4) : Bd (fun z : Test d M => z.bStep j) := by
  unfold bStep
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdz1;omega | apply bdaStep;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdf2 (j : ℕ) (hj : j ≤ 5) : Bd (fun z : Test d M => z.f2 j) := by
  unfold f2
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdrtriple;omega | apply bdg;omega | apply bdf1;omega | apply bdaStep;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdz2 (j : ℕ) (hj : j ≤ 5) : Bd (fun z : Test d M => z.z2 j) := by
  unfold z2
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdz1;omega | apply bdf2;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdaStep2 (j : ℕ) (hj : j ≤ 4) : Bd (fun z : Test d M => z.aStep2 j) := by
  unfold aStep2
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdz1;omega | apply bdz2;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdbStep2 (j : ℕ) (hj : j ≤ 3) : Bd (fun z : Test d M => z.bStep2 j) := by
  unfold bStep2
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdz1;omega | apply bdz2;omega | apply bdaStep2;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdf3 (j : ℕ) (hj : j ≤ 4) : Bd (fun z : Test d M => z.f3 j) := by
  unfold f3
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdg;omega | apply bdbStep;omega | apply bdf2;omega | apply bdaStep2;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdz3 (j : ℕ) (hj : j ≤ 4) : Bd (fun z : Test d M => z.z3 j) := by
  unfold z3
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdm2;omega | apply bdz1;omega | apply bdz2;omega | apply bdf3;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdaStep3 (j : ℕ) (hj : j ≤ 3) : Bd (fun z : Test d M => z.aStep3 j) := by
  unfold aStep3
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdz1;omega | apply bdz2;omega | apply bdz3;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma bdf4 (j : ℕ) (hj : j ≤ 3) : Bd (fun z : Test d M => z.f4 j) := by
  unfold f4 w4
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bdz1;omega | apply bdbStep;omega | apply bdbStep2;omega | apply bdf3;omega | apply bdaStep3;omega | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg

