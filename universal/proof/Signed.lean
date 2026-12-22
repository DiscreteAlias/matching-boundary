module
public import Principal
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

def front := term z.h z.u z.v z.P 5 + term z.h z.u z.v z.P 4 + lead z.h z.P z.u z.v
def total := delta z.h z.P z.u z.v / (2*z.A 2)
def rest := (delta z.h z.P z.u z.v-z.front)/(2*z.A 2*z.x^2)
def excess := coeff 2 z.u-cFour (qd d)
def wiggle := z.excess/8 + z.x*z.r 2*(cFive (qd d)-coeff 3 z.u)/10+
    z.x^2*z.r 2*z.r 3*coeff 4 z.u/12 -
    z.x^3*z.r 2*z.r 3*z.r 4*coeff 5 z.u/14
def error := z.rest + z.coreErr -
    (coeff 4 z.v-l6 (qd d)*z.n)*z.r 2*z.r 3/12+
    (coeff 5 z.v-l7 (qd d)*z.n)*z.x*z.r 2*z.r 3*z.r 4/14

lemma link0 : z.A 0 = z.A 2*z.H 0*z.H 1/z.x^2 := by
  have := z.Ap 2;have := z.Ap 1;have := z.xp
  unfold H;norm_num;field_simp
lemma link1 : z.A 1 = z.A 2*z.H 1/z.x := by
  have := z.Ap 2;have := z.xp;unfold H;norm_num;field_simp
lemma restBound : Bd (fun z : Test d M => z.rest) := by
  have h : Bd (fun z : Test d M => (width d*((z.h:ℝ)/z.n/z.x))^6*
      (8*qd d*z.x^2+8*qd d^2*z.m/p d)*z.H 0*z.H 1/2) := by
    have r := bxr (M:=M) (d:=d)
    with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
  apply h.dom
  intro z
  have xp := z.xp; have pp := pp z.hd; have aa := z.Ap 2
  have m := z.tr.band.rest6 (show 6 ≤ z.h by have := z.hh;omega) z.tr.scale
    (z.tr.scale.good z.tr.bound) z.cost
  rw [rest,abs_div,abs_of_pos (by positivity : 0 < 2*z.A 2*z.x^2)]
  apply (div_le_div_of_nonneg_right m (by positivity)).trans
  have s : ac z.P z.h = z.A 2*z.H 0*z.H 1/z.x^2 := z.link0
  rw [s]
  apply le_of_eq
  unfold Test.m
  field_simp
  <;> ring
theorem errorBound : Bd (fun z : Test d M => z.error) := by
  have h : Bd (fun z : Test d M => coeff 4 z.v-l6 (qd d)*z.n) := Bd.use fun z => z.hv4
  have f : Bd (fun z : Test d M => coeff 5 z.v-l7 (qd d)*z.n) := Bd.use fun z => z.hv5
  have a := coreBound (d:=d) (M:=M);have b := restBound (d:=d) (M:=M)
  unfold error
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg

lemma splitFront :
    z.front = 2*qd d*z.A 0 - 2*a1 (qd d)*z.A 1+
      (coeff 2 z.u-(2*qd d^2*z.n-z.D))/4*z.A 2 -
      (coeff 3 z.u-(20*qd d^3*z.n-10*qd d*z.D))/5*z.A 3+
      (coeff 4 z.u-coeff 4 z.v)/6*z.A 4-
      (coeff 5 z.u-coeff 5 z.v)/7*z.A 5 := by
  norm_num [front,lead,term,z.cost.u0,z.cost.v0,z.first,z.hv2,z.hv3,A]
  ring

lemma rawMain :
    z.front*z.x^2 = 2*z.A 2*(z.main+z.x^2*z.wiggle+z.x^4*(
      -(coeff 4 z.v-l6 (qd d)*z.n)*z.r 2*z.r 3/12+
      (coeff 5 z.v-l7 (qd d)*z.n)*z.x*z.r 2*z.r 3*z.r 4/14)) := by
  have v := z.xp
  rw [z.splitFront,z.link0,z.link1,z.link 4,z.link 3,z.link 2]
  unfold main wiggle excess rtriple rpair m c6 c7 p l6 l7
  field_simp
  <;> ring

theorem signed :
    z.total = z.value+z.x*z.next+z.x^2*z.error+z.wiggle := by
  have v := z.xp
  have w := z.Ap 2
  have e : z.rest*(2*z.A 2*z.x^2)=delta z.h z.P z.u z.v-z.front :=
    div_mul_cancel₀ _ (by positivity)
  have f := z.rawMain
  rw [z.mainOrder] at f
  rw [total,div_eq_iff (by positivity : 2*z.A 2 ≠ 0)]
  apply mul_right_cancel₀ (pow_ne_zero 2 v.ne')
  unfold error
  linear_combination f - z.x^2*e

