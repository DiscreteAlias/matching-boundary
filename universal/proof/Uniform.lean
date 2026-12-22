module
public import Interpolate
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

def slack := z.error-z.x*z.r 2*z.r 3*z.r 4*M/14
def extra := z.x*z.error + z.r 2*cFive (qd d)/10+z.x*z.r 2*z.r 3*M/12
lemma left (a : z.x*M*z.r 2 ≤ 1) (b : z.x*M*z.r 4 ≤ 1) :
    z.value+z.x*z.next+z.x^2*z.slack ≤ z.total := by
  have e : 0 ≤ z.excess := sub_nonneg.mpr z.ue
  have u := z.cost.a.nn 4
  have q := mul_pos z.xp (z.rp 2)
  have t := mul_pos (mul_pos q z.xp) (z.rp 3)
  have u1 := mul_le_mul_of_nonneg_left z.ub q.le
  have u2 := mul_le_mul_of_nonneg_left z.uc (mul_pos (mul_pos t z.xp) (z.rp 4)).le
  have u3 := mul_le_mul_of_nonneg_right a e
  have u4 := mul_le_mul_of_nonneg_right b (mul_nonneg t.le u)
  rw [z.signed,slack,wiggle]
  unfold excess at *
  linarith only [e,u1,u2,u3,u4,mul_nonneg t.le u]
lemma right (a : z.excess=0) (b : coeff 4 z.u ≤ M) :
    z.total ≤ z.value+z.x*(z.next+z.extra) := by
  have t := mul_pos z.xp (z.rp 2)
  have u := mul_pos (mul_pos t z.xp) (z.rp 3)
  rw [z.signed,extra,wiggle,a]
  linarith only [mul_le_mul_of_nonneg_left b u.le,
    mul_nonneg t.le (z.cost.a.nn 3),mul_nonneg (mul_pos (mul_pos u z.xp) (z.rp 4)).le (z.cost.a.nn 5)]
lemma valueBound : Bd (fun z : Test d M => z.value) := by
  have h := dBd (d:=d) (M:=M)
  unfold value head0
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma slackBound : Bd (fun z : Test d M => z.slack) := by
  have a := errorBound (d:=d) (M:=M)
  unfold slack
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
lemma extraBound : Bd (fun z : Test d M => z.extra) := by
  have a := errorBound (d:=d) (M:=M)
  unfold extra
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bt;omega | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg
end Test

lemma Bd.precomp {ι κ : Type*} {f : ι → ℝ} (h : Bd f) (w : κ → ι) : Bd (fun z => f (w z)) := by
  obtain ⟨b,p,q⟩ := h
  exact ⟨b,p,fun z => q (w z)⟩
structure Rel (d : ℕ) (M C : ℝ) where
  z : Test d M
  w : ℝ
  ctrl : |w| ≤ C
  a : 0 < 1+z.x^2*w

namespace Rel
variable {C : ℝ} (r : Rel d M C)
def sh := 1+r.z.x^2*r.w
def num := r.z.k*(r.sh*r.z.total)
def low := (r.z.next+r.z.x*r.z.slack+r.z.x*r.w*(r.z.value+r.z.x*r.z.next+r.z.x^2*r.z.slack))/p d
def atEq := (r.z.slack+r.w*(r.z.value+r.z.x*r.z.next+r.z.x^2*r.z.slack))/(p d)^2
def hi := (r.z.next+r.z.extra+r.z.x*r.w*(r.z.value+r.z.x*(r.z.next+r.z.extra)))/p d
lemma lower (a : r.z.x*M*r.z.r 2 ≤ 1) (b : r.z.x*M*r.z.r 4 ≤ 1) :
    r.z.k*r.z.value+r.low ≤ r.num ∧
    r.z.k*(r.z.next/p d)+r.atEq ≤ r.z.k*(r.num-r.z.k*r.z.value) := by
  have f : r.z.k*r.sh*(r.z.value+r.z.x*r.z.next+r.z.x^2*r.z.slack) ≤ r.num :=
    (mul_le_mul_of_nonneg_left (r.z.left a b) (mul_pos r.z.kp r.a).le).trans_eq (mul_assoc _ _ _)
  have h := Test.pp r.z.hd
  have w := r.z.kp
  constructor
  · apply le_trans _ f
    apply le_of_eq
    unfold low sh Test.x
    field_simp
    <;> ring
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub f (le_refl (r.z.k*r.z.value))) w.le)
  apply le_of_eq
  unfold atEq sh Test.x
  field_simp
  <;> ring
lemma upper (e : r.z.excess=0) (u : coeff 4 r.z.u ≤ M) : r.num ≤ r.z.k*r.z.value+r.hi := by
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (r.z.right e u) r.a.le) r.z.kp.le).trans
  have h := Test.pp r.z.hd
  have w := r.z.kp
  apply le_of_eq
  change r.z.k*(r.sh*_) = _
  unfold hi sh Test.x
  field_simp
  <;> ring

lemma bounded :
    Bd (fun r : Rel d M C => r.low) ∧ Bd (fun r : Rel d M C => r.atEq) ∧
      Bd (fun r : Rel d M C => r.hi) := by
  have a : Bd (fun r : Rel d M C => r.w) := Bd.use fun r => r.ctrl
  have b := Test.valueBound.precomp (@Rel.z d M C)
  have c := Test.nextBound.precomp (@Rel.z d M C)
  have e := Test.bx.precomp (@Rel.z d M C)
  have f := Test.slackBound.precomp (@Rel.z d M C)
  have g := Test.extraBound.precomp (@Rel.z d M C)
  unfold low atEq hi
  refine ⟨?_,?_,?_⟩ <;> with_reducible repeat' first | apply Bd.fixe | assumption | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow

theorem uniform (hd : 4 ≤ d) (M C : ℝ) :
    ∃ (W : ℝ) (K : ℕ), 0 ≤ W ∧ ∀ r : Rel d M C, K ≤ r.z.h →
    r.z.k*r.z.value-W ≤ r.num ∧
    r.z.k*(r.z.next/p d)-W ≤ r.z.k*(r.num-r.z.k*r.z.value) ∧
    (r.z.excess = 0 → coeff 4 r.z.u ≤ M → r.num ≤ r.z.k*r.z.value+W) := by
  obtain ⟨⟨a,ha,l⟩,⟨b,hb,t⟩,⟨c,hc,u⟩⟩ := bounded (d:=d) (M:=M) (C:=C)
  obtain ⟨p1,_,i⟩ := (Bd.fixe M).mul (Test.br (M:=M) (d:=d) 2 (by decide))
  obtain ⟨p2,_,j⟩ := (Bd.fixe M).mul (Test.br (M:=M) (d:=d) 4 (by decide))
  obtain ⟨k1,s1⟩ := late hd p1
  obtain ⟨k2,s2⟩ := late hd p2
  refine ⟨a+b+c,k1+k2,by positivity,fun r h => ?_⟩
  have f : r.z.x*p1 ≤ 1 := s1 r.z.h (by omega)
  have g : r.z.x*p2 ≤ 1 := s2 r.z.h (by omega)
  obtain ⟨q,w⟩ := r.lower (by linarith only [f,mul_le_mul_of_nonneg_left (abs_le.mp (i r.z)).2 r.z.xp.le])
    (by linarith only [g,mul_le_mul_of_nonneg_left (abs_le.mp (j r.z)).2 r.z.xp.le])
  refine ⟨by linarith only [q,(abs_le.mp (l r)).1,hb,hc],
    by linarith only [w,(abs_le.mp (t r)).1,ha,hc],fun e z => ?_⟩
  linarith only [r.upper e z,(abs_le.mp (u r)).2,ha,hb]
end Rel

