module
public import Scale3
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
namespace Boundary.Cubic.Trial
set_option maxHeartbeats 2000000
variable {M : ℝ}
def core (z : Trial M) :=
  4*F (z.h+2)-28*a 0 z-2*a 0 z*a 1 z+32*w 0 z*a 2 z
lemma refineCore : Tendsto core (lim M) (𝓝 984) := by
  have t := (((((shift (M:=M) 0 (by decide)).const_mul (-28)).add
    ((((next (M:=M) 0 (by decide)).add (next 1 (by decide))).add
      ((shift 0 (by decide)).mul (shift 1 (by decide)))).const_mul (-2))).add
    (((wtNext 0 (by decide)).add ((wt 0 (by decide)).mul (shift 2 (by decide)))).const_mul 32)).sub_const 4)
  norm_num at t
  refine t.congr' (Eventually.of_forall fun z => ?_)
  unfold core F H; push_cast;ring

def tail (z : Trial M) := z.n*((Board.width 3*z.x)^5*(4*4+4*(8*z.n)))
lemma tail0 : Tendsto tail (lim M) (𝓝 0) := by
  have y := (((hx2 (M:=M)).mul ((x0 (M:=M)).pow 3)).const_mul 16).add
    ((((hx2 (M:=M)).pow 2).mul x0).const_mul 32)
  have u := y.const_mul (Board.width 3 ^5)
  norm_num at u
  refine u.congr' (Eventually.of_forall fun z => ?_)
  rw [←z.nx];unfold tail;ring

def rad (z : Trial M) := z.tail + M*|w 0 z-2| + M*|w 0 z*(a 2 z/z.n)| +
   |z.core-984| + 2100*|w 0 z*w 2 z/6-2/3|
lemma rad0 : Tendsto rad (lim M) (𝓝 0) := by
  have u := ((((tail0 (M:=M)).add (((wt 0 (by decide)).sub_const 2).abs.const_mul M)).add
    (((wt 0 (by decide)).mul (smallA 2 (by decide))).abs.const_mul M)).add
      (refineCore.sub_const 984).abs).add
    (((((wt 0 (by decide)).mul (wt 2 (by decide))).div_const 6).sub_const (2/3)).abs.const_mul 2100)
  norm_num at u
  change Tendsto (fun z : Trial M => z.rad) _ _; simpa [rad] using u
theorem uniform (M : ℝ) : ∃ h₀ : ℕ, ∀ z : Trial M, h₀ ≤ z.h → z.rad < 1 := by
  have v := (rad0 (M:=M)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨s,h,j⟩ := v
  obtain ⟨b,k⟩ := mem_atTop_sets.mp h
  exact ⟨b,fun z r => j (k z.h r)⟩

def drift (n : ℝ) (u v : S) := coeff 2 u + (8*n - coeff 2 v)
def fee3 (n : ℝ) (u v : S) := coeff 3 u + (160*n - coeff 3 v)
def sixth (n : ℝ) (u v : S) := (coeff 4 u - coeff 4 v)/n
def estimate (z : Trial M) (u v : S) :=
  4*(z.n-F (z.h+2))+z.core + w 0 z*drift z.n u v/4 -
  w 0 z*(a 2 z/z.n)*fee3 z.n u v/5 + (w 0 z*w 2 z/6)*sixth z.n u v

lemma link (z : Trial M) (i : ℕ) (hi : i ≤ 3) :
    ac z.p (z.h-(i+1)) = a i z*ac z.p (z.h-i)/z.n := by
  have hh := z.tr.band.hh
  have t := z.tr.step_eq (j:=z.h-1-i) (by omega)
  rw [show z.h-1-i+1=z.h-i by omega,show z.h-1-i=z.h-(i+1) by omega] at t
  rw [eq_div_iff z.np.ne',a,show z.h-1-i=z.h-(i+1) by omega,t,mul_comm]

lemma exactFive (z : Trial M) {u v : S}
    (q : Cost 3 4 (8*z.n) u v) (f : coeff 1 u = 84) (g : coeff 1 v = 0) :
    z.n*(term z.h u v z.p 4 + lead z.h z.p u v)/ac z.p z.h = z.estimate u v := by
  have l1 := z.link 0 (by decide);have l2 := z.link 1 (by decide)
  have l3 := z.link 2 (by decide);have l4 := z.link 3 (by decide)
  norm_num at l1 l2 l3 l4
  have nn := z.np
  have pp := z.tr.pos le_rfl
  unfold lead term estimate core w drift fee3 sixth
  norm_num [l4,l3,l2,l1,q.u0,q.v0,f,g]
  field_simp
  ring

lemma bound (z : Trial M) {u v : S}
    (q : Cost 3 4 (8*z.n) u v) (f : coeff 1 u = 84) (g : coeff 1 v = 0) :
    |z.n*delta z.h z.p u v/ac z.p z.h - z.estimate u v| ≤ z.tail := by
  have l := z.tr.band.rest5 z.tr.scale (z.tr.scale.good z.tr.bound) q
  have p := z.tr.pos le_rfl
  rw [←z.exactFive q f g,←sub_div,←mul_sub,abs_div,abs_mul,abs_of_pos z.np,abs_of_pos p]
  apply (div_le_iff₀ p).mpr
  unfold tail; rw [mul_assoc z.n]
  exact mul_le_mul_of_nonneg_left l z.np.le
lemma wpos (z : Trial M) (i : ℕ) (hi : i ≤ 2) : 0 ≤ w i z :=
  div_nonneg (mul_nonneg (z.rough i (by omega)).pos (z.rough (i+1) (by omega)).pos) z.np.le
lemma bias (z : Trial M) {u v : S} (l : |drift z.n u v| ≤ M) (c : |fee3 z.n u v| ≤ M)
    {D : ℝ} (d : |D| ≤ 2100) :
    |(z.core-984)+(w 0 z-2)*drift z.n u v/4 - w 0 z*(a 2 z/z.n)*fee3 z.n u v/5 +
    (w 0 z*w 2 z/6-2/3)*D| ≤ z.rad-z.tail := by
  apply le_trans (abs_add_le _ _)
  have b := mul_le_mul_of_nonneg_left l (abs_nonneg (w 0 z - 2))
  have e := mul_le_mul_of_nonneg_left c (abs_nonneg (w 0 z * (a 2 z/z.n)))
  have y := mul_le_mul_of_nonneg_left d (abs_nonneg (w 0 z*w 2 z/6-2/3))
  have m := (abs_nonneg _).trans l
  rw [sub_eq_add_neg]
  apply le_trans (add_le_add (abs_add_le _ _) (le_refl _))
  apply le_trans (add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _))
  rw [abs_neg,abs_div,abs_div,abs_mul (w 0 z-2),abs_mul (_*_/_-_),abs_mul (_*_)]
  norm_num only [Nat.cast_ofNat, abs_of_pos (show (0:ℝ)<5 by norm_num), abs_of_pos (show (0:ℝ)<4 by norm_num)]
  unfold rad
  linarith only [b,e,y,mul_nonneg (abs_nonneg (w 0 z-2)) m,mul_nonneg (abs_nonneg (w 0 z*(a 2 z/z.n))) m]

lemma signs (z : Trial M) {u v : S}
    (q : Cost 3 4 (8*z.n) u v) (f : coeff 1 u = 84) (g : coeff 1 v = 0)
    (l : |drift z.n u v| ≤ M) (c : |fee3 z.n u v| ≤ M) (small : z.rad < 1) :
    (0 ≥ delta z.h z.p u v → -2089 ≤ sixth z.n u v →
      z.n-F (z.h+2)+(drift z.n u v-720)/8 < 13) ∧
    (z.n-F (z.h+2) ≤ 10 → drift z.n u v = 720 → sixth z.n u v ≤ -2078 →
      delta z.h z.p u v < 0) := by
  have s := abs_le.mp (z.bound q f g)
  unfold estimate at s
  have m := div_nonneg (mul_nonneg (z.wpos 0 (by decide)) (z.wpos 2 (by decide)))
    (show (0:ℝ) ≤ 6 by norm_num)
  have y := z.tr.pos le_rfl
  constructor
  · intro a b
    have j := (abs_le.mp (z.bias l c (D:=-2089) (by norm_num))).1
    have e := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos z.np.le a) y.le
    linarith only [e,j,small,s.1,mul_le_mul_of_nonneg_left b m]
  · intro a b h
    have j := (abs_le.mp (z.bias l c (D:=-2078) (by norm_num))).2
    by_contra! t
    have e := div_nonneg (mul_nonneg z.np.le t) y.le
    linarith only [e,j,small,s.2,mul_le_mul_of_nonneg_left h m,a,b]
