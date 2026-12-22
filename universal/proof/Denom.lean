module
public import Signed
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
namespace Boundary
set_option maxHeartbeats 2000000
variable {h d : ℕ} {n x W y t : ℝ} {p u v : S}
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β}
lemma frontTwo (f : ℕ → ℝ) (hh : 2 ≤ h) :
    (∑ i ∈ range (h+1), f i) =
      (∑ i ∈ range (h-1), f (i+1+1))  + f 1 + f 0 := by
  rw [show h+1 = h-1+1+1 by omega]
  rw [sum_range_succ',sum_range_succ']

lemma Zone.restTwo {m : ℕ} (hh : 2 ≤ m) (mh : m ≤ h) (z : Zone h d n W x) (a : Scale h d n y t) (b : Good p n y h)
    {V M} (c : Cost d V M u v) :
    |delta m p u v - (term m u v p 1+term m u v p 0)| ≤ (W*x)^2*(4*V+4*M)*ac p m := by

  let f := fun i => coeff i u * rate d ^ i + coeff i v * rate d ^ i
  have pos (i) : 0 ≤ f i := add_nonneg (mul_nonneg (c.a.nn i) (pow_nonneg (bench z.hd).tp.le _))
    (mul_nonneg (c.b.nn i) (pow_nonneg (bench z.hd).tp.le _))
  have o : (∑ i ∈ range (m-1), f (i+1+1)) ≤ 4*V+4*M := by
    have g : (∑ i ∈ range (m+1), f i) ≤ 4*V+4*M := by
      unfold f;rw [sum_add_distrib]; exact c.cold z.hd m
    rw [frontTwo f hh] at g
    linarith only [g,pos 0,pos 1]
  have front : delta m p u v - (term m u v p 1+term m u v p 0) = ∑ i ∈ range (m-1), term m u v p (i+1+1) := by
    rw [delta,frontTwo _ hh];ring
  rw [front]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left o
    (pow_nonneg (mul_nonneg (by linarith [z.wp]) z.xp.le) _)) (b.1 _ mh).le)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have l := mem_range.mp hi
  let r := i+1+1
  have hi' : r ≤ m := by unfold r;omega
  have j := c.a.nn r
  have k := c.b.nn r
  have md : |coeff r u - coeff r v| / ((r:ℝ)+2) ≤ coeff r u + coeff r v := by
    apply le_trans (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) r]))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have o' := (a.back b le_rfl mh r hi').trans (mul_le_mul_of_nonneg_left
    (z.shrink a (show 2 ≤ r by unfold r;omega)) (b.1 m mh).le)
  change |term m u v p r| ≤ _*f r*_
  rw [term,abs_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos (show 0 < (r:ℝ)+2 by positivity),abs_of_pos (b.1 _ (by omega))]
  apply (mul_le_mul md o' (b.1 _ (by omega)).le (by positivity)).trans
  exact le_of_eq (by unfold f;ring)



end Boundary
namespace Universal.Bridge.Test
open Boundary Boundary.Board
variable {d : ℕ} {M : ℝ} (z : Test d M)
set_option maxHeartbeats 4000000
def lowRate := delta (z.h-4) z.P z.u z.v / (2*z.A 2*z.x^2)

lemma derivativeBound : Bd (fun z : Test d M => z.lowRate) := by
  have k : Bd (fun z : Test d M => (width d*((z.h:ℝ)/z.n/z.x))^2*
      (8*qd d*z.x^2+8*qd d^2*z.m/p d)*z.r 2*z.r 3/2) := by
    have a := bxr (M:=M) (d:=d)
    with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact bm | apply br;omega | apply Bd.mul | apply Bd.pow | apply Bd.div | apply Bd.add
  have h : Bd (fun z : Test d M => z.lowRate -
      (qd d*z.r 2*z.r 3-a1 (qd d)*z.x*z.r 2*z.r 3*z.r 4)) := by
    apply k.dom
    intro z
    have hx := z.xp
    have pp := pp z.hd
    have aa := z.Ap 2
    have w := z.tr.band.restTwo (show 2 ≤ z.h-4 by have := z.hh;omega) (Nat.sub_le _ _)
      z.tr.scale (z.tr.scale.good z.tr.bound) z.cost
    have v : term (z.h-4) z.u z.v z.P 1+term (z.h-4) z.u z.v z.P 0 =
        (qd d*z.r 2*z.r 3-a1 (qd d)*z.x*z.r 2*z.r 3*z.r 4)*(2*z.A 2*z.x^2) := by
      norm_num [term,z.cost.u0,z.cost.v0,z.first]
      rw [show z.h-4-1=z.h-5 by omega]
      change _*z.A 5+_*z.A 4 = _
      rw [z.link 4,z.link 3,z.link 2]
      ring
    rw [lowRate,div_sub' (by positivity : 2*z.A 2*z.x^2 ≠ 0),mul_comm (2*z.A 2*z.x^2),←v,abs_div,
      abs_of_pos (by positivity : 0 < 2*z.A 2*z.x^2)]
    apply (div_le_div_of_nonneg_right w (by positivity)).trans
    rw [show ac z.P (z.h-4) = z.A 4 from rfl,z.link 3,z.link 2]
    unfold m
    apply le_of_eq
    field_simp
    <;> ring
  have g := h.add (((((Bd.fixe (qd d)).mul (br 2 (by decide))).mul (br 3 (by decide)))).sub
    (((((Bd.fixe (a1 (qd d))).mul bx).mul (br 2 (by decide))).mul (br 3 (by decide))).mul (br 4 (by decide))))
  simpa only [sub_add_cancel] using g
