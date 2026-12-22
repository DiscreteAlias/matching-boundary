module
public import Ratio

@[expose] public section
noncomputable section
open Finset PowerSeries
namespace Boundary
variable {p u v : S} {h d : ℕ} {n y t V M : ℝ}

structure Cost (d : ℕ) (V M : ℝ) (u v : S) : Prop where
  vp : 0 ≤ V
  mp : 0 ≤ M
  a : Pos u
  b : Pos v
  u0 : constantCoeff u = 2*V
  v0 : constantCoeff v = 0
  g : u ≪ₚ C (2*V)*H d + C M*(X^2*Y d)
  r : v ≪ₚ C M*(X^2*Y d)

def paid (d : ℕ) (V t : ℝ) (p : S) (h i : ℕ) :=
  2*V/3 * (coeff i (H d)*t^i) * ac p h
def budget (d : ℕ) (M t : ℝ) (p : S) (h i : ℕ) :=
  M/5 * (coeff i (Y d)*t^i) * ac p (h-2)
def delta (h : ℕ) (p u v : S) := ∑ i ∈ range (h+1), term h u v p i
def Extremes (d : ℕ) (V M : ℝ) (u v : S) : Prop :=
   coeff 2 u ≤ 2*V*coeff 2 (H d) ∧ M ≤ coeff 2 v

namespace Cost
lemma usual (c : Cost d V M u v) (s : Scale h d n y t) (b : Good p n y h)
    {i : ℕ} (l : 1 ≤ i) (hi : i ≤ h) :
    |term h u v p i| ≤ paid d V t p h i +
      M * coeff i (X^2*Y d) / (i+2:ℝ) * ac p (h-i) := by
  have g := c.g i
  have r := c.r i
  rw [map_add,coeff_C_mul,coeff_C_mul] at g
  rw [coeff_C_mul] at r
  have a := c.a.nn i
  have j := c.b.nn i
  have w := (hp d).nn i
  have vp := c.vp
  have z := b.1 (h-i) (by omega)
  have dd : |coeff i u - coeff i v| ≤ 2*V*coeff i (H d)+M*coeff i (X^2*Y d) :=
    abs_le.mpr ⟨by linarith [show 0 ≤ 2*V*coeff i (H d) by positivity],by linarith⟩
  have k : (3:ℝ) ≤ i+2 := by exact_mod_cast (show 3 ≤ i+2 by omega)
  unfold term
  rw [abs_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos z,
    abs_of_pos (by positivity : 0 < (i:ℝ)+2)]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right dd (by positivity)) z.le).trans
  rw [add_div,add_mul]
  refine add_le_add ?_ le_rfl
  have e := mul_le_mul (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*V*coeff i (H d))
    (by norm_num : (0:ℝ)<3) k) (s.back b le_rfl le_rfl i hi) z.le (by positivity)
  unfold paid; linarith only [e]

lemma one (c : Cost d V M u v) (s : Scale h d n y t) (b : Good p n y h) :
    |term h u v p 1| ≤ paid d V t p h 1 := by
  have x := c.usual s b le_rfl s.hh
  rw [pow_two (X:S),mul_assoc (X:S),coeff_succ_X_mul] at x
  simpa using x

lemma two (c : Cost d V M u v) (s : Scale h d n y t) (b : Good p n y h) (hh : 2 ≤ h) :
    - (paid d V t p h 2) - M/4*ac p (h-2) ≤ term h u v p 2 ∧
    (Extremes d V M u v → term h u v p 2 ≤ paid d V t p h 2 - M/4*ac p (h-2)) := by
  have x := c.usual s b (by decide : 1 ≤ 2) hh
  rw [pow_two (X:S),mul_assoc (X:S),coeff_succ_X_mul,coeff_succ_X_mul] at x
  norm_num [Y] at x
  refine ⟨by linarith [(abs_le.mp x).1],?_⟩
  rintro ⟨g,r⟩
  unfold term paid
  have vp := c.vp
  have w := (hp d).nn 2
  have e := mul_le_mul_of_nonneg_left (s.back b le_rfl le_rfl 2 hh)
    (by positivity : 0 ≤ 2*V*coeff 2 (H d))
  have a := b.1 (h-2) (by omega)
  have q := mul_le_mul_of_nonneg_right (sub_le_sub g r) a.le
  norm_num
  linarith only [e,q,show 0 ≤ 2*V*coeff 2 (H d)*ac p (h-2) by positivity]

lemma later (c : Cost d V M u v) (s : Scale h d n y t) (b : Good p n y h)
    {i : ℕ} (l : 1 ≤ i) (hi : i+2 ≤ h) :
    |term h u v p (i+2)| ≤ paid d V t p h (i+2) + budget d M t p h i := by
  apply (c.usual s b (by omega) hi).trans
  rw [pow_two (X:S),mul_assoc (X:S),coeff_succ_X_mul,coeff_succ_X_mul,
      show h-(i+2) = h-2-i by omega]
  apply add_le_add le_rfl
  have k : (5:ℝ) ≤ ((↑(i+2:ℕ):ℝ)+2) := by exact_mod_cast (show 5 ≤ i+2+2 by omega)
  have w := (yp d).nn i
  have a := c.mp
  have e := mul_le_mul (div_le_div_of_nonneg_left (by positivity : 0 ≤ M*coeff i (Y d))
    (by norm_num : (0:ℝ)<5) k) (s.back b le_rfl (by omega : h-2 ≤ h) i (by omega))
    (b.1 (h-2-i) (by omega)).le (by positivity)
  unfold budget; linarith only [e]

lemma first (c : Cost d V M u v) (h : ℕ) (p : S) : term h u v p 0 = V*ac p h := by
  simp [term,c.u0,c.v0]

lemma paid_sum (s : Scale h d n y t) (b : Good p n y h) (vp : 0 ≤ V) :
    (∑ i ∈ range h, paid d V t p h (i+1)) ≤ V*ac p h*(6*y) := by
  have e := (s.tails h).1
  unfold ev at e; rw [sum_range_succ'] at e
  have x := b.1 h le_rfl
  have y' := s.yp
  have w : (∑ i ∈ range h, coeff (i+1) (H d)*t^(i+1)) ≤ 9*y := by
    rw [coeff_zero_eq_constantCoeff_apply,show constantCoeff (H d) = 1 by simp [H]] at e
    linarith
  unfold paid; rw [←sum_mul,←mul_sum]
  linarith only [mul_le_mul_of_nonneg_right w (mul_nonneg vp x.le)]

lemma budget_sum (s : Scale h d n y t) (b : Good p n y h) (mp : 0 ≤ M) :
    (∑ i ∈ range (h-2), budget d M t p h (i+1)) ≤ M/4*ac p (h-2)*(14*y) := by
  have e := (s.tails (h-2)).2
  unfold ev at e; rw [sum_range_succ'] at e
  rw [coeff_zero_eq_constantCoeff_apply,show constantCoeff (Y d) = 1 by simp [Y]] at e
  have x := b.1 (h-2) (by omega)
  unfold budget; rw [←sum_mul,←mul_sum]
  linarith only [mul_le_mul_of_nonneg_right e (mul_nonneg mp x.le)]

set_option maxHeartbeats 750000 in
theorem interval (c : Cost d V M u v) (s : Scale h d n y t)
    (b : Good p n y h) (hh : 2 ≤ h) :
    V*ac p h*(1-6*y) - M/4*ac p (h-2)*(1+14*y) ≤ delta h p u v ∧
    (Extremes d V M u v → delta h p u v ≤ V*ac p h*(1+6*y)-M/4*ac p (h-2)*(1-14*y)) := by
  have a := paid_sum s b c.vp
  have j := budget_sum s b c.mp
  obtain ⟨l,r⟩ := abs_le.mp (c.one s b)
  obtain ⟨x,z⟩ := c.two s b hh
  have err : |∑ i ∈ range (h-2), term h u v p (i+1+2)| ≤
      ∑ i ∈ range (h-2), (paid d V t p h (i+1+2)+budget d M t p h (i+1)) := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i hi => c.later s b (by omega) ?_
    simp at hi;omega
  rw [sum_add_distrib] at err
  obtain ⟨f,g⟩ := abs_le.mp err
  have front (w : ℕ → ℝ) : ∑ i ∈ range h, w (i+1) =
        (∑ i ∈ range (h-2), w (i+1+2))+w 2+w 1 := by
    conv_lhs => arg 1; rw [show h = (h-2+1)+1 by omega]
    rw [sum_range_succ',sum_range_succ']
  rw [front] at a
  unfold delta
  rw [sum_range_succ',c.first,front]
  exact ⟨by linarith only [a,j,l,x,f],fun o => by linarith only [a,j,r,z o,g]⟩

theorem small (c : Cost d V M u v) (s : Scale 1 d n y t)
    (b : Good p n y 1) (vp : 0 < V) : 0 < delta 1 p u v := by
  have a := paid_sum s b vp.le
  rw [sum_range_one] at a
  have x := (abs_le.mp (c.one s b)).1
  unfold delta
  rw [sum_range_succ',c.first,sum_range_one]
  have e := mul_pos (mul_pos vp (b.1 1 le_rfl)) (by linarith [s.yh] : 0 < 1-6*y)
  linarith
end Cost
