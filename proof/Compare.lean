module
public import Error

@[expose] public section
noncomputable section
open Finset PowerSeries
namespace Boundary
variable {p u v : S} {h d : ℕ} {n y t V M : ℝ}

def critical (d h : ℕ) := ((d:ℝ)-1)*h*((h:ℝ)-1)/4
lemma scale_of (hd : 2 ≤ d) (hh : 1 ≤ h) (gl : 32*(d:ℝ)*h ≤ n) :
    ∃ y t, Scale h d n y t := by
  have g : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
  have a : (0:ℝ)<h := by exact_mod_cast hh
  have b := lt_of_lt_of_le (by positivity) gl
  let y := (d:ℝ)*h/n
  have yh : y ≤ 1/32 := (div_le_iff₀ b).mpr (by linarith)
  have p : 0 < n*(1-3*y) := mul_pos b (by linarith)
  exact ⟨y,h/(n*(1-3*y)),hd,hh,b,by unfold y; positivity,yh,by positivity,
    mul_div_cancel₀ _ b.ne',mul_div_cancel₀ _ p.ne'⟩

theorem upper_margin (s : Scale h d n y t) (f : critical d h + 32*d*(h:ℝ) ≤ n) :
    critical d h * (1+14*y) < n*(1-6*y)*(1-3*y)^2 := by
  have a := s.yp
  have b := s.yh
  have q : critical d h ≤ n*(1-32*y) := by linarith [s.ey]
  have r := mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ 1+14*y)
  have w : (1-32*y)*(1+14*y) < (1-6*y)*(1-3*y)^2 := by
    linarith only [sq_nonneg y,a,mul_nonneg (by linarith : 0 ≤ 1-32*y) (sq_nonneg y)]
  linarith only [r,mul_lt_mul_of_pos_left w s.np]

theorem lower_margin (s : Scale h d n y t) (f : n+64*d*(h:ℝ) ≤ critical d h) :
    n*(1+6*y)*(1+3*y)^2 < critical d h * (1-14*y) := by
  have a := s.yp
  have b := s.yh
  have q : n*(1+64*y) ≤ critical d h := by linarith [s.ey]
  have g : 0 ≤ 1-32*y := by linarith
  have r := mul_le_mul_of_nonneg_right q (by linarith : 0 ≤ 1-14*y)
  have w : (1+6*y)*(1+3*y)^2 < (1+64*y)*(1-14*y) := by
    linarith only [a,mul_nonneg g a.le,mul_nonneg g (sq_nonneg y)]
  linarith only [r,mul_lt_mul_of_pos_left w s.np]

lemma sandwich (s : Scale h d n y t) (b : Good p n y h) (hh : 2 ≤ h) :
    (n*(1-3*y))^2 * ac p (h-2) ≤ (h:ℝ)*(h-1)*ac p h ∧
    (h:ℝ)*(h-1)*ac p h ≤ (n*(1+3*y))^2*ac p (h-2) := by
  obtain ⟨x,z⟩ := b.2 (h-2) (by omega)
  obtain ⟨i,j⟩ := b.2 (h-1) (by omega)
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  rw [show h-2+1=h-1 by omega,Nat.cast_sub hh,Nat.cast_ofNat] at x z
  rw [Nat.sub_add_cancel (by omega),Nat.cast_sub (by omega),Nat.cast_one] at i j
  have h1 : 0 ≤ (h:ℝ)-1 := by linarith
  have l := s.yp
  have a := s.np
  constructor
  · linarith only [mul_le_mul_of_nonneg_left x (mul_nonneg a.le (by linarith [s.yh] : 0≤1-3*y)),
      mul_le_mul_of_nonneg_left i h1]
  linarith only [mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ n*(1+3*y)),
      mul_le_mul_of_nonneg_left j h1]

set_option maxHeartbeats 800000 in
theorem positive (s : Scale h d n y t) (b : Good p n y h)
    (c : Cost d V (2*n*((d:ℝ)-1)^2) u v) (gap : 2*((d:ℝ)-1) ≤ V)
    (f : critical d h + 32*d*(h:ℝ) ≤ n) : 0 < delta h p u v := by
  have dh : (2:ℝ) ≤ d := by exact_mod_cast s.dh
  have dd : 0 < (d:ℝ)-1 := by linarith
  have y0 := s.yp
  have n0 := s.np
  have x := b.1 h le_rfl
  have hy := s.yh
  by_cases l : h=1
  · subst h; exact c.small s b (by linarith)
  have hh : 2 ≤ h := by have := s.hh;omega
  apply lt_of_lt_of_le _ (c.interval s b hh).1
  apply sub_pos.mpr
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right gap x.le)
    (by linarith : 0 ≤ 1-6*y))
  have a := mul_le_mul_of_nonneg_right (sandwich s b hh).1
    (by positivity : 0 ≤ 2*n*((d:ℝ)-1)^2*(1+14*y))
  have q := mul_lt_mul_of_pos_right (upper_margin s f)
    (by positivity : 0 < n*((d:ℝ)-1)*ac p h)
  unfold critical at q
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n*(1-3*y))^2 by positivity)
  linarith only [a,q]

set_option maxHeartbeats 800000 in
theorem negative (s : Scale h d n y t) (b : Good p n y h) (hh : 2 ≤ h)
    (c : Cost d (2*((d:ℝ)-1)) (2*n*((d:ℝ)-1)^2) u v)
    (o : Extremes d (2*((d:ℝ)-1)) (2*n*((d:ℝ)-1)^2) u v)
    (f : n+64*d*(h:ℝ) ≤ critical d h) : delta h p u v < 0 := by
  have dh : (2:ℝ) ≤ d := by exact_mod_cast s.dh
  have dd : 0 < (d:ℝ)-1 := by linarith
  have x := b.1 h le_rfl
  have n0 := s.np
  have y0 := s.yp
  have z : 0 ≤ 1-14*y := by linarith [s.yh]
  apply lt_of_le_of_lt ((c.interval s b hh).2 o)
  apply sub_neg.mpr
  have a := mul_le_mul_of_nonneg_right (sandwich s b hh).2
    (by positivity : 0 ≤ 2*n*((d:ℝ)-1)^2*(1-14*y))
  have q := mul_lt_mul_of_pos_right (lower_margin s f)
    (by positivity : 0 < n*((d:ℝ)-1)*ac p h)
  unfold critical at q
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n*(1+3*y))^2 by positivity)
  linarith only [a,q]
