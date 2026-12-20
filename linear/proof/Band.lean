module
public import Blocks
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary
variable {h d : ℕ} {n x W y t : ℝ} {p u v : S}
set_option maxHeartbeats 1200000

def line (d h : ℕ) := critical d h + (4-(d:ℝ))*h
structure Wide (d : ℕ) (W : ℝ) : Prop where
  hd : 2 ≤ d
  wd : 128*(d:ℝ) ≤ W
  wf : Board.fee d ≤ W

structure Zone (h d : ℕ) (n W x : ℝ) extends Wide d W where
  hh : 5 ≤ h
  np : 0 < n
  xp : 0 < x
  nx : n*x = h
  small : 1024*d*(W*x) ≤ 1
  lo : 1 ≤ d*(n*x^2)
  hi : n*x^2 ≤ 8
  win : |n-critical d h| ≤ W*h

lemma Wide.dr (w : Wide d W) : (2:ℝ) ≤ d := by exact_mod_cast w.hd
lemma Wide.wp (w : Wide d W) : 1 ≤ W := by linarith [w.wd,w.dr]
lemma Wide.dp (w : Wide d W) : (0:ℝ) < d := by linarith [w.dr]
lemma Wide.wd' (w : Wide d W) : (d:ℝ) ≤ W := by linarith [w.wd,w.dr]

theorem Wide.zone (w : Wide d W) (hbig : 8192*W*d ≤ (h:ℝ))
    (b : |n-critical d h| ≤ W*h) : Zone h d n W (h/n) := by
  have hd := w.dr
  have hp := w.wp
  have a := w.wd
  have b1 : W ≤ W*d := by nlinarith
  have j : 5 ≤ h := by exact_mod_cast (show (5:ℝ) ≤ h by linarith)
  have l : (0:ℝ)<h := by linarith
  obtain ⟨b2,b3⟩ := abs_le.mp b
  unfold critical at b2 b3
  have i : (h:ℝ)*h ≤ 8*n := by
    have m : W*8+2 ≤ (h:ℝ) := by linarith
    linarith only [b2,mul_le_mul_of_nonneg_right m l.le,
      mul_le_mul_of_nonneg_right hd (show 0 ≤ (h:ℝ)*(h-1) by nlinarith)]
  have e : n ≤ d*((h:ℝ)*h) := by
    have m : W ≤ (h:ℝ) := by linarith
    linarith only [b3,mul_le_mul_of_nonneg_right m l.le,
      mul_le_mul_of_nonneg_right hd (sq_nonneg (h:ℝ)),mul_le_mul_of_nonneg_right hd l.le,l,sq_nonneg (h:ℝ)]
  have u : 0<n := by nlinarith
  have y : n*((h:ℝ)/n)^2 = h*(h:ℝ)/n := by field_simp
  refine ⟨w,j,u,by positivity,mul_div_cancel₀ _ u.ne',?_,?_,?_,b⟩
  · rw [←mul_div_assoc,←mul_div_assoc]
    apply (div_le_iff₀ u).mpr
    linarith only [mul_le_mul_of_nonneg_right hbig l.le,i]
  · rw [y,←mul_div_assoc]; exact (le_div_iff₀ u).mpr (by linarith)
  rw [y];exact (div_le_iff₀ u).mpr i

namespace Zone
variable (z : Zone h d n W x)
include z
lemma wx : W*x ≤ 1/1024 := by
  have l : 0 < W := by linarith [z.wp]
  have q := mul_le_mul_of_nonneg_right z.dr (mul_pos l z.xp).le
  linarith [z.small]
lemma dx : d*x ≤ 1/1024 := (mul_le_mul_of_nonneg_right z.wd' z.xp.le).trans z.wx
lemma tiny : x ≤ 1 := by linarith [z.wx,mul_le_mul_of_nonneg_right z.wp z.xp.le]
lemma hx : (h:ℝ)*x ≤ 8 := by rw [←z.nx];linarith [z.hi]
lemma hn : (5:ℝ) ≤ h := by exact_mod_cast z.hh
lemma fan : 32*(d:ℝ)*h ≤ n := by
  rw [←z.nx];linarith only [mul_le_mul_of_nonneg_right z.dx z.np.le,z.np]
lemma near : |(d-1:ℝ)*(n*x^2)-4| ≤ 5*W*x := by
  have i : (d-1:ℝ)*(n*x^2)-4 = (d-1:ℝ)*x-4*((n-critical d h)/n) := by
    unfold critical
    rw [←z.nx];have := z.np;field_simp;ring
  have p : |(n-critical d h)/n| ≤ W*x := by
    rw [abs_div,abs_of_pos z.np]
    exact (div_le_iff₀ z.np).mpr (by rw [mul_right_comm,mul_assoc,z.nx];exact z.win)
  rw [i]
  obtain ⟨l,r⟩ := abs_le.mp p
  have s := mul_le_mul_of_nonneg_right z.wd' z.xp.le
  have t := mul_le_mul_of_nonneg_right z.dr z.xp.le
  generalize (n-critical d h)/n = u at *
  rw [abs_le];constructor <;> linarith [z.xp]
lemma sy (a : Scale h d n y t) : y = d*x := by
  apply mul_left_cancel₀ z.np.ne'
  rw [a.ey,mul_left_comm n,z.nx]
lemma st (a : Scale h d n y t) : t ≤ 2*x := by
  have v := mul_le_mul_of_nonneg_left a.yh a.tp.le
  have q : (1-3*y)*t = x := by apply mul_left_cancel₀ z.np.ne';rw [←mul_assoc,a.et,z.nx]
  linarith [a.tp]
lemma pin (a : Scale h d n y t) (b : Good p n y h)
    {V : ℝ} (c : Cost d V (2*n*((d:ℝ)-1)^2) u v)
    (f : delta h p u v ≤ 0) : V < 2*((d:ℝ)-1)+1 := by
  have hh : 2 ≤ h := by have := z.hh; omega
  have i := (c.interval a b hh).1.trans f
  have j := mul_le_mul_of_nonneg_right (sandwich a b hh).1
    (show 0 ≤ 2*n*((d:ℝ)-1)^2*(1+14*y) by have := z.np;have := a.yp;positivity)
  have m : V*(n*(1-6*y)*(1-3*y)^2) ≤ 2*((d:ℝ)-1)*critical d h*(1+14*y) := by
    apply le_of_mul_le_mul_right _ (mul_pos z.np (b.1 h le_rfl))
    unfold critical
    linarith only [j,mul_le_mul_of_nonneg_right i (sq_nonneg (n*(1-3*y)))]
  have l : critical d h ≤ n*(1+W*x) := by
    have e := (abs_le.mp z.win).1
    rw [mul_add,mul_left_comm n W,z.nx];linarith
  have k : 0 ≤ W*x := mul_nonneg (by linarith [z.wp]) z.xp.le
  have g : y ≤ W*x := by rw [z.sy a];exact mul_le_mul_of_nonneg_right z.wd' z.xp.le
  have y0 := a.yp
  have m1 : (1+W*x)*(1+14*y) ≤ 1+16*(W*x) := by
    linarith only [g,k,mul_le_mul_of_nonneg_right a.yh k]
  have m2 : 1-12*(W*x) ≤ (1-6*y)*(1-3*y)^2 := by
    linarith only [g,sq_nonneg y,mul_le_mul_of_nonneg_right a.yh (sq_nonneg y)]
  have dd : (0:ℝ)<d-1 := by linarith [z.dr]
  have q : (2*((d:ℝ)-1)+1)*(1-12*(W*x)) > 2*((d:ℝ)-1)*(1+16*(W*x)) := by
    linarith only [z.small,k]
  by_contra! bad
  have e := mul_le_mul_of_nonneg_left l (show 0 ≤ 2*((d:ℝ)-1)*(1+14*y) by positivity)
  have aa := mul_le_mul_of_nonneg_left m1 (show 0 ≤ 2*((d:ℝ)-1)*n by have := z.np;positivity)
  have bb := mul_le_mul_of_nonneg_left m2 (show 0 ≤ (2*((d:ℝ)-1)+1)*n by have := z.np;positivity)
  have cc := mul_le_mul_of_nonneg_right bad (show 0 ≤ n*(1-6*y)*(1-3*y)^2 by
    exact mul_nonneg (mul_nonneg z.np.le (by linarith [a.yh])) (sq_nonneg _))
  linarith only [m,e,aa,bb,cc,mul_lt_mul_of_pos_right q z.np]
