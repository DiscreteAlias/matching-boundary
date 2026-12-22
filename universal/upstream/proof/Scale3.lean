module
public import Tails
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
namespace Boundary.Cubic
set_option maxHeartbeats 2000000
def F (k : ℕ) : ℝ := (k:ℝ)*((k:ℝ)-3)/2

structure Trial (M : ℝ) where
  h : ℕ
  n : ℝ
  x : ℝ
  y : ℝ
  t : ℝ
  p : S
  tr : Track h 3 n (Board.width 3) x y t p
  second : |coeff 2 p - 29*n| ≤ 42
  window : |n-F (h+2)| ≤ M

lemma sandwich {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (b : ∀ i, |f i| ≤ g i) (h : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h.neg) h
  · exact Eventually.of_forall fun i => (abs_le.mp (b i)).1
  · exact Eventually.of_forall fun i => (abs_le.mp (b i)).2

lemma little {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {C : ℝ}
    (b : ∀ i, |f i| ≤ C) (h : Tendsto g l (𝓝 0)) :
    Tendsto (fun i => f i*g i) l (𝓝 0) := by
  apply sandwich (g:=fun i => C*|g i|)
  · intro i;rw [abs_mul];exact mul_le_mul_of_nonneg_right (b i) (abs_nonneg _)
  simpa using h.abs.const_mul C

namespace Trial
variable {M : ℝ}
def lim (M : ℝ) := comap (fun z : Trial M => z.h) atTop
abbrev H (z : Trial M) : ℝ := z.h
def a (i : ℕ) (z : Trial M) := stepQ z.p z.n (z.h-1-i)
def w (i : ℕ) (z : Trial M) := a i z * a (i+1) z / z.n
lemma hp (z : Trial M) : 0 < H z := by exact_mod_cast (show 0 < z.h by have := z.tr.band.hh;omega)
lemma np (z : Trial M) : 0 < z.n := z.tr.band.np
lemma nx (z : Trial M) : z.n*z.x=H z := z.tr.band.nx
lemma htop : Tendsto H (lim M) atTop := tendsto_natCast_atTop_atTop.comp tendsto_comap
lemma x0 : Tendsto x (lim M) (𝓝 0) := by
  apply sandwich (g:=fun z => 8/H z)
  · intro z;rw [abs_of_pos z.tr.band.xp,le_div_iff₀ z.hp,mul_comm]; exact z.tr.band.hx
  exact tendsto_const_nhds.div_atTop htop
lemma hx2 : Tendsto (fun z => H z*z.x) (lim M) (𝓝 2) := by
  have w : Tendsto (fun z : Trial M => H z*z.x-2) (lim M) (𝓝 0) := by
    apply sandwich (g:=fun z => (5*Board.width 3/2)*z.x)
    · intro z
      have u := z.tr.band.near
      rw [←z.nx, mul_assoc,←pow_two]
      norm_num at u
      rcases abs_le.mp u with ⟨b,c⟩;apply abs_le.mpr;constructor <;> linarith
    simpa using (x0 (M:=M)).const_mul (5*Board.width 3/2)
  simpa using w.add_const 2

lemma hxNext : Tendsto (fun z => H z*(H z*z.x-2)) (lim M) (𝓝 (-2)) := by
  have q := little (fun z : Trial M => z.window) x0
  have f := ((hx2 (M:=M)).neg.add ((x0 (M:=M)).const_mul 2)).sub (q.const_mul 2)
  norm_num at f
  refine f.congr' (Eventually.of_forall fun z => ?_)
  unfold F H;push_cast
  have b : z.n*z.x = (z.h:ℝ) := z.nx
  linear_combination -2*b

lemma rough (z : Trial M) (i : ℕ) (hi : i ≤ 3) : Rough z.h 3 (a i z) := by
  have := z.tr.band.hh
  exact z.tr.basic (by omega) (by omega)
lemma ax2 (i : ℕ) (hi : i ≤ 3) : Tendsto (fun z => a i z*z.x) (lim M) (𝓝 2) := by
  have v := little (fun z : Trial M => (z.rough i hi).near) x0
  have t := v.add (hx2 (M:=M))
  rw [zero_add] at t
  exact t.congr' (Eventually.of_forall fun z => by unfold H;ring)
lemma shift (i : ℕ) (hi : i ≤ 2) :
    Tendsto (fun z => a i z-H z) (lim M) (𝓝 (10-(i:ℝ))) := by
  have t : Tendsto (fun z => a i z - H z + i - 5*(H z*z.x)) (lim M) (𝓝 0) := by
    apply sandwich (g:=fun z => scaleFee 3 (Board.width 3)*z.x)
    · intro z
      have l := z.tr.band.hh
      have v := z.tr.fine (j:=z.h-1-i) (by omega) (by omega)
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at v
      unfold a H
      convert v using 2
      push_cast;ring
    simpa using (x0 (M:=M)).const_mul (scaleFee 3 (Board.width 3))
  have w := (t.add ((hx2 (M:=M)).const_mul 5)).sub_const (i:ℝ)
  norm_num at w
  exact w.congr' (Eventually.of_forall fun z => by ring)
lemma smallA (i : ℕ) (hi : i ≤ 3) : Tendsto (fun z => a i z/z.n) (lim M) (𝓝 0) := by
  have f := (ax2 (M:=M) i hi).div_atTop htop
  refine f.congr' (Eventually.of_forall fun z => ?_)
  rw [←z.nx];have := z.tr.band.xp; have := z.np; field_simp
lemma wt (i : ℕ) (hi : i ≤ 2) : Tendsto (w i) (lim M) (𝓝 2) := by
  have t := (little (fun z : Trial M => (z.rough i (by omega)).near)
    (smallA (i+1) (by omega))).add (ax2 (i+1) (by omega))
  rw [zero_add] at t
  refine t.congr' (Eventually.of_forall fun z => ?_)
  change (a i z-H z)*(a (i+1) z/z.n)+a (i+1) z*z.x = _
  unfold w;rw [←z.nx];have := z.np;field_simp;ring
lemma wtNext (i : ℕ) (hi : i ≤ 1) :
    Tendsto (fun z => H z*(w i z-2)) (lim M) (𝓝 (36-4*(i:ℝ))) := by
  have f := ((((shift (M:=M) i (by omega)).mul (ax2 (i+1) (by omega))).add
    ((shift (i+1) (by omega)).mul hx2)).add hxNext)
  convert f using 1
  · funext z
    unfold w;rw [show z.x = H z/z.n by rw [←z.nx];have := z.np;field_simp]
    ring
  push_cast; ring_nf

lemma next (i : ℕ) (hi : i ≤ 1) :
    Tendsto (fun z => H z*(a i z-H z-(10-i))) (lim M) (𝓝 (64-20*(i:ℝ))) := by
  have err : Tendsto (fun z => z.x*(z.n*(a i z-(H z-i)) - coeff 1 z.p*w i z +
      coeff 2 z.p*w i z*(a (i+2) z/z.n))) (lim M) (𝓝 0) := by
    apply sandwich (g:=fun z => 2*(Board.width 3)^3*(H z*z.x)*(a i z*z.x)*z.x)
    · intro z
      have hh := z.tr.band.hh
      have u := z.tr.next3 (j:=z.h-1-i) (by omega) (by omega)
      dsimp only at u
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one,
        show (z.h:ℝ)-1-i+1=z.h-i by ring,
        show z.h-1-i-1=z.h-1-(i+1) by omega,show z.h-1-i-2=z.h-1-(i+2) by omega] at u
      rw [abs_mul,abs_of_pos z.tr.band.xp]
      refine (mul_le_mul_of_nonneg_left u z.tr.band.xp.le).trans ?_
      rw [←z.nx]; unfold a; exact le_of_eq (by ring)
    simpa using (((hx2 (M:=M)).const_mul (2*(Board.width 3)^3)).mul
      (ax2 i (by omega))).mul x0
  have e1 := (little (fun z : Trial M => z.tr.first) x0).mul (wt i (by omega))
  have e2 := (little (fun z : Trial M => z.second) x0).mul
    ((wt i (by omega)).mul (smallA (i+2) (by omega)))
  have f := (((err.add e1).sub e2).add ((wtNext i hi).const_mul 5)).sub
    (((wt i (by omega)).mul (ax2 (i+2) (by omega))).const_mul 29)
  convert f using 1
  · funext z
    push_cast
    rw [←z.nx];have := z.np;field_simp;ring
  ring_nf
