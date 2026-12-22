module
public import Denom
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
open Boundary Boundary.Board
namespace Universal.Bridge
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {d : ℕ} {M : ℝ}

lemma interpolateControl {f g : ℝ → ℝ} (dr : ∀ s, HasDerivAt f (g s) s)
    {A : ℝ} (a : 0 ≤ A) (b : A ≤ 1/2) (p : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 < f s)
    (u : ∀ s ∈ Set.Icc (0:ℝ) 1, |g s| ≤ A*f s) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, |f s/f 0-1| ≤ 2*A := by
  have c : Continuous f := continuous_iff_continuousAt.mpr fun s => (dr s).continuousAt
  obtain ⟨v,h,e⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) c.continuousOn
  have n := p 0 ⟨le_rfl,zero_le_one⟩
  have l (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : |f s-f 0| ≤ A*f v := by
    rcases hs.1.eq_or_lt with d|t
    · rw [←d,sub_self,abs_zero];exact mul_nonneg a (p v h).le
    obtain ⟨m,⟨w,y⟩,z⟩ := exists_hasDerivAt_eq_slope f g t c.continuousOn fun x _ => dr x
    have hm : m ∈ Set.Icc (0:ℝ) 1 := ⟨w.le,y.le.trans hs.2⟩
    rw [sub_zero,eq_div_iff t.ne'] at z
    rw [←z,abs_mul,abs_of_pos t]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans
      ((u _ hm).trans (mul_le_mul_of_nonneg_left (e hm) a))
  have r : f v ≤ 2*f 0 := by
    linarith only [(abs_le.mp (l v h)).2,mul_le_mul_of_nonneg_right b (p v h).le]
  intro s hs
  rw [div_sub_one n.ne',abs_div,abs_of_pos n,div_le_iff₀ n]
  apply (l s hs).trans
  linarith only [mul_le_mul_of_nonneg_left r a]

lemma deriv {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β}
    (e : G.size=R.size) (d j : ℕ) (s : ℝ) :
    HasDerivAt (fun s => ac (blend (halfP R) (halfP G) s) (j+2))
    (delta j (blend (halfP R) (halfP G) s) (G.loss d) (R.loss d)/2) s := by
  let t := integ (C (1/2:ℝ)*(G.loss d-R.loss d))
  have dr : PowerSeries.derivative t = halfP R - halfP G := by
    have w := R.center d; rw [←e] at w
    unfold t halfP; rw [di]
    linear_combination C (1/2:ℝ) * w - C (1/2:ℝ) * G.center d
  have v := (curve (halfP R) (halfP G) t (by simp [t,integ]) dr (j+2) s).const_mul ((-1:ℝ)^(j+2))
  suffices eq : delta j (blend (halfP R) (halfP G) s) (G.loss d) (R.loss d)/2 =
      (-1:ℝ)^(j+2)*coeff (j+2) (t*sol (blend (halfP R) (halfP G) s)) by rw [eq];exact v
  unfold delta t integ
  rw [mul_assoc (X:S),mul_assoc (X:S),coeff_succ_X_mul,coeff_succ_X_mul,Boundary.conv,
    mul_sum,Finset.sum_div,pow_add]
  refine sum_congr rfl fun i hi => ?_
  rw [coeff_mk,coeff_C_mul,map_sub,signprod j i (by simp at hi;omega)]
  unfold term ac;ring

lemma late (hd : 4 ≤ d) (B : ℝ) :
    ∃ K : ℕ, ∀ h ≥ K, 1/(p d*((h:ℝ)+2))*B ≤ 1 := by
  obtain ⟨m,h⟩ := exists_nat_gt (B/p d)
  have e := Test.pp hd
  refine ⟨m,fun j hj => ?_⟩
  rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < p d * ((j:ℝ)+2))]
  have t : (m:ℝ) ≤ j := by exact_mod_cast hj
  linarith only [(div_lt_iff₀ e).mp (h.trans_le t),e]
lemma late2 (hd : 4 ≤ d) (B : ℝ) :
    ∃ K : ℕ, ∀ h ≥ K, B*(1/(p d*((h:ℝ)+2)))^2 ≤ 1/2 := by
  obtain ⟨a,b⟩ := late hd 1
  obtain ⟨c,u⟩ := late hd (2*B)
  refine ⟨a+c,fun h v => ?_⟩
  have l := b h (by omega)
  have w := u h (by omega)
  have := Test.pp hd
  have f : 0 < 1/(p d*((h:ℝ)+2)) := by positivity
  linarith only [mul_le_mul_of_nonneg_left w f.le,l]

