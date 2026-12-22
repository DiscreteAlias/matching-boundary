module
public import Weighted
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section
noncomputable section
open Finset PowerSeries Boundary
open scoped Classical
namespace Universal.Extract
set_option maxHeartbeats 2400000
variable {α β : Type} [Fintype α] [Fintype β] (G : Board α) (R : Board β)
variable (q : ℝ) (k : ℕ)

/-- At all indices i ≤ k these are the coefficients of
(1+qt)(1-qt)^(2k-1) Z(t/(1-qt)^2). The extension past k is immaterial. -/
def kernel (j r : ℕ) : ℝ :=
  (-q)^r*((Nat.choose (2*(k-j)-1) r:ℝ) -
        if r=0 then 0 else (Nat.choose (2*(k-j)-1) (r-1):ℝ))

def W : S := PowerSeries.mk fun i =>
  ∑ j ∈ range (i+1), (G.count j:ℝ)*kernel q k j (i-j)

theorem vanishing {j : ℕ} (h : j < k) : kernel q k j (k-j) = 0 := by
  have b : 2*(k-j)-1 = k-j+(k-j-1) := by omega
  have e := Nat.choose_symm_of_eq_add b
  simp [kernel,show k-j ≠ 0 by omega,e]

theorem diagonal (j : ℕ) : kernel q k j 0 = 1 := by simp [kernel]

theorem endpoint : coeff k (W G q k) = (G.count k:ℝ) := by
  rw [W,coeff_mk,sum_range_succ,sum_eq_zero (fun j h => by
    rw [vanishing q k (mem_range.mp h),mul_zero])]
  rw [Nat.sub_self,diagonal,mul_one,zero_add]

theorem unit : constantCoeff (W G q k) = 1 := by
  have a : (G.count 0:ℝ) = 1 := G.mzero ∅
  rw [←coeff_zero_eq_constantCoeff_apply,W,coeff_mk,sum_range_one,diagonal,a,mul_one]

def quotDiff : S := W G q k * (W R q k)⁻¹ - 1

theorem diff : quotDiff G R q k * W R q k = W G q k - W R q k := by
  have u : W R q k * (W R q k)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [unit];norm_num)
  unfold quotDiff
  rw [sub_mul,mul_assoc,mul_comm (W R q k)⁻¹,u,mul_one,one_mul]

theorem exact_count :
    coeff k (quotDiff G R q k * W R q k) = (G.count k:ℝ) - R.count k := by
  rw [diff,map_sub,endpoint,endpoint]

/-- Second truncation of log(1+f) as a polynomial in f.
This is exact as a definition and need not equal the full logarithm. -/
def log2 (f : S) : S := f-Direct.termE f 2

theorem swap_square {t : ℝ} (ht : 0 ≤ t) (f g : S) :
    Direct.mass k t (f-(log2 f+Direct.termE g 2)) ≤
    Direct.mass k t (f-g)*(Direct.mass k t f+Direct.mass k t g) := by
  have h : f-(log2 f+Direct.termE g 2) = PowerSeries.C (1/(Nat.factorial 2:ℝ))*((f-g)*(f+g)) := by
    unfold log2 Direct.termE
    ring
  rw [h]
  apply le_trans _ ((Direct.submult ht (f-g) (f+g)).trans (mul_le_mul_of_nonneg_left
    (Direct.triangle ht f g) (Direct.mass_nn ht (f-g))))
  refine sum_le_sum fun j _ => ?_
  rw [coeff_C_mul,abs_mul]
  norm_num [Nat.factorial]
  nlinarith [mul_nonneg (abs_nonneg (coeff j ((f-g)*(f+g)))) (pow_nonneg ht j)]

theorem board_error {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (w : ∀ j ≤ k, |coeff (k-j) (W R q k)| * t^4 ≤ a*t^j) (g : S) :
    let f := quotDiff G R q k
    |((G.count k:ℝ)-R.count k) - coeff k ((log2 f+Direct.termE g 2)*W R q k)| * t^4 ≤
      a * (Direct.mass k t (f-g)*(Direct.mass k t f+Direct.mass k t g)) := by
  dsimp only
  rw [←exact_count G R q k,←map_sub,←sub_mul]
  apply (Direct.coefficient_control ht _ _ a w).trans
  exact mul_le_mul_of_nonneg_left (swap_square k ht.le _ _) ha

theorem estimate {t a B : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ B)
    (w : ∀ j ≤ k, |coeff (k-j) (W R q k)| * t^4 ≤ a*t^j)
    (g : S) (u : Direct.mass k t (quotDiff G R q k) ≤ B*t^2)
    (v : Direct.mass k t g ≤ B*t^2)
    (e : Direct.mass k t (quotDiff G R q k-g) ≤ B*t^4) :
    |((G.count k:ℝ)-R.count k) - coeff k
      ((log2 (quotDiff G R q k)+Direct.termE g 2)*W R q k)| ≤ 2*a*B^2*t^2 := by
  apply le_of_mul_le_mul_right _ (show 0 < t^4 by positivity)
  apply (board_error G R q k ht ha w g).trans
  have z : 0 ≤ Direct.mass k t (quotDiff G R q k)+Direct.mass k t g :=
    add_nonneg (Direct.mass_nn ht.le _) (Direct.mass_nn ht.le _)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul e (add_le_add u v) z (by positivity)) ha).trans
    (le_of_eq (by ring))
