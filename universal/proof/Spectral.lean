module
public import Least
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
@[expose] public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace Universal
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] {d n : ℕ}

omit [Fintype ι] in
theorem compress {B : ℝ} (b : 0 ≤ B) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ B) (S : Finset ι) :
    ∃ (z : ℤ) (u : ℝ), 0 ≤ u ∧ u ≤ B ∧ ∑ i ∈ S, f i = B*z+u ∧
      u*(B-u) ≤ ∑ i ∈ S, f i*(B-f i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,le_rfl,b,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z,u,w,e,t,v⟩ := ih
    obtain ⟨a,c⟩ := hf i
    rw [sum_insert hi,sum_insert hi,t]
    by_cases h : f i+u ≤ B
    · exact ⟨z,f i+u,by linarith,h,by ring,by nlinarith [mul_nonneg a w]⟩
    exact ⟨z+1,f i+u-B,by linarith,by linarith,by push_cast;ring,
      by nlinarith [mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr e)]⟩

theorem traceSquare {M : Matrix ι ι ℝ} (h : M.IsHermitian) :
    (M*M).trace = ∑ i, h.eigenvalues i ^ 2 := by
  conv_lhs => rw [h.spectral_theorem, ← map_mul, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
  simp [pow_two]

theorem eigBound {M : Matrix ι ι ℝ} {B : ℝ} (p : M.PosSemidef)
    (a : ∀ i j, 0 ≤ M i j) (r : ∀ i, ∑ j, M i j ≤ B) (i : ι) :
    0 ≤ p.isHermitian.eigenvalues i ∧ p.isHermitian.eigenvalues i ≤ B := by
  have e := p.eigenvalues_nonneg i
  refine ⟨e,?_⟩
  let h := p.isHermitian
  let v := (h.eigenvectorBasis i).ofLp
  obtain ⟨j,_,t⟩ := univ.exists_max_image (fun x => |v x|) ⟨i,mem_univ _⟩
  have m : 0 < |v j| := by
    by_contra! l
    have z : h.eigenvectorBasis i = 0 := by
      ext k
      exact abs_nonpos_iff.mp ((t k (mem_univ _)).trans l)
    exact (h.eigenvectorBasis.orthonormal.ne_zero i) z
  have q : ∑ k, M j k * v k = h.eigenvalues i * v j :=
    congrFun (h.mulVec_eigenvectorBasis i) j
  apply le_of_mul_le_mul_right _ m
  change h.eigenvalues i * |v j| ≤ _
  calc
    _ = |∑ k, M j k * v k| := by rw [q, abs_mul, abs_of_nonneg e]
    _ ≤ ∑ k, |M j k * v k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, M j k * |v j| := sum_le_sum fun k hk => by
      rw [abs_mul,abs_of_nonneg (a j k)]
      exact mul_le_mul_of_nonneg_left (t k hk) (a j k)
    _ ≤ B*|v j| := by rw [←sum_mul];exact mul_le_mul_of_nonneg_right (r j) m.le

theorem matrixGap (hd : 2 ≤ d) (div : d ∣ n) (M : Matrix ι ι ℝ)
    (p : M.PosSemidef) (a : ∀ i j, 0 ≤ M i j)
    (r : ∀ i, ∑ j, M i j ≤ (d:ℝ)^2) (e : M.trace = n) :
    0 ≤ (d:ℝ)^2*n - (M*M).trace ∧
    (¬ d^2 ∣ n → (d:ℝ)*((d:ℝ)^2-d) ≤ (d:ℝ)^2*n - (M*M).trace) := by
  have em : ∑ i, p.isHermitian.eigenvalues i = n := by
    simpa using p.isHermitian.trace_eq_sum_eigenvalues.symm.trans e
  obtain ⟨z,u,b,c,h,j⟩ := compress (by positivity) _ (eigBound p a r) univ
  rw [em] at h
  have f : u*((d:ℝ)^2-u) ≤ (d:ℝ)^2*n - (M*M).trace := by
    rw [traceSquare p.isHermitian, ←em, mul_sum, ←sum_sub_distrib]
    simpa only [mul_sub,pow_two,mul_comm] using j
  refine ⟨(mul_nonneg b (sub_nonneg.mpr c)).trans f,fun no => ?_⟩
  obtain ⟨l,ll⟩ := div
  let w := (l:ℤ)-d*z
  have hw : u = (d:ℝ)*w := by unfold w;push_cast; rw [ll] at h;push_cast at h;linarith
  have pos : (0:ℝ) < d := by positivity
  have nz : w ≠ 0 := by
    intro x
    apply no
    apply Int.natCast_dvd_natCast.mp
    refine ⟨z,?_⟩
    unfold w at x
    rw [ll];push_cast;linear_combination (d:ℤ)*x
  have nd : w ≠ d := by
    intro x
    apply no
    apply Int.natCast_dvd_natCast.mp
    refine ⟨z+1,?_⟩
    unfold w at x
    rw [ll];push_cast;linear_combination (d:ℤ)*x
  rw [hw] at b c
  have lo : 0 ≤ w := by exact_mod_cast nonneg_of_mul_nonneg_right b pos
  have hi : w ≤ (d:ℤ) := by
    rw [pow_two] at c
    exact_mod_cast le_of_mul_le_mul_left c pos
  have x : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have y : (w:ℝ)+1 ≤ d := by exact_mod_cast (show w+1 ≤ (d:ℤ) by omega)
  have aa : (d:ℝ) ≤ u := by rw [hw];nlinarith
  have bb : u ≤ (d:ℝ)^2-d := by rw [hw];nlinarith
  exact le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr aa) (sub_nonneg.mpr bb)]) f
