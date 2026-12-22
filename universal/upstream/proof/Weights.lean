module
public import Fan
@[expose] public section
noncomputable section
namespace Two
set_option maxHeartbeats 1500000
def U (x : ℝ) := (x-4)*(x-5)*(x-6)*(x-7)
def V (x y : ℝ) := (y-x-8)^4
def Q (x y : ℝ) := (y-8)*(x-2)*(x-3)
def D (x y : ℝ) := (y-4)*(y-x-3)*(y-x-4)
def A (x y : ℝ) := (y-8)*(y-x-5)*(y-x-6)*(y-x-7)*(y-x-8)
def B (x y : ℝ) := U x * (y-16)
def Z (k n : ℕ) : ℝ := U k/V k n
variable {k n : ℕ}
lemma fraction (hn : 2*k < n) {a i : ℕ} (le : a ≤ i) (s : a < k) :
    step k n i ≤ (k-a:ℝ) / (n-k-a-1:ℝ) := by
  have h : 2*(k:ℝ)+1 ≤ n := by exact_mod_cast hn
  have va : (a:ℝ)+1 ≤ k := by exact_mod_cast s
  have f : 0 < (n:ℝ)-k-a-1 := by linarith
  by_cases hi : k ≤ i
  · simpa [step,hi] using div_nonneg (show 0 ≤ (k:ℝ)-a by linarith) f.le
  have vi : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1≤k by omega)
  have d : (a:ℝ) ≤ i := by exact_mod_cast le
  have g : 0 < (n:ℝ)-k-i-1 := by linarith
  have p : 0 < (n:ℝ)-2*i := by linarith
  calc
    step k n i ≤ (k-i:ℝ)/(n-k-i-1:ℝ) := by
      rw [step,ite_eq_right hi,ite_eq_right (by omega),mul_div_mul_comm]
      exact mul_le_of_le_one_left (div_nonneg (by linarith) g.le)
        ((div_le_one p).mpr (by linarith))
    _ ≤ _ := by
      rw [div_le_div_iff₀ g f]
      nlinarith [mul_nonneg (sub_nonneg.mpr d) (show 0 ≤ (n:ℝ)-2*k-1 by linarith)]

lemma shrink (hk : 8 ≤ k) (hn : 2*k < n) (j : ℕ) (hj : 4 ≤ j) :
    W k n (j+4) ≤ W k n j * Z k n := by
  have x : (8:ℝ) ≤ k := by exact_mod_cast hk
  have y : 2*(k:ℝ)+1 ≤ n := by exact_mod_cast hn
  have f : 0 < (n:ℝ)-k-8 := by linarith
  have hit (a i : ℕ) (ha : a ≤ 7) (hi : a ≤ i) (bi : 2 ≤ i) :
      W k n (i+1) ≤ W k n i * ((k-a:ℝ)/(n-k-8:ℝ)) := by
    have u : (a:ℝ) ≤ 7 := by exact_mod_cast ha
    have h := bi
    rw [ws h]
    exact mul_le_mul_of_nonneg_left ((fraction hn hi (by omega)).trans
        (div_le_div₀ (by linarith) le_rfl f (by linarith))) (nn hn.le _)
  have s (a : ℕ) (h : a ≤ 7) : 0 ≤ (k-a:ℝ)/(n-k-8:ℝ) :=
    div_nonneg (by have t : (a:ℝ) ≤ 7 := by exact_mod_cast h
                   linarith) f.le
  have r := hit 4 j (by decide) hj (by omega)
  have r1 := (hit 5 (j+1) (by decide) (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_right r (s 5 (by decide)))
  have r2 := (hit 6 (j+2) (by decide) (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_right r1 (s 6 (by decide)))
  refine ((hit 7 (j+3) (by decide) (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_right r2 (s 7 (by decide)))).trans_eq ?_
  unfold Z U V
  push_cast
  field_simp

lemma four (hk : 4 ≤ k) (hn : 2*k < n) : W k n 4 = Q k n / D k n := by
  have x : (4:ℝ) ≤ k := by exact_mod_cast hk
  have y : 2*(k:ℝ)+1 ≤ n := by exact_mod_cast hn
  simp only [W,step, ite_eq_right (show ¬ k ≤ 2 by omega), ite_eq_right (show ¬ k ≤ 3 by omega),
    ite_eq_right (show n ≠ 2*k by omega),Q,D]
  push_cast
  field_simp (disch := linarith)
  ring
lemma eight (hk : 8 ≤ k) (hn : 2*k < n) : W k n 8 = W k n 4 * (B k n / A k n) := by
  have x : (8:ℝ) ≤ k := by exact_mod_cast hk
  have y : 2*(k:ℝ)+1 ≤ n := by exact_mod_cast hn
  rw [ws (by decide : 2 ≤ 7),ws (by decide : 2 ≤ 6),ws (by decide : 2 ≤ 5),ws (by decide : 2 ≤ 4)]
  simp only [step,ite_eq_right (show ¬ k ≤ 4 by omega),ite_eq_right (show ¬ k ≤ 5 by omega),
    ite_eq_right (show ¬ k ≤ 6 by omega),ite_eq_right (show ¬ k ≤ 7 by omega),
    ite_eq_right (show n ≠ 2*k by omega),B,A,U]
  push_cast
  field_simp (disch := linarith)
  ring
