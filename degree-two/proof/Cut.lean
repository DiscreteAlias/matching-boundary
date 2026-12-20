module
public import Weights
@[expose] public section
noncomputable section
namespace Two
set_option maxHeartbeats 2000000

def cut (x y a : ℝ) :=
  (D x y - a * Q x y) * (V x y - a * U x) - pair a * Q x y * U x
def lowerMargin (x y : ℝ) :=
  Q x y * (y/4 * A x y + pair (y/4) * B x y) - D x y * A x y
variable {k n : ℕ}
lemma dpos (hk : 4 ≤ k) (hn : 2*k < n) : 0 < D k n := by
  have u : (4:ℝ) ≤ k := by exact_mod_cast hk
  have v : 2*(k:ℝ)+1 ≤ n := by exact_mod_cast hn
  unfold D
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

lemma cutRatio {x y a : ℝ} (d : 0 < D x y) (v : 0 < V x y)
    (h : 0 < cut x y a) :
    a * (Q x y / D x y) * (1-a*(U x / V x y)) +
      pair a * (Q x y / D x y * (U x / V x y)) < 1-a*(U x / V x y) := by
  unfold cut at h
  field_simp
  linarith

theorem exclude (hk : 8 ≤ k) (hn : 2*k < n) {a : ℝ} (ha : ↑(n/4:ℕ) ≤ a)
    (v : 0 < V k n - a * U k) (p : 0 < cut k n a) : ¬ Race k n := by
  have t : (8:ℝ) ≤ k := by exact_mod_cast hk
  have u : 0 < U k := by
    unfold U
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have a1 : 1 ≤ a := le_trans (by exact_mod_cast (by omega : 1 ≤ n/4)) ha
  have y : 0 < V k n := by nlinarith
  have z : 0 ≤ Z k n := (div_pos u y).le
  have b : 0 < 1-a*Z k n := by
    unfold Z
    rw [← mul_div_assoc]
    exact sub_pos.mpr ((div_lt_one y).mpr (by linarith))
  have m : Major k n a (Z k n) := ⟨hn.le,z,b,shrink hk hn⟩
  apply noRace hn.le
  intro l vl hs
  have ll := (pack vl).1
  have f : (l.length:ℝ) ≤ a :=
    le_trans (by exact_mod_cast (by omega : l.length ≤ n/4)) ha
  have c := (bill hn.le vl).1.trans (mul_le_mul_of_nonneg_right f (nn hn.le 4))
  apply m.endgame vl f a1 (a * W k n 4) c
  have j : 0 ≤ pair a := by unfold pair; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  apply lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left (m.shrink 4 le_rfl) j))
  rw [four (by omega) hn]
  exact cutRatio (dpos (by omega) hn) y p

lemma cast4 (h : n%4=0) : (↑(n/4:ℕ):ℝ) = n / 4 := by
  rw [eq_div_iff (by norm_num : (4:ℝ) ≠ 0)]
  exact_mod_cast (by omega : n/4*4=n)
lemma cast2 (h : n%4=2) : (↑(n/4:ℕ):ℝ) = (n-2:ℝ) / 4 := by
  have a : (↑(n/4:ℕ):ℝ)*4+2=n := by exact_mod_cast (by omega : n/4*4+2=n)
  linarith
lemma castLe (n : ℕ) : (↑(n/4:ℕ):ℝ) ≤ n / 4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  exact_mod_cast (by omega : n/4*4 ≤ n)

lemma strictSq (hk : 8 ≤ k) (hn : 2*k < n) (he : n%4 = 0) (p : 0 < lowerMargin k n) :
    1 < ↑(n/4:ℕ) * W k n 4 + pair (n/4:ℕ) * W k n 8 := by
  have d := dpos (by omega) hn
  have t : (8:ℝ) ≤ k := by exact_mod_cast hk
  have u : 2*(k:ℝ)+1 ≤ n := by exact_mod_cast hn
  have a : 0 < A k n := by
    unfold A
    exact mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)) (by linarith)
  rw [eight hk hn,four (by omega) hn,cast4 he]
  unfold lowerMargin at p
  field_simp
  linarith

theorem includeSq (hk : 8 ≤ k) (hn : 2*k < n) (he : n%4 = 0) (p : 0 < lowerMargin k n) :
    Race k n := by
  exact lose hn.le (by omega) he (strictSq hk hn he p).le

theorem smallTail (hk : 4 ≤ k) (ht : k < 8) (hn : 2*k < n)
    (s : 0 < D k n - n/4 * Q k n) : ¬ Race k n := by
  have t : 1 ≤ (n:ℝ)/4 := by
    have u : (9:ℝ) ≤ n := by exact_mod_cast (by omega : 9 ≤ n)
    linarith
  have m : Major k n ((n:ℝ)/4) 0 := by
    refine ⟨hn.le,le_rfl,by simp,?_⟩
    intro j hj
    simp [gone (n:=n) (by omega : 2≤k) (show k<j+4 by omega)]
  apply noRace hn.le
  intro l vl hs
  have ll := (pack vl).1
  have f : (l.length:ℝ) ≤ (n:ℝ)/4 :=
    le_trans (by exact_mod_cast (by omega : l.length ≤ n/4)) (castLe n)
  apply m.endgame vl f t _ ((bill hn.le vl).1.trans
    (mul_le_mul_of_nonneg_right f (nn hn.le 4)))
  rw [four hk hn, gone (n:=n) (by omega : 2≤k) ht]
  simp only [mul_zero,sub_zero, mul_one, add_zero, ← mul_div_assoc]
  exact (div_lt_one (dpos hk hn)).mpr (by linarith)

theorem tinyTail (hk : 2 ≤ k) (ht : k < 4) (hn : 2*k ≤ n) : ¬ Race k n := by
  have m : Major k n (n/4:ℕ) 0 := by
    refine ⟨hn,le_rfl,by simp,?_⟩
    intro j hj
    simp [gone (n:=n) hk (show k<j+4 by omega)]
  apply noRace hn
  intro l vl hs
  have ll := (pack vl).1
  have f : (l.length:ℝ) ≤ ↑(n/4:ℕ) := by exact_mod_cast (by omega : l.length ≤ n/4)
  apply m.endgame vl f (by exact_mod_cast (by omega : 1 ≤ n/4)) _ (bill hn vl).1
  simp [gone (n:=n) hk ht, gone (n:=n) hk (show k<8 by omega)]
