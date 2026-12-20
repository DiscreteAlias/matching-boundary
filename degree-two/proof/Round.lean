module
public import Top0
public import Top1
public import Touch
@[expose] public section
noncomputable section
namespace Two
set_option maxHeartbeats 2000000
def sq (k : ℕ) := k*k+3*k
def grid (k : ℕ) := 4*((sq k + 8)/16)
def boundary (k : ℕ) :=
  if k=2 then 0 else if k=5 then 10 else if k=8 ∨ k=11 ∨ k=21 ∨ k=24 ∨ k=37
  then grid k - 4 else grid k

variable {k n : ℕ}
lemma parity (k : ℕ) : sq k % 2 = 0 := by
  unfold sq
  rw [Nat.add_mod,Nat.mul_mod k k,Nat.mul_mod 3 k]
  have : k%2=0 ∨ k%2=1 := by omega
  rcases this with h|h <;> rw [h]

lemma gridFacts (k : ℕ) : 4*grid k ≤ sq k+8 ∧ sq k ≤ 4*grid k+6 ∧ grid k%4=0 := by
  have p := parity k
  unfold grid
  omega

lemma castSq (k : ℕ) : (sq k:ℝ) = (k:ℝ)^2+3*(k:ℝ) := by simp [sq,pow_two]
lemma big (hk : 16 ≤ k) : 2*k < grid k-4 := by
  have := gridFacts k
  have e : 16*k ≤ k*k := Nat.mul_le_mul_right k hk
  unfold sq at *
  omega

theorem above (hk : 16 ≤ k) (u : grid k < n) : ¬ Race k n := by
  have p := big hk
  have g := gridFacts k
  have hk' : (16:ℝ) ≤ k := by exact_mod_cast hk
  have hn : 2*k < n := by omega
  by_cases b : n%4=0
  · have r : (sq k:ℝ)+10 ≤ 4*n := by exact_mod_cast (by omega : sq k+10 ≤ 4*n)
    rw [castSq] at r
    let y := 4*n-((k:ℝ)^2+3*k+10)
    have h : 0 ≤ y := by unfold y; linarith
    have x : 0 ≤ (k:ℝ)-8 := by linarith
    have a := above0V _ _ x h
    have c := above0C _ _ x h
    have f : ((k:ℝ)^2+3*k+10+y)/4 = n := by unfold y; ring
    rw [sub_add_cancel,f,sub_zero] at a c
    exact exclude (by omega) hn (castLe n) a c
  · by_cases e : n%4=2
    · have r : (sq k:ℝ)+2 ≤ 4*n := by exact_mod_cast (by omega : sq k+2 ≤ 4*n)
      rw [castSq] at r
      let y := 4*n-((k:ℝ)^2+3*k+2)
      have h : 0 ≤ y := by unfold y; linarith
      have x : 0 ≤ (k:ℝ)-16 := by linarith
      have a := above1V _ _ x h
      have c := above1C _ _ x h
      have f : ((k:ℝ)^2+3*k+2+y)/4 = n := by unfold y; ring
      rw [sub_add_cancel,f] at a c
      exact exclude (by omega) hn (cast2 e).le a c
    · rintro ⟨_,h,_⟩;omega

lemma notEight (hk : 16 ≤ k) (u : k < 40) (a : k ≠ 21) (b : k ≠ 24) (c : k ≠ 37) :
    4*grid k ≠ sq k+8 := by
  have enum : ∀ i : Fin 40, 16 ≤ i.val → i.val ≠ 21 → i.val ≠ 24 → i.val ≠ 37 →
      4*grid i.val ≠ sq i.val+8 := by decide
  exact enum ⟨k,u⟩ hk a b c

lemma strictTouch (hk : 16 ≤ k) (a : k ≠ 21) (b : k ≠ 24) (c : k ≠ 37) :
    1 < ↑(grid k/4:ℕ) * W k (grid k) 4 + pair (grid k/4:ℕ) * W k (grid k) 8 := by
  have h := gridFacts k
  have j := big hk
  apply strictSq (by omega) (by omega) h.2.2
  have r := parity k
  have t : (16:ℝ) ≤ k := by exact_mod_cast hk
  have d : 0 ≤ (k:ℝ)-8 := by linarith
  have f : 0 ≤ (k:ℝ)-14 := by linarith
  have cases' : 4*grid k+6 = sq k ∨ 4*grid k+4 = sq k ∨ 4*grid k+2 = sq k ∨
      4*grid k = sq k ∨ 4*grid k = sq k+2 ∨ 4*grid k = sq k+4 ∨
      4*grid k = sq k+6 ∨ 4*grid k = sq k+8 := by omega
  rcases cases' with eq|eq|eq|eq|eq|eq|eq|eq
  · have e : 4*(grid k:ℝ)+6 = (sq k:ℝ) := by exact_mod_cast eq
    rw [castSq] at e
    have z := cross4 _ d
    rw [sub_add_cancel] at z
    rw [show (grid k:ℝ) = ((k:ℝ)^2+3*k+(-6))/4 by linarith]
    exact z
  · have e : 4*(grid k:ℝ)+4 = (sq k:ℝ) := by exact_mod_cast eq
    rw [castSq] at e
    have z := cross6 _ d
    rw [sub_add_cancel] at z
    rw [show (grid k:ℝ) = ((k:ℝ)^2+3*k+(-4))/4 by linarith]
    exact z
  · have e : 4*(grid k:ℝ)+2 = (sq k:ℝ) := by exact_mod_cast eq
    rw [castSq] at e
    have z := cross8 _ d
    rw [sub_add_cancel] at z
    rw [show (grid k:ℝ) = ((k:ℝ)^2+3*k+(-2))/4 by linarith]
    exact z
  · have e : 4*(grid k:ℝ) = (sq k:ℝ) := by exact_mod_cast eq
    rw [castSq] at e
    have z := cross10 _ d
    rw [sub_add_cancel] at z
    rw [show (grid k:ℝ) = ((k:ℝ)^2+3*k+(0))/4 by linarith]
    exact z
  · have e : 4*(grid k:ℝ) = (sq k:ℝ)+2 := by exact_mod_cast eq
    rw [castSq] at e
    have z := cross12 _ d
    rw [sub_add_cancel] at z
    rw [show (grid k:ℝ) = ((k:ℝ)^2+3*k+(2))/4 by linarith]
    exact z
  · have e : 4*(grid k:ℝ) = (sq k:ℝ)+4 := by exact_mod_cast eq
    rw [castSq] at e
    have z := cross14 _ d
    rw [sub_add_cancel] at z
    rw [show (grid k:ℝ) = ((k:ℝ)^2+3*k+(4))/4 by linarith]
    exact z
  · have e : 4*(grid k:ℝ) = (sq k:ℝ)+6 := by exact_mod_cast eq
    rw [castSq] at e
    have z := cross16 _ f
    rw [sub_add_cancel] at z
    rw [show (grid k:ℝ) = ((k:ℝ)^2+3*k+(6))/4 by linarith]
    exact z
  · have e : 4*(grid k:ℝ) = (sq k:ℝ)+8 := by exact_mod_cast eq
    rw [castSq] at e
    have u : 40 ≤ k := by by_contra! lt; exact notEight hk lt a b c eq
    have w : 0 ≤ (k:ℝ)-40 := sub_nonneg.mpr (by exact_mod_cast u)
    have z := cross18 _ w
    rw [sub_add_cancel] at z
    rw [show (grid k:ℝ) = ((k:ℝ)^2+3*k+(8))/4 by linarith]
    exact z

theorem touch (hk : 16 ≤ k) (a : k ≠ 21) (b : k ≠ 24) (c : k ≠ 37) :
    Race k (grid k) := by
  have j := big hk
  exact lose (by omega) (by omega) (gridFacts k).2.2 (strictTouch hk a b c).le
