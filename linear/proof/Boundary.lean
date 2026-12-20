module
public import Threshold

@[expose] public section
open Finset
noncomputable section
namespace Boundary.Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β}
variable {k d : ℕ}

/-- The normalization by degree sum agrees with singleton matchings. -/
theorem edge_count (G : Board α) : G.size = (G.count 1:ℝ) := by
  have e := G.derivative 0
  simp [mzero] at e
  unfold size deg
  change _ = G.m ∅ 1
  linarith

theorem two_exact (hd : 2 ≤ d) (cap : G.Cap d) (r : R.Full d) (eq : G.size = R.size) :
    2*((G.count 2:ℝ)-R.count 2) = G.V d := by
  obtain ⟨p,_,w⟩ := interpolate cap r eq 0
  rw [sum_range_one,(setup hd cap r eq).first,ac0,mul_one] at w
  exact w

theorem two_strict (hd : 2 ≤ d) (cap : G.Cap d) (r : R.Full d) (eq : G.size = R.size)
    (bad : G.Under d) : R.count 2 < G.count 2 := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  have e : (R.count 2:ℝ) < G.count 2 := by linarith [two_exact hd cap r eq,gap r cap eq bad]
  exact_mod_cast e

/-- Statement using only the cardinalities of sets of matchings. -/
theorem all_k (hd : 2 ≤ d) (hk : 2 ≤ k) (cap : G.Cap d) (r : R.Full d)
    (eq : G.count 1 = R.count 1) (bad : G.Under d)
    (enough : ((d:ℝ)-1)*(k-2)*(k-3)/4+32*d*(k-2) ≤ G.count 1) :
    R.count k < G.count k := by
  have e : G.size = R.size := by rw [edge_count,edge_count,eq]
  obtain ⟨h,rfl⟩ : ∃ h, k=h+2 := ⟨k-2,by omega⟩
  cases h with
  | zero => exact two_strict hd cap r e bad
  | succ h =>
    apply separation hd (by omega) cap r e bad
    rw [edge_count]
    unfold critical
    push_cast at *
    linarith
