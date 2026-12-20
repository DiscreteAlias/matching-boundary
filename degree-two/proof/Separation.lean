module
public import Compare

@[expose] public section
noncomputable section
open Finset PowerSeries
open scoped Classical
namespace Boundary.Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β}
variable {h d : ℕ}
def Under (G : Board α) (d : ℕ) := ∃ v, 0 < G.deg v ∧ G.deg v < d
lemma setup (hd : 2 ≤ d) (cap : G.Cap d) (r : R.Full d) (eq : G.size = R.size) :
    Cost d (G.V d) (2*G.size*((d:ℝ)-1)^2) (G.loss d) (R.loss d) := by
  have a := r.cap.envelope hd
  rw [r.noLag,←eq,mul_zero,map_zero,zero_mul,zero_add] at a
  have x : 0 ≤ G.size := by unfold size; positivity
  exact ⟨cap.Vnn,by positivity,cap.loss_pos hd,r.cap.loss_pos hd,G.loss0 d,by rw [R.loss0,r.noLag,mul_zero],
    cap.envelope hd,a⟩

/-- Uniform separation. Both part sizes can vary. The index is k=h+2. -/
theorem separation (hd : 2 ≤ d) (hh : 1 ≤ h)
    (cap : G.Cap d) (r : R.Full d) (eq : G.size = R.size) (bad : G.Under d)
    (enough : critical d h + 32*d*(h:ℝ) ≤ G.size) :
    R.count (h+2) < G.count (h+2) := by
  have d2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have x : 0 ≤ critical d h := by
    have a : 0 ≤ (d:ℝ)-1 := by linarith
    have b : 0 ≤ (h:ℝ)-1 := by linarith
    unfold critical; positivity
  obtain ⟨y,t,s⟩ := scale_of hd hh (show 32*(d:ℝ)*h ≤ G.size by linarith)
  obtain ⟨p,q,w⟩ := interpolate cap r eq h
  have j := positive s (s.good q) (setup hd cap r eq) (gap r cap eq bad) enough
  unfold delta at j
  rw [←w] at j
  have v : R.m ∅ (h+2) < G.m ∅ (h+2) := by linarith
  unfold m at v
  unfold count; exact_mod_cast v

/-- Lower-side comparison on the two structural extremes. -/
theorem reverse_pair (hd : 2 ≤ d) (hh : 2 ≤ h)
    (cap : G.Cap d) (r : R.Full d) (eq : G.size = R.size)
    (v : G.V d = 2*((d:ℝ)-1)) (o : G.Sparse) (cl : R.Dense)
    (lo : 32*d*(h:ℝ) ≤ G.size) (hi : G.size+64*d*(h:ℝ) ≤ critical d h) :
    G.count (h+2) < R.count (h+2) := by
  obtain ⟨y,t,s⟩ := scale_of hd (by omega : 1 ≤ h) lo
  obtain ⟨p,q,w⟩ := interpolate cap r eq h
  have c := setup hd cap r eq
  rw [v] at c
  have j := negative s (s.good q) hh c
    ⟨by rw [←v];exact cap.openBound hd o,by rw [eq];exact r.closedBound hd cl⟩ hi
  unfold delta at j
  rw [←w] at j
  have f : G.m ∅ (h+2) < R.m ∅ (h+2) := by linarith
  unfold m at f
  unfold count; exact_mod_cast f
