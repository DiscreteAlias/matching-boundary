module
public import Comparison
public import Clock3
public import Strict
@[expose] public section
noncomputable section
open Boundary Boundary.Board
open scoped Classical
namespace Universal
set_option maxHeartbeats 4000000
variable {d : ℕ}

theorem two_rule (k : ℕ) :
    prediction (by decide : 2 ≤ 2) k = ↑(4*((k*(k+3)+8)/16):ℕ) := by
  let h : 2 ≤ 2 := by decide
  let a := (k*(k+3)+8)/16
  let X := mainTerm 2 k + constant 2
  have x : X = (k:ℝ)*(k+3)/4+5/2 := by unfold X mainTerm constant;norm_num;ring
  have even : k*(k+3)%2 = 0 := by
    rw [Nat.mul_mod,Nat.add_mod k 3]
    rcases (show k%2=0 ∨ k%2=1 by omega) with t|t <;> rw [t]
  have e : 16*(a:ℝ) ≤ (k:ℝ)*(k+3)+8 := by
    exact_mod_cast (show 16*a ≤ k*(k+3)+8 by unfold a;omega)
  have f : (k:ℝ)*(k+3)+8 ≤ 16*(a:ℝ)+14 := by
    exact_mod_cast (show k*(k+3)+8 ≤ 16*a+14 by unfold a;omega)
  have u : 4*(a:ℝ) < X := by linarith
  have v : X ≤ 4*(a:ℝ)+4 := by linarith
  change (profile h).best h X = ↑(4*a:ℕ)
  have w := (profile h).spec h X
  apply le_antisymm
  · obtain ⟨_,⟨α,i,R,r,b,rfl⟩,t⟩ := w.1
    have y := (cost_bound h r).1
    by_contra! gt
    have l : 4*(a:ℝ) < ((profile h).best h X:ℝ) := by exact_mod_cast gt
    have o : 4 ∣ R.count 1 := by
      by_contra z
      have g := (r.graphGap h).2 z
      unfold cost at t
      norm_num at g t
      linarith
    have dv : (4:ℤ) ∣ R.count 1 := by exact_mod_cast o
    norm_num at b
    have z : (4:ℤ) ∣ (profile h).best h X := by simpa using dvd_add b dv
    have t1 : (4:ℤ)*a+4 ≤ (profile h).best h X := by push_cast at gt;omega
    have t2 : 4*(a:ℝ)+4 ≤ ((profile h).best h X:ℝ) := by exact_mod_cast t1
    linarith
  apply w.2
  refine ⟨0,?_,?_⟩
  · simpa using (profile h).free (a:ℤ)
  push_cast
  linarith

theorem three_rule (k : ℕ) (hk : 3 ≤ k) :
    prediction (by decide : 2 ≤ 3) k = ↑(Cubic.grid k) := by
  let h : 2 ≤ 3 := by decide
  let X := mainTerm 3 k + constant 3
  have x : X = Cubic.F k + 12 := by unfold X mainTerm constant Cubic.F;norm_num;ring
  obtain ⟨t1,t2⟩ := Cubic.tickRange k
  have e : (4:ℝ) ≤ Cubic.tick k := by exact_mod_cast t1
  have f : (Cubic.tick k:ℝ) ≤ 10 := by exact_mod_cast t2
  have u : (Cubic.grid k:ℝ) < X := by linarith only [x,f,Cubic.gridE k hk]
  have v : X ≤ (Cubic.grid k:ℝ)+8 := by linarith only [x,e,Cubic.gridE k hk]
  have m : (9:ℤ) ∣ Cubic.grid k := by exact_mod_cast Cubic.gridDvd k
  change (profile h).best h X = _
  have w := (profile h).spec h X
  apply le_antisymm
  · have b3 : (3:ℤ) ∣ (profile h).best h X := (profile h).multiple w.1.choose_spec.1
    obtain ⟨_,⟨α,i,R,r,b,rfl⟩,t⟩ := w.1
    have y := (cost_bound h r).1
    by_contra! gt
    have l : (Cubic.grid k:ℝ)+3 ≤ ((profile h).best h X:ℝ) := by
      exact_mod_cast (show (Cubic.grid k:ℤ)+3 ≤ (profile h).best h X by omega)
    have o : 9 ∣ R.count 1 := by
      by_contra z
      have g := r.sixGap z
      rw [R.edge_count] at g
      unfold cost at t
      norm_num at t
      linarith
    have dv : (9:ℤ) ∣ R.count 1 := by exact_mod_cast o
    norm_num at b
    have z : (9:ℤ) ∣ (profile h).best h X := by simpa using dvd_add b dv
    have t3 : (Cubic.grid k:ℝ)+9 ≤ ((profile h).best h X:ℝ) := by
      exact_mod_cast (show (Cubic.grid k:ℤ)+9 ≤ (profile h).best h X by omega)
    linarith
  apply w.2
  refine ⟨0,?_,by push_cast;linarith⟩
  obtain ⟨b,t⟩ := m
  rw [t]
  simpa using (profile h).free b

def Exact (hd : 2 ≤ d) :=
  (∃ K, ∀ k ≥ K, (lastFailure d k:ℤ) = prediction hd k ∧ StrictPair d k (lastFailure d k)) ∧
    (∀ p, Periodic (residual d) p ↔ period d ∣ p)

theorem two : Exact (by decide : 2 ≤ 2) := by
  have a (k : ℕ) (e : 38 ≤ k) :
      (lastFailure 2 k:ℤ) = prediction (by decide : 2 ≤ 2) k := by
    rw [two_rule,Two.tail e]
  exact ⟨⟨38,fun k hk => ⟨a k hk,Two.strictHit (by omega)⟩⟩,
    actual_periods_of_formula _ ⟨38,a⟩⟩

theorem three : Exact (by decide : 2 ≤ 3) := by
  obtain ⟨K,h⟩ := Cubic.eventual
  have a (k : ℕ) (e : K+3 ≤ k) :
      (lastFailure 3 k:ℤ) = prediction (by decide : 2 ≤ 3) k := by
    rw [three_rule k (by omega),(h k (by omega)).1]
    rfl
  exact ⟨⟨K+3,fun k hk => ⟨a k hk,(h k (by omega)).2.1⟩⟩,
    actual_periods_of_formula _ ⟨K+3,a⟩⟩

/-- Conditional in degrees at least four. Both remaining estimates are explicit. -/
theorem period_reduction (hd : 2 ≤ d)
    (localEstimates : 4 ≤ d → LocalLower d ∧ LocalWitness d) : Exact hd := by
  rcases (show d=2 ∨ d=3 ∨ 4 ≤ d by omega) with rfl|rfl|a
  · exact two
  · exact three
  exact reduction hd (by omega) (localEstimates a).1 (localEstimates a).2
