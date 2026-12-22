module
public import LocalBoth
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
open Boundary Boundary.Board
namespace Universal
open Bridge
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {d : ℕ} {M : ℝ}

/-- Degree two and three already have exact formulae.
In the remaining degrees both comparison estimates are now proved. -/
theorem universal_exclusion (hd : 2 ≤ d) :
    ∃ K, ∀ k ≥ K, (lastFailure d k:ℤ) ≤ prediction hd k := by
  by_cases a : 4 ≤ d
  · exact upper hd (by omega) (localLower a)
  obtain ⟨K,h⟩ := (period_reduction hd (fun b => False.elim (a b))).1
  exact ⟨K,fun k hk => (h k hk).1.le⟩

/-- Strict reversal at the predicted integer, including the low degrees. -/
theorem universal_attainment (hd : 2 ≤ d) :
    ∃ K, ∀ k ≥ K, ∃ n : ℕ, (n:ℤ) = prediction hd k ∧ StrictPair d k n := by
  by_cases a : 4 ≤ d
  · exact lower hd (localWitness a)
  obtain ⟨K,h⟩ := (period_reduction hd (fun b => False.elim (a b))).1
  exact ⟨K,fun k hk => ⟨_,h k hk⟩⟩

theorem boundary_and_reversal (hd : 2 ≤ d) :
    ∃ K, ∀ k ≥ K, (lastFailure d k:ℤ) = prediction hd k ∧ StrictPair d k (lastFailure d k) := by
  obtain ⟨A,a⟩ := universal_exclusion hd
  obtain ⟨B,b⟩ := universal_attainment hd
  refine ⟨A+B+3,fun k hk => ?_⟩
  have u := a k (by omega)
  obtain ⟨n,e,w⟩ := b k (by omega)
  have l : n ≤ lastFailure d k := by
    obtain ⟨h,rfl⟩ : ∃ h, k=h+2 := ⟨k-2,by omega⟩
    exact (Boundary.Board.maximum hd (by omega : 1 ≤ h)).2 n w.fail
  have v : n = lastFailure d k := by omega
  exact ⟨by omega,v ▸ w⟩

/-- No analytic hypothesis or oracle. Every eventual shift is characterized. -/
theorem universal_period (d : ℕ) (hd : 2 ≤ d) :
    (∃ K, ∀ k ≥ K, (lastFailure d k:ℤ) = prediction hd k ∧ StrictPair d k (lastFailure d k)) ∧
    (∀ p : ℕ, (∃ K, ∀ k ≥ K, residual d (k+p) = residual d k) ↔
      (if d%2=1 then d^2 else 4*d^2) ∣ p) := by
  have t := boundary_and_reversal hd
  refine ⟨t,actual_periods_of_formula hd ?_⟩
  obtain ⟨K,h⟩ := t
  exact ⟨K,fun k hk => (h k hk).1⟩

theorem unconditional (hd : 2 ≤ d) : Exact hd := universal_period d hd

theorem least_period (hd : 2 ≤ d) :
    0 < period d ∧ Periodic (residual d) (period d) ∧
    ∀ p, 0 < p → Periodic (residual d) p → period d ≤ p := by
  have t := (unconditional hd).2
  refine ⟨?_,(t _).mpr (dvd_refl _),fun p h a => Nat.le_of_dvd h ((t p).mp a)⟩
  have : 0 < d := by omega
  unfold period;split <;> positivity

theorem no_failure_above (hd : 2 ≤ d) :
    ∃ K, ∀ k ≥ K, ∀ n : ℕ, prediction hd k < (n:ℤ) → ¬ Fails d k n := by
  obtain ⟨A,a⟩ := universal_exclusion hd
  refine ⟨A+3,fun k hk n l f => ?_⟩
  have x := a k (by omega)
  obtain ⟨h,rfl⟩ : ∃ h, k=h+2 := ⟨k-2,by omega⟩
  have y := (Boundary.Board.maximum hd (by omega : 1 ≤ h)).2 n f
  omega

