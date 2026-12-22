module
public import Gram
@[expose] public section
noncomputable section
open Finset Boundary Boundary.Board
open scoped Classical
namespace Universal
set_option maxHeartbeats 3000000
variable {d : ℕ} {α : Type} [Fintype α] {R : Board α}

def constant (d : ℕ) : ℝ :=
  let q := (d:ℝ)-1
  (73*q^2-90*q+32)/(6*q)

def cost (d : ℕ) (R : Board α) : ℝ :=
  (((d:ℝ)-1)^2*R.count 1-R.loops/2)/((d:ℝ)-1)^2

theorem cost_bound (hd : 2 ≤ d) (r : R.Full d) :
    0 ≤ cost d R ∧ (cost d R < d → d^2 ∣ R.count 1) := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  have z : 0 < ((d:ℝ)-1)^2 := pow_pos (by linarith) _
  obtain ⟨p,u⟩ := r.graphGap hd
  refine ⟨div_nonneg p z.le,fun l => ?_⟩
  by_contra g
  nlinarith only [u g,(div_lt_iff₀ z).mp l,h]

def realized (d : ℕ) (n : ℤ) (c : ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (R : Board α), R.Full d ∧
    (d:ℤ)^2 ∣ n-R.count 1 ∧ c = cost d R

def nullBoard : Board Empty where
  N := fun _ => ∅
  side := fun _ => false
  sym := by intro a;cases a
  cross := by intro a;cases a

theorem null_count : nullBoard.count 1 = 0 := by
  have e := nullBoard.edge_count
  simpa [size] using e.symm

def profile (hd : 2 ≤ d) : Prices d where
  rel := realized d
  nonneg := by
    rintro n _ ⟨α,i,R,r,_,rfl⟩
    exact (cost_bound hd r).1
  multiple := by
    rintro n _ ⟨α,i,R,r,h,_⟩
    have m : (d:ℤ) ∣ R.count 1 := Int.natCast_dvd_natCast.mpr r.multiple
    have t : (d:ℤ) ∣ (d:ℤ)^2 := by rw [sq];exact dvd_mul_right _ _
    simpa using dvd_add (dvd_trans t h) m
  free := by
    intro z
    refine ⟨Empty,inferInstance,nullBoard,(fun a => by cases a),?_,?_⟩
    · simp [null_count]
    simp [cost,null_count,loops,trips]
  invariant := by
    rintro n c z ⟨α,i,R,r,h,l⟩
    refine ⟨α,i,R,r,?_,l⟩
    rw [add_sub_right_comm]
    exact dvd_add h (dvd_mul_right _ _)
  gap := by
    rintro n _ ⟨α,i,R,r,h,rfl⟩ l
    have w : (d:ℤ)^2 ∣ R.count 1 := by exact_mod_cast (cost_bound hd r).2 l
    simpa using dvd_add h w

def prediction (hd : 2 ≤ d) := (profile hd).value hd (constant d)
def residual (d k : ℕ) := (lastFailure d k:ℝ) - mainTerm d k

theorem predicted_periods (hd : 2 ≤ d) (p : ℕ) :
    Periodic (fun k => (prediction hd k:ℝ) - mainTerm d k) p ↔ period d ∣ p :=
  (profile hd).allPeriods hd (constant d) p

theorem graph_multiple (hd : 2 ≤ d) {k : ℕ} (hk : 3 ≤ k) :
    d ∣ lastFailure d k := by
  obtain ⟨h,rfl⟩ : ∃ h,k=h+2 := ⟨k-2,by omega⟩
  rcases (maximum hd (by omega : 1 ≤ h)).1 with x|⟨α,β,i,j,G,R,_,_,r,_,y,_⟩
  · rw [x];exact dvd_zero _
  rw [R.edge_count] at y
  rw [←show R.count 1 = lastFailure d (h+2) by exact_mod_cast y]
  exact r.multiple

theorem actual_obstruction (hd : 2 ≤ d) {p : ℕ} (e : Periodic (residual d) p) :
    d ∣ p := by
  obtain ⟨K,t⟩ := e
  let u (k : ℕ) : ℤ := if k ≥ 3 then ↑(lastFailure d k) else 0
  have m (k : ℕ) : (d:ℤ) ∣ u k := by
    unfold u
    split
    · rename_i h
      exact Int.natCast_dvd_natCast.mpr (graph_multiple hd h)
    exact dvd_zero _
  apply difference_dvd m (K:=max K 3)
  intro k hk
  simpa [u,show k ≥ 3 by omega,show k+p ≥ 3 by omega,residual] using t k (by omega)

theorem actual_periods_of_formula (hd : 2 ≤ d)
    (h : ∃ K, ∀ k ≥ K, (lastFailure d k:ℤ) = prediction hd k) (p : ℕ) :
    Periodic (residual d) p ↔ period d ∣ p := by
  apply (profile hd).transfer hd (constant d)
  obtain ⟨K,t⟩ := h
  refine ⟨K,fun k hk => ?_⟩
  change _ = (prediction hd k:ℝ) - mainTerm d k
  rw [←t k hk]
  simp [residual]
