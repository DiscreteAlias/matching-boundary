module
public import Padding
@[expose] public section
noncomputable section
open Finset Boundary Boundary.Board
open scoped Classical
namespace Universal
set_option maxHeartbeats 3200000
variable {d k : ℕ} {α : Type} [Fintype α] {R : Board α}

def unitStep (d : ℕ) := if d%2=1 then d else 4*d

/-- Unconditional. Requires neither a rounding formula nor a claim of periodicity. -/
theorem actual_divisor (hd : 2 ≤ d) {p : ℕ} (e : Periodic (residual d) p) :
    unitStep d ∣ p := by
  have dp := actual_obstruction hd e
  unfold unitStep
  split
  · exact dp
  rename_i ev
  obtain ⟨K,r⟩ := e
  let j := K+3
  obtain ⟨u,x⟩ := Int.natCast_dvd_natCast.mpr dp
  obtain ⟨v,y⟩ := dvd_sub (Int.natCast_dvd_natCast.mpr (graph_multiple hd (show 3 ≤ j+p by omega)))
    (Int.natCast_dvd_natCast.mpr (graph_multiple hd (show 3 ≤ j by omega)))
  have e1 : jump d j p = 4*(d:ℤ)*v := by
    apply Int.cast_injective (α:=ℝ)
    have a := r j (by unfold j;omega)
    unfold residual at a
    have b := congrArg (Int.cast (R:=ℝ)) y
    rw [jump_eq]
    push_cast at b ⊢
    linarith
  let b := ((d:ℤ)-1)*(2*j+p-9)+12
  have e2 : u*b = 4*v := by
    apply mul_left_cancel₀ (show (d:ℤ) ≠ 0 by positivity)
    change (p:ℤ)*b = _ at e1
    rw [x] at e1
    linarith
  let t := (d:ℤ)/2
  have t2 : (d:ℤ) = 2*t := by unfold t;omega
  let z := (2*t-1)*((j:ℤ)+t*u)-9*t+10
  have odd : b = 2*z+1 := by unfold b z; rw [x,t2];ring
  have f : u = 4*(v*(1-2*z)+u*z^2) := by
    rw [odd] at e2
    linear_combination (1-2*z)*e2
  apply Int.natCast_dvd_natCast.mp
  push_cast
  refine ⟨v*(1-2*z)+u*z^2,?_⟩
  rw [x,mul_comm (4:ℤ) (d:ℤ),mul_assoc,←f]

def slope (d : ℕ) := ((d:ℝ)-1)^2/4
def margin (d k : ℕ) (R : Board α) :=
  (R.count 1:ℝ)+cost d R-(mainTerm d k+constant d)

theorem lattice (hd : 2 ≤ d) (r : R.Full d) (k : ℕ) :
    ∃ w : ℤ, 48*(slope d*margin d k R) = w := by
  obtain ⟨v,e⟩ := cost_discrete hd R r
  let q := (d:ℤ)-1
  let m := q*k^2+(21-9*(d:ℤ))*k
  refine ⟨12*q^2*(R.count 1)+6*v-3*q^2*m-2*q*(73*q^2-90*q+32),?_⟩
  unfold margin mainTerm slope
  unfold m q
  push_cast
  have a : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have c : 12*((d:ℝ)-1)^2*constant d =
      2*((d:ℝ)-1)*(73*((d:ℝ)-1)^2-90*((d:ℝ)-1)+32) := by
    unfold constant
    dsimp
    field_simp
    ring
  linarith only [e,c]

def correction (q s t : ℝ) : ℝ :=
  (-24*t*q^2+129*q^3-6*q^2*s-455*q^2+18*q*s+456*q-112)/6

theorem atTie (hd : 2 ≤ d) (c t : ℝ) :
    let q := (d:ℝ)-1
    correction q (constant d-c) t =
      (28*q^3-85*q^2+77*q-8)/3+4*(1-t)*q^2+c*q*(q-3) := by
  have a : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  dsimp [correction,constant]
  field_simp
  ring

theorem tie_positive (hd : 2 ≤ d) {c t : ℝ} (u : 0 ≤ c) (s : 4 ≤ d ∨ c=0)
    (e : t ≤ 1) : 4 ≤ correction ((d:ℝ)-1) (constant d-c) t := by
  rw [atTie hd]
  have p : 0 ≤ 4*(1-t)*((d:ℝ)-1)^2 := by have := sub_nonneg.mpr e;positivity
  by_cases h : 4 ≤ d
  · let z := (d:ℝ)-4
    have a : 0 ≤ z := sub_nonneg.mpr (by exact_mod_cast h)
    have v : 0 ≤ c*(z+3)*z := by positivity
    have w : 0 ≤ 323*z+167*z^2+28*z^3 := by positivity
    unfold z at w v
    linarith only [w,v,p]
  rw [s.resolve_left h,zero_mul,zero_mul]
  rcases (show d=2 ∨ d=3 by omega) with rfl|rfl <;> norm_num at p ⊢ <;> linarith

theorem gapAtTwo {k : ℕ} (r : R.Full 2)
    (large : prediction (by decide : 2 ≤ 2) k < (R.count 1:ℤ))
    (tie : margin 2 k R = 0) : cost 2 R = 0 := by
  let h : 2 ≤ 2 := by decide
  have e := (profile h).lower h (mainTerm 2 k+constant 2)
  have b : (prediction h k:ℝ) < R.count 1 := by exact_mod_cast large
  change _ ≤ (prediction h k:ℝ) at e
  unfold margin at tie
  by_cases j : 2^2 ∣ R.count 1
  · by_contra c
    have x := lt_of_le_of_ne (cost_bound h r).1 (Ne.symm c)
    obtain ⟨w,u⟩ := Int.natCast_dvd_natCast.mpr j
    push_cast at u
    have ok : (profile h).ok (mainTerm 2 k+constant 2) (R.count 1) := by
      refine ⟨0,?_,?_⟩
      · rw [u];exact (profile h).free w
      push_cast
      linarith
    exact (not_lt_of_ge (((profile h).spec h _).2 _ ok)) large
  have g := (r.graphGap h).2 j
  unfold cost at tie
  norm_num at g e tie
  linarith
