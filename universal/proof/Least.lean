module
public import Period
@[expose] public section
noncomputable section
namespace Universal
set_option maxHeartbeats 4000000
variable {d h : ℕ}

def jump (d k h : ℕ) : ℤ :=
  (h:ℤ)*(((d:ℤ)-1)*(2*k+h-9)+12)

lemma jump_eq (d k h : ℕ) :
    (jump d k h : ℝ) = 4 * (mainTerm d (k+h) - mainTerm d k) := by
  unfold jump mainTerm
  push_cast
  ring

lemma jump_period (d k : ℕ) : 4*(d:ℤ)^2 ∣ jump d k (period d) := by
  unfold period
  split
  · rename_i odd
    let m : ℤ := (d:ℤ)/2
    have h : (d:ℤ) = 2*m+1 := by unfold m; omega
    refine ⟨m*(k+2*m^2+2*m-4)+3,?_⟩
    unfold jump
    push_cast
    rw [h]
    ring
  unfold jump
  push_cast
  exact dvd_mul_right _ _

theorem difference_dvd {u : ℕ → ℤ}
    (du : ∀ k, (d:ℤ) ∣ u k) {K : ℕ}
    (rep : ∀ k ≥ K, (u (k+h):ℝ) - mainTerm d (k+h) = (u k:ℝ)-mainTerm d k) :
    d ∣ h := by
  have e (i : ℕ) (w : K ≤ i) :
      jump d i h = 4*(u (i+h)-u i) := by
    apply Int.cast_injective (α:=ℝ)
    rw [jump_eq]
    push_cast
    linarith only [rep i w]
  have a : (h:ℤ)*((d:ℤ)-1) =
      2*((u (K+1+h)-u (K+1))-(u (K+h)-u K)) := by
    have c := e K le_rfl
    have v := e (K+1) (by omega)
    unfold jump at c v
    push_cast at v
    linarith
  have b : (d:ℤ) ∣ (h:ℤ)*((d:ℤ)-1) := by
    rw [a]
    exact dvd_mul_of_dvd_right (dvd_sub (dvd_sub (du _) (du _)) (dvd_sub (du _) (du _))) _
  apply Int.natCast_dvd_natCast.mp
  convert dvd_sub (dvd_mul_left (d:ℤ) (h:ℤ)) b using 1
  ring

lemma lock_divisor (hd : 2 ≤ d) (dh : d ∣ h) (t : ℕ)
    (r : 4*(d:ℤ)^2 ∣ jump d (10+4*d*t) h) : period d ∣ h := by
  obtain ⟨u,hu⟩ := Int.natCast_dvd_natCast.mpr dh
  obtain ⟨v,hv⟩ := r
  let b : ℤ := ((d:ℤ)-1)*(2*↑(10+4*d*t:ℕ)+h-9)+12
  let z : ℤ := 11+((d:ℤ)-1)*(8*t+u)
  have be : b = 1+(d:ℤ)*z := by
    unfold b z
    push_cast
    rw [hu]
    ring
  change (h:ℤ)*b = 4*(d:ℤ)^2*v at hv
  let w := 4*v-u*z
  have e : (h:ℤ) = (d:ℤ)^2*w := by
    rw [be,hu] at hv
    rw [hu]
    unfold w
    linarith
  apply Int.natCast_dvd_natCast.mp
  unfold period
  split
  · push_cast
    exact ⟨w,e⟩
  · rename_i he
    have dv : (d:ℤ) = 2*((d:ℤ)/2) := by omega
    have dd : (d:ℤ)^2 ≠ 0 := by positivity
    have eq : w*b = 4*v := by
      apply mul_left_cancel₀ dd
      rw [e] at hv
      linarith
    have bb : b = 2*((d:ℤ)/2*z)+1 := by rw [be];linear_combination z*dv
    have f : w = 4*(v*(1-2*((d:ℤ)/2*z))+w*((d:ℤ)/2*z)^2) := by
      rw [bb] at eq
      linear_combination (1-2*((d:ℤ)/2*z))*eq
    push_cast
    refine ⟨v*(1-2*((d:ℤ)/2*z))+w*((d:ℤ)/2*z)^2,?_⟩
    rw [e, mul_comm (4:ℤ) ((d:ℤ)^2), mul_assoc, ← f]

namespace Prices
variable (P : Prices d) (hd : 2 ≤ d) (C : ℝ)

theorem step (k : ℕ) : P.rem hd C (k+period d) = P.rem hd C k := by
  obtain ⟨z,h⟩ := jump_period d k
  have e := congrArg (Int.cast (R:=ℝ)) h
  rw [jump_eq] at e
  push_cast at e
  unfold rem value
  rw [P.shift hd (x:=mainTerm d k+C) (y:=mainTerm d (k+period d)+C) z (by linarith)]
  push_cast
  linarith

theorem allPeriods (h : ℕ) : Periodic (P.rem hd C) h ↔ period d ∣ h := by
  constructor
  · rintro ⟨K,r⟩
    have dh := difference_dvd (P.value_dvd hd C) (h:=h) (K:=K) r
    obtain ⟨t,w,s⟩ := P.small hd C K
    let k := 10+4*d*t
    have q : P.rem hd C (k+h) = P.rem hd C k := r k w
    have x : (d:ℤ)^2 ∣ P.value hd C k :=
      P.lock hd (x:=mainTerm d k+C) (by change C-((P.value hd C k:ℝ)-mainTerm d k) ≤ d at s; unfold value at s;linarith)
    have l : C-P.rem hd C (k+h) ≤ d := by rw [q];exact s
    have y : (d:ℤ)^2 ∣ P.value hd C (k+h) :=
      P.lock hd (x:=mainTerm d (k+h)+C) (by unfold rem value at l;linarith)
    apply lock_divisor hd dh t
    obtain ⟨z,v⟩ := dvd_sub y x
    refine ⟨z,?_⟩
    apply Int.cast_injective (α:=ℝ)
    rw [jump_eq]
    have j := congrArg (Int.cast (R:=ℝ)) v
    push_cast at j ⊢
    unfold rem at q
    change 4 * (mainTerm d (k+h) - mainTerm d k) = _
    linarith only [q,j]
  · rintro ⟨m,rfl⟩
    refine ⟨0, fun k _ => ?_⟩
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ←add_assoc, P.step, ih]

theorem transfer {f : ℕ → ℝ} (eq : ∃ K, ∀ k ≥ K, f k = P.rem hd C k) (p : ℕ) :
    Periodic f p ↔ period d ∣ p := by
  obtain ⟨K,w⟩ := eq
  rw [←P.allPeriods hd C p]
  constructor
  · rintro ⟨M,t⟩
    refine ⟨max K M, fun k h => ?_⟩
    rw [←w (k+p) (by omega), ←w k (by omega), t _ (by omega)]
  rintro ⟨M,t⟩
  refine ⟨max K M, fun k h => ?_⟩
  rw [w (k+p) (by omega), w k (by omega), t _ (by omega)]
