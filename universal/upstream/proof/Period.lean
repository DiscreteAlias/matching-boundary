module
public import Finite
@[expose] public section
noncomputable section
namespace Two
set_option maxHeartbeats 1400000
/-- Four times the signed error, an integer. -/
def rem4 (k : ℕ) : ℤ := 4 * ↑(boundary k) - ↑(sq k)
def repeats (p t : ℕ) : Prop := ∀ k, t ≤ k → rem4 (k+p) = rem4 k

theorem formula {k : ℕ} (h : 38 ≤ k) : boundary k = grid k := by
  unfold boundary
  split_ifs <;> omega

theorem residues {k : ℕ} (h : 38 ≤ k) :
    rem4 k = 8 - (↑((sq k + 8) % 16) : ℤ) := by
  rw [rem4,formula h,grid]
  omega

theorem sharp {k : ℕ} (h : 38 ≤ k) : -6 ≤ rem4 k ∧ rem4 k ≤ 8 := by
  have b := gridFacts k
  rw [rem4,formula h]; omega

theorem period16 : repeats 16 38 := by
  intro k h
  have e : sq (k+16) = sq k + 16*(2*k+19) := by unfold sq; ring
  rw [residues (by omega : 38 ≤ k+16),residues h,e]
  omega

theorem periodDivides {p t : ℕ} (h : repeats p t) : 16 ∣ p := by
  let k := t+38
  have r (m : ℕ) (v : k ≤ m) : 16 ∣ (2*m*p + p*p + 3*p) := by
    have u := h m (by unfold k at v; omega)
    have a : 38 ≤ m := by unfold k at v; omega
    rw [residues (by omega : 38 ≤ m+p),residues a] at u
    rw [show sq (m+p) = sq m+(2*m*p+p*p+3*p) by unfold sq;ring] at u
    omega
  have x := r k le_rfl
  have y := r (k+1) (by omega)
  rw [show 2*(k+1)*p=2*k*p+2*p by ring] at y
  have hp : 8 ∣ p := by omega
  obtain ⟨a,ha⟩ := hp
  have b : 16 ∣ 2*k*p := ⟨k*a,by rw [ha]; ring⟩
  have c : 16 ∣ p*p := ⟨4*a*a,by rw [ha]; ring⟩
  omega

theorem periods (p : ℕ) : (∃ t, repeats p t) ↔ 16 ∣ p := by
  constructor
  · rintro ⟨t,h⟩; exact periodDivides h
  rintro ⟨a,rfl⟩
  refine ⟨38,?_⟩
  intro k h
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,period16 _ (by omega),ih]

theorem startOptimal {p t : ℕ} (hp : 0 < p) (h : repeats p t) : 38 ≤ t := by
  by_contra! u
  have a := h 37 (by omega)
  obtain ⟨v,rfl⟩ := periodDivides h
  have eq : sq (37 + 16*v) = sq 37 + 16*(77*v+16*v*v) := by unfold sq;ring
  rw [residues (by omega : 38 ≤ 37+16*v), eq] at a
  have r : rem4 37 = -8 := by decide
  have q : sq 37 = 1480 := by decide
  omega

theorem extremes (v : ℕ) : rem4 (40+16*v) = 8 ∧ rem4 (38+16*v) = -6 := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc,period16 _ (by omega),period16 _ (by omega)]
    exact ih
