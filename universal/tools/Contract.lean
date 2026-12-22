import FullPeriod

/- Read-only type checks against a second spelling of the problem.
   No new definitions below participate in the exported result. -/
noncomputable section
open Finset Boundary Universal
open scoped Classical
namespace Audit
set_option maxHeartbeats 4000000

def m {α : Type} [Fintype α] (G : Board α) (k : ℕ) : ℕ :=
  (univ.filter fun M : Finset (Finset α) => M.card = k ∧
    (∀ e ∈ M, ∃ a, ∃ b ∈ G.N a, e = {a,b}) ∧
    (∀ e ∈ M, ∀ f ∈ M, ∀ v ∈ e, v ∈ f → e = f)).card

lemma count {α : Type} [Fintype α] (G : Board α) (k : ℕ) : m G k = G.count k := by
  simp [m,Board.count,Board.sets,Board.Valid]

def pair (cmp : ℕ → ℕ → Prop) (d k n : ℕ) : Prop :=
  ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (G : Board α) (R : Board β),
    (∀ x, (G.N x).card ≤ d) ∧ (∃ x, 0 < (G.N x).card ∧ (G.N x).card < d) ∧
    (∀ y, (R.N y).card = d) ∧ m G 1 = n ∧ m R 1 = n ∧ cmp (m G k) (m R k)

def N (d k : ℕ) := sSup {n : ℕ | n=0 ∨ pair (· ≤ ·) d k n}
def L (d k : ℕ) : ℝ := (((d:ℝ)-1)*k^2 + (21-9*(d:ℝ))*k)/4

lemma le_pair (d k n : ℕ) : pair (· ≤ ·) d k n ↔ Board.Fails d k n := by
  simp only [pair,Board.Fails,Board.Cap,Board.Under,Board.Full,Board.deg,count,
    Board.edge_count,Nat.cast_inj]
lemma lt_pair (d k n : ℕ) : pair (· < ·) d k n ↔ Board.StrictPair d k n := by
  simp only [pair,Board.StrictPair,Board.Cap,Board.Under,Board.Full,Board.deg,count,
    Board.edge_count,Nat.cast_inj]
lemma n_eq (d k : ℕ) : N d k = Board.lastFailure d k := by
  unfold N Board.lastFailure Board.casesAt
  simp_rw [le_pair]

def affordable (d k : ℕ) (n : ℤ) :=
  let q := (d:ℝ)-1
  ∃ (α : Type) (_ : Fintype α) (R : Board α),
    (∀ x, (R.N x).card=d) ∧ (d:ℤ)^2 ∣ n-(m R 1:ℤ) ∧
    (n:ℝ)+((m R 1:ℝ)-R.loops/(2*q^2)) <
      L d k+(73*q^2-90*q+32)/(6*q)

lemma main_eq (d k : ℕ) : L d k = mainTerm d k := by unfold L mainTerm;ring
lemma profile_eq {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (n : ℤ) :
    affordable d k n ↔ (profile hd).ok (mainTerm d k+constant d) n := by
  have t : (1:ℝ)<d := by exact_mod_cast (show 1<d by omega)
  have c {α : Type} [Fintype α] (R : Board α) :
      (R.count 1:ℝ)-R.loops/(2*((d:ℝ)-1)^2) = cost d R := by
    unfold cost;field_simp
  simp only [affordable,c,main_eq,count]
  constructor
  · rintro ⟨α,fa,R,r,modu,e⟩
    exact ⟨_,⟨α,fa,R,r,modu,rfl⟩,e⟩
  rintro ⟨_,⟨α,fa,R,r,modu,rfl⟩,e⟩
  exact ⟨α,fa,R,r,modu,e⟩

example (d : ℕ) (hd : 2 ≤ d) :
    ∃ K, ∀ k ≥ K, affordable d k (N d k) ∧
      (∀ n : ℤ, affordable d k n → n ≤ N d k) ∧
      pair (· < ·) d k (N d k) ∧ (∀ n > N d k, ¬ pair (· ≤ ·) d k n) := by
  obtain ⟨K,h⟩ := (universal_period d hd).1
  obtain ⟨J,e⟩ := no_failure_above hd
  refine ⟨K+J,fun k hk => ?_⟩
  obtain ⟨x,y⟩ := h k (by omega)
  have a := (profile hd).spec hd (mainTerm d k+constant d)
  rw [n_eq,lt_pair]
  refine ⟨(profile_eq hd k _).mpr (by rw [x];exact a.1),?_,y,?_⟩
  · intro n b
    rw [x]
    exact a.2 n ((profile_eq hd k n).mp b)
  intro n l b
  exact e k (by omega) n (by omega) ((le_pair d k n).mp b)

example (d : ℕ) (hd : 2 ≤ d) (p : ℕ) :
    (∃ K, ∀ k ≥ K, (N d (k+p):ℝ)-L d (k+p) = (N d k:ℝ)-L d k) ↔
      (if d%2=1 then d^2 else 4*d^2) ∣ p := by
  simp_rw [n_eq,main_eq]
  exact (universal_period d hd).2 p

example : ¬ Periodic (residual 4) 16 := by rw [(unconditional (by decide : 2 ≤ 4)).2];decide
example : Periodic (residual 4) 64 := by rw [(unconditional (by decide : 2 ≤ 4)).2];decide
example : Periodic (residual 5) 25 := by rw [(unconditional (by decide : 2 ≤ 5)).2];decide
end Audit

namespace Audit
/-- Changing the price test to a weak inequality gives a wrong answer
on an infinite progression. The displayed price is allowed, but the
actual last failure is at least ten edges earlier, eventually. -/
theorem weak_fails :
    ∃ K, ∀ t : ℕ, t ≥ K →
    let k := 10+25*t
    let X : ℤ := 25*(3+14*(t:ℤ)+25*(t:ℤ)^2)
    (X:ℝ) = L 5 k + constant 5 ∧
    (∃ c : ℝ, realized 5 X c ∧ (X:ℝ)+c ≤ L 5 k+constant 5) ∧
    (N 5 k:ℤ)+10 ≤ X := by
  have hd : 2 ≤ 5 := by decide
  obtain ⟨K,u⟩ := (universal_period 5 hd).1
  refine ⟨K,fun t ht => ?_⟩
  let k := 10+25*t
  let z := 3+14*(t:ℤ)+25*(t:ℤ)^2
  let X := 25*z
  have ex : (X:ℝ) = L 5 k + constant 5 := by
    unfold X z L k constant;norm_num;ring
  have zero : realized 5 X 0 := by
    have h := (profile hd).free z
    norm_num at h
    exact h
  refine ⟨ex,⟨0,zero,by rw [add_zero];exact ex.le⟩,?_⟩
  change (N 5 k:ℤ)+10 ≤ X
  rw [n_eq,(u k (by unfold k;omega)).1]
  let P := profile hd
  have e : (X:ℝ) = mainTerm 5 k + constant 5 := by rw [ex,main_eq]
  change P.best hd (mainTerm 5 k + constant 5)+10 ≤ X
  rw [←e]
  have m : (5:ℤ) ∣ P.best hd X := by
    have v := (P.spec hd X).1.choose_spec.1
    simpa using P.multiple v
  have b : P.best hd X < X := by exact_mod_cast P.below hd X
  have c : (25:ℤ) ∣ X := dvd_mul_right _ z
  by_contra! l
  have y : X ≤ P.best hd X + 5 := by omega
  have v := P.lock hd (x:=X) (by
    have i : (X:ℝ) ≤ (P.best hd X:ℝ)+5 := by exact_mod_cast y
    norm_num;linarith)
  norm_num at v
  omega
#print axioms weak_fails
end Audit
