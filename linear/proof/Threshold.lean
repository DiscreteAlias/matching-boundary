module
public import Family

@[expose] public section
open Filter
open scoped Topology Classical
noncomputable section
namespace Boundary.Board
variable {d k h n : ℕ}

def casesAt (d k : ℕ) : Set ℕ := {n | n=0 ∨ Fails d k n}
/-- Largest failing edge count. Zero if there are no failures, in the range d≥2,k≥3. -/
def lastFailure (d k : ℕ) := sSup (casesAt d k)
lemma below (hd : 2 ≤ d) (hh : 1 ≤ h) {n : ℕ} (x : n ∈ casesAt d (h+2)) :
    (n:ℝ) < critical d h + 32*d*(h:ℝ) := by
  rcases x with rfl|⟨α,β,fa,fb,G,R,g,b,r,e,f,c⟩
  · have a : (2:ℝ) ≤ d := by exact_mod_cast hd
    have t : (1:ℝ) ≤ h := by exact_mod_cast hh
    have l : 0 ≤ (d:ℝ)-1 := by linarith
    have u : 0 ≤ (h:ℝ)-1 := by linarith
    simp only [Nat.cast_zero];unfold critical;positivity
  by_contra! z
  exact not_lt_of_ge c (separation hd hh g r (e.trans f.symm) b (by rw [e];exact z))

lemma bounded (hd : 2 ≤ d) (hh : 1 ≤ h) : BddAbove (casesAt d (h+2)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (critical d h + 32*d*(h:ℝ))
  exact ⟨m,fun n hn => by exact_mod_cast ((below hd hh hn).trans hm).le⟩

theorem maximum (hd : 2 ≤ d) (hh : 1 ≤ h) :
    (lastFailure d (h+2) = 0 ∨ Fails d (h+2) (lastFailure d (h+2))) ∧
    ∀ n, Fails d (h+2) n → n ≤ lastFailure d (h+2) :=
  ⟨Nat.sSup_mem ⟨0,Or.inl rfl⟩ (bounded hd hh),fun _ f => le_csSup (bounded hd hh) (Or.inr f)⟩

/-- The reversed pair lies less than one construction block below the lower cutoff. -/
theorem rounded (hd : 2 ≤ d) (hh : 2 ≤ h)
    (large : 96*d*(h:ℝ) + block d ≤ critical d h) :
    ∃ n, StrictPair d (h+2) n ∧ critical d h < (n:ℝ)+64*d*(h:ℝ)+block d := by
  have dh : 0 < d := by omega
  have h1 : 0 < h := by omega
  have b : 0 < (block d:ℝ) := by unfold block;positivity
  let x := (critical d h - 64*d*(h:ℝ)) / block d
  let p := ⌊x⌋₊
  have dp : 0 < 32*d*(h:ℝ) := by positivity
  have xp : 1 ≤ x := (le_div_iff₀ b).mpr (by linarith)
  have pp : 1 ≤ p := Nat.le_floor (by simpa using xp)
  have fl := (le_div_iff₀ b).mp (show (p:ℝ) ≤ x from Nat.floor_le (by linarith))
  have ce := (div_lt_iff₀ b).mp (show x < (p:ℝ)+1 from Nat.lt_floor_add_one x)
  exact ⟨block d*p,construction hd hh pp (by push_cast;linarith) (by push_cast;linarith),
    by push_cast;linarith⟩

theorem window (hd : 2 ≤ d) (hh : 1 ≤ h) :
    critical d h - 96*d*(h:ℝ) - block d ≤ lastFailure d (h+2) ∧
    ↑(lastFailure d (h+2)) < critical d h + 32*d*(h:ℝ) := by
  have m := maximum hd hh
  refine ⟨?_,below hd hh m.1⟩
  have a : (0:ℝ) ≤ lastFailure d (h+2) := by positivity
  have u : (0:ℝ) ≤ block d := by positivity
  by_cases big : 96*d*(h:ℝ)+block d ≤ critical d h
  · by_cases q : 2 ≤ h
    · obtain ⟨n,f,g⟩ := rounded hd q big
      have z : (n:ℝ) ≤ lastFailure d (h+2) := by exact_mod_cast m.2 n f.fail
      linarith [show 0 ≤ (d:ℝ)*h by positivity]
    have : h=1 := by omega
    subst h
    simp [critical] at big
    linarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  linarith

/-- Explicit fixed-cap O(k) remainder. -/
theorem linear_error (hd : 2 ≤ d) (hk : 3 ≤ k) :
    |(lastFailure d k:ℝ) - ((d:ℝ)-1)/4*(k:ℝ)^2| ≤ (98*d+(block d:ℝ))*k := by
  obtain ⟨h,rfl⟩ : ∃ h, k=h+2 := ⟨k-2, by omega⟩
  obtain ⟨l,u⟩ := window hd (show 1 ≤ h by omega)
  have dh : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hh : (1:ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have a : 0 ≤ (d:ℝ)*h := by positivity
  have b : 0 ≤ (block d:ℝ)*h := by positivity
  have c : 0 ≤ (block d:ℝ) := by positivity
  have z := mul_le_mul_of_nonneg_right dh (Nat.cast_nonneg (α:=ℝ) h)
  unfold critical at *
  push_cast
  rw [abs_le]; constructor <;> linarith

theorem sharp_constant (hd : 2 ≤ d) :
    Tendsto (fun k : ℕ => (lastFailure d k:ℝ)/(k:ℝ)^2) atTop (𝓝 (((d:ℝ)-1)/4)) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε he
  obtain ⟨m,hm⟩ := exists_nat_gt ((98*d+(block d:ℝ))/ε)
  refine ⟨m+3,fun k hk => ?_⟩
  have u : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have ml : (m:ℝ) ≤ k := by exact_mod_cast (by omega : m≤k)
  have a := (div_lt_iff₀ he).mp (hm.trans_le ml)
  rw [Real.dist_eq,div_sub' (by positivity : (k:ℝ)^2 ≠ 0), abs_div,abs_of_pos (by positivity : (0:ℝ)<(k:ℝ)^2)]
  apply (div_lt_iff₀ (by positivity)).mpr
  rw [mul_comm ((k:ℝ)^2)]
  exact (linear_error hd (by omega : 3 ≤ k)).trans_lt (by linarith only [mul_lt_mul_of_pos_right a u])
