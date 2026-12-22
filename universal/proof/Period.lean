module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Int.ModEq

@[expose] public section
noncomputable section
namespace Universal
open scoped Classical
set_option maxHeartbeats 2400000

def mainTerm (d k : ℕ) : ℝ :=
  ((d:ℝ)-1)/4*k^2 + (21-9*(d:ℝ))/4*k

def period (d : ℕ) : ℕ := if d%2=1 then d^2 else 4*d^2
def Periodic (f : ℕ → ℝ) (p : ℕ) := ∃ K, ∀ k ≥ K, f (k+p) = f k

/-- A price need not be unique or explicitly known. -/
structure Prices (d : ℕ) where
  rel : ℤ → ℝ → Prop
  nonneg : ∀ {n c}, rel n c → 0 ≤ c
  multiple : ∀ {n c}, rel n c → (d:ℤ) ∣ n
  free : ∀ z : ℤ, rel ((d:ℤ)^2*z) 0
  invariant : ∀ {n c} (z : ℤ), rel n c → rel (n+(d:ℤ)^2*z) c
  gap : ∀ {n c}, rel n c → c < d → (d:ℤ)^2 ∣ n

variable {d : ℕ} (P : Prices d)
namespace Prices

def ok (x : ℝ) (n : ℤ) := ∃ c, P.rel n c ∧ n+c<x

theorem block (hd : 2 ≤ d) (x : ℝ) :
    ∃ z : ℤ, ((d:ℝ)^2*z < x) ∧ x ≤ (d:ℝ)^2*z+(d:ℝ)^2 := by
  have t : 0 < (d:ℝ)^2 := by positivity
  refine ⟨⌈x/(d:ℝ)^2⌉-1,?_⟩
  push_cast
  have h := (div_le_iff₀ t).mp (Int.le_ceil (x/(d:ℝ)^2))
  have g := (lt_div_iff₀ t).mp (show (⌈x/(d:ℝ)^2⌉:ℤ)- (1:ℝ) < x/(d:ℝ)^2 by
    linarith only [Int.ceil_lt_add_one (x/(d:ℝ)^2)])
  constructor <;> linarith

theorem existsBest (hd : 2 ≤ d) (x : ℝ) :
    ∃ n, P.ok x n ∧ ∀ m, P.ok x m → m ≤ n := by
  apply Int.exists_greatest_of_bdd
  · refine ⟨⌈x⌉,?_⟩
    rintro m ⟨c,h,w⟩
    exact Int.cast_le (R:=ℝ) |>.mp (by linarith only [P.nonneg h,w,Int.le_ceil x])
  obtain ⟨z,h,_⟩ := block hd x
  exact ⟨_,0,P.free z,by push_cast; linarith⟩

def best (hd : 2 ≤ d) (x : ℝ) := (P.existsBest hd x).choose
theorem spec (hd : 2 ≤ d) (x : ℝ) :
    P.ok x (P.best hd x) ∧ ∀ m, P.ok x m → m ≤ P.best hd x :=
  (P.existsBest hd x).choose_spec

theorem below (hd : 2 ≤ d) (x : ℝ) : (P.best hd x:ℝ) < x := by
  obtain ⟨c,h,w⟩ := (P.spec hd x).1
  linarith only [w,P.nonneg h]

theorem lower (hd : 2 ≤ d) (x : ℝ) : x-(d:ℝ)^2 ≤ P.best hd x := by
  obtain ⟨z,a,b⟩ := block hd x
  have e := (P.spec hd x).2 _ ⟨0,P.free z,by push_cast; linarith⟩
  have t := (Int.cast_le (R:=ℝ)).mpr e
  push_cast at t
  linarith

theorem shift (hd : 2 ≤ d) {x y : ℝ} (z : ℤ) (e : y = x+(d:ℝ)^2*z) :
    P.best hd y = P.best hd x + (d:ℤ)^2*z := by
  obtain ⟨c,r,t⟩ := (P.spec hd x).1
  obtain ⟨b,s,v⟩ := (P.spec hd y).1
  have l := (P.spec hd x).2 _ ⟨b,P.invariant (-z) s,by push_cast; linarith⟩
  have u := (P.spec hd y).2 _ ⟨c,P.invariant z r,by push_cast; linarith⟩
  rw [mul_neg] at l
  omega

theorem lock (hd : 2 ≤ d) {x : ℝ} (w : x - (P.best hd x:ℝ) ≤ d) :
    (d:ℤ)^2 ∣ P.best hd x := by
  obtain ⟨c,r,t⟩ := (P.spec hd x).1
  exact P.gap r (by linarith)

def value (hd : 2 ≤ d) (C : ℝ) (k : ℕ) := P.best hd (mainTerm d k + C)
def rem (hd : 2 ≤ d) (C : ℝ) (k : ℕ) : ℝ := P.value hd C k - mainTerm d k

theorem value_dvd (hd : 2 ≤ d) (C : ℝ) (k : ℕ) :
    (d:ℤ) ∣ P.value hd C k := by
  obtain ⟨c,r,_⟩ := (P.spec hd (mainTerm d k+C)).1
  exact P.multiple r

theorem small (hd : 2 ≤ d) (C : ℝ) (K : ℕ) :
    ∃ t : ℕ, K ≤ 10+4*d*t ∧ C-P.rem hd C (10+4*d*t) ≤ d := by
  let x := mainTerm d 10 + C
  have dp : 0 < (d:ℝ) := by positivity
  let b := ⌈x/d⌉ - 1
  have a : (d:ℝ)*b < x := by
    have e : (b:ℝ) < x/d := by
      unfold b
      push_cast
      linarith only [Int.ceil_lt_add_one (x/d)]
    linarith only [(lt_div_iff₀ dp).mp e]
  have f : x ≤ (d:ℝ)*b + d := by
    unfold b
    push_cast
    linarith only [(div_le_iff₀ dp).mp (Int.le_ceil (x/d))]
  let z := (K:ℤ)+b.natAbs
  have dz : (K:ℤ) + b ≤ (d:ℤ)*z := by
    have e : (K:ℤ)+b ≤ z := by unfold z; omega
    exact e.trans (le_mul_of_one_le_left (by unfold z; positivity) (by omega))
  obtain ⟨t,ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (d:ℤ)*z-b by omega)
  have tK : K ≤ t := by omega
  refine ⟨t, tK.trans ((le_mul_of_one_le_left (Nat.zero_le t)
    (by omega : 1 ≤ 4*d)).trans (Nat.le_add_left _ _)),?_⟩
  let w : ℤ := z+11*t+4*((d:ℤ)-1)*t^2
  have u : (d:ℝ)*z-(b:ℝ) = (t:ℝ) := by exact_mod_cast ht
  have v : mainTerm d (10+4*d*t)+C = x - (d:ℝ)*b + (d:ℝ)^2*w := by
    unfold w x mainTerm
    push_cast
    linear_combination -(d:ℝ)*u
  have j := (P.spec hd (mainTerm d (10+4*d*t)+C)).2 _ ⟨0,P.free w,by push_cast; linarith⟩
  have r := (Int.cast_le (R:=ℝ)).mpr j
  push_cast at r
  unfold rem value
  linarith only [v,r,f]
end Prices
