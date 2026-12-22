module
public import Graph
@[expose] public section
noncomputable section
namespace Two
set_option maxHeartbeats 1200000
open Finset
/-- Consecutive ratios for the change of variable x=t/(1-t)^2.
At n=2k the last step halves the weight. -/
def step (k n i : ℕ) : ℝ :=
  if k ≤ i then 0 else if n = 2*k then (if k = i+1 then 1/2 else 1)
  else ((n:ℝ)-2*(i+1)) * (k-i:ℝ) / (((n:ℝ)-2*i)*(n-k-i-1:ℝ))

/-- The j=0 term is common and removed. The j=1 term never occurs.
The remaining weights are normalized by the weight at j=2. -/
def W (k n : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | i+3 => W k n (i+2) * step k n (i+2)

def cycles (w : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [], j => w j
  | l :: ls, j => cycles w ls j + cycles w ls (j+l)

/-- Shifts beyond 0 and 2 for a path with e edges. -/
def extra (k e : ℕ) : List ℕ :=
  if e%2 = 0 then ((List.range (e/2-1)).map fun j => 2*j+4)
  else ((List.range (k+1)).map fun j => 2*j+4) ++
       ((List.range (k+1)).map fun j => 2*j+e+2)

def paths (k : ℕ) (w : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [], j => w j
  | e :: es, j => paths k w es j + paths k w es (j+2) +
      ((extra k e).map (fun s => paths k w es (j+s))).sum

def valid (ls : List ℕ) : Prop := ∀ s ∈ ls, 4 ≤ s ∧ s%2=0

/-- A comparison in the component model. Below 2k edges a path of
even length n and a cycle on n vertices both have zero k-matchings. -/
def Race (k n : ℕ) : Prop :=
  4 ≤ n ∧ n%2=0 ∧ (n < 2*k ∨
    ∃ r g p : List ℕ, valid r ∧ valid g ∧ p ≠ [] ∧ (∀ e ∈ p, 0 < e) ∧
    r.sum = n ∧ g.sum + p.sum = n ∧
    paths k (cycles (W k n) g) p 0 ≤ cycles (W k n) r 0)

def Last (k b : ℕ) : Prop :=
  (b = 0 ∨ Race k b) ∧ ∀ n, Race k n → n ≤ b

variable {k n i j : ℕ}
lemma ws (hi : 2 ≤ i) : W k n (i+1) = W k n i * step k n i := by
  obtain ⟨t,rfl⟩ : ∃ t, i = t+2 := ⟨i-2,by omega⟩
  rfl

lemma interval (hn : 2*k ≤ n) (i : ℕ) : 0 ≤ step k n i ∧ step k n i ≤ 1 := by
  unfold step
  split
  · norm_num
  split
  · split <;> norm_num
  have a : (i:ℝ) + 1 ≤ k := by exact_mod_cast (by omega : i+1 ≤ k)
  have b : 2*(k:ℝ)+1 ≤ n := by exact_mod_cast (by omega : 2*k+1 ≤ n)
  have u : 0 < (n:ℝ)-2*i := by linarith
  have v : 0 < (n:ℝ)-k-i-1 := by linarith
  have t : 0 ≤ (k:ℝ)-i := by linarith
  exact ⟨div_nonneg (mul_nonneg (by linarith) t) (mul_pos u v).le,
    (div_le_one (mul_pos u v)).mpr (mul_le_mul (by linarith) (by linarith) t u.le)⟩

lemma nn (hn : 2*k ≤ n) (i : ℕ) : 0 ≤ W k n i := by
  induction i with
  | zero => simp [W]
  | succ i ih =>
    by_cases h : 2 ≤ i
    · rw [ws h]; exact mul_nonneg ih (interval hn _).1
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl <;> norm_num [W]

lemma down (hn : 2*k ≤ n) (hi : 2 ≤ i) (h : i ≤ j) : W k n j ≤ W k n i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    rw [ws (hi.trans h)]
    exact (mul_le_of_le_one_right (nn hn _) (interval hn _).2).trans ih

lemma gone (hk : 2 ≤ k) (h : k < i) : W k n i = 0 := by
  obtain ⟨s,rfl⟩ : ∃ s, i=s+1 := ⟨i-1,by omega⟩
  rw [ws (by omega : 2 ≤ s)]
  simp [step,show k ≤ s by omega]

lemma cbase {w : ℕ → ℝ} (h : ∀ j, 0 ≤ w j) (l : List ℕ) (i : ℕ) :
    w i ≤ cycles w l i := by
  induction l generalizing i with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [cycles]
    exact (ih i).trans (le_add_of_nonneg_right ((h _).trans (ih _)))

lemma lists_nn {l : List ℕ} {f : ℕ → ℝ} (h : ∀ j, 0 ≤ f j) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simpa using add_nonneg (h x) ih

lemma pbase {w : ℕ → ℝ} (h : ∀ j, 0 ≤ w j) (l : List ℕ) (i : ℕ) :
    w i ≤ paths k w l i := by
  induction l generalizing i with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [paths]
    exact (ih i).trans ((le_add_of_nonneg_right ((h _).trans (ih _))).trans
      (le_add_of_nonneg_right (lists_nn fun _ => (h _).trans (ih _))))

theorem lower (hn : 2*k ≤ n) (g p : List ℕ) (hp : p ≠ []) :
    1 ≤ paths k (cycles (W k n) g) p 0 := by
  cases p with
  | nil => contradiction
  | cons e es =>
    have h := cbase (nn hn) g
    have u := pbase (k:=k) (fun j => (nn hn j).trans (h j)) es
    have v := fun j => (nn hn j).trans ((h j).trans (u j))
    rw [paths]
    exact ((h 2).trans (u 2)).trans ((le_add_of_nonneg_left (v 0)).trans
      (le_add_of_nonneg_right (lists_nn fun j => v (0+j))))

theorem realize (hn : 2*k ≤ n) (hk : 3 ≤ k) (he : n%2 = 0)
    (r : List ℕ) (hr : valid r) (hs : r.sum = n) (h : 1 ≤ cycles (W k n) r 0) :
    Race k n := by
  refine ⟨by omega,he,Or.inr ⟨r,[n-2],[2],hr,?_,by simp,by simp,hs,?_,?_⟩⟩
  · intro s hs'; simp at hs'; subst s; omega
  · simp; omega
  · simpa [paths,extra,cycles, gone (n:=n) (by omega : 2 ≤ k) (show k<n-2 by omega),
      gone (n:=n) (by omega : 2 ≤ k) (show k<2+(n-2) by omega), W] using h

theorem noRace (hn : 2*k ≤ n)
    (h : ∀ r : List ℕ, valid r → r.sum = n → cycles (W k n) r 0 < 1) :
    ¬ Race k n := by
  rintro ⟨_,_,s|⟨r,g,p,v,_,e,_,t,_,z⟩⟩
  · omega
  exact (h r v t).not_ge ((lower hn g p e).trans z)
