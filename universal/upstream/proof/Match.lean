module
public import Kernel
@[expose] public section
noncomputable section
namespace Two
open Boundary PowerSeries
set_option maxHeartbeats 2000000

/-- The ordinary matching polynomial (positive coefficients) on lists of
cycle lengths and path lengths. All lengths count edges. -/
def poly (c l : List ℕ) (x : S) := many pathZ l x * many cycleZ c x
def count (k : ℕ) (c l : List ℕ) := coeff k (poly c l X)
def normC (c : List ℕ) := R^c.sum * many cycleZ c Y
def normP (l : List ℕ) := R^l.sum * many pathZ l Y

lemma prodHead (f : ℕ → S → S) (a : ℕ) (l : List ℕ) :
    R^(a::l).sum * many f (a::l) Y = R^a * f a Y * (R^l.sum * many f l Y) := by
  simp [many,pow_add];ring
lemma phead (e : ℕ) (l : List ℕ) : normP (e::l) = p e * normP l := prodHead _ _ _
lemma chead {s : ℕ} {l : List ℕ} (v : valid (s::l)) :
    normC (s::l) = (1+X^s)*normC l := by
  have h := v s (by simp)
  unfold normC
  rw [prodHead, ceven s h.1 h.2]
@[simp] lemma cn : normC [] = 1 := by simp [normC,many]
@[simp] lemma pn : normP [] = 1 := by simp [normP,many]
lemma oneC {c : List ℕ} (v : valid c) : (1:S) ≪ₚ normC c := by
  induction c with
  | nil => rw [cn];exact .refl _
  | cons s l ih =>
    rw [chead v]
    have u := ih (fun i hi => v i (by simp [hi]))
    have j := pos1.tail (posX.powP s)
    simpa using j.mul u pos1 pos1
lemma oneP (l : List ℕ) : (1:S) ≪ₚ normP l := by
  induction l with
  | nil => rw [pn]; exact .refl _
  | cons e l ih =>
    rw [phead]
    have j : (1:S) ≪ₚ p e := by
      by_cases t : e=0
      · rw [t,p0]; exact .refl _
      exact (pos1.tail (posX.powP 2)).trans ((ppos e).2 (by omega))
    simpa using j.mul ih pos1 pos1

variable {k n : ℕ} {c l : List ℕ}
lemma getCount (h : c.sum+l.sum=n) (hn : 2*k ≤ n) :
    count k c l = coeff k ((normP l * normC c)*H (n-2*k)) := by
  have a : Word (poly c l) := (wm wp l).mul (wm wc c)
  rw [count,← transfer a k]
  congr 1
  have e : R^l.sum * R^c.sum * g^(n-2*k+1) = R^(2*k)*g := by
    rw [← pow_add,add_comm l.sum, h, pow_succ]
    have j : R^n = R^(2*k)*R^(n-2*k) := by rw [←pow_add,Nat.add_sub_of_le hn]
    rw [j, mul_assoc, ← mul_assoc (R^(n-2*k)),←mul_pow,cancel,one_pow,one_mul]
  unfold normP normC H K poly
  linear_combination -(1+X)*many pathZ l Y * many cycleZ c Y * e

theorem challenger (h : c.sum+l.sum=n) (hn : 2*k ≤ n) (v : valid c)
    (e : l ≠ []) (t : ∀ i ∈ l, 0 < i) :
    weight (n-2*k) k 0 + weight (n-2*k) k 2 ≤ count k c l := by
  rw [getCount h hn]
  cases l with
  | nil => contradiction
  | cons u l =>
    have j := (ppos u).2 (t u (by simp))
    have p2 := pos1.addP (posX.powP 2)
    have m : (1+X^2:S) ≪ₚ normP (u::l)*normC c := by
      rw [phead]
      simpa using (j.mul (oneP l) p2 pos1).mul (oneC v) (p2.mulP pos1) pos1
    simpa [weight,add_mul] using (m.scaleR (hpos (n-2*k))) k

theorem best (hk : 3 ≤ k) (hn : 2*k ≤ n) (e : n%2=0) :
    count k [n-2] [2] = weight (n-2*k) k 0 + weight (n-2*k) k 2 := by
  have u : valid [n-2] := by intro i hi; simp at hi; omega
  rw [getCount (n:=n) (by simp;omega) hn,chead u,cn,mul_one,phead,pn,mul_one,
    plus2 0,p0,mul_one]
  let f := (1+X^2)*H (n-2*k)
  rw [show (1+X^2)*(1+X^(n-2))*H (n-2*k) = f + X^(n-2)*f by unfold f;ring]
  rw [map_add,coeff_X_pow_mul',ite_eq_right (by omega : ¬ n-2 ≤ k),add_zero]
  simp [f,weight,add_mul]

lemma reg_aux (m k j : ℕ) (v : valid c) :
    coeff k (X^j * (normC c * H m)) = cycles (weight m k) c j := by
  induction c generalizing j with
  | nil => simp [cycles,weight]
  | cons s c ih =>
    have a : valid c := fun i h => v i (by simp [h])
    rw [chead v, cycles,← ih j a,← ih (j+s) a, ← map_add]
    congr 1
    rw [pow_add];ring

lemma norm_aux (hk : 2 ≤ k) (hn : 2*k ≤ n) (v : valid c) (j : ℕ) :
    cycles (weight (n-2*k) k) c j =
    weight (n-2*k) k j + weight (n-2*k) k 2 * (cycles (W k n) c j - W k n j) := by
  induction c generalizing j with
  | nil => simp [cycles]
  | cons s c ih =>
    have a : valid c := fun i h => v i (by simp [h])
    have u := (v s (by simp)).1
    rw [cycles,cycles,ih a j,ih a (j+s),bridge hk hn (show 2 ≤ j+s by omega)]
    ring
theorem regular (hk : 2 ≤ k) (hn : 2*k ≤ n) (v : valid c) (h : c.sum = n) :
    count k c [] = weight (n-2*k) k 0 + weight (n-2*k) k 2 * cycles (W k n) c 0 := by
  rw [getCount (n:=n) (by simpa using h) hn,pn,one_mul]
  simpa [norm_aux hk hn v 0,show W k n 0 = 0 from rfl] using reg_aux (n-2*k) k 0 v

def HasPair (k n : ℕ) := ∃ c g l : List ℕ, valid c ∧ valid g ∧ l ≠ [] ∧
    (∀ e ∈ l, 0 < e) ∧ c.sum=n ∧ g.sum+l.sum=n ∧ count k g l ≤ count k c []
lemma positive (hk : 2 ≤ k) (n : ℕ) : 0 < weight (n-2*k) k 2 := by
  rw [weight,coeff_X_pow_mul',ite_eq_left hk]
  exact highPos _ _
lemma necessary (hk : 2 ≤ k) (hn : 2*k ≤ n) (hp : HasPair k n) : Race k n := by
  obtain ⟨c,g,l,v,u,e,t,r,s,z⟩ := hp
  have q := pack v
  have h := challenger s hn u e t
  rw [regular hk hn v r] at z
  have k3 : 3 ≤ k := by
    by_contra! a
    have b : cycles (W k n) c 0 = 0 := by
      have bad (j : ℕ) (w : 4 ≤ j) (l : List ℕ) : cycles (W k n) l j = 0 := by
        induction l generalizing j with
        | nil => exact gone hk (by omega)
        | cons x l ih => rw [cycles,ih _ w,ih _ (by omega),add_zero]
      clear r q z
      induction c with
      | nil => rfl
      | cons x c ih =>
        have u' := (v x (by simp)).1
        rw [cycles,bad (0+x) (by omega), add_zero, ih (fun y t' => v y (by simp [t']))]
    rw [b,mul_zero,add_zero] at z
    linarith [positive hk n]
  apply realize hn k3 (by omega) c v r
  apply (mul_le_mul_iff_of_pos_left (positive hk n)).mp
  linarith
lemma sufficient (hk : 3 ≤ k) (hn : 2*k ≤ n) (r : Race k n) : HasPair k n := by
  obtain ⟨_,he,u|⟨c,g,l,v,_,e,_,s,_,h⟩⟩ := r
  · omega
  refine ⟨c,[n-2],[2],v,?_,by simp,by simp,s,by simp;omega,?_⟩
  · intro i hi;simp at hi;omega
  rw [best hk hn he,regular (by omega) hn v s]
  have f := (lower hn g l e).trans h
  exact add_le_add le_rfl (le_mul_of_one_le_right (positive (by omega : 2 ≤ k) n).le f)

lemma ends (hk : 4 ≤ k) : 2*k ≤ boundary k := by
  by_cases h : k < 16
  · have enum : ∀ j : Fin 16, 4 ≤ j.val → 2*j.val ≤ boundary j.val := by decide
    exact enum ⟨k,h⟩ hk
  have := big (show 16 ≤ k by omega)
  unfold boundary
  split_ifs <;> omega

theorem last_match {k : ℕ} (hk : 4 ≤ k) :
    HasPair k (boundary k) ∧ ∀ n, HasPair k n → n ≤ boundary k := by
  have g := exact_boundary (show 2 ≤ k by omega)
  have h := ends hk
  refine ⟨sufficient (by omega) h (g.1.resolve_left (by omega)),?_⟩
  intro n v
  by_contra! u
  exact u.not_ge (g.2 n (necessary (by omega) (by omega) v))
