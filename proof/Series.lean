module
public import Graph
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section
open Finset PowerSeries
noncomputable section
open scoped Classical
namespace Boundary

abbrev S := PowerSeries ℝ
def Dom (f g : S) := ∀ n, coeff n f ≤ coeff n g
infix:50 " ≪ₚ " => Dom
abbrev Pos (f : S) := (0:S) ≪ₚ f
def pre (k : ℕ) (f g : S) := ∀ n, n ≤ k → coeff n f ≤ coeff n g
abbrev P (k : ℕ) (f : S) := pre k 0 f

lemma conv (f g : S) (n : ℕ) :
    coeff n (f*g) = ∑ i ∈ range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

variable {k : ℕ} {a b c d : S}
lemma pre.refl (a : S) : pre k a a := fun _ _ => le_rfl
lemma pre.trans (h : pre k a b) (j : pre k b c) : pre k a c := fun i hi => (h i hi).trans (j i hi)
lemma Dom.atN (h : a ≪ₚ b) (k : ℕ) : pre k a b := fun i _ => h i
lemma pre.down (h : pre (k+1) a b) : pre k a b := fun i hi => h i (by omega)
lemma pre.add (h : pre k a b) (j : pre k c d) : pre k (a+c) (b+d) := by
  intro i hi; simpa only [map_add] using add_le_add (h i hi) (j i hi)
lemma pre.mul (h : pre k a b) (j : pre k c d) (ha : P k a) (hc : P k c) :
    pre k (a*c) (b*d) := by
  intro n hn; rw [conv,conv]; refine sum_le_sum fun i hi => ?_
  simp only [mem_range] at hi
  have t : i ≤ k := by omega
  have q : n-i ≤ k := by omega
  exact mul_le_mul (h i t) (j _ q) (by simpa using hc _ q) (by simpa using (ha.trans h) _ t)

lemma pre.addP (h : P k a) (j : P k c) : P k (a+c) := by
  simpa only [zero_add] using h.add j
lemma pre.mulP (h : P k a) (j : P k c) : P k (a*c) := by
  simpa only [mul_zero] using (pre.refl a).mul j h (pre.refl 0)
lemma pre.shift (h : pre k a b) : pre (k+1) (X*a) (X*b) := by
  rintro (_|i) hi
  · simp
  rw [coeff_succ_X_mul,coeff_succ_X_mul]; exact h _ (by omega)
lemma pre.weaken (h : pre k a b) (l : ℕ) (hl : l ≤ k) : pre l a b := fun i hi => h i (hi.trans hl)
lemma pre.summ {ι : Type} {s : Finset ι} {a b : ι → S}
    (h : ∀ i ∈ s, pre k (a i) (b i)) : pre k (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  intro n hn; simp only [map_sum]; exact sum_le_sum fun i hi => h i hi n hn
lemma pre.sumP {ι : Type} {s : Finset ι} {a : ι → S}
    (h : ∀ i ∈ s, P k (a i)) : P k (∑ i ∈ s, a i) := by
  simpa only [sum_const_zero] using (pre.summ (a:=fun _ => 0) (b:=a) h)
lemma dom_all (h : ∀ k, pre k a b) : a ≪ₚ b := fun n => h n n le_rfl
lemma Dom.refl (a : S) : a ≪ₚ a := fun _ => le_rfl
lemma Dom.trans (h : a ≪ₚ b) (j : b ≪ₚ c) : a ≪ₚ c := fun i => (h i).trans (j i)
lemma Dom.add (h : a ≪ₚ b) (j : c ≪ₚ d) : (a+c) ≪ₚ (b+d) :=
  dom_all fun k => (h.atN k).add (j.atN k)
lemma Dom.mul (h : a ≪ₚ b) (j : c ≪ₚ d) (ha : Pos a) (hc : Pos c) : a*c ≪ₚ b*d :=
  dom_all fun k => (h.atN k).mul (j.atN k) (ha.atN k) (hc.atN k)
lemma Dom.addP (h : Pos a) (j : Pos c) : Pos (a+c) := dom_all fun k => (h.atN k).addP (j.atN k)
lemma Dom.mulP (h : Pos a) (j : Pos c) : Pos (a*c) := dom_all fun k => (h.atN k).mulP (j.atN k)
lemma Dom.sumP {ι : Type} {s : Finset ι} {a : ι → S}
    (h : ∀ i ∈ s, Pos (a i)) : Pos (∑ i ∈ s, a i) :=
  dom_all fun _ => pre.sumP fun i hi => (h i hi).atN _
lemma Dom.summ {ι : Type} {s : Finset ι} {a b : ι → S}
    (h : ∀ i ∈ s, a i ≪ₚ b i) : (∑ i ∈ s, a i) ≪ₚ (∑ i ∈ s, b i) :=
  dom_all fun _ => pre.summ fun i hi => (h i hi).atN _

lemma const_le {x y : ℝ} (h : x ≤ y) : (C x:S) ≪ₚ C y := by
  rintro (_|i) <;> simp [h]
lemma posC {x : ℝ} (h : 0 ≤ x) : Pos (C x) := by simpa only [map_zero] using const_le h
lemma pos1 : Pos 1 := by simpa using posC (show (0:ℝ) ≤ 1 by norm_num)
lemma posX : Pos X := by intro i; simp [coeff_X]; split <;> norm_num
lemma Dom.nn (h : Pos a) (n : ℕ) : 0 ≤ coeff n a := by simpa using h n
lemma pre.nn (h : P k a) {n : ℕ} (hn : n ≤ k) : 0 ≤ coeff n a := by simpa using h n hn
lemma Dom.powP (h : Pos a) (n : ℕ) : Pos (a^n) := by
  induction n with
  | zero => simpa using pos1
  | succ n ih => rw [pow_succ]; exact ih.mulP h
lemma Dom.scale (h : a ≪ₚ b) (hc : Pos c) : c*a ≪ₚ c*b := by
  intro n; rw [conv,conv]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (hc.nn i)
lemma Dom.scaleR (h : a ≪ₚ b) (hc : Pos c) : a*c ≪ₚ b*c := by
  rw [mul_comm a,mul_comm b]; exact h.scale hc
lemma Dom.tail (_h : Pos a) (j : Pos b) : a ≪ₚ a+b := by
  simpa using (Dom.refl a).add j
lemma copies {ι : Type} (s : Finset ι) (f : S) : (∑ _ ∈ s, f) = C (s.card:ℝ) * f := by
  simp [nsmul_eq_mul]

lemma pre.scale (h : pre k a b) (hc : P k c) : pre k (c*a) (c*b) := by
  intro n hn; rw [conv,conv]; refine sum_le_sum fun i hi => ?_
  simp only [mem_range] at hi
  exact mul_le_mul_of_nonneg_left (h _ (by omega)) (hc.nn (by omega))
lemma pre.scaleR (h : pre k a b) (hc : P k c) : pre k (a*c) (b*c) := by
  rw [mul_comm a,mul_comm b]; exact h.scale hc
lemma pre.XP (h : P k a) : P (k+1) (X*a) := by simpa only [mul_zero] using h.shift
lemma zero_pre (h : constantCoeff a ≤ constantCoeff b) : pre 0 a b := by
  rintro (_|n) hn
  · simpa only [coeff_zero_eq_constantCoeff_apply]
  omega

/-- Solve a simultaneous triangular recursion by stable finite approximants. -/
theorem fixed {ι : Type} (a : ι → S) (F : (ι → S) → ι → S)
    (mono : ∀ {j : ℕ} {f g : ι → S},
      (∀ i n, n ≤ j → coeff n (f i) = coeff n (g i)) →
        ∀ i, coeff j (F f i) = coeff j (F g i)) :
    ∃ f : ι → S, ∀ i, f i = a i + X * F f i := by
  let A : ℕ → ι → S := Nat.rec (motive := fun _ => ι → S) a (fun _ b i => a i + X * F b i)
  have hs : ∀ n j, n ≤ j → ∀ i, coeff n (A j i) = coeff n (A n i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j h i
      cases n with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => simp [A]
      | succ n =>
        cases j with
        | zero => omega
        | succ j =>
          change coeff _ (a i + X * F (A j) i) = coeff _ (a i + X * F (A n) i)
          simp only [map_add,coeff_succ_X_mul]
          exact congrArg (_ + ·) (mono (fun x m hm => (ih m (by omega) j (by omega) x).trans
            (ih m (by omega) n hm x).symm) i)
  let f := fun i => PowerSeries.mk fun n => coeff n (A n i)
  refine ⟨f, fun i => PowerSeries.ext fun n => ?_⟩
  rw [show f i = _ from rfl,coeff_mk]
  cases n with
  | zero => simp [A]
  | succ n =>
    change coeff _ (a i + X * F (A n) i) = _
    simp only [map_add,coeff_succ_X_mul]
    apply congrArg (_ + ·)
    apply mono
    intro x m hm
    simp only [f,coeff_mk,hs m n hm x]

lemma mult_eq {a b c d : S} {n : ℕ}
    (h : ∀ j, j ≤ n → coeff j a = coeff j b)
    (k : ∀ j, j ≤ n → coeff j c = coeff j d) :
    coeff n (a*c) = coeff n (b*d) := by
  rw [conv,conv]; refine sum_congr rfl fun i hi => ?_
  rw [h i (by simp at hi; omega),k _ (by omega)]

lemma getU (d : ℝ) : ∃ u : S, u = 1 + X * (C d * (u*u)) := by
  obtain ⟨f,h⟩ := fixed (fun _ : Unit => 1) (fun v i => C d * (v i*v i))
    (fun {j v w} e i => mult_eq (fun _ _ => rfl) (fun n l =>
       mult_eq (fun m u => e i m (u.trans l)) (fun m u => e i m (u.trans l))))
  exact ⟨_,h ()⟩
def U (d : ℝ) := (getU d).choose
theorem U_eq (d : ℝ) : U d = 1 + X * (C d * (U d*U d)) := (getU d).choose_spec

def geom (p : S) := (1-X*p)⁻¹
theorem geom_eq (p : S) : geom p = 1 + X * (p * geom p) := by
  have e : (1-X*p)*geom p = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  rw [sub_mul,one_mul,mul_assoc] at e
  exact sub_eq_iff_eq_add.mp e

theorem geom_pos (h : Pos a) : Pos (geom a) := by
  apply dom_all
  intro k
  induction k with
  | zero => apply zero_pre; simp [geom]
  | succ k ih =>
    rw [geom_eq a]; exact (pos1.atN _).addP (((h.atN k).mulP ih).XP)

theorem U_pos {d : ℝ} (h : 0 ≤ d) : Pos (U d) := by
  apply dom_all
  intro k
  induction k with
  | zero => rw [U_eq d]; apply zero_pre; simp
  | succ k ih =>
    rw [U_eq d]; exact (pos1.atN _).addP ((((posC h).atN k).mulP (ih.mulP ih)).XP)

lemma U_mono {d e : ℝ} (h : 0 ≤ d) (he : d ≤ e) : U d ≪ₚ U e := by
  apply dom_all
  intro k
  induction k with
  | zero => rw [U_eq d,U_eq e]; apply zero_pre; simp
  | succ k ih =>
    have t := (U_pos h).atN k
    rw [U_eq d, U_eq e]
    exact (pre.refl _).add (((const_le he).atN k |>.mul (ih.mul ih t t)
      ((posC h).atN _) (t.mulP t)).shift)
@[simp] lemma U_zero (d : ℝ) : constantCoeff (U d) = 1 := by rw [U_eq d]; simp
@[simp] lemma geom_zero (a : S) : constantCoeff (geom a) = 1 := by simp [geom]
lemma geo_le {d : ℝ} (_h : 0 ≤ d) (ha : Pos a) (le : a ≪ₚ C d * U d) :
    geom a ≪ₚ U d := by
  apply dom_all
  intro k
  induction k with
  | zero => apply zero_pre; simp
  | succ k ih =>
    rw [geom_eq,U_eq d,mul_assoc (C d) (U d) (U d) |>.symm]
    exact (pre.refl _).add (((le.atN _).mul ih (ha.atN _) ((geom_pos ha).atN _)).shift)
