module
public import Separation
public import Mathlib.Data.Fintype.Option

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Boundary.Board
variable {α : Type} [Fintype α] {G : Board α} {a b : α} {d : ℕ}

def splitN (G : Board α) (a b : α) : Option α → Finset (Option α)
 | none => {some b}
 | some x => if x = a then ((G.N x).erase b).image some
     else if x = b then insert none (((G.N x).erase a).image some)
     else (G.N x).image some

omit [Fintype α] in
lemma splitmem {x y : α} : some y ∈ G.splitN a b (some x) ↔
    y ∈ G.N x ∧ ¬(x=a ∧ y=b) ∧ ¬(x=b ∧ y=a) := by
  simp only [splitN]; split_ifs <;> simp <;> grind
lemma splitnone (hb : b ∈ G.N a) {x : α} : none ∈ G.splitN a b (some x) ↔ x=b := by
  have := G.ne hb
  simp only [splitN]; split_ifs <;> simp_all
def back (a : α) : Option α → α := fun x => x.getD a
lemma proj (hb : b ∈ G.N a) {x y} (w : y ∈ G.splitN a b x) : back a y ∈ G.N (back a x) := by
  cases x with
  | none => simp only [splitN,mem_singleton] at w;subst y;exact hb
  | some x =>
    cases y with
    | none => rw [splitnone hb] at w;subst x;exact G.sym hb
    | some y => exact (splitmem.mp w).1
def split (hb : b ∈ G.N a) : Board (Option α) where
  N := G.splitN a b
  side := fun x => G.side (back a x)
  cross := fun w => G.cross (proj hb w)
  sym := by
    intro x y w
    cases x <;> cases y
    · exact w
    · rw [splitnone hb]; simpa [splitN] using w
    · simpa [splitN] using (splitnone hb).mp w
    rw [splitmem] at w ⊢
    exact ⟨G.sym w.1,fun z => w.2.2 ⟨z.2,z.1⟩,fun z => w.2.1 ⟨z.2,z.1⟩⟩

lemma local_inj (hb : b ∈ G.N a) {x y z} (w : y ∈ (split hb).N x) (t : z ∈ (split hb).N x)
    (h : back a y = back a z) : y=z := by
  change y ∈ G.splitN a b x at w
  change z ∈ G.splitN a b x at t
  cases x with
  | none => simp only [splitN,mem_singleton] at w t; exact w.trans t.symm
  | some x =>
    cases y <;> cases z
    · rfl
    · exact False.elim ((splitmem.mp t).2.2 ⟨(splitnone hb).mp w,h.symm⟩)
    · exact False.elim ((splitmem.mp w).2.2 ⟨(splitnone hb).mp t,h⟩)
    exact congrArg some h

lemma Sparse.lift (o : G.Sparse) (hb : b ∈ G.N a) : (split hb).Sparse := by
  intro x y z w i j k l m f
  exact o (proj hb i) (proj hb j) (fun r => k (local_inj hb j ((split hb).sym i) r))
    (proj hb l) (fun r => m (local_inj hb l ((split hb).sym j) r)) (proj hb f)

@[simp] lemma leaf (hb : b ∈ G.N a) : (split hb).deg none = 1 := card_singleton _
lemma Full.other (r : G.Full d) (hd : 2 ≤ d) (hb : b ∈ G.N a) (x : α) :
    (split hb).deg (some x) = if x=a then d-1 else d := by
  have e : (G.N x).card = d := r x
  change (G.splitN a b (some x)).card = _
  simp only [splitN]
  split_ifs with h k
  · subst x;rw [card_image_of_injective _ (show Function.Injective (some : α → Option α) from fun _ _ h => Option.some.inj h),card_erase_of_mem hb,e]
  · subst x;rw [card_insert_of_notMem (by simp),card_image_of_injective _ (show Function.Injective (some : α → Option α) from fun _ _ h => Option.some.inj h),
      card_erase_of_mem (G.sym hb),e];omega
  rw [card_image_of_injective _ (show Function.Injective (some : α → Option α) from fun _ _ h => Option.some.inj h),e]

lemma Full.splitInfo (r : G.Full d) (hd : 2 ≤ d) (hb : b ∈ G.N a) :
    (split hb).Cap d ∧ (split hb).Under d ∧ (split hb).size = G.size ∧
      (split hb).V d = 2*((d:ℝ)-1) := by
  have c : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have j (x : α) : ((split hb).deg (some x):ℝ) = d - (if x=a then (1:ℝ) else 0) := by
    rw [r.other hd hb]; split <;> simp [Nat.cast_sub (show 1 ≤ d by omega)]
  refine ⟨?_,⟨none,by simp,by rw [leaf];omega⟩,?_,?_⟩
  · rintro (_|x)
    · rw [leaf];omega
    rw [r.other hd hb]; split <;> omega
  · unfold size
    rw [Fintype.sum_option]
    simp only [j,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,leaf,Nat.cast_one,
      show ∀ x, G.deg x = d from r]
    ring
  unfold V lag
  rw [Fintype.sum_option,Fintype.sum_eq_single a]
  · simp [j];ring
  intro x hx; simp [j,hx]
