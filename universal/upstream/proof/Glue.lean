module
public import Breakdown
@[expose] public section
open PowerSeries Boundary Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
namespace Two
attribute [-instance] instDecidableEqSum
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {J : Board β}
variable {s : Finset α} {t : Finset β}
structure Copy (G : Board α) (J : Board β) (s : Finset α) (t : Finset β) (f : α → β) : Prop where
  inj : Function.Injective f
  outside : ∀ a, f a ∉ t ↔ a ∉ s
  onto : ∀ b, b ∉ t → ∃ a, f a = b
  free : ∀ a, a ∉ s → J.free t (f a) = (G.free s a).image f

variable {f : α → β}
omit [Fintype α] [Fintype β] in
theorem Copy.remove (c : Copy G J s t f) (x : α) :
    Copy G J (insert x s) (insert (f x) t) f := by
  refine ⟨c.inj,?_,?_,?_⟩
  · intro a
    simp only [mem_insert,not_or,c.outside,c.inj.eq_iff]
  · intro b h; exact c.onto b (fun u => h (mem_insert_of_mem u))
  intro a h
  have ha : a ∉ s := fun u => h (mem_insert_of_mem u)
  have p : J.free (insert (f x) t) (f a) = (J.free t (f a)).erase (f x) := by
    ext b; simp [Board.free]; tauto
  rw [p,c.free a ha]
  ext b
  simp only [mem_erase,mem_image]
  constructor
  · rintro ⟨q,y,w,rfl⟩
    refine ⟨y,?_,rfl⟩
    simp [Board.free] at w ⊢
    exact ⟨w.1,fun e => q (congrArg f e),w.2⟩
  · rintro ⟨y,w,rfl⟩
    simp [Board.free] at w
    exact ⟨fun e => w.2.1 (c.inj e),y,mem_sdiff.mpr ⟨w.1,w.2.2⟩,rfl⟩

theorem Copy.gen_eq (c : Copy G J s t f) : gen J t = gen G s := by
  let P := fun u => ∀ v, Copy G J u v f → gen J v = gen G u
  suffices step : ∀ u, (∀ w, u ⊂ w → P w) → P u from upward P s step t c
  intro u ih v h
  by_cases top : ∀ x, x ∈ u
  · have z : ∀ y, y ∈ v := by
      intro y
      by_contra g
      obtain ⟨a,rfl⟩ := h.onto y g
      exact (h.outside a).mp g (top a)
    rw [eq_univ_of_forall top,eq_univ_of_forall z,allgone,allgone]
  push Not at top
  obtain ⟨x,hx⟩ := top
  rw [peel ((h.outside x).mpr hx),peel hx,h.free x hx,
      ih (insert x u) (ssubset_insert hx) _ (h.remove x),sum_image h.inj.injOn]
  congr 2
  apply sum_congr rfl
  intro a _
  exact ih _ (lt_of_lt_of_le (ssubset_insert hx) (subset_insert a _)) _ ((h.remove x).remove a)

def leftEdge (b : Bool) (d i j : ℕ) := i+1=j ∨ j+1=i ∨
  (b=true ∧ ((i=0 ∧ j+1=d) ∨ (j=0 ∧ i+1=d)))

def blockEdge (G : Board α) (b : Bool) (d : ℕ) : Fin d ⊕ α → Fin d ⊕ α → Prop
  | .inl i, .inl j => leftEdge b d i j
  | .inr x, .inr y => y ∈ G.N x
  | _,_ => False

def attach (G : Board α) (b : Bool) (d : ℕ) (even : b=true → d%2=0) :
    Board (Fin d ⊕ α) where
  N x := univ.filter (blockEdge G b d x)
  side := Sum.elim (fun i => decide (i.val%2 = 0)) G.side
  sym := by
    rintro (x|x) (y|y) h <;> simp [blockEdge,leftEdge] at h ⊢
    · tauto
    · exact G.sym h
  cross := by
    rintro (x|x) (y|y) h <;> simp [blockEdge,leftEdge] at h ⊢
    · cases b <;>simp_all <;>omega
    · exact G.cross h

variable {b : Bool} {d : ℕ} {even : b=true → d%2=0}
def lefts (α : Type) [Fintype α] (d i : ℕ) : Finset (Fin d ⊕ α) :=
  univ.filter (fun x => match x with | .inl j => j.val < i | .inr _ => False)
abbrev L {d : ℕ} {α : Type} (i : ℕ) (h : i < d) : Fin d ⊕ α := .inl ⟨i,h⟩

lemma noneLeft (α : Type) [Fintype α] (d : ℕ) : lefts α d 0 = ∅ := by
  ext a;cases a <;>simp [lefts]
lemma moreLeft {i : ℕ} (hi : i < d) :
    insert (L i hi) (lefts α d i) = lefts α d (i+1) := by
  ext a;cases a <;> simp [lefts,L,Fin.ext_iff]; omega
lemma rightN (x : α) : (attach G b d even).N (.inr x) =
    (G.N x).image (@Sum.inr (Fin d) α) := by
  ext y;cases y <;>simp [attach,blockEdge]
lemma rightGen : gen (attach G b d even) (lefts α d d) = gen G ∅ := by
  apply Copy.gen_eq (f:=Sum.inr)
  refine ⟨Sum.inr_injective,by simp [lefts],?_,?_⟩
  · rintro (i|x) h
    · simp [lefts] at h
    · exact ⟨x,rfl⟩
  intro a _
  ext y;cases y <;>simp [Board.free,rightN,lefts]
