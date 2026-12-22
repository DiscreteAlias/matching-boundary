module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Boundary

structure Board (α : Type) where
  N : α → Finset α
  side : α → Bool
  sym : ∀ {a b}, b ∈ N a → a ∈ N b
  cross : ∀ {a b}, b ∈ N a → side a ≠ side b

namespace Board
variable {α : Type} [Fintype α] (G : Board α)
omit [Fintype α] in
theorem ne {a b} (h : b ∈ G.N a) : a ≠ b := by
  intro e; exact G.cross h (congrArg G.side e)

def deg (a : α) := (G.N a).card
def size : ℝ := (∑ a, (G.deg a : ℝ)) / 2
def Cap (d : ℕ) := ∀ v, G.deg v ≤ d
def Full (d : ℕ) := ∀ v, G.deg v = d
def lag (d : ℕ) (v : α) : ℝ := d - (G.deg v : ℝ)
def V (d : ℕ) : ℝ := ∑ v, (G.deg v : ℝ) * G.lag d v
def free (S : Finset α) (v : α) := G.N v \ S

def Valid (S : Finset α) (M : Finset (Finset α)) : Prop :=
  (∀ e ∈ M, (∃ a, ∃ b ∈ G.N a, e = {a,b}) ∧ ∀ v ∈ e, v ∉ S) ∧
  (∀ e ∈ M, ∀ f ∈ M, ∀ v ∈ e, v ∈ f → e = f)

def sets (S : Finset α) (k : ℕ) : Finset (Finset (Finset α)) :=
  univ.filter fun M => M.card = k ∧ G.Valid S M

def m (S : Finset α) (k : ℕ) : ℝ := (G.sets S k).card
def count (k : ℕ) : ℕ := (G.sets ∅ k).card

@[simp] theorem mem_sets {S : Finset α} {k} {M} :
    M ∈ G.sets S k ↔ M.card = k ∧ G.Valid S M := by simp [sets]
@[simp] theorem mzero (S : Finset α) : G.m S 0 = 1 := by
  have : G.sets S 0 = {∅} := by
    ext M; simp [Valid]; rintro rfl; simp
  simp [m,this]

omit [Fintype α] in
theorem root {S M e v} (h : G.Valid S M) (he : e ∈ M) (hv : v ∈ e) :
    ∃ w ∈ G.free S v, e = {v,w} := by
  obtain ⟨⟨a,b,hab,rfl⟩,t⟩ := h.1 e he
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact ⟨b,mem_sdiff.mpr ⟨hab,t b (by simp)⟩,rfl⟩
  · exact ⟨a,mem_sdiff.mpr ⟨G.sym hab,t a (by simp)⟩,pair_comm ..⟩

omit [Fintype α] in
theorem one_neighbor {S M e v} (h : G.Valid S M) (he : e ∈ M) (hv : v ∈ e) :
    ∑ w ∈ G.free S v, (if ({v,w} : Finset α) ∈ M then (1:ℝ) else 0) = 1 := by
  obtain ⟨w, hw,rfl⟩ := G.root h he hv
  rw [sum_eq_single_of_mem w hw, ite_eq_left he]
  intro z hz hzw; apply ite_eq_right; intro i
  have e := h.2 _ i _ he v (by simp) (by simp)
  have t : z ∈ ({v,w} : Finset α) := e ▸ (show z ∈ ({v,z}:Finset α) by simp)
  exact hzw ((mem_insert.mp t).resolve_left (G.ne (mem_sdiff.mp hz).1).symm |> mem_singleton.mp)

theorem marked {S : Finset α} {v w : α} {j : ℕ} (hv : v ∉ S) (hw : w ∈ G.free S v) :
    ∑ M ∈ G.sets S (j+1), (if ({v,w}:Finset α) ∈ M then (1:ℝ) else 0) =
      G.m (insert v (insert w S)) j := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,m]
  congr 1
  let e : Finset α := {v,w}
  apply card_bij' (fun M _ => M.erase e) (fun M _ => insert e M)
  · intro M hm; exact insert_erase (mem_filter.mp hm).2
  · intro M hm; apply erase_insert
    intro i; exact ((G.mem_sets.mp hm).2.1 _ i).2 v (by simp [e]) (by simp)
  · intro M hm
    obtain ⟨hm,he⟩ := mem_filter.mp hm
    obtain ⟨c,g⟩ := (G.mem_sets).mp hm
    rw [mem_sets, card_erase_of_mem (show e ∈ M from he), c]
    refine ⟨by omega, ?_, fun a ha b hb => g.2 a (mem_erase.mp ha).2 b (mem_erase.mp hb).2⟩
    intro a ha
    obtain ⟨ne,ha2⟩ := mem_erase.mp ha
    refine ⟨(g.1 a ha2).1, ?_⟩
    intro x hx hi
    rcases mem_insert.mp hi with rfl|hi
    · exact ne (g.2 a ha2 e he _ hx (by simp [e]))
    rcases mem_insert.mp hi with rfl|hi
    · exact ne (g.2 a ha2 e he _ hx (by simp [e]))
    exact (g.1 a ha2).2 x hx hi
  · intro M hm
    obtain ⟨c,g⟩ := G.mem_sets.mp hm
    have dis : ∀ a ∈ M, ∀ x ∈ a, x ∉ e := by
      intro a ha x hx he; apply (g.1 a ha).2 x hx
      simp [e] at he; simp only [mem_insert]; exact he.imp_right Or.inl
    have en : e ∉ M := fun h => dis e h v (by simp [e]) (by simp [e])
    rw [mem_filter,mem_sets,card_insert_of_notMem en,c]
    refine ⟨⟨rfl,?_,?_⟩, mem_insert_self ..⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · refine ⟨⟨v,w,(mem_sdiff.mp hw).1,rfl⟩,?_⟩
        intro x hx; simp [e] at hx
        rcases hx with rfl|rfl
        · exact hv
        · exact (mem_sdiff.mp hw).2
      exact ⟨(g.1 a ha).1,fun x hx h => (g.1 a ha).2 x hx (by simp [h])⟩
    · intro a ha b hb x hx hy
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · rfl
      · exact (dis _ hb _ hy hx).elim
      · exact (dis _ ha _ hx hy).elim
      exact g.2 a ha b hb x hx hy

theorem del {S : Finset α} {v : α} (hv : v ∉ S) (j : ℕ) :
    G.m S (j+1) = G.m (insert v S) (j+1) +
    ∑ w ∈ G.free S v, G.m (insert v (insert w S)) j := by
  let p (M : Finset (Finset α)) := ∀ e ∈ M, v ∉ e
  have me : G.sets (insert v S) (j+1) = (G.sets S (j+1)).filter p := by
    ext M
    simp only [mem_filter,mem_sets,Valid,p,mem_insert,not_or]
    constructor
    · rintro ⟨a,h,t⟩
      exact ⟨⟨a,fun e he => ⟨(h e he).1, fun x hx => ((h e he).2 x hx).2⟩,t⟩,
        fun e he i => ((h e he).2 v i).1 rfl⟩
    · rintro ⟨⟨a,h,t⟩,m⟩
      exact ⟨a,fun e he => ⟨(h e he).1, fun x hx =>
        ⟨fun i => m e he (i ▸ hx),(h e he).2 x hx⟩⟩,t⟩
  have r : ∑ w ∈ G.free S v, G.m (insert v (insert w S)) j =
      ∑ M ∈ G.sets S (j+1), ∑ w ∈ G.free S v, if ({v,w}:Finset α) ∈ M then (1:ℝ) else 0 := by
    rw [sum_comm (s := G.sets S (j+1))]
    exact sum_congr rfl fun w hw => (G.marked hv hw).symm
  rw [r,m,m,me,← mul_one ((#((G.sets S (j+1)).filter p)):ℝ),← nsmul_eq_mul,← sum_const, sum_filter,← sum_add_distrib]
  conv_lhs => rw [← mul_one ((#(G.sets S (j+1))):ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun M hm => ?_
  by_cases h : p M
  · rw [ite_eq_left h,sum_eq_zero,add_zero]
    intro w _; exact ite_eq_right fun i => h _ i (by simp)
  rw [ite_eq_right h,zero_add]; unfold p at h; simp only [not_forall,exists_prop,not_not] at h
  obtain ⟨e,he,t⟩ := h
  exact (G.one_neighbor (G.mem_sets.mp hm).2 he t).symm

omit [Fintype α] in
theorem incid {M : Finset (Finset α)} (h : G.Valid ∅ M) (v : α) :
    (∑ w ∈ G.N v, if ({v,w}:Finset α) ∈ M then (1:ℝ) else 0) =
      ∑ e ∈ M, if v ∈ e then (1:ℝ) else 0 := by
  by_cases b : ∃ e ∈ M, v ∈ e
  · obtain ⟨e,he,hv⟩ := b
    have a := G.one_neighbor h he hv
    simp only [free, sdiff_empty] at a
    rw [a,sum_eq_single_of_mem e he,ite_eq_left hv]
    exact fun f hf ne => ite_eq_right fun x => ne (h.2 _ hf _ he v x hv)
  rw [sum_eq_zero, sum_eq_zero]
  · exact fun e he => ite_eq_right fun m => b ⟨e,he,m⟩
  · exact fun w _ => ite_eq_right fun m => b ⟨_,m,by simp⟩

theorem derivative (j : ℕ) :
    (∑ v, ∑ w ∈ G.N v, G.m {v,w} j) = 2 * (j+1:ℝ) * G.m ∅ (j+1) := by
  have hi : ∀ v, ∀ w ∈ G.N v, G.m {v,w} j =
      ∑ M ∈ G.sets ∅ (j+1), if ({v,w}:Finset α) ∈ M then (1:ℝ) else 0 :=
    fun _ _ h => (G.marked (notMem_empty _) (by simpa [free] using h)).symm
  simp_rw [sum_congr rfl (hi _)]
  conv_lhs =>
    arg 2
    ext v
    rw [sum_comm]
  rw [sum_comm]
  have h : 2 * (j+1:ℝ) * G.m ∅ (j+1) = ∑ _M ∈ G.sets ∅ (j+1), 2 * (j+1:ℝ) := by
    simp [m, mul_comm]
  rw [h]
  refine sum_congr rfl fun M hm => ?_
  obtain ⟨hc,hv⟩ := G.mem_sets.mp hm
  simp_rw [G.incid hv]
  rw [sum_comm]
  have eq : ∀ e ∈ M, (∑ v : α, if v ∈ e then (1:ℝ) else 0) = 2 := by
    intro e he
    obtain ⟨v,w,hw,rfl⟩ := (hv.1 _ he).1
    rw [← sum_filter]
    rw [show (univ.filter (fun x => x ∈ ({v,w} : Finset α))) = {v,w} by ext; simp]
    simp [G.ne hw]
  rw [sum_congr rfl eq]
  simp [hc,mul_comm]

theorem flip {A : Type} [AddCommMonoid A] (f : α → α → A) :
    ∑ v, ∑ w ∈ G.N v, f v w = ∑ w, ∑ v ∈ G.N w, f v w := by
  have u (v : α) : G.N v = univ.filter (· ∈ G.N v) := by ext; simp
  calc
    _ = ∑ v, ∑ w, if w ∈ G.N v then f v w else 0 := by
      exact sum_congr rfl fun v _ => by rw [← sum_filter,← u]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      conv_rhs => rw [u, sum_filter]
      refine sum_congr rfl fun v _ => ?_
      simp only [show w ∈ G.N v ↔ v ∈ G.N w from ⟨G.sym,G.sym⟩]
