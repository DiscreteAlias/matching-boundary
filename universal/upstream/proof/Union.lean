module
public import RootBound
@[expose] public section
noncomputable section
open Finset PowerSeries Function
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 1800000
variable {α β : Type} [Fintype α] [Fintype β] (G : Board α) (R : Board β)
omit [Fintype α] [Fintype β] in
def union3 : Board (α ⊕ β) where
  N := Sum.elim (fun i => (G.N i).map Embedding.inl) (fun j => (R.N j).map Embedding.inr)
  side := Sum.elim G.side R.side
  sym := by
    rintro (a|a) (b|b) <;> simp [mem_map] <;> intro h
    · exact G.sym h
    · exact R.sym h
  cross := by
    rintro (a|a) (b|b) <;> simp [mem_map] <;> intro h
    · exact G.cross h
    · exact R.cross h

omit [Fintype α] [Fintype β] in
@[simp] lemma degL (a : α) : (G.union3 R).deg (.inl a) = G.deg a := by simp [union3,deg]
omit [Fintype α] [Fintype β] in
@[simp] lemma degR (a : β) : (G.union3 R).deg (.inr a) = R.deg a := by simp [union3,deg]
lemma sizeUnion : (G.union3 R).size = G.size + R.size := by
  simp [size,Fintype.sum_sum_type];ring
lemma transport (e : α ↪ β) (eq : ∀ v, R.N (e v) = (G.N v).map e)
    (j : ℕ) (s : Finset α) (v : α) (h : v ∉ s) :
    coeff j (R.F (s.map e) (e v)) = coeff j (G.F s v) := by
  induction j using Nat.strong_induction_on generalizing s v with
  | ind j ih =>
    cases j with
    | zero => simp
    | succ t =>
      have u : e v ∉ s.map e := by simpa only [mem_map']
      have w : R.free (s.map e) (e v) = (G.free s v).map e := by rw [free,eq,free,map_sdiff]
      rw [recF h,recF u,w,←map_insert]
      refine sum_congr rfl fun i hi => ?_
      rw [ih _ (mem_range.mp hi) _ _ h,sum_map]
      congr 1
      refine sum_congr rfl fun a ha => ?_
      apply ih _ (by omega)
      exact (next_link ha).1
lemma depthUnion (j : ℕ) :
    (G.union3 R).depthSum j = G.depthSum j + R.depthSum j := by
  unfold depthSum
  rw [Fintype.sum_sum_type]
  apply congrArg₂ (·+·)
  · exact sum_congr rfl fun v _ => G.transport (G.union3 R) Embedding.inl (by intro; rfl) j ∅ v (notMem_empty _)
  exact sum_congr rfl fun v _ => R.transport (G.union3 R) Embedding.inr (by intro; rfl) j ∅ v (notMem_empty _)
lemma cost2Union :
    coeff 2 ((G.union3 R).loss 3) = coeff 2 (G.loss 3) + coeff 2 (R.loss 3) := by
  rw [toFour,toFour,toFour,sizeUnion,depthUnion];ring
lemma cost4Union :
    coeff 4 ((G.union3 R).loss 3) = coeff 4 (G.loss 3) + coeff 4 (R.loss 3) := by
  rw [toSix,toSix,toSix,sizeUnion,depthUnion];ring

variable {G R}
lemma Full.union3 (g : G.Full 3) (r : R.Full 3) : (G.union3 R).Full 3 := by
  rintro (x|y) <;> simp [g _,r _]
lemma Cap.union3 (g : G.Cap 3) (r : R.Full 3) : (G.union3 R).Cap 3 := by
  rintro (x|y)
  · rw [degL];exact g x
  rw [degR];exact r.cap y
lemma Pins.union3 (p : G.Pins 3) (r : R.Full 3) : (G.union3 R).Pins 3 := by
  obtain ⟨x,y,ne,s,d,e,f⟩ := p
  refine ⟨.inl x,.inl y,by simp [ne],s,by rwa [degL],by rwa [degL],?_⟩
  rintro (a|b) u v
  · rw [degL];exact f a (fun h => u (congrArg _ h)) (fun h => v (congrArg _ h))
  exact Or.inr (by rw [degR,r])
