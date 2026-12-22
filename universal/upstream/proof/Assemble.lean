module
public import Union
public import Nets
@[expose] public section
noncomputable section
open Finset PowerSeries
open scoped Classical
namespace Boundary.Cubic
set_option maxHeartbeats 1500000
open Board

def Packed (n : ℕ) := ∃ (β : Type) (_fb : Fintype β) (R : Board β),
  R.Full 3 ∧ R.size=n ∧ coeff 2 (R.loss 3)=8*R.size ∧ coeff 4 (R.loss 3)=2088*R.size

def Loose (n : ℕ) := ∃ (α : Type) (_fa : Fintype α) (G : Board α),
  G.Cap 3 ∧ G.Pins 3 ∧ G.size=n ∧ coeff 2 (G.loss 3)=720 ∧ 3*coeff 4 (G.loss 3) ≤ 28*G.size+138000

lemma pack (m : ℕ) : Packed (9*(m+1)) := by
  induction m with
  | zero =>
    refine ⟨_,inferInstance,denseG,denseFull,?_,?_,?_⟩
    · rw [denseSize];norm_num
    · rw [denseSize,denseCost2];norm_num
    rw [denseSize,denseCost4];norm_num
  | succ m ih =>
    obtain ⟨β,fb,R,r,s,l,t⟩ := ih
    refine ⟨_,inferInstance,R.union3 denseG,r.union3 denseFull,?_,?_,?_⟩
    · rw [sizeUnion,s,denseSize];push_cast;ring
    · rw [sizeUnion,cost2Union,l,denseSize,denseCost2];ring
    rw [sizeUnion,cost4Union,t,denseSize,denseCost4];ring

lemma Loose.more {n m} (b : Loose n) {β : Type} [Fintype β] {R : Board β}
    (r : R.Full 3) (s : R.size=(m:ℕ)) (u : coeff 2 (R.loss 3)=0)
    (v : 3*coeff 4 (R.loss 3) ≤ 28*R.size) : Loose (n+m) := by
  obtain ⟨α,fa,G,g,p,e,c,d⟩ := b
  refine ⟨_,inferInstance,G.union3 R,g.union3 r,p.union3 r,?_,?_,?_⟩
  · rw [sizeUnion,e,s,Nat.cast_add]
  · rw [cost2Union,c,u,add_zero]
  rw [sizeUnion,cost4Union];linarith

lemma Loose.bulk {n} (b : Loose n) : Loose (n+27) := b.more bulkFull
  (by rw [bulkSize];norm_num) bulkCost2 (by rw [bulkSize,bulkCost4];norm_num)
lemma Loose.fill {n} (b : Loose n) : Loose (n+36) := b.more fillFull
  (by rw [fillSize];norm_num) fillCost2 (by rw [fillSize,fillCost4];norm_num)
lemma starters (a b : ℕ) : Loose (27+27*a+36*b) := by
  induction b with
  | zero =>
    simp only [mul_zero,add_zero]
    induction a with
    | zero =>
      refine ⟨_,inferInstance,seedG,seedCap,seedPins,?_,seedCost2,?_⟩
      · rw [seedSize];norm_num
      rw [seedSize,seedCost4];norm_num
    | succ a ih => rw [Nat.mul_succ,←add_assoc];exact ih.bulk
  | succ b ih => rw [Nat.mul_succ,←add_assoc];exact ih.fill
theorem combine (n : ℕ) (dvd : 9 ∣ n) (large : 99 ≤ n) : Packed n ∧ Loose n := by
  have eq : n = 9*(n/9-1+1) := by omega
  constructor
  · exact eq.symm ▸ pack (n/9-1)
  let b := n/9%3
  let a := (n-27-36*b)/27
  have p : n=27+27*a+36*b := by
    unfold a b;omega
  exact p.symm ▸ starters a b
