module
public import RawFour
@[expose] public section
noncomputable section
open Finset PowerSeries
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 7000000
set_option maxRecDepth 4096
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β}

lemma fifthMoment {s : Finset α} {v : α} (h : v ∉ s) :
    coeff 5 (G.F s v) = ((G.free s v).card:ℝ)^5 +
    4*((G.free s v).card:ℝ)^3*coeff 1 (G.A s v) +
    3*(G.free s v).card*(coeff 1 (G.A s v))^2 +
    (3*((G.free s v).card:ℝ)^2 + 2*coeff 1 (G.A s v))*coeff 2 (G.A s v) +
    2*(G.free s v).card*coeff 3 (G.A s v) + coeff 4 (G.A s v) := by
  conv_lhs => rw [G.fstep h,map_add,coeff_succ_X_mul,fiveMul]
  rw [F1 h,mom2 h,mom3 h,mom4 h]
  simp [A,coeff_one]
  ring

def lastSquare (G : Board α) (a b c e : α) : ℝ :=
  ∑ f ∈ G.free {c,b,a} e, G.shut b f
def closeSum (G : Board α) (a b c : α) : ℝ :=
  ∑ e ∈ G.free {b,a} c, G.shut a e
def lastSum (G : Board α) (a b c : α) : ℝ :=
  ∑ e ∈ G.free {b,a} c, G.lastSquare a b c e
def closePair (G : Board α) (a b : α) : ℝ :=
  ∑ c ∈ G.free {a} b, G.closeSum a b c
def lastPair (G : Board α) (a b : α) : ℝ :=
  ∑ c ∈ G.free {a} b, G.lastSum a b c
def lastRow (G : Board α) (a : α) : ℝ :=
  ∑ b ∈ G.N a, G.lastPair a b

lemma valCapFive {d : ℕ} (g : G.Cap d) (x : α) : G.val3 x ≤ d := by
  unfold val3
  exact_mod_cast g x

lemma branchCapFive {d : ℕ} (g : G.Cap d) (x : α) : G.branch x ≤ (d:ℝ)-1 := by
  unfold branch
  linarith only [valCapFive g x]

lemma fiveErase {a b : α} (i : b ∈ G.N a) (f : α → ℝ) :
    (∑ c ∈ G.free {a} b, f c) = G.hops f b - f a := by
  rw [free,sdiff_singleton_eq_erase,sum_erase_eq_sub (G.sym i),hops]

lemma fiveAone {a b c : α} (i : b ∈ G.N a) (j : c ∈ G.free {a} b) :
    coeff 1 (G.A {b,a} c) = (G.s1 c - G.branch b) - G.closeSum a b c := by
  have jc := (mem_sdiff.mp j).1
  rw [A,map_sum,s1,hops,←sum_erase_eq_sub (G.sym jc)]
  have v : (G.N c).erase b = G.free {b,a} c := by
    rw [trim i jc,free,sdiff_singleton_eq_erase]
  rw [v,closeSum,←sum_sub_distrib]
  refine sum_congr rfl fun e k => ?_
  rw [F1 (next_link k).1]
  have h := thirds i j k 3
  unfold miss lag at h
  unfold branch val3
  linarith only [h]

lemma fiveAtwo {a b : α} (i : b ∈ G.N a) :
    coeff 2 (G.A {a} b) = G.s2 b - G.pair2 a - G.branch b*G.branch b -
      G.closePair a b := by
  unfold closePair closeSum
  rw [A,map_sum,sum_congr rfl (fun _ j => closeTwo i j)]
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,G.free1 i,
    free,sdiff_singleton_eq_erase,sum_erase_eq_sub (G.sym i)] <;> rfl

lemma fiveAthree (G : Board α) (a : α) :
    coeff 3 (G.A ∅ a) = G.hops G.pair3 a - 2*G.s1 a*G.branch a -
      G.val3 a*G.pair2 a - G.squareRow a := by
  simp only [squareRow,A,map_sum,free,sdiff_empty]
  trans ∑ b ∈ G.N a, (G.pair3 b - 2*G.branch b*G.branch a - G.pair2 a -
    ∑ c ∈ G.free {a} b, ∑ e ∈ G.free {b,a} c, G.shut a e)
  · refine sum_congr rfl fun b i => ?_
    change coeff 3 (G.F {a} b) = _
    exact closeEdge i
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ←sum_mul,←mul_sum] <;> rfl

lemma fiveDeep {d : ℕ} (g : G.Cap d) {a b c e : α}
    (i : b ∈ G.N a) (j : c ∈ G.free {a} b) (k : e ∈ G.free {b,a} c) :
    G.pair2 e - G.branch c - (3*(d:ℝ)-4)*G.shut a e - G.lastSquare a b c e ≤
    coeff 2 (G.F {c,b,a} e) := by
  have jc := (mem_sdiff.mp j).1
  have ke := (mem_sdiff.mp k).1
  have ca : c ≠ a := by simpa using (mem_sdiff.mp j).2
  have one : coeff 1 (G.A {c,b,a} e) =
      (G.s1 e - G.branch c - G.shut a e * G.branch a) - G.lastSquare a b c e := by
    have z : (∑ f ∈ G.free {c,b,a} e, G.branch f) =
        G.s1 e - G.branch c - G.shut a e * G.branch a := by
      have h : G.free {c,b,a} e = (G.free {c} e).erase a := by
        have u := apart jc ke
        ext f
        simp only [free,mem_erase,mem_sdiff,mem_insert,mem_singleton]
        grind
      rw [h,shut]
      split
      · rename_i l
        have p : a ∈ G.free {c} e := mem_sdiff.mpr ⟨l,by simpa using ca.symm⟩
        rw [sum_erase_eq_sub p,fiveErase ke,one_mul,s1]
      rename_i l
      have p : a ∉ G.free {c} e := fun q => l (mem_sdiff.mp q).1
      rw [erase_eq_of_notMem p,fiveErase ke,zero_mul,sub_zero,s1]
    rw [A,map_sum,←z,lastSquare,←sum_sub_distrib]
    refine sum_congr rfl fun f l => ?_
    rw [F1 (next_link l).1]
    have h := fourths i j k l 3
    unfold miss lag at h
    unfold branch val3
    linarith only [h]
  have card : ((G.free {c,b,a} e).card:ℝ) = G.branch e - G.shut a e := by
    have h := thirds i j k 3
    unfold miss lag at h
    unfold branch val3
    linarith only [h]
  rw [mom2 (next_link k).1,one,card,pair2,shut]
  split
  · linarith only [branchCapFive g e,branchCapFive g a]
  linarith only [le_refl (G.branch a)]

lemma fiveMid {d : ℕ} (g : G.Cap d) {a b c : α}
    (i : b ∈ G.N a) (j : c ∈ G.free {a} b) :
    G.pair3 c - 2*G.branch c*G.branch b - G.pair2 b -
      (5*(d:ℝ)-6)*G.closeSum a b c - G.lastSum a b c ≤ coeff 3 (G.F {b,a} c) := by
  have jc := (mem_sdiff.mp j).1
  have u : G.s2 c - G.pair2 b - G.branch c*G.branch c -
      (3*(d:ℝ)-4)*G.closeSum a b c - G.lastSum a b c ≤ coeff 2 (G.A {b,a} c) := by
    rw [A,map_sum]
    refine le_trans ?_ (sum_le_sum fun e k => fiveDeep g i j k)
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    unfold closeSum lastSum
    rw [trim i jc,G.free1 jc,fiveErase jc G.pair2]
    exact le_refl _
  have nonneg : 0 ≤ G.closeSum a b c := by
    refine sum_nonneg fun e _ => ?_
    unfold shut
    split <;> norm_num
  have p := mul_le_mul_of_nonneg_right (branchCapFive g c) nonneg
  rw [mom3 (next_link j).1,fiveAone i j,trim i jc,G.free1 jc]
  change _ ≤ (G.branch c)^3 + 2*G.branch c*_ + _
  unfold pair3
  linarith only [u,p]

def fiveD (G : Board α) (b : α) : ℝ :=
  G.branch b^4 + 3*G.branch b^2*G.s1 b + G.s1 b^2 +
  2*G.branch b*(G.s2 b-G.branch b^2) - 2*G.branch b*G.s1 b -
  G.branch b*G.pair2 b + G.hops G.pair3 b
def fiveJ (G : Board α) (b : α) : ℝ :=
  3*G.branch b^2+2*G.s1 b-2*G.branch b

lemma fiveEdge {d : ℕ} (g : G.Cap d) {a b : α} (i : b ∈ G.N a) :
    G.fiveD b - G.branch a*G.fiveJ b + G.branch a^2 -
    2*G.pair2 a*G.branch b - G.pair3 a - (7*(d:ℝ)-8)*G.closePair a b - G.lastPair a b ≤
    coeff 4 (G.F {a} b) := by
  have u : G.hops G.pair3 b - G.pair3 a - 2*(G.s1 b - G.branch a)*G.branch b -
      G.branch b*G.pair2 b - (5*(d:ℝ)-6)*G.closePair a b - G.lastPair a b ≤
      coeff 3 (G.A {a} b) := by
    rw [A,map_sum]
    refine le_trans ?_ (sum_le_sum fun c j => fiveMid g i j)
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,
      sum_const,nsmul_eq_mul,G.free1 i,←sum_mul,←mul_sum,←mul_sum,
      fiveErase i G.pair3,fiveErase i G.branch]
    exact le_rfl
  have nn : 0 ≤ G.closePair a b := by
    refine sum_nonneg fun c _ => sum_nonneg fun e _ => ?_
    unfold shut
    split <;> norm_num
  have p := mul_le_mul_of_nonneg_right (branchCapFive g b) nn
  rw [mom4 (single_link i).1,oneAway i,fiveAtwo i,G.free1 i]
  change _ ≤ G.branch b^4 + 3*G.branch b^2*_ + _ + 2*G.branch b*_ + _
  unfold fiveD fiveJ
  linarith only [u,p]

def fiveRaw (G : Board α) (a : α) : ℝ :=
  G.val3 a^5 + 4*G.val3 a^3*G.s1 a + 3*G.val3 a*G.s1 a^2 +
    (3*G.val3 a^2 + 2*G.s1 a)*(G.s2 a - G.val3 a*G.branch a) +
    2*G.val3 a*(G.hops G.pair3 a - 2*G.s1 a*G.branch a - G.val3 a*G.pair2 a) +
    G.hops G.fiveD a - G.branch a*G.hops G.fiveJ a + G.val3 a*G.branch a^2 -
    2*G.pair2 a*G.s1 a - G.val3 a*G.pair3 a

lemma fiveRoot {d : ℕ} (g : G.Cap d) (a : α) :
    G.fiveRaw a - (9*(d:ℝ)-8)*G.squareRow a - G.lastRow a ≤ coeff 5 (G.F ∅ a) := by
  have u : G.hops G.fiveD a - G.branch a*G.hops G.fiveJ a + G.val3 a*G.branch a^2 -
      2*G.pair2 a*G.s1 a - G.val3 a*G.pair3 a - (7*(d:ℝ)-8)*G.squareRow a - G.lastRow a ≤
      coeff 4 (G.A ∅ a) := by
    rw [A,map_sum,free,sdiff_empty]
    refine le_trans ?_ (sum_le_sum fun b i => fiveEdge g i)
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,
      sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,
      nsmul_eq_mul,←mul_sum,←mul_sum,←mul_sum]
    exact le_rfl
  have nn : 0 ≤ G.squareRow a := by
    refine sum_nonneg fun b _ => sum_nonneg fun c _ => sum_nonneg fun e _ => ?_
    unfold shut
    split <;> norm_num
  have p := mul_le_mul_of_nonneg_right (valCapFive g a) nn
  rw [fifthMoment (notMem_empty _),G.onsetA1,G.onsetA2,G.fiveAthree,free,sdiff_empty]
  change _ ≤ G.val3 a^5 + 4*G.val3 a^3*_ + 3*G.val3 a*_ +
    (3*G.val3 a^2 + _)*_ + 2*G.val3 a*_ + _
  unfold fiveRaw
  linarith only [u,p]

lemma fifthLast {d : ℕ} (g : G.Cap d) : (∑ a, G.lastRow a) ≤ (d:ℝ)*G.loops := by
  change (G.trips fun a b c e => ∑ f ∈ G.free {c,b,a} e, G.shut b f) ≤ (d:ℝ)*G.loops
  rw [G.trips_flip (fun _ b _ _ f => G.shut b f)]
  unfold loops trips
  simp only [mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b i => sum_le_sum fun c j =>
    sum_le_sum fun e k => ?_
  by_cases l : a ∈ G.N e
  · have ne : b ≠ e := fun h => (mem_sdiff.mp k).2 (by simp [h])
    have h := card_sdiff_add_card_eq_card (insert_subset i (singleton_subset_iff.mpr (G.sym l)))
    rw [card_pair ne,←deg] at h
    have q := g a
    simp only [shut,l,ite_true,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show (G.N a \ {b,e}).card ≤ d by omega)
  simp [shut,l]
def fifthP (x y : ℝ) :=
  2*x^5 - 10*x^4 + 10*x^3*y + 15*x^3 - 30*x^2*y - 7*x^2 +
  10*x*y^2 + 35*x*y + x - 10*y^2 - 13*y

def fiveMain (G : Board α) (a : α) : ℝ :=
  fifthP (G.val3 a) (G.s1 a) + 5*(G.val3 a^2+G.s1 a)*G.s2 a

lemma fiveParts (G : Board α) (a : α) :
    G.fiveRaw a = G.fiveMain a + (G.hops G.fiveD a - G.val3 a*G.fiveD a)
      - (G.branch a*G.hops G.fiveJ a - G.s1 a*G.fiveJ a)
      + 3*(G.val3 a*G.hops G.pair3 a - (G.s1 a + G.val3 a)*G.pair3 a) := by
  unfold fiveRaw fiveMain fifthP fiveD fiveJ pair3 pair2 branch
  ring

lemma fiveAdjoint (G : Board α) (f h : α → ℝ) :
    (∑ a, f a * G.hops h a) = ∑ a, G.hops f a * h a := by
  simp only [hops,mul_sum,sum_mul]
  exact G.flip (fun a b => f a*h b)

lemma fiveGlobal (G : Board α) : (∑ a, G.fiveRaw a) = ∑ a, G.fiveMain a := by
  have q : (∑ a, G.branch a*G.hops G.fiveJ a) = ∑ a, G.s1 a*G.fiveJ a :=
    G.fiveAdjoint _ _
  have u : (∑ a, G.val3 a*G.hops G.pair3 a) =
      ∑ a, (G.s1 a+G.val3 a)*G.pair3 a := by
    rw [G.fiveAdjoint]
    refine sum_congr rfl fun a _ => ?_
    have h : G.hops G.val3 a = G.s1 a + G.val3 a := by
      simp [s1,hops,branch,sum_sub_distrib,val3,deg]
    rw [h]
  simp only [G.fiveParts,sum_add_distrib,sum_sub_distrib,←mul_sum,
    G.hopSum G.fiveD,q,u,sub_self,mul_zero,add_zero,sub_zero]

theorem depthFiveLower {d : ℕ} (g : G.Cap d) :
    (∑ a, G.fiveMain a) ≤ G.depthSum 5 + (10*(d:ℝ)-8)*G.loops := by
  have v := sum_le_sum (s:=univ) fun a _ => fiveRoot g a
  have r : (∑ a, G.squareRow a) = G.loops := rfl
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,r,G.fiveGlobal] at v
  unfold depthSum
  linarith only [v,fifthLast g]
