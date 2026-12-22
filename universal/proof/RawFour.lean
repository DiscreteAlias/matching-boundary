module
public import PinCost
@[expose] public section
noncomputable section
open Finset PowerSeries
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 7000000
set_option maxRecDepth 4096
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β}

lemma onsetA1 (G : Board α) (a : α) : coeff 1 (G.A ∅ a) = G.s1 a := by
  simp only [A,map_sum,s1,hops,free,sdiff_empty]
  exact sum_congr rfl fun b i => (F1 (single_link i).1).trans (G.free1 i)

lemma onsetA2 (G : Board α) (a : α) :
    coeff 2 (G.A ∅ a) = G.s2 a - G.val3 a*G.branch a := by
  simp only [A,map_sum,free,sdiff_empty,s2,hops]
  rw [show G.val3 a*G.branch a = ∑ _ ∈ G.N a, G.branch a by simp [val3,deg],
    ←sum_sub_distrib]
  refine sum_congr rfl fun b i => ?_
  change coeff 2 (G.F {a} b) = _
  rw [mom2 (single_link i).1,G.free1 i,oneAway i,pair2,add_sub_assoc]
  rfl

/- The inequality in PinCost.twoAway drops closures. Keep their exact count. -/
lemma closeTwo {a b c : α} (i : b ∈ G.N a) (j : c ∈ G.free {a} b) :
    coeff 2 (G.F {b,a} c) = G.pair2 c - G.branch b -
      ∑ e ∈ G.free {b,a} c, G.shut a e := by
  have jc := (mem_sdiff.mp j).1
  have t : coeff 1 (G.A {b,a} c) = (G.s1 c - G.branch b) -
      ∑ e ∈ G.free {b,a} c, G.shut a e := by
    rw [A,map_sum,s1,hops,←sum_erase_eq_sub (G.sym jc)]
    have v : (G.N c).erase b = G.free {b,a} c := by
      rw [trim i jc,free,sdiff_singleton_eq_erase]
    rw [v,←sum_sub_distrib]
    refine sum_congr rfl fun e k => ?_
    rw [F1 (next_link k).1]
    have h := thirds i j k 3
    unfold miss lag at h
    unfold branch val3
    linarith only [h]
  rw [mom2 (next_link j).1,t,trim i jc,G.free1 jc,pair2]
  -- The same trim also applies under the sum.
  unfold branch val3
  ring

lemma closeEdge {a b : α} (i : b ∈ G.N a) :
    coeff 3 (G.F {a} b) =
      G.pair3 b - 2*G.branch b*G.branch a-G.pair2 a -
        ∑ c ∈ G.free {a} b, ∑ e ∈ G.free {b,a} c, G.shut a e := by
  have p : coeff 2 (G.A {a} b) = G.s2 b - G.pair2 a - G.branch b*G.branch b -
      ∑ c ∈ G.free {a} b, ∑ e ∈ G.free {b,a} c, G.shut a e := by
    rw [A,map_sum,sum_congr rfl (fun _ j => closeTwo i j)]
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,G.free1 i,
      free,sdiff_singleton_eq_erase,sum_erase_eq_sub (G.sym i)] <;> rfl
  rw [mom3 (single_link i).1,oneAway i,p,G.free1 i]
  unfold pair3 branch val3
  ring

lemma closeLocal (G : Board α) (a : α) :
    coeff 4 (G.F ∅ a) = polyTop (G.val3 a) (G.s1 a)
     + (2*G.val3 a*G.s2 a - 3*(G.s1 a+G.val3 a)*G.pair2 a)
     + G.hops G.pair3 a - G.val3 a*G.pair3 a + G.val3 a*G.s2 a
     - ∑ b ∈ G.N a, ∑ c ∈ G.free {a} b, ∑ e ∈ G.free {b,a} c, G.shut a e := by
  have u : coeff 3 (G.A ∅ a) = G.hops G.pair3 a - 2*G.s1 a*G.branch a -
      G.val3 a*G.pair2 a -
      ∑ b ∈ G.N a, ∑ c ∈ G.free {a} b, ∑ e ∈ G.free {b,a} c, G.shut a e := by
    simp only [A,map_sum,free,sdiff_empty]
    simp only [insert_empty_eq]
    rw [sum_congr rfl (fun _ i => closeEdge i),sum_sub_distrib,
      sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_mul,←mul_sum] <;> rfl
  rw [mom4 (notMem_empty _),G.onsetA1,G.onsetA2,u,free,sdiff_empty]
  unfold polyTop pair3 pair2 branch val3 deg
  ring

theorem depthFourExact (G : Board α) :
    G.depthSum 4 = (∑ a, polyTop (G.val3 a) (G.s1 a)) - G.loops := by
  have v : ∑ a, G.val3 a*G.s2 a = ∑ a, (G.s1 a + G.val3 a)*G.pair2 a := by
    simp only [s2,hops,mul_sum]
    rw [G.flip (fun a b => G.val3 a*G.pair2 b)]
    apply sum_congr rfl
    intro a _
    have h : (∑ v ∈ G.N a, G.val3 v) = G.s1 a + G.val3 a := by
      simp [s1,hops,branch,sum_sub_distrib,val3,deg]
    rw [←sum_mul,h]
  unfold depthSum loops trips
  simp only [G.closeLocal,sum_add_distrib,sum_sub_distrib,G.hopSum,
    mul_assoc (2:ℝ),mul_assoc (3:ℝ),←mul_sum]
  linarith only [v]

lemma fiveMul (f g : S) : coeff 4 (f*g) = constantCoeff f * coeff 4 g +
    coeff 1 f * coeff 3 g + coeff 2 f * coeff 2 g + coeff 3 f * coeff 1 g +
    coeff 4 f * constantCoeff g := by
  rw [Boundary.conv]
  simp [sum_range_succ]

def squareRow (G : Board α) (a : α) : ℝ :=
  ∑ b ∈ G.N a, ∑ c ∈ G.free {a} b, ∑ e ∈ G.free {b,a} c, G.shut a e
