module
public import Local
@[expose] public section
noncomputable section
open Finset PowerSeries
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 2000000
variable {α : Type} [Fintype α] {G : Board α}

section
variable (G)
def val3 (a : α) : ℝ := G.deg a
def branch (a : α) := G.val3 a - 1
def s1 (a : α) := G.hops G.branch a
def pair2 (a : α) := G.branch a ^ 2 + G.s1 a
def s2 (a : α) := G.hops G.pair2 a
def pair3 (a : α) := G.branch a^3+2*G.branch a*G.s1 a+G.s2 a-G.branch a^2
end

lemma mom2 {s : Finset α} {v : α} (h : v ∉ s) :
    coeff 2 (G.F s v) = ((G.free s v).card:ℝ)^2 + coeff 1 (G.A s v) := by
  conv_lhs => rw [G.fstep h,map_add,coeff_succ_X_mul,mul1]
  rw [F1 h]
  simp [A,coeff_one];ring
lemma mom3 {s : Finset α} {v : α} (h : v ∉ s) :
    coeff 3 (G.F s v) = ((G.free s v).card:ℝ)^3 +
    2*(G.free s v).card*coeff 1 (G.A s v) + coeff 2 (G.A s v) := by
  conv_lhs => rw [G.fstep h,map_add,coeff_succ_X_mul,mul2]
  rw [F1 h,mom2 h]
  simp [A,coeff_one];ring
lemma mom4 {s : Finset α} {v : α} (h : v ∉ s) :
    coeff 4 (G.F s v) = ((G.free s v).card:ℝ)^4 +
    3*((G.free s v).card:ℝ)^2*coeff 1 (G.A s v) + (coeff 1 (G.A s v))^2 +
    2*(G.free s v).card*coeff 2 (G.A s v) + coeff 3 (G.A s v) := by
  conv_lhs => rw [G.fstep h,map_add,coeff_succ_X_mul,mul3]
  rw [F1 h,mom2 h,mom3 h]
  simp [A,coeff_one];ring
lemma oneAway {a b : α} (i : b ∈ G.N a) :
    coeff 1 (G.A {a} b) = G.s1 b - G.branch a := by
  rw [A,map_sum]
  have p : ∀ c ∈ G.free {a} b, coeff 1 (G.F {b,a} c) = G.branch c := by
    intro c j
    rw [F1 (next_link j).1,trim i (mem_sdiff.mp j).1,G.free1 (mem_sdiff.mp j).1]
    rfl
  rw [sum_congr rfl p,s1,hops,free,sdiff_singleton_eq_erase,sum_erase_eq_sub (G.sym i)]
lemma twoAway {a b c : α} (i : b ∈ G.N a) (j : c ∈ G.free {a} b) :
    coeff 2 (G.F {b,a} c) ≤ G.pair2 c - G.branch b := by
  have jc := (mem_sdiff.mp j).1
  rw [mom2 (next_link j).1,trim i jc,G.free1 jc,A,map_sum,pair2,s1,hops,
    add_sub_assoc,←sum_erase_eq_sub (G.sym jc)]
  apply add_le_add (le_refl _)
  rw [trim i jc,free,sdiff_singleton_eq_erase]
  refine sum_le_sum fun e k => ?_
  have ke : e ∈ G.free {b,a} c := by rwa [trim i jc,free,sdiff_singleton_eq_erase]
  rw [F1 (next_link ke).1]
  apply le_trans (b:=((G.free {c} e).card:ℝ))
  · exact Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff (by exact le_rfl) (by simp)))
  rw [G.free1 (mem_erase.mp k).2];exact le_rfl

lemma edgeMom {a b : α} (i : b ∈ G.N a) :
    coeff 3 (G.F {a} b) ≤ G.pair3 b - 2*G.branch b*G.branch a-G.pair2 a := by
  rw [mom3 (single_link i).1,oneAway i,G.free1 i]
  have p : coeff 2 (G.A {a} b) ≤ G.s2 b - G.pair2 a - G.branch b*G.branch b := by
    rw [A,map_sum]
    apply le_trans (sum_le_sum fun _ j => twoAway i j)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,G.free1 i,free,sdiff_singleton_eq_erase,
      sum_erase_eq_sub (G.sym i)]
    exact le_rfl
  change G.branch b^3 + 2*G.branch b*_+_ ≤ _
  unfold pair3
  linarith

def polyTop (x w : ℝ) := 2*x^4 - 4*x^3+3*x^2+(8*x^2-8*x+5)*w+4*w^2
lemma topLocal (G : Board α) (a : α) :
    coeff 4 (G.F ∅ a) ≤ polyTop (G.val3 a) (G.s1 a)
     + (2*G.val3 a*G.s2 a - 3*(G.s1 a+G.val3 a)*G.pair2 a)
     + G.hops G.pair3 a - G.val3 a*G.pair3 a + G.val3 a*G.s2 a := by
  have l : coeff 1 (G.A ∅ a) = G.s1 a := by
    simp only [A,map_sum,s1,hops,free,sdiff_empty];exact sum_congr rfl fun b i =>
      (F1 (single_link i).1).trans (G.free1 i)
  have m : coeff 2 (G.A ∅ a) = G.s2 a - G.val3 a*G.branch a := by
    simp only [A,map_sum,free,sdiff_empty,s2,hops]
    rw [show G.val3 a*G.branch a = ∑ _ ∈ G.N a, G.branch a by simp [val3,deg],
      ←sum_sub_distrib]
    refine sum_congr rfl fun b i => ?_
    change coeff 2 (G.F {a} b) = _
    rw [mom2 (single_link i).1,G.free1 i,oneAway i,pair2,add_sub_assoc];rfl
  have r : coeff 3 (G.A ∅ a) ≤ G.hops G.pair3 a - 2*G.s1 a*G.branch a -
      G.val3 a*G.pair2 a := by
    simp only [A,map_sum,free,sdiff_empty]
    apply le_trans (sum_le_sum fun b i => edgeMom i)
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_mul,←mul_sum]
    exact le_rfl
  rw [mom4 (notMem_empty _),l,m,free,sdiff_empty]
  apply le_trans (add_le_add le_rfl r)
  apply le_of_eq;unfold polyTop pair3 pair2 branch val3 deg;ring

lemma hopSum (G : Board α) (f : α → ℝ) :
    ∑ v, G.hops f v = ∑ v, G.val3 v*f v := by
  unfold hops
  rw [G.flip (fun _ w => f w)]
  simp [val3,deg]
lemma depthTop (G : Board α) : G.depthSum 4 ≤ ∑ a, polyTop (G.val3 a) (G.s1 a) := by
  have v : ∑ a, G.val3 a*G.s2 a = ∑ a, (G.s1 a + G.val3 a)*G.pair2 a := by
    simp only [s2,hops,mul_sum]
    rw [G.flip (fun a b => G.val3 a*G.pair2 b)]
    apply sum_congr rfl
    intro a _
    have h : (∑ v ∈ G.N a, G.val3 v) = G.s1 a + G.val3 a := by
      simp [s1,hops,branch,sum_sub_distrib,val3,deg]
    rw [←sum_mul,h]
  apply le_trans (sum_le_sum (s:=univ) fun a _ => G.topLocal a)
  simp only [sum_add_distrib,sum_sub_distrib,G.hopSum, mul_assoc (2:ℝ),mul_assoc (3:ℝ),←mul_sum]
  linarith

omit [Fintype α] in
lemma s1eq (G : Board α) (a : α) : G.s1 a = 2*G.val3 a-G.nbrLag 3 a := by
  unfold s1 hops nbrLag branch val3 lag
  simp [sum_sub_distrib,deg];ring

lemma cubicPin (_g : G.Cap 3) (p : G.Pins 3) : 720 ≤ coeff 2 (G.loss 3) := by
  obtain ⟨x,y,xy,s,hx,hy,rest⟩ := p
  have h2 : G.deg y = 2 := by omega
  have one : (G.N x).card = 1 := hx
  have v : ∑ a, G.nbrLag 3 a = 4 := by
    have a := (Pins.values (G:=G) (d:=3) ⟨x,y,xy,s,hx,hy,rest⟩).1
    have h : ∑ a, G.nbrLag 3 a = G.V 3 := G.lagTotal 3
    rw [h,a];norm_num
  have b (a : α) : G.nbrLag 3 a = (if a ∈ G.N x then 2 else 0) + (if a ∈ G.N y then 1 else 0) := by
    have u : ∀ w ∈ G.N a, G.lag 3 w = (if w=x then 2 else 0) + (if w=y then 1 else 0) := by
      intro w i;unfold lag
      by_cases e : w=x
      · subst w;norm_num [hx,xy]
      by_cases f : w=y
      · subst w;norm_num [h2,xy.symm]
      obtain l|l := rest w e f
      · have : 0 < (G.N w).card := card_pos.mpr ⟨a,G.sym i⟩
        exact absurd l this.ne'
      norm_num [l,e,f]
    rw [nbrLag,sum_congr rfl u,sum_add_distrib,sum_ite_eq',sum_ite_eq']
    simp only [show x ∈ G.N a ↔ a ∈ G.N x from ⟨@G.sym _ _,@G.sym _ _⟩,
        show y ∈ G.N a ↔ a ∈ G.N y from ⟨@G.sym _ _,@G.sym _ _⟩]
  have u (a : α) : polyTop (G.val3 a) (G.s1 a) ≤ 181*G.val3 a -
      (if a=x then 154 else 0) - (if a=y then 202 else 0)
      - 97*G.nbrLag 3 a + (if a ∈ G.N x then 24 else 0) := by
    rw [G.s1eq,b]
    unfold polyTop val3
    have xx : x ∉ G.N x := fun i => G.ne i rfl
    have yy : y ∉ G.N y := fun i => G.ne i rfl
    have q : x ∉ G.N y := fun i => G.cross i s.symm
    have q' : y ∉ G.N x := fun i => G.cross i s
    by_cases e : a=x
    · subst a;norm_num [xx,q,hx,xy]
    by_cases f : a=y
    · subst a;norm_num [yy,q',h2,xy.symm]
    rcases rest a e f with l|l
    · have emp : G.N a = ∅ := card_eq_zero.mp l
      have ux : a ∉ G.N x := fun i => by simpa [emp] using G.sym i
      have uy : a ∉ G.N y := fun i => by simpa [emp] using G.sym i
      norm_num [l,ux,uy,e,f]
    rw [l];simp only [ite_eq_right e,ite_eq_right f];split_ifs <;> norm_num
  have w := sum_le_sum (s:=univ) fun a _ => u a
  have last : (∑ a, if a ∈ G.N x then (24:ℝ) else 0) = 24 := by
    rw [← sum_filter];simp [one]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_ite_eq',mem_univ,ite_true,last,v] at w
  rw [toFour,size]
  have gtop := G.depthTop.trans w
  unfold val3 at gtop
  linarith only [gtop]
