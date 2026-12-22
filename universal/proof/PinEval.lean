module
public import RawFive
public import TreeVals
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}

structure Partial (G : Board α) (d : ℕ) (x y : α) : Prop where
  ne : x ≠ y
  same : G.side x = G.side y
  lo : G.deg x = 1
  hi : G.deg y+1 = d
  rest : ∀ w, w ≠ x → w ≠ y → G.deg w = 0 ∨ G.deg w = d

def mark (G : Board α) (x a : α) : ℝ := if a ∈ G.N x then 1 else 0
def overlap (G : Board α) (x y : α) : ℝ := (G.N x ∩ G.N y).card

namespace Partial
variable {x y : α} (p : G.Partial d x y)
include p

lemma pins : G.Pins d := ⟨x,y,p.ne,p.same,p.lo,p.hi,p.rest⟩
lemma hiR : G.val3 y = qd d := by
  unfold val3 qd
  rw [←p.hi];push_cast;ring
lemma hit : G.overlap x y ≤ 1 := by
  unfold overlap
  exact_mod_cast ((card_le_card inter_subset_left).trans_eq (show (G.N x).card=1 from p.lo))
lemma hsum (f : ℝ → ℝ) (a : α) :
    G.hops (fun z => f (G.val3 z)) a =
    G.val3 a * f d + G.mark x a*(f 1-f d) + G.mark y a*(f (qd d)-f d) := by
  have t (z) (hz : z ∈ G.N a) :
      f (G.val3 z) = f d + (if z=x then f 1 - f d else 0) +
        (if z=y then f (qd d) - f d else 0) := by
    by_cases e : z=x
    · subst z;simp [p.ne,val3,p.lo]
    by_cases u : z=y
    · subst z;simp [p.ne.symm,p.hiR]
    rcases p.rest z e u with h|h
    · have : 0 < G.deg z := card_pos.mpr ⟨a,G.sym hz⟩
      omega
    simp [e,u,val3,h]
  rw [hops,sum_congr rfl t,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    sum_ite_eq',sum_ite_eq']
  simp only [show x ∈ G.N a ↔ a ∈ G.N x from ⟨@G.sym _ _,@G.sym _ _⟩,
    show y ∈ G.N a ↔ a ∈ G.N y from ⟨@G.sym _ _,@G.sym _ _⟩,mark,val3,deg]
  split_ifs <;> ring

lemma sone (a : α) : G.s1 a = qd d*G.val3 a - (qd d*G.mark x a+G.mark y a) := by
  have h := p.hsum (fun z => z-1) a
  change G.s1 a = _ at h
  rw [h];unfold qd;ring

lemma scoreSum (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (zero : f 0 0 0 = 0)
    (bulk : f d 0 0 = t*d) :
    (∑ a, f (G.val3 a) (G.mark x a) (G.mark y a)) =
      2*G.size*t + (f 1 0 0-t)+(f (qd d) 0 0-t*qd d) +
      (f d 1 0-t*d) + qd d*(f d 0 1-t*d) +
      G.overlap x y*(f d 1 1 - f d 1 0 - f d 0 1 + t*d) := by
  have u (a : α) :
      f (G.val3 a) (G.mark x a) (G.mark y a) =
      G.val3 a*t + (if a=x then f 1 0 0-t else 0) +
      (if a=y then f (qd d) 0 0-t*qd d else 0) +
      (if a ∈ G.N x then f d 1 0-t*d else 0) +
      (if a ∈ G.N y then f d 0 1-t*d else 0) +
      (if a ∈ G.N x ∩ G.N y then f d 1 1 - f d 1 0 - f d 0 1 + t*d else 0) := by
    have xx : x ∉ G.N x := fun i => G.ne i rfl
    have yy : y ∉ G.N y := fun i => G.ne i rfl
    have q : x ∉ G.N y := fun i => G.cross i p.same.symm
    have q' : y ∉ G.N x := fun i => G.cross i p.same
    by_cases e : a=x
    · subst a;simp [mark,p.ne,val3,p.lo,xx,q] <;> ring
    by_cases b : a=y
    · subst a;simp [mark,p.ne.symm,p.hiR,yy,q'] <;> ring
    rcases p.rest a e b with h|h
    · have emp : G.N a = ∅ := card_eq_zero.mp h
      have ux : a ∉ G.N x := fun i => by simpa [emp] using G.sym i
      have uy : a ∉ G.N y := fun i => by simpa [emp] using G.sym i
      simp [h,ux,uy,e,b,val3,mark,zero]
    simp only [val3,h,ite_eq_right e,ite_eq_right b,mark,mem_inter]
    by_cases hx : a ∈ G.N x <;> by_cases hy : a ∈ G.N y <;> simp [hx,hy,bulk] <;> ring
  have one : (G.N x).card = 1 := p.lo
  have other : ((G.N y).card:ℝ) = qd d := p.hiR
  have v : ∑ a, G.val3 a = 2*G.size := by unfold size val3;ring
  simp only [u,sum_add_distrib,←sum_mul,v,sum_ite_eq',mem_univ,ite_true,←sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul,one,Nat.cast_one,one_mul,other,overlap] <;> ring

end Partial

def score4 (q t i j : ℝ) := polyTop t (q*t-(q*i+j))
def atH (q t : ℝ) := t^2+q*t
def atB (q t : ℝ) := (t-1)^2+q*t
def nearPins (f : ℝ → ℝ) (q t i j : ℝ) :=
  t*f (q+1)+i*(f 1-f (q+1))+j*(f q-f (q+1))
def score5 (q t i j : ℝ) :=
  let w := q*i+j
  fifthP t (q*t-w)+5*((atH q t-w)*nearPins (atB q) q t i j -
    w*nearPins (atH q) q t i j)
namespace Partial
variable {x y : α} (p : G.Partial d x y)
include p

theorem pin4 :
    coeff 2 (G.loss d) = cFour (qd d)+G.loops+8*qd d*(1-G.overlap x y) := by
  have t := p.scoreSum (score4 (qd d)) (t4 (qd d)) (by unfold score4 polyTop;ring)
    (by unfold score4 polyTop t4 qd;ring)
  unfold score4 at t
  rw [G.treeTo4,G.depthFourExact]
  simp_rw [p.sone]
  rw [t]
  unfold polyTop t4 qd cFour
  ring

lemma mainSum :
    (∑ a, G.fiveMain a) = ∑ a, score5 (qd d) (G.val3 a) (G.mark x a) (G.mark y a) := by
  let w := fun a => qd d * G.mark x a + G.mark y a
  let H := fun a => atH (qd d) (G.val3 a)
  let B := fun a => atB (qd d) (G.val3 a)
  have z : ∀ a, G.s1 a = qd d * G.val3 a - w a := p.sone
  have hb (a) : G.s2 a = G.hops B a - G.hops w a := by
    unfold s2 hops
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun b _ => by unfold pair2 branch B atB;rw [z];ring
  have eq (f : ℝ → ℝ) (a) :
      nearPins f (qd d) (G.val3 a) (G.mark x a) (G.mark y a) =
      G.hops (fun z => f (G.val3 z)) a := by
    rw [p.hsum]; unfold nearPins;rw [show qd d + 1 = (d:ℝ) by unfold qd;ring]
  have nul (a) : w a * G.hops w a = 0 := by
    unfold hops;rw [mul_sum]
    apply sum_eq_zero
    intro b i
    by_cases k : G.side x = G.side a
    · have i1 : a ∉ G.N x := fun h => G.cross h k
      have i2 : a ∉ G.N y := fun h => G.cross h (p.same.symm.trans k)
      simp [w,mark,i1,i2]
    have bf : G.side x = G.side b := by
      have h := G.cross i; revert k h;cases G.side x <;> cases G.side a <;> cases G.side b <;> decide
    have i1 : b ∉ G.N x := fun h => G.cross h bf
    have i2 : b ∉ G.N y := fun h => G.cross h (p.same.symm.trans bf)
    simp [w,mark,i1,i2]
  have cv (a) :
      G.fiveMain a = score5 (qd d) (G.val3 a) (G.mark x a) (G.mark y a) +
      5*(G.hops H a*w a-H a*G.hops w a) := by
    unfold fiveMain score5
    dsimp only
    rw [eq,eq,hb,z]
    have e := nul a
    unfold w H B at *
    unfold atH at *
    linear_combination 5*e
  simp only [cv,sum_add_distrib,←mul_sum,sum_sub_distrib,G.fiveAdjoint H w,sub_self,mul_zero,add_zero]

theorem pin5 (cap : G.Cap d) :
    coeff 3 (G.loss d) ≤ cFive (qd d)+(70*(qd d)^2+10*qd d)*(1-G.overlap x y)+
       (10*(d:ℝ)-8)*G.loops := by
  have t := p.scoreSum (score5 (qd d)) (t5 (qd d)) (by unfold score5 fifthP nearPins atH atB;ring)
    (by unfold score5 fifthP nearPins atH atB t5 qd;ring)
  have b := depthFiveLower cap
  rw [p.mainSum,t] at b
  rw [G.treeTo5]
  apply le_trans (sub_le_sub_left (sub_le_iff_le_add.mpr b) _)
  exact le_of_eq (by unfold score5 fifthP nearPins atH atB t5 qd cFive;ring)
end Partial
