module
public import Shallow
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Infinite
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}

def NoSix (G : Board α) := ∀ ⦃a b c e f g⦄, b ∈ G.N a → c ∈ G.N b → e ∈ G.N c →
    f ∈ G.N e → g ∈ G.N f → a ∈ G.N g →
    a ≠ c → c ≠ f → f ≠ a → b ≠ e → e ≠ g → g ≠ b → False

theorem Full.noSixCost (r : R.Full d) (s : R.Sparse) (t : R.NoSix) :
    coeff 4 (R.loss d) = 0 := by
  rw [loss,map_sum]
  refine sum_eq_zero fun a _ => vanishes 4 (.inl (r a)) ?_
  intro b i
  rw [Fine]
  refine ⟨by rw [byOne _ _ i,r.lag0],fun c j l hl => ?_⟩
  obtain ⟨jc,jx⟩ := mem_sdiff.mp j
  rw [Fine]
  refine ⟨by rw [byTwo _ _ i jc,r.lag0],fun e k m hm => ?_⟩
  obtain ⟨ke,kx⟩ := mem_sdiff.mp k
  have ca : c ≠ a := by simpa using jx
  have eb : e ≠ b := fun h => kx (by simp [h])
  have ea := s i jc ca ke eb
  rw [Fine]
  refine ⟨by rw [thirds i j k,r.lag0,shut,ite_eq_right (fun h => ea (R.sym h)),add_zero],
    fun f w n hn => ?_⟩
  obtain ⟨wf,wx⟩ := mem_sdiff.mp w
  have fc : f ≠ c := fun h => wx (by simp [h])
  have fa : f ≠ a := fun h => wx (by simp [h])
  have fb := s jc ke eb wf fc
  rw [Fine]
  refine ⟨by rw [fourths i j k w,r.lag0,shut,ite_eq_right (fun h => fb (R.sym h)),add_zero],
    fun g z o ho => ?_⟩
  obtain ⟨zg,zx⟩ := mem_sdiff.mp z
  have ge : g ≠ e := fun h => zx (by simp [h])
  have gb : g ≠ b := fun h => zx (by simp [h])
  have gc := s ke wf fc zg ge
  have ga : a ∉ R.N g := fun h => t i jc ke wf zg h ca.symm fc.symm fa eb.symm ge.symm gb
  have bg : b ∉ R.N g := by
    have he := R.cross jc;have hx := R.cross ke;have hy := R.cross wf;have hz := R.cross zg
    intro i;have := R.cross i
    revert he hx hy hz this
    cases R.side b <;> cases R.side c <;> cases R.side e <;> cases R.side f <;> cases R.side g <;> decide
  have cg : c ∉ R.N g := fun h => gc (R.sym h)
  have eg := apart wf zg
  have fg := R.sym zg
  have cut : R.N g ∩ {f,e,c,b,a} = {f} := by ext; simp; grind
  rw [Fine]
  exact ⟨by rw [miss_eq,r.lag0,cut,card_singleton];norm_num,fun _ _ _ _ => by omega⟩

namespace Cage
variable {p : ℕ} [Fact p.Prime]
abbrev Pt (p : ℕ) := Bool × ZMod p × ZMod p × ZMod p
def hop (i : ZMod p) (a : Pt p) : Pt p :=
  let x := i-a.2.1
  (!a.1,x,a.2.1*x-a.2.2.1, (if a.1 then a.2.1^2*x else a.2.1*x^2)-a.2.2.2)
lemma inv (i : ZMod p) (a : Pt p) : hop i (hop i a) = a := by
  rcases a with ⟨b,x,y,z⟩
  cases b <;> simp [hop,mul_comm]
def board (I : Fin d ↪ ZMod p) : Board (Pt p) where
  N a := univ.image fun i => hop (I i) a
  side := Prod.fst
  sym := by
    intro a b h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i,mem_univ _,inv ..⟩
  cross := by
    intro a b h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simp [hop]

variable {I : Fin d ↪ ZMod p} {a b c e f g : Pt p}
def Xc (a : Pt p) := a.2.1
def Yc (a : Pt p) := a.2.2.1
def Zc (a : Pt p) := a.2.2.2
lemma rel (h : b ∈ (board I).N a) :
    b.1 = !a.1 ∧ Yc a + Yc b = Xc a * Xc b ∧
    Zc a + Zc b = if a.1 then Xc a^2*Xc b else Xc a*Xc b^2 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  simp [Xc,Yc,Zc,hop]
lemma uniq (i : b ∈ (board I).N a) (j : c ∈ (board I).N a)
    (ne : b ≠ c) : Xc b ≠ Xc c := by
  obtain ⟨s,_,rfl⟩ := mem_image.mp i
  obtain ⟨t,_,rfl⟩ := mem_image.mp j
  intro e
  exact ne (congrArg (fun r => hop r a) (sub_left_inj.mp e))
theorem full (I : Fin d ↪ ZMod p) : (board I).Full d := by
  intro a
  change (univ.image _).card = _
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro i j e
  exact I.injective (sub_left_inj.mp (congrArg (fun r : Pt p => r.2.1) e))
theorem sparse (I : Fin d ↪ ZMod p) : (board I).Sparse := by
  intro a b c e i j u k v w
  apply mul_ne_zero (sub_ne_zero.mpr (uniq j ((board I).sym i) u))
    (sub_ne_zero.mpr (uniq k ((board I).sym j) v))
  linear_combination -(rel k).2.1 + (rel j).2.1 + (rel w).2.1 - (rel i).2.1

lemma oriented (i : b ∈ (board I).N a) (j : c ∈ (board I).N b)
    (k : e ∈ (board I).N c) (l : f ∈ (board I).N e)
    (m : g ∈ (board I).N f) (n : a ∈ (board I).N g)
    (ac : a ≠ c) (cf : c ≠ f) (_fa : f ≠ a) (be : b ≠ e) (left : a.1 = true) : False := by
  have ce := (rel j).1; rw [(rel i).1,left] at ce
  have fe := (rel l).1; rw [(rel k).1,ce] at fe
  have u := (rel i).2.2; have v := (rel ((board I).sym j)).2.2
  have w := (rel k).2.2; have x := (rel ((board I).sym l)).2.2
  have y := (rel m).2.2; have z := (rel ((board I).sym n)).2.2
  simp [left,ce,fe] at u v w x y z
  -- annihilate the second and third point terms
  have lin : Xc a*(Xc b-Xc g)+Xc c*(Xc e-Xc b)+Xc f*(Xc g-Xc e) = 0 := by
    linear_combination -(rel i).2.1 + (rel j).2.1 - (rel k).2.1 + (rel l).2.1 -
      (rel m).2.1 + (rel n).2.1
  have quad : Xc a^2*(Xc b-Xc g)+Xc c^2*(Xc e-Xc b)+Xc f^2*(Xc g-Xc e) = 0 := by
    linear_combination -u+v-w+x-y+z
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (uniq ((board I).sym i) j ac))
    (sub_ne_zero.mpr (uniq ((board I).sym k) l cf))) (sub_ne_zero.mpr (uniq ((board I).sym j) k be))
  linear_combination quad - (Xc a + Xc f)*lin

theorem noSix (I : Fin d ↪ ZMod p) : (board I).NoSix := by
  intro a b c e f g i j k l m n ac cf fa be eg gb
  cases h : a.1
  · exact oriented j k l m n i be eg gb cf (by simp [(rel i).1,h])
  exact oriented i j k l m n ac cf fa be h

lemma edges (I : Fin d ↪ ZMod p) : (board I).size = ↑(d*p^3) := by
  have h : ∀ a, (board I).deg a = d := full I
  simp [size,h,Pt,Fintype.card_prod,ZMod.card];ring
end Cage

