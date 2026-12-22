module
public import Cages
public import PinEval
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}

structure Shift (G : Board α) (z u y v : α) : Prop where
  zu : u ∈ G.N z
  uy : y ∈ G.N u
  yv : v ∈ G.N y
  zy : y ≠ z
  uv : v ≠ u
  sq : G.Sparse
  sx : G.NoSix

def rewire (G : Board α) (z u y v : α) : Option α → Finset (Option α)
  | none => {some u}
  | some a =>
    if a=u then insert none (((G.N a).erase z).image some)
    else if a=y then ((G.N a).erase v).image some
    else if a=z then insert (some v) (((G.N a).erase u).image some)
    else if a=v then insert (some z) (((G.N a).erase y).image some)
    else (G.N a).image some

namespace Shift
variable {z u y v : α} (s : G.Shift z u y v)
include s
lemma neq : z ≠ u ∧ u ≠ y ∧ y ≠ v ∧ z ≠ v ∧ v ∉ G.N z ∧ z ∉ G.N v ∧
    G.side z = G.side y := by
  have h := G.cross s.zu
  have k := G.cross s.uy
  have l := G.cross s.yv
  have a : G.side z = G.side y := by
    revert h k;cases G.side z <;> cases G.side u <;> cases G.side y <;> decide
  have e := s.sq s.zu s.uy s.zy s.yv s.uv
  exact ⟨G.ne s.zu,G.ne s.uy,G.ne s.yv,fun b => l (a.symm.trans (congrArg G.side b)),
    e,fun i => e (G.sym i),a⟩

lemma old {a b : α} : some b ∈ G.rewire z u y v (some a) ↔
    (b ∈ G.N a ∧ ¬(a=z ∧ b=u) ∧ ¬(a=u ∧ b=z) ∧ ¬(a=y ∧ b=v) ∧ ¬(a=v ∧ b=y))
    ∨ (a=z ∧ b=v) ∨ (a=v ∧ b=z) := by
  obtain ⟨a1,a2,a3,a4,_⟩ := s.neq
  have a5 := s.zy;have a6 := s.uv
  simp only [rewire]
  split_ifs <;> simp <;> grind

lemma fresh {a : α} : none ∈ G.rewire z u y v (some a) ↔ a=u := by
  simp only [rewire]; split_ifs <;> simp_all

def graph : Board (Option α) where
  N := G.rewire z u y v
  side a := G.side (a.getD y)
  sym := by
    rintro (_|a) (_|b) w
    · exact w
    · rw [s.fresh];simpa [rewire] using w
    · simpa [rewire] using (s.fresh.mp w)
    rw [s.old] at w ⊢
    rcases w with ⟨i,j⟩|h|h
    · have := G.sym i;grind only
    all_goals grind only
  cross := by
    rintro (_|a) (_|b) w
    · simp [rewire] at w
    · simp [rewire] at w;subst b;exact (G.cross s.uy).symm
    · rw [s.fresh] at w;subst a;exact G.cross s.uy
    rw [s.old] at w
    have t := s.neq.2.2.2.2.2.2
    rcases w with ⟨i,j⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact G.cross i
    · exact fun h => G.cross s.yv (t.symm.trans h)
    exact fun h => G.cross s.yv (t.symm.trans h.symm)

lemma detour {b c : α} (i : some b ∈ s.graph.N (some z))
    (j : some c ∈ s.graph.N (some b)) (k : some v ∈ s.graph.N (some c))
    (h : c ≠ z) (t : b ≠ v) : False := by
  have vb := s.graph.ne j
  have zb := s.graph.ne i
  have cv := s.graph.ne k
  have bz : z ≠ b := fun e => zb (congrArg some e)
  have vc : c ≠ v := fun e => cv (congrArg some e)
  change some b ∈ G.rewire _ _ _ _ (some z) at i
  change some c ∈ G.rewire _ _ _ _ (some b) at j
  change some v ∈ G.rewire _ _ _ _ (some c) at k
  rw [s.old] at i j k
  have a := s.neq.2.2.2.1
  have i1 : b ∈ G.N z := by grind only
  have i2 : c ∈ G.N b := by grind only
  have i3 : v ∈ G.N c := by grind only
  have bu : b ≠ u := by grind only
  have cy : c ≠ y := by grind only
  exact s.sx i1 i2 i3 (G.sym s.yv) (G.sym s.uy) (G.sym s.zu)
    h.symm cy s.zy t s.uv bu.symm

lemma squarefree : s.graph.Sparse := by
  intro a b c e i j ca k eb l
  have no {a b e : Option α} (x : b ∈ s.graph.N a) (hy : e ∈ s.graph.N a) (w : e ≠ b) :
      ∃ t, a = some t := by
    cases a with
    | none =>
      change b ∈ G.rewire z u y v none at x
      change e ∈ G.rewire z u y v none at hy
      simp [rewire] at x hy;exact (w (hy.trans x.symm)).elim
    | some a => exact ⟨a,rfl⟩
  obtain ⟨a,rfl⟩ := no i l eb
  obtain ⟨b,rfl⟩ := no (s.graph.sym i) j ca
  obtain ⟨c,rfl⟩ := no (s.graph.sym j) k eb
  obtain ⟨e,rfl⟩ := no (s.graph.sym l) (s.graph.sym k) ca
  have keep {a b c e : α} (i : some b ∈ s.graph.N (some a)) (j : some c ∈ s.graph.N (some b))
      (k : some e ∈ s.graph.N (some c)) (l : some e ∈ s.graph.N (some a))
      (ca : some c ≠ some a) (eb : some e ≠ some b) : e ∈ G.N a := by
    rcases s.old.mp l with m | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact m.1
    · exact (s.detour i j k (fun h => ca (congrArg some h)) (fun h => eb (congrArg some h.symm))).elim
    exact (s.detour (s.graph.sym k) (s.graph.sym j) (s.graph.sym i)
      (fun h => eb (congrArg some h.symm)) (fun h => ca (congrArg some h))).elim
  have l' := s.graph.sym l
  exact s.sq (keep j k l' (s.graph.sym i) eb ca.symm |> G.sym)
    (keep k l' i (s.graph.sym j) ca.symm eb.symm |> G.sym)
    (fun h => ca (congrArg some h))
    (keep l' i j (s.graph.sym k) eb.symm ca |> G.sym) (fun h => eb (congrArg some h))
    (keep i j k l ca eb)

theorem facts (r : G.Full d) (hd : 2 ≤ d) :
    s.graph.Cap d ∧ s.graph.Partial d none (some y) ∧
    s.graph.overlap none (some y) = 1 ∧ s.graph.size = G.size := by
  obtain ⟨zu,uy,yv,zv,no,on,side⟩ := s.neq
  have uv := s.uv
  have zy := s.zy
  have inj : Function.Injective (@some α) := fun _ _ e => Option.some.inj e
  have nv : some v ∉ ((G.N z).erase u).image some := by simp [no]
  have nz : some z ∉ ((G.N v).erase y).image some := by simp [on]
  have deg' (a : α) : s.graph.deg (some a) = if a=y then d-1 else d := by
    have w : ∀ a, (G.N a).card = d := r
    change (G.rewire z u y v (some a)).card = _
    simp only [rewire]
    split_ifs with b c e h
    · subst a;contradiction
    · subst a;rw [card_insert_of_notMem (by simp),card_image_of_injective _ inj,
        card_erase_of_mem (G.sym s.zu),w];omega
    · subst a;rw [card_image_of_injective _ inj,card_erase_of_mem s.yv,w]
    · subst a;rw [card_insert_of_notMem nv,card_image_of_injective _ inj,
        card_erase_of_mem s.zu,w];omega
    · subst a;rw [card_insert_of_notMem nz,card_image_of_injective _ inj,
        card_erase_of_mem (G.sym s.yv),w];omega
    · rw [card_image_of_injective _ inj,w]
  have n : s.graph.deg none = 1 := card_singleton _
  have o : some u ∈ s.graph.N (some y) := s.old.mpr (Or.inl ⟨G.sym s.uy,by grind⟩)
  refine ⟨?_,⟨by simp,rfl,n,by rw [deg'];simp;omega,?_⟩,?_,?_⟩
  · rintro (_|w)
    · rw [n];omega
    rw [deg'];split <;> omega
  · rintro (_|w) j h
    · contradiction
    exact Or.inr (by rw [deg',ite_eq_right (fun e => h (congrArg some e))])
  · have hh : s.graph.N none = {some u} := rfl
    rw [overlap,hh]
    simp only [Nat.cast_eq_one];exact card_eq_one.mpr ⟨some u,by ext; simp only [mem_inter,mem_singleton];grind⟩
  have e (a : α) : (s.graph.deg (some a):ℝ) = (G.deg a:ℝ) - if a=y then 1 else 0 := by
    rw [r a,deg'];split <;>simp [Nat.cast_sub (by omega : 1 ≤ d)]
  rw [size,size,Fintype.sum_option,n]
  simp only [e,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,Nat.cast_one];ring
end Shift
