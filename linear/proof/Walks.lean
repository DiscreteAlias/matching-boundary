module
public import First
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary.Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}
set_option maxHeartbeats 1500000

def shut (G : Board α) (a e : α) : ℝ := if a ∈ G.N e then 1 else 0
def trips (G : Board α) (f : α → α → α → α → ℝ) :=
  ∑ a, ∑ b ∈ G.N a, ∑ c ∈ G.free {a} b, ∑ e ∈ G.free {b,a} c, f a b c e
/-- Directed squares. Eight traversals for each unlabelled four-cycle. -/
def loops (G : Board α) := G.trips (fun a _ _ e => G.shut a e)
omit [Fintype α] in
lemma trim {a b c} (i : b ∈ G.N a) (j : c ∈ G.N b) : G.free {b,a} c = G.free {b} c := by
  ext e
  have h := apart i j
  simp only [free,mem_sdiff,mem_insert,mem_singleton];grind
omit [Fintype α] in
lemma thirds {a b c e} (_i : b ∈ G.N a) (j : c ∈ G.free {a} b)
    (k : e ∈ G.free {b,a} c) (d : ℕ) :
    G.miss d {c,b,a} e = G.lag d e + G.shut a e := by
  have y := mem_sdiff.mp j
  have z := mem_sdiff.mp k
  have w := apart y.1 z.1
  have o := G.sym z.1
  have ca : c ≠ a := by simpa using y.2
  rw [miss_eq,shut]
  split
  · rename_i x
    rw [show G.N e ∩ {c,b,a} = {c,a} by ext; simp; grind,card_pair ca]
    push_cast;ring
  rename_i x
  rw [show G.N e ∩ {c,b,a} = {c} by ext; simp; grind,card_singleton];push_cast;ring
omit [Fintype α] in
lemma fourths {a b c e f} (i : b ∈ G.N a) (j : c ∈ G.free {a} b)
    (k : e ∈ G.free {b,a} c) (l : f ∈ G.free {c,b,a} e) (d : ℕ) :
    G.miss d {e,c,b,a} f = G.lag d f + G.shut b f := by
  have y := mem_sdiff.mp j
  have z := mem_sdiff.mp k
  have u := mem_sdiff.mp l
  have w : a ∉ G.N f := by
    intro q
    have h1 := G.cross i
    have h2 := G.cross y.1
    have h3 := G.cross z.1
    have h4 := G.cross u.1
    have h5 := G.cross q
    have pair {x y z : Bool} (l : x ≠ y) (r : y ≠ z) : x = z := by cases x <;> cases y <;> cases z <;> simp_all
    exact h5 ((pair h3 h4).symm.trans (pair h1 h2).symm)
  have eq : G.N f ∩ {e,c,b,a} = G.N f ∩ {e,c,b} := by ext; simp;grind
  have j' : e ∈ G.free {b} c := by rw [←trim i y.1]; exact k
  have k' : f ∈ G.free {c,b} e := mem_sdiff.mpr ⟨u.1,fun h => u.2 (by simp at *;grind)⟩
  rw [←thirds y.1 j' k' d,miss_eq,miss_eq,eq]

lemma trips_flip (G : Board α) (F : α → α → α → α → α → ℝ) :
    (G.trips fun a b c e => ∑ f ∈ G.free {c,b,a} e, F a b c e f) =
    (G.trips fun b c e f => ∑ a ∈ (G.N b \ {c,f}), F a b c e f) := by
  unfold trips
  rw [G.flip (fun a b => ∑ c ∈ G.free {a} b, ∑ e ∈ G.free {b,a} c,
    ∑ f ∈ G.free {c,b,a} e, F a b c e f)]
  refine sum_congr rfl fun b _ => ?_
  have red (a) (i : a ∈ G.N b) :
      (∑ c ∈ G.free {a} b, ∑ e ∈ G.free {b,a} c, ∑ f ∈ G.free {c,b,a} e, F a b c e f) =
      ∑ c ∈ G.N b, ∑ e ∈ G.free {b} c, ∑ f ∈ G.free {c,b} e, if a=c ∨ a=f then 0 else F a b c e f := by
    rw [free,sdiff_eq_filter,sum_filter]
    refine sum_congr rfl fun c j => ?_
    rw [trim (G.sym i) j]
    by_cases ca : a=c
    · simp [ca]
    rw [ite_eq_left (by simpa using Ne.symm ca : c ∉ ({a}:Finset α))]
    refine sum_congr rfl fun e k => ?_
    have g : G.free {c,b,a} e = (G.free {c,b} e).filter (fun f => f ≠ a) := by
      ext; simp [free];tauto
    rw [g,sum_filter]
    refine sum_congr rfl fun f l => ?_
    simp [ca,eq_comm]
  rw [sum_congr rfl red,sum_comm]
  refine sum_congr rfl fun c j => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e k => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f l => ?_
  dsimp only
  rw [sdiff_eq_filter,sum_filter]
  simp
  exact sum_congr rfl fun _ _ => by split <;> split <;> grind

lemma loops_nn (G : Board α) : 0 ≤ G.loops := by
  unfold loops trips
  repeat' apply sum_nonneg; intros
  simp [shut]; split <;> norm_num

lemma loops_le (cap : G.Cap d) (hd : 2 ≤ d) : G.loops ≤ coeff 2 (G.loss d) := by
  unfold loops trips loss
  rw [map_sum]
  refine sum_le_sum fun a _ => ?_
  have p : Pos (∑ b ∈ G.N a, G.D d {a} b) := Dom.sumP fun _ h => cap.Dpos hd (single_link h)
  have e := unit_scale ((qp hd).mulP (cap.bounds ∅ a).1) (by simp) p 2
  have q := ((qp hd).mulP (cap.bounds ∅ a).1).mulP
    ((posC (cap.lag_nonneg a)).mulP ((bp hd).mulP (show Pos (G.A ∅ a) from Dom.sumP fun _ _ => (cap.bounds _ _).1)))
  rw [short,mul_add,map_add]
  apply le_trans _ (le_add_of_nonneg_left (q.nn _))
  apply le_trans _ e
  rw [map_sum]
  refine sum_le_sum fun b i => le_trans ?_ (descend hd cap (single_link i) 1)
  refine sum_le_sum fun c j => le_trans ?_ (descend hd cap (next_link j) 0)
  refine sum_le_sum fun e k => ?_
  rw [coeff_zero_eq_constantCoeff_apply,dc,thirds i j k]
  exact le_add_of_nonneg_left (cap.lag_nonneg e)
lemma Sparse.zero (o : G.Sparse) : G.loops = 0 := by
  unfold loops trips
  refine sum_eq_zero fun a _ => sum_eq_zero fun b i => sum_eq_zero fun c j => sum_eq_zero fun e k => ?_
  exact ite_eq_right fun t => o i (mem_sdiff.mp j).1 (by simpa using (mem_sdiff.mp j).2)
    (mem_sdiff.mp k).1 (fun v => (mem_sdiff.mp k).2 (by simp [v])) (G.sym t)
