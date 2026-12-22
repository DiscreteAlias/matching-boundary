module
public import Closed
public import LocalCost
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary.Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}
set_option maxHeartbeats 1500000

def BlockAt (G : Board α) (a b : α) := (∀ c ∈ G.N b, G.N c = G.N a) ∧
  (∀ e ∈ G.N a, G.N e = G.N b)
/-- Both orientations are counted. -/
def exceptions (G : Board α) : ℕ := ∑ a, ((G.N a).filter fun b => ¬G.BlockAt a b).card
def misses (G : Board α) (a b : α) :=
  ∑ c ∈ G.free {a} b, ∑ e ∈ G.free {b,a} c, (1-G.shut a e)
omit [Fintype α] in
lemma miss_nn (G : Board α) (a b) : 0 ≤ G.misses a b := by
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  unfold shut;split <;>norm_num
omit [Fintype β] in
lemma Full.complete_at (r : R.Full d) {a b} (h : b ∈ R.N a) (s : R.misses a b < 1) :
    R.BlockAt a b := by
  have first : ∀ c ∈ R.N b, R.N c = R.N a := by
    intro c j
    apply eq_of_subset_of_card_le _ (le_of_eq (show R.deg a = R.deg c by rw [r,r]))
    intro e k
    by_cases ca : c=a
    · rwa [←ca]
    by_cases eb : e=b
    · rwa [eb]
    have jc : c ∈ R.free {a} b := mem_sdiff.mpr ⟨j,by simpa⟩
    have ke : e ∈ R.free {b,a} c := by
      rw [trim h j];exact mem_sdiff.mpr ⟨k,by simpa⟩
    by_contra u
    have nn (x) : 0 ≤ 1-R.shut a x := by unfold shut;split <;>norm_num
    have z : 1-R.shut a e ≤ R.misses a b :=
      (single_le_sum (f:=fun x => 1-R.shut a x) (fun x _ => nn x) ke).trans
        (single_le_sum (f:=fun y => ∑ x ∈ R.free {b,a} y, (1-R.shut a x))
          (fun _ _ => sum_nonneg fun _ _ => nn _) jc)
    rw [shut,ite_eq_right (fun i => u (R.sym i))] at z
    linarith
  refine ⟨first,fun e i => Eq.symm ?_⟩
  apply eq_of_subset_of_card_le _ (le_of_eq (show R.deg e = R.deg b by rw [r,r]))
  intro c j
  exact R.sym (by rw [first c j];exact i)

lemma Full.missTotal (r : R.Full d) :
    (∑ a, ∑ b ∈ R.N a, R.misses a b) + R.loops = 2*R.size*((d:ℝ)-1)^2 := by
  unfold misses loops trips
  simp only [←sum_add_distrib,sub_add_cancel]
  rw [size,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [deg,←nsmul_eq_mul,←sum_const]
  refine sum_congr rfl fun b i => ?_
  have x := r.free_one (show (R.N b ∩ {a}).card = 1 by rw [sing i,card_singleton])
  have p : (∑ _ ∈ R.free {a} b, ((d:ℝ)-1)) = ((d:ℝ)-1)^2 := by simp [x,pow_two];ring
  rw [←p]
  refine sum_congr rfl fun c j => ?_
  simp [r.free_one (show (R.N c ∩ {b,a}).card = 1 by rw [two i (mem_sdiff.mp j).1,card_singleton])]

theorem Full.faults (r : R.Full d) :
    (R.exceptions:ℝ) + R.loops ≤ 2*R.size*((d:ℝ)-1)^2 := by
  rw [←r.missTotal,exceptions,Nat.cast_sum]
  apply add_le_add_left
  refine sum_le_sum fun a _ => ?_
  rw [←sum_boole]
  refine sum_le_sum fun b i => ?_
  split
  · rename_i n;exact le_of_not_gt fun h => n (r.complete_at i h)
  exact R.miss_nn a b

lemma Full.maximal (r : R.Full d) (hd : 2 ≤ d) (o : R.Dense) :
    R.loops = 2*R.size*((d:ℝ)-1)^2 := by
  apply le_antisymm
  · exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans r.faults
  rw [←r.second];exact r.closedBound hd o
