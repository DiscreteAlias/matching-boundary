module
public import RootBound
@[expose] public section
open Finset PowerSeries
open scoped Classical
namespace Boundary.Cubic
set_option maxHeartbeats 3000000
variable {m : ℕ}
abbrev Net (m : ℕ) := Fin m → List (Fin m)
def paths (L : Net m) : ℕ → List (Fin m) → Fin m → ℕ → ℕ
| 0,_,_,j => if j=0 then 1 else 0
| _+1,_,_,0 => 1
| t+1,s,v,j+1 =>
  ((List.range (j+1)).map fun i => paths L t s v i *
     (((L v).filter (fun w => !(s.contains w))).map fun w => paths L t (v::s) w (j-i)).sum).sum

def obs (L : Net m) (j : ℕ) :=
  ((List.finRange m).map fun v => paths L j [] v j).sum

def checkNet (L : Net m) (c : ℕ) := ∀ a, (L a).Nodup ∧ ∀ b ∈ L a,
    a ∈ L b ∧ decide (a.val < c) ≠ decide (b.val < c)
def graph (L : Net m) (c : ℕ) (h : checkNet L c) : Board (Fin m) where
  N v := (L v).toFinset
  side v := decide (v.val < c)
  sym := fun {a b} m => List.mem_toFinset.mpr (((h a).2 b (List.mem_toFinset.mp m)).1)
  cross := fun {a b} m => ((h a).2 b (List.mem_toFinset.mp m)).2
lemma deg_net {L : Net m} {c} (h : checkNet L c) (a) : (graph L c h).deg a = (L a).length :=
  List.toFinset_card_of_nodup (h a).1


lemma pathsCorrect {L : Net m} {c} (h : checkNet L c)
    (t j : ℕ) (l : j ≤ t) (s : List (Fin m)) (v : Fin m) (hv : v ∉ s) :
    (paths L t s v j : ℝ) = coeff j ((graph L c h).F s.toFinset v) := by
  induction t generalizing j s v with
  | zero =>
    rw [show j=0 by omega];simp [paths]
  | succ t ih =>
    cases j with
    | zero => simp [paths]
    | succ j =>
      have h1 : v ∉ s.toFinset := by simpa
      rw [Board.recF h1,paths,←List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum]
      refine sum_congr rfl fun i hi => ?_
      have q := mem_range.mp hi
      rw [Nat.cast_mul,ih i (by omega) s v hv,
        ← List.sum_toFinset _ ((h v).1.filter _),Nat.cast_sum]
      have eq : ((L v).filter fun w => !s.contains w).toFinset = (graph L c h).free s.toFinset v := by
        ext w;simp [Board.free,graph]
      rw [eq]
      congr 1
      apply sum_congr rfl
      intro w hw
      have ok : w ∉ v::s := by
        have hw' : w ∈ (graph L c h).N v ∧ w ∉ s := by simpa [Board.free] using hw
        simp only [List.mem_cons,not_or]
        exact ⟨((graph L c h).ne hw'.1).symm,hw'.2⟩
      rw [ih _ (by omega) _ _ ok,List.toFinset_cons]
      congr 2;ext u;simp

theorem obsCorrect {L : Net m} {c} (h : checkNet L c) (j) :
    (graph L c h).depthSum j = (obs L j:ℝ) := by
  rw [Board.depthSum,obs,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,Nat.cast_sum]
  exact sum_congr rfl fun v _ => (pathsCorrect h j j le_rfl [] v (by simp)).symm

theorem netSize {L : Net m} {c} (h : checkNet L c) :
    (graph L c h).size = (↑(((List.finRange m).map fun v => (L v).length).sum):ℝ)/2 := by
  rw [Board.size,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,Nat.cast_sum]
  simp_rw [deg_net]
