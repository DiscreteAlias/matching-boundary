module
public import Finite3
public import Digits
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Boundary.Cubic
open Board
set_option maxHeartbeats 2000000
variable {m c : ℕ} {L : Net m}

def covers (c : ℕ) (rows s : List (Fin m)) : Prop :=
  rows.Nodup ∧ (∀ v ∈ rows, v.val < c ∧ v ∉ s) ∧ ∀ v : Fin m, v.val < c → v ∈ rows ∨ v ∈ s

def transversal (L : Net m) : List (Fin m) → List (Fin m) → ℕ
| [],_ => 1
| v::t,s => (((L v).filter fun w => !(s.contains w)).map fun w =>
    transversal L t (v::w::s)).sum

lemma peel {v : Fin m} {t s} (cov : covers c (v::t) s) (h : checkNet L c) :
    covers c t (v::s) ∧ ∀ w ∈ L v, covers c t (v::w::s) := by
  obtain ⟨a,b,d⟩ := cov
  simp only [List.nodup_cons] at a
  have p := b v (by simp)
  have q : covers c t (v::s) := by
    refine ⟨a.2,fun i hi => ?_,fun i hi => ?_⟩
    · obtain ⟨l,u⟩ := b i (by simp [hi])
      exact ⟨l,by simp [u,show i≠v from fun e => a.1 (e ▸ hi)]⟩
    have w := d i hi
    simp only [List.mem_cons] at *;tauto
  refine ⟨q,fun w hw => ⟨q.1,fun i hi => ?_,fun i hi => ?_⟩⟩
  · obtain ⟨l,u⟩ := q.2.1 i hi
    have y := ((h v).2 w hw).2
    have e : i ≠ w := by rintro rfl; simp [l,p.1] at y
    exact ⟨l,by simp_all⟩
  have w := q.2.2 i hi
  simp only [List.mem_cons] at *;tauto

lemma tooLarge (h : checkNet L c) {rows s} (cov : covers c rows s) {k : ℕ} (q : rows.length < k) :
    (graph L c h).m s.toFinset k = 0 := by
  induction rows generalizing s k with
  | nil =>
    have eq : (graph L c h).sets s.toFinset k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro M hm
      obtain ⟨l,u⟩ := ((graph L c h).mem_sets).mp hm
      obtain ⟨e,he⟩ := card_pos.mp (show 0 < M.card by omega)
      obtain ⟨⟨a,b,hab,rfl⟩,free⟩ := u.1 e he
      have j := ((h a).2 b (List.mem_toFinset.mp hab)).2
      have t : ∀ x : Fin m, x.val < c → x ∈ s.toFinset := by
        intro x y;simpa using cov.2.2 x y
      by_cases i : a.val < c
      · exact free a (by simp) (t a i)
      have z : b.val < c := by by_contra y;simp [i,y] at j
      exact free b (by simp) (t b z)
    simp [Board.m,eq]
  | cons v t ih =>
    obtain ⟨a,b⟩ := peel cov h
    have e := (cov.2.1 v (by simp)).2
    simp only [List.length_cons] at q
    cases k with
    | zero => omega
    | succ k =>
      have drop := ih a (show t.length < k+1 by omega)
      simp only [List.toFinset_cons] at drop
      rw [del _ (show v ∉ s.toFinset by simpa)]
      trans (0:ℝ) + 0
      · refine congrArg₂ (·+·) ?_ ?_
        · exact Eq.trans (congrArg (fun S => (graph L c h).m S (k+1)) (by ext;simp)) drop
        apply sum_eq_zero
        intro w hw
        have j : w ∈ (graph L c h).N v ∧ w ∉ s := by simpa [Board.free] using hw
        have y : w ∈ L v := List.mem_toFinset.mp j.1
        exact Eq.trans (congrArg (fun S => (graph L c h).m S k) (by ext;simp)) (ih (b w y) (by omega))
      simp


theorem transversalCorrect (h : checkNet L c) {rows s} (cov : covers c rows s) :
    (graph L c h).m s.toFinset rows.length = (transversal L rows s:ℝ) := by
  induction rows generalizing s with
  | nil => simp [transversal]
  | cons v t ih =>
    obtain ⟨a,b⟩ := peel cov h
    have e := (cov.2.1 v (by simp)).2
    have drop := tooLarge h a (show t.length < t.length+1 by omega)
    simp only [List.toFinset_cons] at drop
    rw [List.length_cons,del _ (show v ∉ s.toFinset by simpa)]
    rw [transversal,←List.sum_toFinset _ ((h v).1.filter _),Nat.cast_sum]
    have y : ((L v).filter fun w => !s.contains w).toFinset = (graph L c h).free s.toFinset v := by
      ext w;simp [Board.free,graph]
    rw [y]
    conv_rhs => rw [← zero_add (∑ w ∈ (graph L c h).free s.toFinset v, ((transversal L t (v::w::s)):ℝ))]
    refine congrArg₂ (·+·) ?_ ?_
    · exact Eq.trans (congrArg (fun S => (graph L c h).m S (t.length+1)) (by ext;simp)) drop
    refine sum_congr rfl fun w hw => ?_
    have j : w ∈ (graph L c h).N v ∧ w ∉ s := by simpa [Board.free] using hw
    exact Eq.trans (congrArg (fun S => (graph L c h).m S t.length) (by ext;simp)) (ih (b w (List.mem_toFinset.mp j.1)))

lemma rowCount (h : checkNet L c) (rows : List (Fin m)) (z : covers c rows []) :
    (graph L c h).count rows.length = transversal L rows [] := by
  have u := transversalCorrect h z
  rw [List.toFinset_nil,Board.m] at u
  unfold Board.count;exact_mod_cast u
-- Explicit pairs
def g5 : Net 10 := fun i => match i.val with
  | 0 => [4, 5, 6]
  | 1 => [4, 5, 6]
  | 2 => [4, 5, 6]
  | 3 => [7, 8, 9]
  | 4 => [0, 1, 2]
  | 5 => [0, 1, 2]
  | 6 => [0, 1, 2]
  | 7 => [3]
  | 8 => [3]
  | 9 => [3]
  | _ => []
lemma g5OK : checkNet g5 4 := by unfold checkNet; decide +kernel
def g5B := graph g5 4 g5OK
lemma g5Size : g5B.size = 12 := by
  rw [g5B, netSize,show ((List.finRange 10).map fun i => (g5 i).length).sum=24 by decide +kernel]
  norm_num
lemma g5Deg : g5B.Cap 3 := by
  simp only [Board.Cap,g5B,deg_net]
  decide +kernel
lemma g5Count : g5B.count 5 = 0 := by
  have cv : covers 4 ([0, 1, 2, 3] : List (Fin 10)) [] := by unfold covers;decide +kernel
  have y := tooLarge g5OK cv (k:=5) (by decide)
  rw [Board.m,List.toFinset_nil] at y
  unfold Board.count g5B
  exact_mod_cast y
def r5 : Net 8 := fun i => match i.val with
  | 0 => [5, 6, 7]
  | 1 => [4, 6, 7]
  | 2 => [4, 5, 7]
  | 3 => [4, 5, 6]
  | 4 => [1, 2, 3]
  | 5 => [0, 2, 3]
  | 6 => [0, 1, 3]
  | 7 => [0, 1, 2]
  | _ => []
lemma r5OK : checkNet r5 4 := by unfold checkNet; decide +kernel
def r5B := graph r5 4 r5OK
lemma r5Size : r5B.size = 12 := by
  rw [r5B, netSize,show ((List.finRange 8).map fun i => (r5 i).length).sum=24 by decide +kernel]
  norm_num
lemma r5Deg : r5B.Full 3 := by
  simp only [Board.Full,r5B,deg_net]
  decide +kernel
lemma r5Count : r5B.count 5 = 0 := by
  have cv : covers 4 ([0, 1, 2, 3] : List (Fin 8)) [] := by unfold covers;decide +kernel
  have y := tooLarge r5OK cv (k:=5) (by decide)
  rw [Board.m,List.toFinset_nil] at y
  unfold Board.count r5B
  exact_mod_cast y
theorem witness5 : Fails 3 5 12 := by
  refine ⟨_,_,inferInstance,inferInstance,g5B,r5B,g5Deg,?_,r5Deg,?_,?_,?_⟩
  · refine ⟨7,?_⟩
    simp only [g5B,deg_net]
    decide +kernel
  · rw [g5Size];norm_num
  · rw [r5Size];norm_num
  rw [g5Count,r5Count]
def g6 : Net 14 := fun i => match i.val with
  | 0 => [6, 7, 8]
  | 1 => [6, 7, 8]
  | 2 => [6, 9, 10]
  | 3 => [7, 9, 10]
  | 4 => [8, 9, 10]
  | 5 => [11, 12, 13]
  | 6 => [0, 1, 2]
  | 7 => [0, 1, 3]
  | 8 => [0, 1, 4]
  | 9 => [2, 3, 4]
  | 10 => [2, 3, 4]
  | 11 => [5]
  | 12 => [5]
  | 13 => [5]
  | _ => []
lemma g6OK : checkNet g6 6 := by unfold checkNet; decide +kernel
def g6B := graph g6 6 g6OK
lemma g6Size : g6B.size = 18 := by
  rw [g6B, netSize,show ((List.finRange 14).map fun i => (g6 i).length).sum=36 by decide +kernel]
  norm_num
lemma g6Deg : g6B.Cap 3 := by
  simp only [Board.Cap,g6B,deg_net]
  decide +kernel
lemma g6Count : g6B.count 6 = 36 := by
  have cv : covers 6 ([0, 1, 2, 3, 4, 5] : List (Fin 14)) [] := by unfold covers;decide +kernel
  exact (rowCount g6OK _ cv).trans (by decide +kernel)
def r6 : Net 12 := fun i => match i.val with
  | 0 => [6, 7, 8]
  | 1 => [6, 7, 8]
  | 2 => [6, 7, 8]
  | 3 => [9, 10, 11]
  | 4 => [9, 10, 11]
  | 5 => [9, 10, 11]
  | 6 => [0, 1, 2]
  | 7 => [0, 1, 2]
  | 8 => [0, 1, 2]
  | 9 => [3, 4, 5]
  | 10 => [3, 4, 5]
  | 11 => [3, 4, 5]
  | _ => []
lemma r6OK : checkNet r6 6 := by unfold checkNet; decide +kernel
def r6B := graph r6 6 r6OK
lemma r6Size : r6B.size = 18 := by
  rw [r6B, netSize,show ((List.finRange 12).map fun i => (r6 i).length).sum=36 by decide +kernel]
  norm_num
lemma r6Deg : r6B.Full 3 := by
  simp only [Board.Full,r6B,deg_net]
  decide +kernel
lemma r6Count : r6B.count 6 = 36 := by
  have cv : covers 6 ([0, 1, 2, 3, 4, 5] : List (Fin 12)) [] := by unfold covers;decide +kernel
  exact (rowCount r6OK _ cv).trans (by decide +kernel)
theorem witness6 : Fails 3 6 18 := by
  refine ⟨_,_,inferInstance,inferInstance,g6B,r6B,g6Deg,?_,r6Deg,?_,?_,?_⟩
  · refine ⟨11,?_⟩
    simp only [g6B,deg_net]
    decide +kernel
  · rw [g6Size];norm_num
  · rw [r6Size];norm_num
  rw [g6Count,r6Count]
def g7 : Net 16 := fun i => match i.val with
  | 0 => [7, 8, 9]
  | 1 => [7, 8, 10]
  | 2 => [7, 11, 12]
  | 3 => [8, 11, 12]
  | 4 => [9, 10, 11]
  | 5 => [9, 10, 12]
  | 6 => [13, 14, 15]
  | 7 => [0, 1, 2]
  | 8 => [0, 1, 3]
  | 9 => [0, 4, 5]
  | 10 => [1, 4, 5]
  | 11 => [2, 3, 4]
  | 12 => [2, 3, 5]
  | 13 => [6]
  | 14 => [6]
  | 15 => [6]
  | _ => []
lemma g7OK : checkNet g7 7 := by unfold checkNet; decide +kernel
def g7B := graph g7 7 g7OK
lemma g7Size : g7B.size = 21 := by
  rw [g7B, netSize,show ((List.finRange 16).map fun i => (g7 i).length).sum=42 by decide +kernel]
  norm_num
lemma g7Deg : g7B.Cap 3 := by
  simp only [Board.Cap,g7B,deg_net]
  decide +kernel
lemma g7Count : g7B.count 7 = 51 := by
  have cv : covers 7 ([0, 1, 2, 3, 4, 5, 6] : List (Fin 16)) [] := by unfold covers;decide +kernel
  exact (rowCount g7OK _ cv).trans (by decide +kernel)
def r7 : Net 14 := fun i => match i.val with
  | 0 => [8, 9, 10]
  | 1 => [7, 9, 10]
  | 2 => [7, 8, 10]
  | 3 => [7, 8, 9]
  | 4 => [11, 12, 13]
  | 5 => [11, 12, 13]
  | 6 => [11, 12, 13]
  | 7 => [1, 2, 3]
  | 8 => [0, 2, 3]
  | 9 => [0, 1, 3]
  | 10 => [0, 1, 2]
  | 11 => [4, 5, 6]
  | 12 => [4, 5, 6]
  | 13 => [4, 5, 6]
  | _ => []
lemma r7OK : checkNet r7 7 := by unfold checkNet; decide +kernel
def r7B := graph r7 7 r7OK
lemma r7Size : r7B.size = 21 := by
  rw [r7B, netSize,show ((List.finRange 14).map fun i => (r7 i).length).sum=42 by decide +kernel]
  norm_num
lemma r7Deg : r7B.Full 3 := by
  simp only [Board.Full,r7B,deg_net]
  decide +kernel
lemma r7Count : r7B.count 7 = 54 := by
  have cv : covers 7 ([0, 1, 2, 3, 4, 5, 6] : List (Fin 14)) [] := by unfold covers;decide +kernel
  exact (rowCount r7OK _ cv).trans (by decide +kernel)
theorem witness7 : StrictPair 3 7 21 := by
  refine ⟨_,_,inferInstance,inferInstance,g7B,r7B,g7Deg,?_,r7Deg,?_,?_,?_⟩
  · refine ⟨13,?_⟩
    simp only [g7B,deg_net]
    decide +kernel
  · rw [g7Size];norm_num
  · rw [r7Size];norm_num
  rw [g7Count,r7Count];decide
theorem exceptions : 12 ≤ lastFailure 3 5 ∧ 18 ≤ lastFailure 3 6 ∧ 21 ≤ lastFailure 3 7 :=
  ⟨(maximum (by decide : 2 ≤ 3) (by decide : 1 ≤ 3)).2 _ witness5,
   (maximum (by decide : 2 ≤ 3) (by decide : 1 ≤ 4)).2 _ witness6,
   (maximum (by decide : 2 ≤ 3) (by decide : 1 ≤ 5)).2 _ witness7.fail⟩
theorem noEarlyClock (a : ℕ)
    (h : ∀ k ≥ a, lastFailure 3 k = 9*((k*(k-3)+24)/18)) : 8 ≤ a := by
  have q := exceptions.2.2
  by_contra! z
  rw [h 7 (by omega)] at q
  norm_num at q
