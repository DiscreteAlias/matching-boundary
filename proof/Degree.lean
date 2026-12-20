module
public import Graph

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Boundary.Board
variable {α : Type} [Fintype α] {G : Board α} {d : ℕ}

omit [Fintype α] in
theorem Cap.lag_nonneg (cap : G.Cap d) (v : α) : 0 ≤ G.lag d v := by
  unfold lag; exact sub_nonneg.mpr (by exact_mod_cast cap v)
omit [Fintype α] in
theorem Cap.one (_cap : G.Cap d) (v : α) (lo : 0 < G.deg v) (hi : G.deg v < d) :
    (d:ℝ)-1 ≤ G.deg v * G.lag d v := by
  have ha : (1:ℝ) ≤ G.deg v := by exact_mod_cast lo
  have hb : (G.deg v:ℝ)+1 ≤ d := by exact_mod_cast hi
  unfold lag
  nlinarith

omit [Fintype α] in
theorem Full.cap (r : G.Full d) : G.Cap d := fun v => (r v).le
theorem Full.noLag (r : G.Full d) : G.V d = 0 := by
  have h : ∀ v, G.deg v = d := r
  simp [V,lag,h]

def half (G : Board α) (b : Bool) : Finset α := univ.filter (fun v => G.side v = b)
theorem half_count (G : Board α) (b : Bool) :
    ∑ a ∈ G.half b, (G.deg a : ℝ) = G.size := by
  have h : ∑ a, ∑ _ ∈ G.N a, (if G.side a = b then (1:ℝ) else 0) =
     ∑ a, ∑ _ ∈ G.N a, (if G.side a = b then (0:ℝ) else 1) := by
    rw [G.flip (fun a _ => if G.side a = b then (1:ℝ) else 0)]
    refine sum_congr rfl fun w _ => sum_congr rfl fun v hv => ?_
    have t := G.cross hv
    cases e : G.side v <;> cases f : G.side w <;> cases b <;> simp_all
  simp only [sum_const,nsmul_eq_mul,mul_ite,mul_one,mul_zero] at h
  rw [half,sum_filter,size,eq_div_iff (by norm_num)]
  rw [mul_two]
  unfold deg
  conv_lhs => rhs; rw [h]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

theorem gap {β : Type} [Fintype β] {R : Board β} (r : R.Full d)
    (cap : G.Cap d) (eq : G.size = R.size)
    (bad : ∃ v, 0 < G.deg v ∧ G.deg v < d) :
    2*((d:ℝ)-1) ≤ G.V d := by
  obtain ⟨v,hv,lt⟩ := bad
  let T := (G.half (G.side v)).erase v
  have ex : ∃ w ∈ T, 0 < G.deg w ∧ G.deg w < d := by
    by_contra hn
    let U := T.filter (fun a => 0 < G.deg a)
    have hb : ∑ a ∈ T, (G.deg a:ℝ) = U.card * (d:ℝ) := by
      have u : ∑ a ∈ T, (G.deg a:ℝ) = ∑ _a ∈ U, (d:ℝ) := by
        rw [show U = T.filter (fun a => 0 < G.deg a) from rfl,sum_filter]
        refine sum_congr rfl fun w hw => ?_
        split
        · rename_i h
          have t := cap w
          have s : ¬G.deg w < d := fun l => hn ⟨w,hw,h,l⟩
          exact_mod_cast (le_antisymm t (le_of_not_gt s))
        · rename_i h
          simp [Nat.eq_zero_of_not_pos h]
      simpa using u
    have x := G.half_count (G.side v)
    rw [← add_sum_erase _ _ (show v ∈ G.half (G.side v) by simp [half]),hb,eq,
      ← R.half_count true] at x
    have hr : ∀ i, R.deg i = d := r
    simp only [hr,sum_const,nsmul_eq_mul] at x
    have m : G.deg v + U.card*d = (R.half true).card*d := by exact_mod_cast x
    have c : U.card < (R.half true).card := by
      by_contra! hi
      have := Nat.mul_le_mul_right d hi
      omega
    have := Nat.mul_le_mul_right d (show U.card + 1 ≤ _ from c)
    change (U.card + 1)*d ≤ _ at this
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
  obtain ⟨w,hw,ha,hb⟩ := ex
  have ne := (mem_erase.mp hw).1
  have h := sum_le_sum_of_subset_of_nonneg
    (f:= fun i => (G.deg i:ℝ)*G.lag d i) (subset_univ ({w,v}:Finset α))
    (fun i _ _ => mul_nonneg (by positivity) (cap.lag_nonneg i))
  rw [sum_pair ne] at h
  unfold V
  linarith only [h, cap.one v hv lt, cap.one w ha hb]
