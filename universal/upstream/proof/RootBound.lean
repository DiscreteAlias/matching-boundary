module
public import Local
@[expose] public section
noncomputable section
open Finset PowerSeries
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 2000000
variable {α : Type} [Fintype α] {G : Board α}

lemma recF {s : Finset α} {v : α} (h : v ∉ s) (j : ℕ) :
    coeff (j+1) (G.F s v) =
    ∑ i ∈ range (j+1), coeff i (G.F s v) *
      ∑ w ∈ G.free s v, coeff (j-i) (G.F (insert v s) w) := by
  conv_lhs => rw [G.fstep h,map_add,coeff_succ_X_mul,Boundary.conv]
  simp [coeff_one,A,map_sum]

def botMoment (j a b : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | t+1 => ∑ i : Fin (t+1), botMoment i.val a b * ((3-b) * botMoment (t-i.val) b (a+1))
termination_by j
decreasing_by all_goals omega

lemma botSix : botMoment 6 0 0 = 20691 := by
  decide +kernel

def used (G : Board α) (s : Finset α) (b : Bool) := (s.filter fun u => G.side u = b).card
lemma Full.floor (g : G.Full 3) (j a b : ℕ) {s : Finset α} {v} (hv : v ∉ s)
    (l : G.used s (G.side v) ≤ a) (r : G.used s (!G.side v) ≤ b) :
    (botMoment j a b:ℝ) ≤ coeff j (G.F s v) := by
  induction j using Nat.strong_induction_on generalizing s a b v with
  | ind j ih =>
    cases j with
    | zero => simp [botMoment]
    | succ t =>
      have low : 3-b ≤ (G.free s v).card := by
        have u : G.N v ∩ s ⊆ s.filter (fun w => G.side w = !G.side v) := by
          intro w e
          obtain ⟨m,n⟩ := mem_inter.mp e
          have q := G.cross m
          exact mem_filter.mpr ⟨n,by cases p : G.side v <;> cases o : G.side w <;> simp [p,o] at q ⊢⟩
        have x := (card_le_card u).trans r
        have y := G.free_eq s v
        have d : G.deg v = 3 := g v
        omega
      rw [recF hv,botMoment,← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
      refine sum_le_sum fun i _ => ?_
      rw [Nat.cast_mul,Nat.cast_mul]
      apply mul_le_mul (ih i.val i.isLt a b hv l r) _ (by positivity)
        ((g.cap.bounds s v).1.nn _)
      apply le_trans (b:=(∑ _ ∈ G.free s v, (botMoment (t-i.val) b (a+1):ℝ)))
      · rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr low) (by positivity)
      refine sum_le_sum fun w hw => ?_
      obtain ⟨m,n⟩ := mem_sdiff.mp hw
      have diff := G.cross m
      have q : G.side w = !G.side v := by cases e : G.side v <;> cases f : G.side w <;> simp [e,f] at diff ⊢
      apply ih (t-i.val) (by omega) b (a+1) (by simp [(G.ne m).symm,n])
      · unfold used at *
        simpa [filter_insert,diff,q] using r
      · unfold used at *
        rw [q,Bool.not_not,filter_insert,ite_eq_left rfl,card_insert_of_notMem (by simp [hv])]
        omega

lemma Full.six_upper (g : G.Full 3) : coeff 4 (G.loss 3) ≤ 2088*G.size := by
  have l : (∑ v, (6897:ℝ)*G.deg v) ≤ G.depthSum 6 := by
    apply sum_le_sum
    intro v _
    have m := g.floor 6 0 0 (notMem_empty v) (by simp [used]) (by simp [used])
    rw [botSix] at m
    rw [g v];norm_num at m ⊢;exact m
  rw [G.toSix,size]; rw [←mul_sum] at l
  linarith
