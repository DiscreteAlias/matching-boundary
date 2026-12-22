module
public import Price
@[expose] public section
noncomputable section
open Finset PowerSeries
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 2000000
variable {α : Type} [Fintype α] (G : Board α)

lemma treeNumbers :
    coeff 2 (Q 3*B 3) = 29 ∧ coeff 3 (Q 3*B 3) = 181 ∧ coeff 5 (Q 3*B 3) = 7941 := by
  have b1 : coeff 1 (B 3) = 2 := by

    rw [B_eq,map_add,coeff_succ_X_mul,coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ]
  have q1 : coeff 1 (Q 3) = 3 := by

    rw [Q_eq,map_add,coeff_succ_X_mul,mul_assoc (C _),coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ]
  have b2 : coeff 2 (B 3) = 8 := by

    rw [B_eq,map_add,coeff_succ_X_mul,coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1]
  have q2 : coeff 2 (Q 3) = 15 := by

    rw [Q_eq,map_add,coeff_succ_X_mul,mul_assoc (C _),coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1]
  have b3 : coeff 3 (B 3) = 40 := by

    rw [B_eq,map_add,coeff_succ_X_mul,coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2,q2]
  have q3 : coeff 3 (Q 3) = 87 := by

    rw [Q_eq,map_add,coeff_succ_X_mul,mul_assoc (C _),coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2,q2]
  have b4 : coeff 4 (B 3) = 224 := by

    rw [B_eq,map_add,coeff_succ_X_mul,coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2,q2,b3,q3]
  have q4 : coeff 4 (Q 3) = 543 := by

    rw [Q_eq,map_add,coeff_succ_X_mul,mul_assoc (C _),coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2,q2,b3,q3]
  have b5 : coeff 5 (B 3) = 1344 := by

    rw [B_eq,map_add,coeff_succ_X_mul,coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2,q2,b3,q3,b4,q4]
  have q5 : coeff 5 (Q 3) = 3543 := by

    rw [Q_eq,map_add,coeff_succ_X_mul,mul_assoc (C _),coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2,q2,b3,q3,b4,q4]
  norm_num [Boundary.conv,sum_range_succ,b1,b2,b3,b4,b5,q1,q2,q3,q4,q5]
lemma halfTwo : coeff 2 (halfP G) = 29*G.size - coeff 1 (G.loss 3)/2 := by
  have t := congrArg (coeff 2) (G.center 3)
  rw [map_sub,coeff_C_mul,treeNumbers.1,coeff_succ_X_mul] at t
  rw [halfP,coeff_C_mul]
  linarith

def depthSum (k : ℕ) := ∑ v, coeff k (G.F ∅ v)
lemma pressTo (j : ℕ) : coeff j G.press = G.depthSum (j+1) := by
  rw [press,map_sum,depthSum]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [G.fstep (notMem_empty a),map_add,coeff_succ_X_mul]
  simp [coeff_one]
lemma toFour : coeff 2 (G.loss 3) = 362*G.size - G.depthSum 4 := by
  have t := congrArg (coeff 3) (G.center 3)
  rw [map_sub,coeff_C_mul,treeNumbers.2.1,G.pressTo,coeff_succ_X_mul] at t
  linarith
lemma toSix : coeff 4 (G.loss 3) = 15882*G.size - G.depthSum 6 := by
  have t := congrArg (coeff 5) (G.center 3)
  rw [map_sub,coeff_C_mul,treeNumbers.2.2,G.pressTo,coeff_succ_X_mul] at t
  linarith
