module
public import Union
@[expose] public section
noncomputable section
open Finset PowerSeries
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 7000000
set_option maxRecDepth 4096
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β}

variable {d : ℕ}
def t3 (q : ℝ) := 5*q^2 + 4*q + 1
def t4 (q : ℝ) := 14*q^3 + 14*q^2 + 6*q + 1
def t5 (q : ℝ) := 42*q^4 + 48*q^3 + 27*q^2 + 8*q + 1
def t6 (q : ℝ) := 132*q^5 + 165*q^4 + 110*q^3 + 44*q^2 + 10*q + 1
def t7 (q : ℝ) := 429*q^6 + 572*q^5 + 429*q^4 + 208*q^3 + 65*q^2 + 12*q + 1
def l6 (q : ℝ) := 134*q^4 - 12*q^3 + 10*q^2
def l7 (q : ℝ) := 756*q^5 - 196*q^4 + 196*q^3 - 28*q^2

def cFour (q : ℝ) := 72*q^3 + 36*q^2
def cFive (q : ℝ) := 280*q^4 + 170*q^3 - 10*q^2
def qd (d : ℕ) := (d:ℝ)-1

lemma treeVals (d : ℕ) :
  coeff 2 (Q d*B d) = t3 (qd d) ∧
  coeff 3 (Q d*B d) = t4 (qd d) ∧
  coeff 4 (Q d*B d) = t5 (qd d) ∧
  coeff 5 (Q d*B d) = t6 (qd d) ∧
  coeff 6 (Q d*B d) = t7 (qd d) := by
  have b1 : coeff 1 (B d) = (qd d) := by
    rw [B_eq,map_add,coeff_succ_X_mul,coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ] <;> unfold qd <;> ring
  have q1 : coeff 1 (Q d) = (qd d) + 1 := by
    rw [Q_eq,map_add,coeff_succ_X_mul,mul_assoc (C _),coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1] <;> unfold qd <;> ring
  have b2 : coeff 2 (B d) = 2*(qd d)^2 := by
    rw [B_eq,map_add,coeff_succ_X_mul,coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1] <;> unfold qd <;> ring
  have q2 : coeff 2 (Q d) = 2*(qd d)^2 + 3*(qd d) + 1 := by
    rw [Q_eq,map_add,coeff_succ_X_mul,mul_assoc (C _),coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2] <;> unfold qd <;> ring
  have b3 : coeff 3 (B d) = 5*(qd d)^3 := by
    rw [B_eq,map_add,coeff_succ_X_mul,coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2,q2] <;> unfold qd <;> ring
  have q3 : coeff 3 (Q d) = 5*(qd d)^3 + 9*(qd d)^2 + 5*(qd d) + 1 := by
    rw [Q_eq,map_add,coeff_succ_X_mul,mul_assoc (C _),coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2,q2,b3] <;> unfold qd <;> ring
  have b4 : coeff 4 (B d) = 14*(qd d)^4 := by
    rw [B_eq,map_add,coeff_succ_X_mul,coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2,q2,b3,q3] <;> unfold qd <;> ring
  have q4 : coeff 4 (Q d) = 14*(qd d)^4 + 28*(qd d)^3 + 20*(qd d)^2 + 7*(qd d) + 1 := by
    rw [Q_eq,map_add,coeff_succ_X_mul,mul_assoc (C _),coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2,q2,b3,q3,b4] <;> unfold qd <;> ring
  have b5 : coeff 5 (B d) = 42*(qd d)^5 := by
    rw [B_eq,map_add,coeff_succ_X_mul,coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2,q2,b3,q3,b4,q4] <;> unfold qd <;> ring
  have q5 : coeff 5 (Q d) = 42*(qd d)^5 + 90*(qd d)^4 + 75*(qd d)^3 + 35*(qd d)^2 + 9*(qd d) + 1 := by
    rw [Q_eq,map_add,coeff_succ_X_mul,mul_assoc (C _),coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2,q2,b3,q3,b4,q4,b5] <;> unfold qd <;> ring
  have b6 : coeff 6 (B d) = 132*(qd d)^6 := by
    rw [B_eq,map_add,coeff_succ_X_mul,coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2,q2,b3,q3,b4,q4,b5,q5] <;> unfold qd <;> ring
  have q6 : coeff 6 (Q d) = 132*(qd d)^6 + 297*(qd d)^5 + 275*(qd d)^4 + 154*(qd d)^3 + 54*(qd d)^2 + 11*(qd d) + 1 := by
    rw [Q_eq,map_add,coeff_succ_X_mul,mul_assoc (C _),coeff_C_mul,Boundary.conv]
    norm_num [sum_range_succ,b1,q1,b2,q2,b3,q3,b4,q4,b5,q5,b6] <;> unfold qd <;> ring
  norm_num [Boundary.conv,sum_range_succ,t3,t4,t5,t6,t7,b1,q1,b2,q2,b3,q3,b4,q4,b5,q5,b6,q6]
  unfold qd
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

lemma treeTo (G : Board α) (d j : ℕ) :
    coeff j (G.loss d) = 2*G.size*coeff (j+1) (Q d*B d) - G.depthSum (j+2) := by
  have t := congrArg (coeff (j+1)) (G.center d)
  rw [map_sub,coeff_C_mul,G.pressTo,coeff_succ_X_mul] at t
  exact t.symm
lemma treeTo3 (G : Board α) (d : ℕ) :
    coeff 1 (G.loss d) = 2*G.size*t3 (qd d) - G.depthSum 3 := by
  rw [G.treeTo,(treeVals d).1]
lemma treeTo4 (G : Board α) (d : ℕ) :
    coeff 2 (G.loss d) = 2*G.size*t4 (qd d) - G.depthSum 4 := by
  rw [G.treeTo,(treeVals d).2.1]
lemma treeTo5 (G : Board α) (d : ℕ) :
    coeff 3 (G.loss d) = 2*G.size*t5 (qd d) - G.depthSum 5 := by
  rw [G.treeTo,(treeVals d).2.2.1]
lemma treeTo6 (G : Board α) (d : ℕ) :
    coeff 4 (G.loss d) = 2*G.size*t6 (qd d) - G.depthSum 6 := by
  rw [G.treeTo,(treeVals d).2.2.2.1]
lemma treeTo7 (G : Board α) (d : ℕ) :
    coeff 5 (G.loss d) = 2*G.size*t7 (qd d) - G.depthSum 7 := by
  rw [G.treeTo,(treeVals d).2.2.2.2]
