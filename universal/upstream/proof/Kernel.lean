module
public import Transfer
@[expose] public section
noncomputable section
namespace Two
open Boundary PowerSeries
set_option maxHeartbeats 1800000
def H (m : ℕ) := (1+X)*g^(m+1)
def weight (m k i : ℕ) : ℝ := coeff k (X^i * H m)
lemma hpos (m : ℕ) : Pos (H m) :=
  (pos1.addP posX).mulP ((geom_pos pos1).powP _)
lemma gp (m i : ℕ) : 0 < coeff i (g^(m+1)) := by
  have ge (j : ℕ) : coeff j g = 1 := by
    induction j with
    | zero => simp [g]
    | succ j ih =>
      have d : g = 1+X*g := by simpa [g] using geom_eq (1:S)
      rw [d,map_add,coeff_succ_X_mul,ih,coeff_one]; simp
  have pp (s : ℕ) : (1:S) ≪ₚ g^s := by
    induction s with
    | zero => simpa using Dom.refl (1:S)
    | succ s ih =>
      rw [pow_succ]
      have a : (1:S) ≪ₚ g := by intro j;rw [ge,coeff_one];split <;> simp
      exact ih.trans (by simpa [g] using a.scale ((geom_pos pos1).powP s))
  have h : g ≪ₚ g^(m+1) := by rw [pow_succ];simpa using (pp m).scaleR (show Pos g from geom_pos pos1)
  exact lt_of_lt_of_le (by rw [ge]; norm_num) (h i)
lemma highPos (m i : ℕ) : 0 < coeff i (H m) := by
  rw [H,add_mul,one_mul]
  exact (gp m i).trans_le (le_add_of_nonneg_right ((posX.mulP ((geom_pos pos1).powP (m+1))).nn _))

lemma deriv_g : derivative g = g^2 := by
  have h := congrArg derivative cancel
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,show derivative R = -1 by simp [R],show derivative (1:S) = 0 by simp] at h
  calc
    _ = (R*g)*derivative g := by rw [cancel,one_mul]
    _ = _ := by linear_combination g*h

lemma geo_recur (m i : ℕ) :
    (i+1:ℝ)*coeff (i+1) (g^(m+1)) = (m+i+1:ℝ)*coeff i (g^(m+1)) := by
  have eq : R*derivative (g^(m+1)) = ((m+1:ℕ):S)*g^(m+1) := by
    rw [derivative_pow,deriv_g,Nat.add_sub_cancel]
    calc
      _ = R*g*(((m+1:ℕ):S)*g^(m+1)) := by ring
      _ = _ := by rw [cancel,one_mul]
  have e := congrArg (coeff i) eq
  rw [R,sub_mul,one_mul,map_sub,coeff_derivative,coeff_natCast_mul] at e
  push_cast at e
  cases i with
  | zero =>
    simp at e
    simpa using e
  | succ i =>
    rw [coeff_succ_X_mul,coeff_derivative] at e
    push_cast at *
    linarith

lemma cc (m i : ℕ) :
    (i+1:ℝ)*coeff (i+1) (H m) = (m+2*i+2:ℝ)*coeff i (g^(m+1)) := by
  rw [H,add_mul (1:S) X,one_mul,map_add,coeff_succ_X_mul]
  linarith [geo_recur m i]
lemma cc' (m i : ℕ) :
    (m+i:ℝ)*coeff i (H m) = (m+2*i:ℝ)*coeff i (g^(m+1)) := by
  cases i with
  | zero => simp [H]
  | succ i =>
    rw [H,add_mul (1:S) X,one_mul,map_add,coeff_succ_X_mul]
    push_cast
    linarith [geo_recur m i]
lemma ratio (m i : ℕ) :
    (m+2*i:ℝ)*(i+1:ℝ)*coeff (i+1) (H m) =
    (m+2*i+2:ℝ)*(m+i:ℝ)*coeff i (H m) := by
  linear_combination (m+2*i:ℝ)*cc m i - (m+2*i+2:ℝ)*cc' m i

lemma edgeStep {n k i : ℕ} (hn : 2*k ≤ n) (hi : i < k) :
    weight (n-2*k) k (i+1) = weight (n-2*k) k i * step k n i := by
  let r := k-(i+1)
  let m := n-2*k
  have er : (k:ℝ) = r + (i:ℝ) + 1 := by exact_mod_cast (show k=r+i+1 by unfold r;omega)
  have em : (n:ℝ) = m + 2*(k:ℝ) := by exact_mod_cast (show n=m+2*k by unfold m;omega)
  rw [weight,weight,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left (show i+1 ≤ k by omega),ite_eq_left hi.le,
    show k-i=r+1 by unfold r;omega]
  change coeff r (H m) = coeff (r+1) (H m) * _
  rw [step,ite_eq_right (by omega : ¬ k ≤ i)]
  by_cases he : n=2*k
  · rw [ite_eq_left he]
    have e : m=0 := by unfold m;omega
    rw [e]
    have t := ratio 0 r
    by_cases h : k = i+1
    · rw [ite_eq_left h,show r = 0 by unfold r;omega]
      have f : coeff 0 (g^(0+1)) = 1 := by simp [g]
      have c := cc 0 0
      rw [f] at c
      have l : coeff 0 (H 0)=1 := by simp [H,g]
      rw [l];norm_num at *; linarith
    · rw [ite_eq_right h,mul_one]
      have d : (0:ℝ)<r := by exact_mod_cast (show 0 < r by unfold r;omega)
      norm_num at t
      apply mul_left_cancel₀ (show (2:ℝ)*r*(r+1) ≠ 0 by positivity)
      linarith
  rw [ite_eq_right he]
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0 < m by unfold m;omega)
  rw [show (n:ℝ)-2*(i+1) = m+2*(r:ℝ) by linarith,
      show (k:ℝ)-i = (r:ℝ)+1 by linarith,
      show (n:ℝ)-2*i = m+2*(r:ℝ)+2 by linarith,
      show (n:ℝ)-k-i-1 = m+(r:ℝ) by linarith]
  rw [←mul_div_assoc,eq_div_iff (by positivity)]
  linarith [ratio m r]

theorem bridge {k n i : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n) (h : 2 ≤ i) :
    weight (n-2*k) k i = weight (n-2*k) k 2 * W k n i := by
  induction i,h using Nat.le_induction with
  | base => simp [W]
  | succ i hi ih =>
    by_cases u : i < k
    · rw [edgeStep hn u,ws hi,ih,mul_assoc]
    rw [gone hk (by omega : k < i+1),mul_zero,weight,coeff_X_pow_mul',ite_eq_right (by omega : ¬ i+1 ≤ k)]
