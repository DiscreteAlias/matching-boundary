module
public import Curve
public import Eval

@[expose] public section
noncomputable section
open PowerSeries Finset
namespace Boundary
variable {p : S} {h d : ℕ} {n y t : ℝ}

@[simp] lemma ac0 (p : S) : ac p 0 = 1 := by simp [ac]
lemma parity (i : ℕ) : (-1:ℝ)^i=1 ∨ (-1:ℝ)^i= -1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ]; rcases ih with a|a <;> simp [a]
lemma recA (p : S) (j : ℕ) : (j+1:ℝ)*ac p (j+1) =
    ∑ i ∈ range (j+1), (-1:ℝ)^i*coeff i p*ac p (j-i) := by
  unfold ac
  rw [advance,pow_succ,←mul_assoc,mul_comm (↑j+1:ℝ),mul_assoc,mul_div_cancel₀ _
    (by positivity : (↑j+1:ℝ) ≠ 0),Boundary.conv,←neg_one_mul (∑ _ ∈ _, _),←mul_assoc,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [signprod j i (by simp at hi;omega)]
  ring

def Good (p : S) (n y : ℝ) (h : ℕ) :=
  (∀ j, j ≤ h → 0 < ac p j) ∧ (∀ j, j < h →
   n*(1-3*y)*ac p j ≤ (j+1:ℝ)*ac p (j+1) ∧ (j+1:ℝ)*ac p (j+1) ≤ n*(1+3*y)*ac p j)

lemma Scale.back (s : Scale h d n y t) {m : ℕ} (b : Good p n y m)
    (le : m ≤ h) {j : ℕ} (lj : j ≤ m) (i : ℕ) (hi : i ≤ j) :
    ac p (j-i) ≤ ac p j * t^i := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have x := b.1 (j+1) lj
      have a := s.yh
      have u := s.np
      have g : (j:ℝ)+1 ≤ h := by exact_mod_cast lj.trans le
      have z : ac p j ≤ ac p (j+1)*t := by
        apply le_of_mul_le_mul_left _ (show 0 < n*(1-3*y) from mul_pos u (by linarith))
        rw [mul_left_comm _ (ac p (j+1)),s.et,mul_comm (ac p (j+1))]
        exact (b.2 j (by omega)).1.trans (mul_le_mul_of_nonneg_right g x.le)
      rw [Nat.succ_sub_succ_eq_sub,pow_succ',←mul_assoc]
      exact (ih (by omega : j ≤ m) (by omega)).trans (mul_le_mul_of_nonneg_right z (pow_nonneg s.tp.le _))

lemma Scale.press (s : Scale h d n y t) (q : Limits d n p) (m : ℕ) :
    ev m t p ≤ n*(1+3*y) := by
  have x := (s.cat m).1
  have a := s.yh
  have l := s.yp
  apply (ev_le m s.tp.le q.2.2).trans
  rw [ev_C]
  apply mul_le_mul_of_nonneg_left _ s.np.le
  apply (ev_mul m s.tp.le (udp d) (udp d)).trans
  apply (mul_self_le_mul_self (ev_nn m s.tp.le (udp d)) x).trans
  nlinarith

lemma Scale.good (s : Scale h d n y t) (q : Limits d n p) : Good p n y h := by
  suffices ∀ m, m ≤ h → Good p n y m from this _ le_rfl
  intro m
  induction m with
  | zero => simp [Good]
  | succ j ih =>
    intro hj
    have b := ih (by omega)
    have x := b.1 j le_rfl
    have l := s.yp
    have a := s.yh
    have u := s.np
    let f := fun i => (-1:ℝ)^i*coeff i p*ac p (j-i)
    let g := fun i => coeff i p*t^i
    have est (i : ℕ) (hi : i ≤ j) : |f i| ≤ g i * ac p j := by
      have nn := q.2.1.nn i
      have v := b.1 (j-i) (by omega)
      have y' := mul_le_mul_of_nonneg_left (s.back b (by omega) le_rfl i hi) nn
      unfold f g
      rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg nn,
          abs_of_pos v,mul_assoc,mul_comm (t^i)]
      exact y'
    have r : |(j+1:ℝ)*ac p (j+1)-n*ac p j| ≤ n*(3*y)*ac p j := by
      have id : (j+1:ℝ)*ac p (j+1)-n*ac p j = ∑ i ∈ range j, f (i+1) := by
        rw [recA,sum_range_succ']; simp [f,q.1]
      rw [id]
      apply (abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum (fun i hi => est (i+1) (mem_range.mp hi))).trans
      rw [←sum_mul]
      apply mul_le_mul_of_nonneg_right _ x.le
      have w := s.press q j
      unfold ev at w
      rw [sum_range_succ'] at w
      simp only [coeff_zero_eq_constantCoeff_apply,q.1,pow_zero,mul_one] at w
      unfold g; linarith
    obtain ⟨i,k⟩ := abs_le.mp r
    have u' : n*(1-3*y)*ac p j ≤ (j+1:ℝ)*ac p (j+1) := by linarith
    constructor
    · intro m lm
      rcases lt_or_eq_of_le lm with lt | rfl
      · exact b.1 m (by omega)
      exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (mul_pos u (by linarith)) x) u') (by positivity)
    intro m lm
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ lm) with lt | rfl
    · exact b.2 _ lt
    exact ⟨u',by linarith⟩
