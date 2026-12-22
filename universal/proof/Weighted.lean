module
public import Direct
public import Series
@[expose] public section
noncomputable section
open Finset PowerSeries Boundary
namespace Universal.Direct
set_option maxHeartbeats 2600000
variable {m : ℕ} {t : ℝ}

def mass (m : ℕ) (t : ℝ) (f : S) := ∑ i ∈ range (m+1), |coeff i f| *t^i

theorem mass_nn (ht : 0 ≤ t) (f : S) : 0 ≤ mass m t f :=
  sum_nonneg fun _ _ => by positivity

theorem triangle (ht : 0 ≤ t) (f g : S) :
    mass m t (f+g) ≤ mass m t f + mass m t g := by
  unfold mass
  rw [←sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [map_add,←add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)

theorem submult (ht : 0 ≤ t) (f g : S) : mass m t (f*g) ≤ mass m t f*mass m t g := by
  let a := fun (i j : ℕ) => (|coeff i f| *t^i)*(|coeff j g| *t^j)
  have e : mass m t (f*g) ≤ ∑ l ∈ range (m+1), ∑ i ∈ range (l+1), a i (l-i) := by
    refine sum_le_sum fun l _ => ?_
    rw [Boundary.conv]
    apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg ht _))
    rw [sum_mul]
    refine le_of_eq (sum_congr rfl fun i hi => ?_)
    unfold a
    have x : t^l=t^i*t^(l-i) := by rw [←pow_add,Nat.add_sub_of_le (by simp at hi; omega)]
    rw [x,abs_mul];ring
  apply e.trans
  rw [sum_range_diag_flip]
  unfold mass
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => by positivity

theorem mass_pow (ht : 0 ≤ t) (f : S) (j : ℕ) : mass m t (f^j) ≤ mass m t f ^ j := by
  induction j with
  | zero => simp [mass,coeff_one,apply_ite abs]
  | succ i h =>
    rw [pow_succ,pow_succ]
    exact (submult ht _ _).trans (mul_le_mul_of_nonneg_right h (mass_nn ht f))

def termE (f : S) (i : ℕ) : S := PowerSeries.C (1/(i.factorial:ℝ)) * f^i

theorem term_bound (ht : 0 ≤ t) (f : S) (i : ℕ) :
    mass m t (termE f i) ≤ (mass m t f)^i := by
  refine le_trans ?_ (mass_pow ht f i)
  refine sum_le_sum fun j _ => ?_
  rw [termE,coeff_C_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(i.factorial:ℝ))]
  have p : (1:ℝ) ≤ i.factorial := by exact_mod_cast Nat.factorial_pos i
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _)
    ((div_le_iff₀ (by positivity)).mpr (by linarith))) (by positivity)

theorem tail_bound (ht : 0 ≤ t) (f : S) (small : mass m t f ≤ 1/2) (l : ℕ) :
    mass m t (∑ i ∈ range l,termE f (i+3)) + 2*mass m t f^(l+3)
        ≤ 2*mass m t f^3 := by
  induction l with
  | zero => simp [mass]
  | succ l ih =>
    rw [sum_range_succ,show l+1+3=l+3+1 by omega,pow_succ]
    linarith only [ih,triangle (m:=m) ht (∑ i ∈ range l,termE f (i+3)) (termE f (l+3)),
      term_bound (m:=m) ht f (l+3),mul_le_mul_of_nonneg_left small
        (pow_nonneg (mass_nn ht f : 0 ≤ mass m t f) (l+3))]

def truncated (f : S) (l : ℕ) := ∑ i ∈ range (l+3),termE f i

theorem remainder (ht : 0 ≤ t) (f g : S) (small : mass m t f ≤ 1/2) (l : ℕ) :
    mass m t (truncated f l - 1 - f - termE g 2) ≤
      2*mass m t f^3 + mass m t (f-g)*(mass m t f+mass m t g) := by
  have eq : truncated f l - 1 - f - termE g 2 =
      (∑ i ∈ range l,termE f (i+3)) + PowerSeries.C (1/(Nat.factorial 2:ℝ))*((f-g)*(f+g)) := by
    unfold truncated
    rw [sum_range_succ',sum_range_succ',sum_range_succ']
    have t0 : termE f 0 = 1 := by simp [termE]
    have t1 : termE f 1 = f := by simp [termE]
    change (((∑ i ∈ range l,termE f (i+3)) + termE f 2) + termE f 1) + termE f 0 - 1 - f - termE g 2 = _
    rw [t0,t1,show termE f 2=PowerSeries.C (1/(Nat.factorial 2:ℝ))*f^2 from rfl,
      show termE g 2=PowerSeries.C (1/(Nat.factorial 2:ℝ))*g^2 from rfl]
    ring
  rw [eq]
  refine (triangle ht _ _).trans (add_le_add ?_ ?_)
  · exact (le_add_of_nonneg_right (by have := mass_nn (m:=m) ht f;positivity)).trans
      (tail_bound ht f small l)
  apply le_trans _ ((submult ht (f-g) (f+g)).trans (mul_le_mul_of_nonneg_left
    (triangle ht f g) (mass_nn ht (f-g))))
  refine sum_le_sum fun j _ => ?_
  rw [coeff_C_mul,abs_mul]
  norm_num [Nat.factorial]
  nlinarith [mul_nonneg (abs_nonneg (coeff j ((f-g)*(f+g)))) (pow_nonneg ht j)]

theorem coefficient_control (ht : 0 < t) (W f : S) (a : ℝ)
    (bounds : ∀ j ≤ m, |coeff (m-j) W| * t^4 ≤ a*t^j) :
    |coeff m (f*W)| * t^4 ≤ a*mass m t f := by
  rw [Boundary.conv]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg ht.le _))
  rw [sum_mul,mass,mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [abs_mul,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (bounds j (by simp at hj;omega)) (abs_nonneg _))
  exact le_of_eq (by ring)

/-- No positivity assumption on the series f. This gives an explicit uniform
error at the scale needed after the four-index normalization. -/
theorem fourth_scale {x B : ℝ} (hx : 0 < x) (hb : 0 ≤ B) (W f g : S) (a : ℝ) (ha : 0 ≤ a)
    (bounds : ∀ j ≤ m, |coeff (m-j) W| * x^4 ≤ a*x^j)
    (small : B*x^2 ≤ 1/2) (u : mass m x f ≤ B*x^2) (v : mass m x g ≤ B*x^2)
    (e : mass m x (f-g) ≤ B*x^4) (l : ℕ) :
    |coeff m ((truncated f l - 1 - f - termE g 2)*W)| ≤
        a*(2*B^3+2*B^2)*x^2 := by
  have b := mass_nn (m:=m) hx.le f
  have c := mass_nn (m:=m) hx.le g
  have h : mass m x (truncated f l - 1 - f - termE g 2) ≤
      (2*B^3+2*B^2)*x^6 := by
    apply (remainder hx.le f g (u.trans small) l).trans
    have s := mul_le_mul e (add_le_add u v) (add_nonneg b c) (by positivity)
    have j := pow_le_pow_left₀ b u 3
    linarith only [s,j]
  apply le_of_mul_le_mul_right _ (show 0 < x^4 by positivity)
  apply (coefficient_control hx W _ a bounds).trans
  exact (mul_le_mul_of_nonneg_left h ha).trans (le_of_eq (by ring))
