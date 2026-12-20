module
public import Path

@[expose] public section
noncomputable section
open PowerSeries Finset
namespace Boundary
def ev (m : ℕ) (t : ℝ) (f : S) := ∑ j ∈ range (m+1), coeff j f * t^j
variable {m : ℕ} {t : ℝ} {f g : S}
lemma ev_nn (m : ℕ) (ht : 0 ≤ t) (hf : Pos f) : 0 ≤ ev m t f :=
  sum_nonneg fun i _ => mul_nonneg (hf.nn i) (by positivity)
lemma ev_le (m : ℕ) (ht : 0 ≤ t) (h : f ≪ₚ g) : ev m t f ≤ ev m t g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (by positivity)
lemma ev_mono {k : ℕ} (ht : 0 ≤ t) (h : k ≤ m) (hf : Pos f) : ev k t f ≤ ev m t f :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => mul_nonneg (hf.nn j) (by positivity)
@[simp] lemma ev_zero (f : S) (t : ℝ) : ev 0 t f = constantCoeff f := by simp [ev]
lemma ev_add (m : ℕ) (t : ℝ) (f g : S) : ev m t (f+g) = ev m t f + ev m t g := by
  simp only [ev,map_add,add_mul,sum_add_distrib]
lemma ev_C (m : ℕ) (t a : ℝ) (f : S) : ev m t (C a*f) = a * ev m t f := by
  simp only [ev,coeff_C_mul,mul_sum,mul_assoc]
@[simp] lemma ev_one (m : ℕ) (t : ℝ) : ev m t 1 = 1 := by
  simp [ev,coeff_one]
lemma ev_X (m : ℕ) (t : ℝ) (f : S) : ev (m+1) t (X*f) = t * ev m t f := by
  unfold ev
  rw [sum_range_succ',mul_sum]
  simp only [coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,
    zero_mul,add_zero,pow_succ]
  exact sum_congr rfl fun _ _ => by ring
lemma ev_mul (m : ℕ) (ht : 0 ≤ t) (hf : Pos f) (hg : Pos g) :
    ev m t (f*g) ≤ ev m t f * ev m t g := by
  let a := fun (i j : ℕ) => (coeff i f*t^i)*(coeff j g*t^j)
  have e : ev m t (f*g) = ∑ l ∈ range (m+1), ∑ i ∈ range (l+1), a i (l-i) := by
    refine sum_congr rfl fun l _ => ?_
    rw [Boundary.conv,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    unfold a
    have x : t^l=t^i*t^(l-i) := by rw [←pow_add,Nat.add_sub_of_le (by simp at hi; omega)]
    rw [x];ring
  rw [e,sum_range_diag_flip]
  unfold ev
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ =>
    mul_nonneg (mul_nonneg (hf.nn i) (by positivity)) (mul_nonneg (hg.nn j) (by positivity))
lemma ev_pow (m : ℕ) (ht : 0 ≤ t) (hf : Pos f) (j : ℕ) : ev m t (f^j) ≤ ev m t f ^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ]
    exact (ev_mul m ht (hf.powP _) hf).trans (mul_le_mul_of_nonneg_right ih (ev_nn m ht hf))

lemma factor (m : ℕ) (ht : 0 ≤ t) (hf : Pos f) (hg : Pos g) (i j : ℕ)
    {a b : ℝ} (x : ev m t f ≤ a) (y : ev m t g ≤ b) :
    ev m t (f^i * g^j) ≤ a^i*b^j := by
  have q := ev_nn m ht hf
  have r := ev_nn m ht hg
  have nn := q.trans x
  apply (ev_mul m ht (hf.powP i) (hg.powP j)).trans
  apply (mul_le_mul (ev_pow m ht hf i) (ev_pow m ht hg j) (ev_nn m ht (hg.powP _)) (by positivity)).trans
  gcongr

lemma scalarH {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ 5/128) :
    (1+u)^5 ≤ (1+7*u)*(1-u) ∧ (1+u)^9 ≤ (1+14*u)*(1-u)^2 := by
  have grow (i : ℕ) (a b : ℝ) (h : (1+u)^i ≤ 1+a*u)
      (x : 1+a+a*u ≤ b) : (1+u)^(i+1) ≤ 1+b*u := by
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1+u)).trans
    linarith [mul_le_mul_of_nonneg_left x lo]
  have a := grow 1 1 2.04 (by simp) (by linarith)
  have b := grow 2 _ 3.12 a (by linarith)
  have c := grow 3 _ 4.25 b (by linarith)
  have d := grow 4 _ 5.42 c (by linarith)
  have e := grow 5 _ 6.64 d (by linarith)
  have f := grow 6 _ 7.90 e (by linarith)
  have g := grow 7 _ 9.21 f (by linarith)
  have j := grow 8 _ 10.58 g (by linarith)
  constructor
  · apply d.trans; nlinarith
  apply j.trans
  nlinarith [show 0 ≤ u^3 by positivity]

structure Scale (h d : ℕ) (n y t : ℝ) : Prop where
  dh : 2 ≤ d
  hh : 1 ≤ h
  np : 0 < n
  yp : 0 < y
  yh : y ≤ 1/32
  tp : 0 < t
  ey : n*y = d*(h:ℝ)
  et : n*(1-3*y)*t = h
variable {h d : ℕ} {n y : ℝ}
namespace Scale
lemma cat (s : Scale h d n y t) (m : ℕ) :
    ev m t (U d) ≤ 1+5*y/4 ∧ ev m t (J d) ≤ 1/(1-5*y/4) := by
  let u := 5*y/4
  have l := s.yp
  have b := s.yh
  have p := s.np
  have a := s.tp.le
  have eq : t*d*(1-3*y) = y := by
    apply mul_left_cancel₀ p.ne'
    linear_combination (d:ℝ)*s.et - s.ey
  have inc : t*d*(1+u)^2 ≤ u := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-3*y)
    rw [mul_right_comm _ _ (1-3*y),eq]
    have q : (1+u)^2 ≤ 5/4*(1-3*y) := by unfold u; nlinarith
    apply (mul_le_mul_of_nonneg_left q l.le).trans; unfold u; exact le_of_eq (by ring)
  have mid : 0 < 1-u := by unfold u;linarith
  induction m with
  | zero =>
    simp only [ev_zero,U_zero,jc]
    exact ⟨by linarith,(le_div_iff₀ mid).mpr (by unfold u; linarith)⟩
  | succ m ih =>
    have eu : t * ev m t (W d) ≤ u := by
      unfold W
      rw [ev_C,←mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left ((ev_mul m a (udp d) (udp d)).trans
        (by rw [pow_two]; exact mul_self_le_mul_self (ev_nn m a (udp d)) ih.1))
        (by positivity : 0 ≤ t*d)) inc
    constructor
    · conv_lhs => rw [U_eq,ev_add,ev_one,ev_X]
      exact add_le_add le_rfl eu
    conv_lhs => rw [jstep,ev_add,ev_one,ev_X]
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ev_mul m a (wp d) (jp d)) a)).trans
    rw [←mul_assoc]
    apply (add_le_add le_rfl (mul_le_mul eu ih.2 (ev_nn m a (jp d)) (by unfold u;positivity))).trans
    change 1+u*(1/(1-u)) ≤ 1/(1-u)
    field_simp;linarith
lemma tails (s : Scale h d n y t) (m : ℕ) :
    ev m t (H d) ≤ 1+35*y/4 ∧ ev m t (Y d) ≤ 1+35*y/2 := by
  have a := s.yp
  have b := s.yh
  have l := s.cat m
  have q := scalarH (show 0 ≤ 5*y/4 by positivity) (by linarith)
  have x : 0 < 1-5*y/4 := by linarith
  constructor
  · unfold H; nth_rw 1 [← pow_one (J d)]
    apply (factor m s.tp.le (udp d) (jp d) 5 1 l.1 l.2).trans
    rw [pow_one,mul_one_div]
    exact (div_le_iff₀ x).mpr (by linarith [q.1])
  apply (factor m s.tp.le (udp d) (jp d) 9 2 l.1 l.2).trans
  rw [div_pow,one_pow,mul_one_div]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith [q.2])
