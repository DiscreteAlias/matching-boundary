module
public import Higher
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary
variable {h d : ℕ} {n x W y t : ℝ} {p u v : S}
set_option maxHeartbeats 1200000

def lead (h : ℕ) (p u v : S) :=
  term h u v p 3 + term h u v p 2 + term h u v p 1 + term h u v p 0

lemma frontFour (f : ℕ → ℝ) (hh : 4 ≤ h) :
    (∑ i ∈ range (h+1), f i) =
      (∑ i ∈ range (h-3), f (i+1+1+1+1)) + f 3 + f 2 + f 1 + f 0 := by
  rw [show h+1 = h-3+1+1+1+1 by omega]
  rw [sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']

lemma Zone.rest (z : Zone h d n W x) (a : Scale h d n y t) (b : Good p n y h)
    {V M} (c : Cost d V M u v) :
    |delta h p u v - lead h p u v| ≤ (W*x)^4*(4*V+4*M)*ac p h := by
  have hh : 4 ≤ h := by have := z.hh;omega
  let f := fun i => coeff i u * rate d ^ i + coeff i v * rate d ^ i
  have pos (i) : 0 ≤ f i := add_nonneg (mul_nonneg (c.a.nn i) (pow_nonneg (bench z.hd).tp.le _))
    (mul_nonneg (c.b.nn i) (pow_nonneg (bench z.hd).tp.le _))
  have o : (∑ i ∈ range (h-3), f (i+1+1+1+1)) ≤ 4*V+4*M := by
    have g : (∑ i ∈ range (h+1), f i) ≤ 4*V+4*M := by
      unfold f;rw [sum_add_distrib]; exact c.cold z.hd h
    rw [frontFour f hh] at g
    linarith only [g,pos 0,pos 1,pos 2,pos 3]
  have front : delta h p u v - lead h p u v = ∑ i ∈ range (h-3), term h u v p (i+1+1+1+1) := by
    rw [delta,frontFour _ hh,lead];ring
  rw [front]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left o
    (pow_nonneg (mul_nonneg (by linarith [z.wp]) z.xp.le) _)) (b.1 _ le_rfl).le)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have l := mem_range.mp hi
  let r := i+1+1+1+1
  have hi' : r ≤ h := by unfold r;omega
  have j := c.a.nn r
  have k := c.b.nn r
  have m : |coeff r u - coeff r v| / ((r:ℝ)+2) ≤ coeff r u + coeff r v := by
    apply le_trans (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) r]))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have o' := (a.back b le_rfl le_rfl r hi').trans (mul_le_mul_of_nonneg_left
    (z.shrink a (show 4 ≤ r by unfold r;omega)) (b.1 h le_rfl).le)
  change |term h u v p r| ≤ _*f r*_
  rw [term,abs_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos (show 0 < (r:ℝ)+2 by positivity),abs_of_pos (b.1 _ (by omega))]
  apply (mul_le_mul m o' (b.1 _ (by omega)).le (by positivity)).trans
  exact le_of_eq (by unfold f;ring)

def tailFee (d : ℕ) (W : ℝ) := 1024*W^4*((d:ℝ)+(d:ℝ)^2)
lemma Zone.price (z : Zone h d n W x) :
    n*((W*x)^4*(4*(2*((d:ℝ)-1))+4*(2*n*((d:ℝ)-1)^2))) ≤ tailFee d W := by
  have m : 1 ≤ n := by
    have := mul_le_mul_of_nonneg_left z.tiny z.np.le
    linarith [z.nx,z.hn]
  have a : 4*(2*((d:ℝ)-1))+4*(2*n*((d:ℝ)-1)^2) ≤ n*(8*((d:ℝ)+(d:ℝ)^2)) := by
    linarith only [mul_le_mul_of_nonneg_right m z.dp.le,
       mul_le_mul_of_nonneg_right (show ((d:ℝ)-1)^2 ≤ (d:ℝ)^2 by linarith [z.dr]) z.np.le]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (W*x)^4)) z.np.le).trans
  have b : (n*x^2)^2 ≤ 128 := by
    have := mul_self_le_mul_self (mul_nonneg z.np.le (sq_nonneg x)) z.hi
    linarith
  unfold tailFee
  linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ W^4*((d:ℝ)+(d:ℝ)^2) by positivity)]
