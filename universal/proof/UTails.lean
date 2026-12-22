module
public import Price
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
namespace Boundary
set_option maxHeartbeats 2000000
variable {h d : ℕ} {n x W y t : ℝ} {p u v : S}
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β}
set_option maxHeartbeats 700000 in
theorem witnessBlend (cap : G.Cap d) (r : R.Full d) (eq : G.size = R.size) (h : ℕ) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 2*(G.m ∅ (h+2) - R.m ∅ (h+2)) =
      delta h (blend (halfP R) (halfP G) s) (G.loss d) (R.loss d) := by
  let t := integ (C (1/2:ℝ)*(G.loss d-R.loss d))
  have dr : PowerSeries.derivative t = halfP R - halfP G := by
    have e := R.center d; rw [←eq] at e
    unfold t halfP; rw [di]
    linear_combination C (1/2:ℝ) * e - C (1/2:ℝ) * G.center d
  let b := blend (halfP R) (halfP G)
  have v := curve (halfP R) (halfP G) t (by simp [t,integ]) dr (h+2)
  obtain ⟨s,hs,z⟩ := exists_hasDerivAt_eq_slope (fun s => coeff (h+2) (sol (b s)))
      (fun s => coeff (h+2) (t*sol (b s))) (show (0:ℝ)<1 by norm_num)
      (fun x _ => (v x).continuousAt.continuousWithinAt) (fun x _ => v x)
  refine ⟨s,hs.1.le,hs.2.le,?_⟩
  unfold delta
  have a : b 1 = halfP G := by simp [b,blend]
  have y : b 0 = halfP R := by simp [b,blend]
  rw [a,y,endpoint,endpoint,Board.Z,Board.Z,coeff_mk,coeff_mk,sub_zero,div_one] at z
  have e : 2*(G.m ∅ (h+2)-R.m ∅ (h+2)) =
       2*(-1:ℝ)^h * coeff (h+2) (t*sol (b s)) := by
    rw [z,pow_add,←mul_sub,←mul_assoc,←mul_assoc, mul_assoc (2:ℝ) ((-1:ℝ)^h),
      ←mul_pow]; norm_num
  rw [e]
  unfold t integ
  rw [mul_assoc (X:S),mul_assoc (X:S),coeff_succ_X_mul,coeff_succ_X_mul,Boundary.conv,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [coeff_mk,coeff_C_mul,map_sub,signprod h i (by simp at hi; omega)]
  unfold term ac; ring


lemma Zone.residue4 (z : Zone h d n W x) (a : Scale h d n y t) (b : Good p n y h)
    (q : Limits d n p) {j} (ji : 3 ≤ j) (jh : j ≤ h) :
    |(j+1:ℝ)*ac p (j+1) - n*ac p j + coeff 1 p*ac p (j-1) - coeff 2 p*ac p (j-2) + coeff 3 p*ac p (j-3)| ≤
      (W*x)^4*(2*n)*ac p j := by
  let f := fun i => (-1:ℝ)^i*coeff i p*ac p (j-i)
  have front (f : ℕ → ℝ) : (∑ i ∈ range (j+1), f i) =
      (∑ i ∈ range (j-3), f (i+1+1+1+1)) + f 3 + f 2 + f 1 + f 0 := by
    rw [show j+1 = j-3+1+1+1+1 by omega,sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']
  have l : (j+1:ℝ)*ac p (j+1) - n*ac p j + coeff 1 p*ac p (j-1) - coeff 2 p*ac p (j-2) + coeff 3 p*ac p (j-3) =
      ∑ i ∈ range (j-3), f (i+1+1+1+1) := by
    rw [recA,front];norm_num [f,q.1]
  have t' : (∑ i ∈ range (j-3), coeff (i+1+1+1+1) p*rate d^(i+1+1+1+1)) ≤ 2*n := by
    have w := q.cold z.hd j z.np
    unfold ev at w;rw [front] at w
    have := q.2.1.nn 0
    have v := mul_nonneg (q.2.1.nn 1) (bench z.hd).tp.le
    simp only [pow_zero,pow_one,mul_one] at w
    linarith [mul_nonneg (q.2.1.nn 3) (pow_nonneg (bench z.hd).tp.le 3),mul_nonneg (q.2.1.nn 2) (sq_nonneg (rate d))]
  rw [l]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t' (pow_nonneg (mul_nonneg (by linarith [z.wp]) z.xp.le) 4)) (b.1 _ jh).le)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have h' := mem_range.mp hi
  let r := i+1+1+1+1
  have nn := q.2.1.nn r
  have y' := mul_le_mul_of_nonneg_left ((a.back b le_rfl jh r (by unfold r; omega)).trans
    (mul_le_mul_of_nonneg_left (z.shrink a (show 4 ≤ r by unfold r;omega)) (b.1 _ jh).le)) nn
  change |(-1:ℝ)^r*coeff r p*ac p (j-r)| ≤ _
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg nn,abs_of_pos (b.1 _ (by omega))]
  exact y'.trans (le_of_eq (by unfold r;ring))

lemma frontSix (f : ℕ → ℝ) (hh : 6 ≤ h) :
    (∑ i ∈ range (h+1), f i) =
      (∑ i ∈ range (h-5), f (i+1+1+1+1+1+1)) + f 5 + f 4 + f 3 + f 2 + f 1 + f 0 := by
  rw [show h+1 = h-5+1+1+1+1+1+1 by omega]
  rw [sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']

lemma Zone.rest6 (hh : 6 ≤ h) (z : Zone h d n W x) (a : Scale h d n y t) (b : Good p n y h)
    {V M} (c : Cost d V M u v) :
    |delta h p u v - (term h u v p 5+term h u v p 4+lead h p u v)| ≤ (W*x)^6*(4*V+4*M)*ac p h := by

  let f := fun i => coeff i u * rate d ^ i + coeff i v * rate d ^ i
  have pos (i) : 0 ≤ f i := add_nonneg (mul_nonneg (c.a.nn i) (pow_nonneg (bench z.hd).tp.le _))
    (mul_nonneg (c.b.nn i) (pow_nonneg (bench z.hd).tp.le _))
  have o : (∑ i ∈ range (h-5), f (i+1+1+1+1+1+1)) ≤ 4*V+4*M := by
    have g : (∑ i ∈ range (h+1), f i) ≤ 4*V+4*M := by
      unfold f;rw [sum_add_distrib]; exact c.cold z.hd h
    rw [frontSix f hh] at g
    linarith only [g,pos 0,pos 1,pos 2,pos 3,pos 4,pos 5]
  have front : delta h p u v - (term h u v p 5+term h u v p 4+lead h p u v) = ∑ i ∈ range (h-5), term h u v p (i+1+1+1+1+1+1) := by
    rw [delta,frontSix _ hh,lead];ring
  rw [front]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left o
    (pow_nonneg (mul_nonneg (by linarith [z.wp]) z.xp.le) _)) (b.1 _ le_rfl).le)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have l := mem_range.mp hi
  let r := i+1+1+1+1+1+1
  have hi' : r ≤ h := by unfold r;omega
  have j := c.a.nn r
  have k := c.b.nn r
  have m : |coeff r u - coeff r v| / ((r:ℝ)+2) ≤ coeff r u + coeff r v := by
    apply le_trans (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) r]))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have o' := (a.back b le_rfl le_rfl r hi').trans (mul_le_mul_of_nonneg_left
    (z.shrink a (show 6 ≤ r by unfold r;omega)) (b.1 h le_rfl).le)
  change |term h u v p r| ≤ _*f r*_
  rw [term,abs_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos (show 0 < (r:ℝ)+2 by positivity),abs_of_pos (b.1 _ (by omega))]
  apply (mul_le_mul m o' (b.1 _ (by omega)).le (by positivity)).trans
  exact le_of_eq (by unfold f;ring)


