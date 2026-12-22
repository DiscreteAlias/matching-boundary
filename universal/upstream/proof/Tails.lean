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
theorem cubicInterpolate (cap : G.Cap d) (r : R.Full d) (eq : G.size = R.size) (h : ℕ) (p2 : |coeff 2 (halfP G)-29*G.size| ≤ 42) (r2 : coeff 2 (halfP R)=29*G.size) :
    ∃ p, Limits d G.size p ∧ |coeff 1 p - (2*d-1:ℝ)*G.size| ≤ G.V d ∧ |coeff 2 p - 29*G.size| ≤ 42 ∧
    2*(G.m ∅ (h+2) - R.m ∅ (h+2)) =
      ∑ i ∈ range (h+1), term h (G.loss d) (R.loss d) p i := by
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
  have nr := boundsP r.cap
  rw [←eq] at nr
  refine ⟨b s,nr.mix (boundsP cap) hs.1.le hs.2.le,?_,?_,?_⟩
  · unfold b blend
    rw [map_add,coeff_C_mul,coeff_C_mul,halfOne R d,halfOne G d,←eq,r.noLag,abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right hs.2.le cap.Vnn,mul_nonneg hs.1.le cap.Vnn,cap.Vnn]
  · unfold b blend
    rw [map_add,coeff_C_mul,coeff_C_mul,r2,abs_le]
    obtain ⟨l,u⟩ := abs_le.mp p2
    constructor <;> linarith only [mul_le_mul_of_nonneg_left l hs.1.le,
      mul_le_mul_of_nonneg_left u hs.1.le,hs.2]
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


lemma Zone.residue3 (z : Zone h d n W x) (a : Scale h d n y t) (b : Good p n y h)
    (q : Limits d n p) {j} (ji : 2 ≤ j) (jh : j ≤ h) :
    |(j+1:ℝ)*ac p (j+1) - n*ac p j + coeff 1 p*ac p (j-1) - coeff 2 p*ac p (j-2)| ≤
      (W*x)^3*(2*n)*ac p j := by
  let f := fun i => (-1:ℝ)^i*coeff i p*ac p (j-i)
  have front (f : ℕ → ℝ) : (∑ i ∈ range (j+1), f i) =
      (∑ i ∈ range (j-2), f (i+1+1+1)) + f 2 + f 1 + f 0 := by
    rw [show j+1 = j-2+1+1+1 by omega,sum_range_succ',sum_range_succ',sum_range_succ']
  have l : (j+1:ℝ)*ac p (j+1) - n*ac p j + coeff 1 p*ac p (j-1) - coeff 2 p*ac p (j-2) =
      ∑ i ∈ range (j-2), f (i+1+1+1) := by
    rw [recA,front];norm_num [f,q.1]
  have t' : (∑ i ∈ range (j-2), coeff (i+1+1+1) p*rate d^(i+1+1+1)) ≤ 2*n := by
    have w := q.cold z.hd j z.np
    unfold ev at w;rw [front] at w
    have := q.2.1.nn 0
    have v := mul_nonneg (q.2.1.nn 1) (bench z.hd).tp.le
    simp only [pow_zero,pow_one,mul_one] at w
    linarith [mul_nonneg (q.2.1.nn 2) (sq_nonneg (rate d))]
  rw [l]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t' (pow_nonneg (mul_nonneg (by linarith [z.wp]) z.xp.le) 3)) (b.1 _ jh).le)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have h' := mem_range.mp hi
  let r := i+1+1+1
  have nn := q.2.1.nn r
  have y' := mul_le_mul_of_nonneg_left ((a.back b le_rfl jh r (by unfold r; omega)).trans
    (mul_le_mul_of_nonneg_left (z.shrink a (show 3 ≤ r by unfold r;omega)) (b.1 _ jh).le)) nn
  change |(-1:ℝ)^r*coeff r p*ac p (j-r)| ≤ _
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg nn,abs_of_pos (b.1 _ (by omega))]
  exact y'.trans (le_of_eq (by unfold r;ring))

lemma frontFive (f : ℕ → ℝ) (hh : 5 ≤ h) :
    (∑ i ∈ range (h+1), f i) =
      (∑ i ∈ range (h-4), f (i+1+1+1+1+1)) + f 4 + f 3 + f 2 + f 1 + f 0 := by
  rw [show h+1 = h-4+1+1+1+1+1 by omega]
  rw [sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']

lemma Zone.rest5 (z : Zone h d n W x) (a : Scale h d n y t) (b : Good p n y h)
    {V M} (c : Cost d V M u v) :
    |delta h p u v - (term h u v p 4+lead h p u v)| ≤ (W*x)^5*(4*V+4*M)*ac p h := by
  have hh : 5 ≤ h := by have := z.hh;omega
  let f := fun i => coeff i u * rate d ^ i + coeff i v * rate d ^ i
  have pos (i) : 0 ≤ f i := add_nonneg (mul_nonneg (c.a.nn i) (pow_nonneg (bench z.hd).tp.le _))
    (mul_nonneg (c.b.nn i) (pow_nonneg (bench z.hd).tp.le _))
  have o : (∑ i ∈ range (h-4), f (i+1+1+1+1+1)) ≤ 4*V+4*M := by
    have g : (∑ i ∈ range (h+1), f i) ≤ 4*V+4*M := by
      unfold f;rw [sum_add_distrib]; exact c.cold z.hd h
    rw [frontFive f hh] at g
    linarith only [g,pos 0,pos 1,pos 2,pos 3,pos 4]
  have front : delta h p u v - (term h u v p 4+lead h p u v) = ∑ i ∈ range (h-4), term h u v p (i+1+1+1+1+1) := by
    rw [delta,frontFive _ hh,lead];ring
  rw [front]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left o
    (pow_nonneg (mul_nonneg (by linarith [z.wp]) z.xp.le) _)) (b.1 _ le_rfl).le)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have l := mem_range.mp hi
  let r := i+1+1+1+1+1
  have hi' : r ≤ h := by unfold r;omega
  have j := c.a.nn r
  have k := c.b.nn r
  have m : |coeff r u - coeff r v| / ((r:ℝ)+2) ≤ coeff r u + coeff r v := by
    apply le_trans (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) r]))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have o' := (a.back b le_rfl le_rfl r hi').trans (mul_le_mul_of_nonneg_left
    (z.shrink a (show 5 ≤ r by unfold r;omega)) (b.1 h le_rfl).le)
  change |term h u v p r| ≤ _*f r*_
  rw [term,abs_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos (show 0 < (r:ℝ)+2 by positivity),abs_of_pos (b.1 _ (by omega))]
  apply (mul_le_mul m o' (b.1 _ (by omega)).le (by positivity)).trans
  exact le_of_eq (by unfold f;ring)


lemma Track.next3 (tr : Track h 3 n W x y t p)
    {j : ℕ} (l : j < h) (ji : 2 ≤ j) :
    let a := stepQ p n j
    let b := stepQ p n (j-1)
    let c := stepQ p n (j-2)
    |n*(a-((j:ℝ)+1)) - coeff 1 p*(a*b/n) + coeff 2 p*(a*b/n)*(c/n)| ≤
      n*(W*x)^3*2*a := by
  let a := stepQ p n j
  let b := stepQ p n (j-1)
  let c := stepQ p n (j-2)
  have i : a*ac p (j+1) = n*ac p j := tr.step_eq l
  have w : b*ac p j = n*ac p (j-1) := by
    have f := tr.step_eq (show j-1 < h by omega)
    rwa [show j-1+1 = j by omega] at f
  have u : c*ac p (j-1) = n*ac p (j-2) := by
    have f := tr.step_eq (show j-2 < h by omega)
    rwa [show j-2+1 = j-1 by omega] at f
  have m := tr.band.residue3 tr.scale (tr.scale.good tr.bound) tr.bound ji l.le
  have np := tr.band.np
  have p0 := tr.pos l
  dsimp only
  apply le_of_mul_le_mul_right _ p0
  rw [←abs_of_pos p0,←abs_mul,abs_of_pos p0]
  have id : (n*(a-((j:ℝ)+1)) - coeff 1 p*(a*b/n) + coeff 2 p*(a*b/n)*(c/n))*ac p (j+1) =
      -(n*(((j:ℝ)+1)*ac p (j+1) - n*ac p j + coeff 1 p*ac p (j-1) - coeff 2 p*ac p (j-2))) := by
    field_simp
    linear_combination (n^3-n*coeff 1 p*b+coeff 2 p*b*c)*i +
      (-n^2*coeff 1 p+n*coeff 2 p*c)*w+n^2*coeff 2 p*u
  rw [id,abs_neg,abs_mul,abs_of_pos np,mul_assoc _ (stepQ _ _ _),i]
  linarith only [mul_le_mul_of_nonneg_left m np.le]
