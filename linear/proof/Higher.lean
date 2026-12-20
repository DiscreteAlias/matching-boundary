module
public import Band
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary
variable {h d : ℕ} {n x W y t : ℝ} {p u v : S}
set_option maxHeartbeats 1200000

def rate (d : ℕ) := 1/(29*(d:ℝ))
lemma bench (hd : 2 ≤ d) : Scale 1 d (32*(d:ℝ)) (1/32) (rate d) := by
  have : 0 < d := by omega
  refine ⟨hd,by decide,by positivity,by norm_num,le_rfl,by unfold rate;positivity,by simp;ring,?_⟩
  unfold rate;push_cast;field_simp;ring

lemma Limits.cold (q : Limits d n p) (hd : 2 ≤ d) (m) (np : 0 < n) :
    ev m (rate d) p ≤ 2*n := by
  have s := bench hd
  have g := (s.cat m).1
  apply (ev_le m s.tp.le q.2.2).trans
  rw [ev_C,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ np.le
  apply (ev_mul _ s.tp.le (udp d) (udp d)).trans
  nlinarith [ev_nn m s.tp.le (udp d)]

lemma Cost.cold {V M : ℝ} (q : Cost d V M u v) (hd : 2 ≤ d) (m : ℕ) :
    ev m (rate d) u + ev m (rate d) v ≤ 4*V+4*M := by
  have s := bench hd
  obtain ⟨a,b⟩ := s.tails m
  have r : rate d ≤ 1 := by
    unfold rate
    have dd : (2:ℝ) ≤ d := by exact_mod_cast hd
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have z : ev m (rate d) (X^2*Y d) ≤ 2 := by
    rw [pow_two,mul_assoc]
    cases m with
    | zero => simp
    | succ m =>
      rw [ev_X]
      apply le_trans (mul_le_of_le_one_left (ev_nn _ s.tp.le (posX.mulP (yp d))) r)
      cases m with
      | zero => simp
      | succ m =>
        rw [ev_X]
        apply (mul_le_of_le_one_left (ev_nn _ s.tp.le (yp d)) r).trans
        linarith [(s.tails m).2]
  apply (add_le_add (ev_le _ s.tp.le q.g) (ev_le _ s.tp.le q.r)).trans
  rw [ev_add,ev_C,ev_C]
  linarith only [mul_le_mul_of_nonneg_left (show ev m (rate d) (H d) ≤ 2 by linarith) q.vp,
    mul_le_mul_of_nonneg_left z q.mp]

lemma halfOne {α : Type} [Fintype α] (G : Board α) (d : ℕ) :
    coeff 1 (halfP G) = (2*(d:ℝ)-1)*G.size - G.V d := by
  have l := congrArg (coeff 1) (G.center d)
  rw [map_sub,coeff_C_mul,Board.mul1,bc,qc,Board.Q1,Board.B1,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply,G.loss0] at l
  rw [halfP,coeff_C_mul]
  linarith

variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β}
set_option maxHeartbeats 700000 in
theorem interpolate2 (cap : G.Cap d) (r : R.Full d) (eq : G.size = R.size) (h : ℕ) :
    ∃ p, Limits d G.size p ∧ |coeff 1 p - (2*d-1:ℝ)*G.size| ≤ G.V d ∧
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
  refine ⟨b s,nr.mix (boundsP cap) hs.1.le hs.2.le,?_,?_⟩
  · unfold b blend
    rw [map_add,coeff_C_mul,coeff_C_mul,halfOne R d,halfOne G d,←eq,r.noLag,abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right hs.2.le cap.Vnn,mul_nonneg hs.1.le cap.Vnn,cap.Vnn]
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


lemma Zone.shrink (z : Zone h d n W x) (a : Scale h d n y t) {i j : ℕ} (l : j ≤ i) :
    t^i ≤ (W*x)^j*(rate d)^i := by
  have k := z.wx
  have b : 0 ≤ W*x := mul_nonneg (by linarith [z.wp]) z.xp.le
  have r : t ≤ W*x*rate d := by
    apply (z.st a).trans
    rw [rate,←mul_div_assoc]
    have := z.dp
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right z.wd z.xp.le, mul_nonneg z.dp.le z.xp.le]
  apply (pow_le_pow_left₀ a.tp.le r i).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one b (by linarith) l)
    (pow_nonneg (bench z.hd).tp.le _)

lemma Zone.residue (z : Zone h d n W x) (a : Scale h d n y t) (b : Good p n y h)
    (q : Limits d n p) {j} (ji : 1 ≤ j) (jh : j ≤ h) :
    |(j+1:ℝ)*ac p (j+1) - n*ac p j + coeff 1 p*ac p (j-1)| ≤
      (W*x)^2*(2*n)*ac p j := by
  let f := fun i => (-1:ℝ)^i*coeff i p*ac p (j-i)
  have front (f : ℕ → ℝ) : (∑ i ∈ range (j+1), f i) =
      (∑ i ∈ range (j-1), f (i+1+1)) + f 1 + f 0 := by
    rw [sum_range_succ',show range j = range (j-1+1) by rw [Nat.sub_add_cancel ji],sum_range_succ']
  have l : (j+1:ℝ)*ac p (j+1) - n*ac p j + coeff 1 p*ac p (j-1) =
      ∑ i ∈ range (j-1), f (i+1+1) := by
    rw [recA,front];simp [f,q.1]
  have t' : (∑ i ∈ range (j-1), coeff (i+1+1) p*rate d^(i+1+1)) ≤ 2*n := by
    have w := q.cold z.hd j z.np
    unfold ev at w;rw [front] at w
    have := q.2.1.nn 0
    have v := mul_nonneg (q.2.1.nn 1) (bench z.hd).tp.le
    simp only [pow_zero,pow_one,mul_one] at w
    linarith
  rw [l]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t' (sq_nonneg (W*x))) (b.1 _ jh).le)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have h' := mem_range.mp hi
  let r := i+1+1
  have nn := q.2.1.nn r
  have y' := mul_le_mul_of_nonneg_left ((a.back b le_rfl jh r (by unfold r; omega)).trans
    (mul_le_mul_of_nonneg_left (z.shrink a (show 2 ≤ r by unfold r;omega)) (b.1 _ jh).le)) nn
  change |(-1:ℝ)^r*coeff r p*ac p (j-r)| ≤ _
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg nn,abs_of_pos (b.1 _ (by omega))]
  exact y'.trans (le_of_eq (by unfold r;ring))
