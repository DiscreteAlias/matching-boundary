module
public import Slope
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary
variable {h d : ℕ} {n x W y t : ℝ} {p u v : S}
set_option maxHeartbeats 1200000

variable {a b c : ℝ}
def pairFee (d : ℕ) (W : ℝ) := ((d:ℝ)-1)*(16*scaleFee d W+2500*(d:ℝ)^2) +
   80*(2*(d:ℝ)-1)*W
def cubeFee (d : ℕ) (W : ℝ) := 2400*((d:ℝ)-1)*d+80*W+200*d
def centerFee (d : ℕ) (W : ℝ) := 100*((d:ℝ)-1)*(3*d-2)*d +
  ((d:ℝ)-1)/2*pairFee d W + 4*((d:ℝ)-1)^2*cubeFee d W

structure Terms (h d : ℕ) (n W x a b c : ℝ) extends Zone h d n W x where
  one : Rough h d a
  two : Rough h d b
  three : Rough h d c
  u : |a-h-(2*d-1:ℝ)*h*x| ≤ scaleFee d W*x
  v : |b-((h:ℝ)-1)-(2*d-1:ℝ)*h*x| ≤ scaleFee d W*x

def bulk (d : ℕ) (n a b c : ℝ) :=
    2*((d:ℝ)-1)*(n-(3*d-2)*a) - ((d:ℝ)-1)^2/2*(a*b) +
    4*((d:ℝ)-1)^3*(a*b/n*c)

namespace Terms
variable (s : Terms h d n W x a b c)
include s
lemma pair :
    |((d:ℝ)-1)*(a*b-h*(h-1:ℝ)) - 8*(2*d-1:ℝ)*h| ≤ pairFee d W := by
  let A := (2*d-1:ℝ)
  have ap : 0 ≤ A := by unfold A;linarith [s.dr]
  have dp : (0:ℝ) ≤ d-1 := by linarith [s.dr]
  have ep : 0 ≤ scaleFee d W := by unfold scaleFee;positivity
  have a1 : |a*b-h*(h-1:ℝ)-2*A*h*h*x| ≤ 16*scaleFee d W+2500*(d:ℝ)^2 := by
    have id : a*b-h*(h-1:ℝ)-2*A*h*h*x =
        (a-h-A*h*x+(b-((h:ℝ)-1)-A*h*x))*h+(a-h)*(b-h) := by ring
    rw [id]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) h)]
    have l := (abs_add_le _ _).trans (add_le_add s.u s.v)
    apply add_le_add
    · unfold A
      linarith only [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) h),
        mul_le_mul_of_nonneg_left s.hx ep]
    linarith only [mul_le_mul s.one.near s.two.near (abs_nonneg _) (by positivity)]
  have a2 : |((d:ℝ)-1)*(h*x)-4| ≤ 5*W*x := by
    rw [←s.nx]; simpa only [pow_two,←mul_assoc] using s.near
  have wp : 0 ≤ W := by linarith [s.wp]
  change |((d:ℝ)-1)*(a*b-h*(h-1:ℝ)) - 8*A*h| ≤ _
  rw [show ((d:ℝ)-1)*(a*b-h*(h-1:ℝ)) - 8*A*h =
    ((d:ℝ)-1)*(a*b-h*(h-1:ℝ)-2*A*h*h*x)+2*A*h*(((d:ℝ)-1)*(h*x)-4) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg dp,abs_of_nonneg (show 0 ≤ 2*A*h by positivity)]
  apply add_le_add (mul_le_mul_of_nonneg_left a1 dp)
  change _ ≤ 80*A*W
  linarith only [mul_le_mul_of_nonneg_left a2 (show 0 ≤ 2*A*h by positivity),
    mul_le_mul_of_nonneg_left s.hx (mul_nonneg ap wp)]

lemma cube : |((d:ℝ)-1)*(a*b/n*c)-4*h| ≤ cubeFee d W := by
  have np := s.np
  have dp : (0:ℝ) ≤ d-1 := by linarith [s.dr]
  have wp : 0 ≤ W := by linarith [s.wp]
  have l : |a*b/n-n*x^2| ≤ 150*d*x := by
    rw [show a*b/n-n*x^2 = (a*b-h*(h:ℝ))/n by rw [←s.nx]; field_simp,abs_div,abs_of_pos np]
    apply (div_le_iff₀ np).mpr
    apply (s.one.product s.two).trans;rw [←s.nx]; exact le_of_eq (by ring)
  have e : |((d:ℝ)-1)*(a*b/n)-4| ≤ ((d:ℝ)-1)*(150*d*x)+5*W*x := by
    rw [show ((d:ℝ)-1)*(a*b/n)-4 =
      ((d:ℝ)-1)*(a*b/n-n*x^2)+(((d:ℝ)-1)*(n*x^2)-4) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg dp]
    exact add_le_add (mul_le_mul_of_nonneg_left l dp) s.near
  rw [show ((d:ℝ)-1)*(a*b/n*c)-4*h = (((d:ℝ)-1)*(a*b/n)-4)*c+4*(c-h) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg s.three.pos,abs_of_pos (show (0:ℝ)<4 by norm_num)]
  unfold cubeFee
  linarith only [mul_le_mul e s.three.high s.three.pos ((abs_nonneg _).trans e),s.three.near,
    mul_le_mul_of_nonneg_left s.hx (mul_nonneg dp s.dp.le),mul_le_mul_of_nonneg_left s.hx wp]

theorem center :
    |bulk d n a b c - 2*((d:ℝ)-1)*(n-line d h)| ≤ centerFee d W := by
  let D := ((d:ℝ)-1)
  have dp : 0 ≤ D := by unfold D;linarith [s.dr]
  have t : 0 ≤ 3*(d:ℝ)-2 := by linarith [s.dr]
  let A := - (2*D*(3*d-2)*(a-h))
  let B := -(D/2*(D*(a*b-h*(h-1:ℝ))-8*(2*d-1:ℝ)*h))
  let C := 4*D^2*(D*(a*b/n*c)-4*h)
  have id : bulk d n a b c - 2*((d:ℝ)-1)*(n-line d h) = A+B+C := by
    unfold A B C D bulk line critical;ring
  rw [id]
  apply (abs_add_le _ _).trans
  unfold centerFee
  apply add_le_add
  · apply (abs_add_le _ _).trans
    unfold A B
    rw [abs_neg,abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ 2*D*(3*d-2) by positivity),abs_mul,
      abs_of_nonneg (show 0 ≤ D/2 by positivity)]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left s.pair (by positivity))
    unfold D
    linarith only [mul_le_mul_of_nonneg_left s.one.near
      (show 0 ≤ 2*((d:ℝ)-1)*(3*d-2) by exact mul_nonneg (mul_nonneg (by norm_num) dp) t)]
  unfold C
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*D^2)]
  exact mul_le_mul_of_nonneg_left s.cube (by positivity)

lemma weight : 1 ≤ 4*d*(a*b/n) ∧ a*b/n ≤ 32 ∧ 0 ≤ a*b/n := by
  have m := s.np
  refine ⟨?_,?_,div_nonneg (mul_nonneg s.one.pos s.two.pos) m.le⟩
  · rw [←mul_div_assoc]
    apply (le_div_iff₀ m).mpr
    have l := mul_le_mul s.one.low s.two.low (Nat.cast_nonneg (α:=ℝ) h) (by linarith [s.one.pos])
    rw [←s.nx] at l
    linarith only [mul_le_mul_of_nonneg_left l s.dp.le,mul_le_mul_of_nonneg_left s.lo m.le]
  apply (div_le_iff₀ m).mpr
  have l := mul_le_mul s.one.high s.two.high s.two.pos (by positivity)
  rw [←s.nx] at l
  linarith only [l,mul_le_mul_of_nonneg_left s.hi m.le]

lemma small3 : W*(c/n) ≤ 1/8 ∧ 10*((d:ℝ)-1)*(c/n) ≤ 1/8 := by
  have pp : 0 ≤ W := by linarith [s.wp]
  have l : c/n ≤ 2*x := (div_le_iff₀ s.np).mpr (by linarith [s.nx,s.three.high])
  have e : 0 ≤ c/n := div_nonneg s.three.pos s.np.le
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l pp,s.wx]
  linarith only [mul_le_mul_of_nonneg_left l s.dp.le,s.dx,e]
