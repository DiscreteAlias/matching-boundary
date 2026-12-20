module
public import Remainder
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary
variable {h d : ℕ} {n x W y t : ℝ} {p u v : S}
set_option maxHeartbeats 1200000

structure Track (h d : ℕ) (n W x y t : ℝ) (p : S) : Prop where
  band : Zone h d n W x
  scale : Scale h d n y t
  bound : Limits d n p
  first : |coeff 1 p - (2*d-1:ℝ)*n| ≤ 2*((d:ℝ)-1)
def stepQ (p : S) (n : ℝ) (j : ℕ) := n*ac p j / ac p (j+1)
def scaleFee (d : ℕ) (W : ℝ) := 32*W^2+300*(d:ℝ)^2+64*d

/-- A ratio multiplied by the edge count. -/
structure Rough (h d : ℕ) (a : ℝ) : Prop where
  low : (h:ℝ) ≤ 2*a
  high : a ≤ 2*(h:ℝ)
  pos : 0 ≤ a
  near : |a-h| ≤ 50*(d:ℝ)

lemma Rough.product {a b} (i : Rough h d a) (j : Rough h d b) :
    |a*b-h*(h:ℝ)| ≤ 150*d*(h:ℝ) := by
  rw [show a*b-h*(h:ℝ) = a*(b-h)+(a-h)*h by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg i.pos,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) h)]
  linarith only [mul_le_mul i.high j.near (abs_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right i.near (Nat.cast_nonneg (α:=ℝ) h)]

lemma rough_scalar {u j : ℝ} (z : Zone h d n W x)
    (p : 0 < u) (l : (1-3*d*x)*u ≤ j) (r : j ≤ (1+3*d*x)*u)
    (a : (h:ℝ) ≤ j+3) (b : j ≤ h) : Rough h d u := by
  have i := mul_le_mul_of_nonneg_right z.dx p.le
  have hi : u ≤ 2*h := by linarith
  have h' : (h:ℝ) ≤ 3*u := by linarith [z.hn]
  have q := mul_le_mul_of_nonneg_left hi (mul_nonneg z.dp.le z.xp.le)
  have w := mul_le_mul_of_nonneg_left z.hx z.dp.le
  have low : (h:ℝ) ≤ 2*u := by
    have zz := mul_le_mul_of_nonneg_left (show (d:ℝ)*x ≤ 1/1024 from z.dx) (Nat.cast_nonneg (α:=ℝ) h)
    have xx : (h:ℝ) ≥ 8 := by
      have tt := mul_le_mul_of_nonneg_left z.dx (Nat.cast_nonneg (α:=ℝ) h)
      rw [←z.nx] at tt ⊢
      linarith [z.lo]
    linarith
  refine ⟨low,hi,p.le,abs_le.mpr ?_⟩
  constructor <;> linarith [z.dr]

namespace Track
variable (tr : Track h d n W x y t p)
include tr
lemma pos {i} (l : i ≤ h) : 0 < ac p i := (tr.scale.good tr.bound).1 _ l
lemma step_eq {j} (l : j < h) :
    stepQ p n j*ac p (j+1) = n*ac p j := div_mul_cancel₀ _ (tr.pos l).ne'
lemma basic {j : ℕ} (l : j < h) (r : h ≤ j+4) : Rough h d (stepQ p n j) := by
  have z := tr.band
  have i := tr.step_eq l
  have a := tr.pos l
  have b := tr.pos (le_of_lt l)
  have x1 := z.sy tr.scale
  obtain ⟨u,v⟩ := (tr.scale.good tr.bound).2 _ l
  rw [x1] at u v
  have p' := z.np
  apply rough_scalar (j:=(j:ℝ)+1) z (by unfold stepQ; positivity)
  · apply le_of_mul_le_mul_right _ a;rw [mul_assoc,i];linarith only [u]
  · apply le_of_mul_le_mul_right _ a;rw [mul_assoc _ (stepQ _ _ _),i];linarith only [v]
  · have : (h:ℝ) ≤ (j:ℝ)+4 := by exact_mod_cast r
    linarith
  exact_mod_cast l

lemma middle {j : ℕ} (l : j < h) (r : h ≤ j+3) (ji : 1 ≤ j) :
    |n*(stepQ p n j-((j:ℝ)+1)) - (coeff 1 p)*stepQ p n (j-1)*stepQ p n j/n| ≤
      n*(W*x)^2*2*(stepQ p n j) := by
  have z := tr.band
  have i := tr.step_eq l
  have w := tr.step_eq (show j-1 < h by omega)
  rw [Nat.sub_add_cancel ji] at w
  have m := z.residue tr.scale (tr.scale.good tr.bound) tr.bound ji l.le
  have np := z.np
  have p0 := tr.pos l
  apply le_of_mul_le_mul_right _ p0
  rw [←abs_of_pos p0,←abs_mul,abs_of_pos p0]
  rw [mul_assoc _ (stepQ p n j),i]
  have id : (n*(stepQ p n j-((j:ℝ)+1)) - (coeff 1 p)*stepQ p n (j-1)*stepQ p n j/n)*ac p (j+1) =
      -(n*(((j:ℝ)+1)*ac p (j+1) - n*ac p j + coeff 1 p*ac p (j-1))) := by
    field_simp
    linear_combination (n^2-coeff 1 p*stepQ p n (j-1))*i - n*coeff 1 p*w
  rw [id,abs_neg,abs_mul,abs_of_pos np]
  linarith only [mul_le_mul_of_nonneg_left m np.le]

lemma fine {j : ℕ} (l : j < h) (r : h ≤ j+3) :
    |stepQ p n j-((j:ℝ)+1)-(2*d-1:ℝ)*h*x| ≤ scaleFee d W*x := by
  have z := tr.band
  have ji : 1 ≤ j := by have := z.hh;omega
  let u := stepQ p n j
  let v := stepQ p n (j-1)
  let A := (2*d-1:ℝ)
  have i : Rough h d u := tr.basic l (by omega)
  have w : Rough h d v := tr.basic (by omega) (by omega)
  have np := z.np
  have ap : 0 ≤ A := by unfold A;linarith [z.dr]
  have q : |n*(u-((j:ℝ)+1))-coeff 1 p*v*u/n| ≤ 32*W^2*h := by
    apply (tr.middle l r ji).trans
    have f := mul_le_mul z.hi i.high i.pos (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left f (sq_nonneg W)]
  have b : |coeff 1 p*v*u/n-A*(v*u)| ≤ 64*(d:ℝ) := by
    rw [show coeff 1 p*v*u/n-A*(v*u) = (coeff 1 p-A*n)*(v*u/n) by field_simp,
      abs_mul,abs_of_nonneg (div_nonneg (mul_nonneg w.pos i.pos) np.le)]
    have b1 : v*u/n ≤ 32 := by
      apply (div_le_iff₀ np).mpr
      have hu := mul_le_mul w.high i.high i.pos (by positivity)
      rw [←z.nx] at hu
      linarith only [hu,mul_le_mul_of_nonneg_left z.hi np.le]
    have m : |coeff 1 p-A*n| ≤ 2*(d:ℝ) := tr.first.trans (by linarith)
    linarith only [mul_le_mul m b1 (div_nonneg (mul_nonneg w.pos i.pos) np.le) (by positivity)]
  have c : |A*(v*u)-A*(h*(h:ℝ))| ≤ 300*(d:ℝ)^2*h := by
    rw [←mul_sub,abs_mul,abs_of_nonneg ap]
    linarith only [mul_le_mul (show A ≤ 2*(d:ℝ) by unfold A; linarith)
       (w.product i) (abs_nonneg _) (by positivity)]
  apply le_of_mul_le_mul_right _ np
  rw [←abs_of_pos np,←abs_mul,abs_of_pos np]
  change |(u-((j:ℝ)+1)-A*h*x)*n| ≤ _
  rw [show (u-((j:ℝ)+1)-A*h*x)*n = n*(u-((j:ℝ)+1))-A*(h*(h:ℝ)) by
      linear_combination -(A*h)*z.nx,mul_right_comm (scaleFee d W),mul_assoc _ n,z.nx]
  have e := abs_sub_le (n*(u-((j:ℝ)+1))) (coeff 1 p*v*u/n) (A*(v*u))
  have f := abs_sub_le (n*(u-((j:ℝ)+1))) (A*(v*u)) (A*(h*(h:ℝ)))
  unfold scaleFee
  linarith only [e,f,q,b,c,mul_le_mul_of_nonneg_left z.hn z.dp.le,z.dp]
