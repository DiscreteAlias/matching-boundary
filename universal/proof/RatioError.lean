module
public import Estimate
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
open Boundary Boundary.Board
namespace Universal.Bridge
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {d : ℕ} {M : ℝ}

namespace Test
variable (z : Test d M)
def c (d j : ℕ) := (j+2:ℝ)*p d
def raw (j : ℕ) := (1-c d j*z.x)*z.H j-z.m+
    p d*z.x^3*coeff 1 z.P*z.r (j+1) -
    p d*z.x^4*coeff 2 z.P*z.r (j+1)*z.r (j+2) +
    p d*z.x^5*coeff 3 z.P*z.r (j+1)*z.r (j+2)*z.r (j+3)
lemma rawBd (j : ℕ) (hj : j ≤ 6) : Bd (fun z : Test d M => z.raw j/z.x^4) := by
  apply ((((Bd.fixe (width d)).mul bxr).pow 4).mul ((Bd.fixe 2).mul bm)).dom
  intro z
  let i := z.h-j-1
  have e : 3 ≤ i := by unfold i;have := z.hh;omega
  have u := z.tr.band.residue4 z.tr.scale (z.tr.scale.good z.tr.bound) z.tr.bound
    e (show i ≤ z.h by unfold i;omega)
  have t : (i:ℝ)+1 = z.k-(j+2:ℝ) := by
    unfold i k;rw [Nat.cast_sub (by have := z.hh;omega),Nat.cast_sub (by have := z.hh;omega)]
    push_cast;ring
  rw [t,show i+1=z.h-j by unfold i;have := z.hh;omega,
      show i-1=z.h-(j+2) by unfold i;omega,show i-2=z.h-(j+3) by unfold i;omega,
      show i-3=z.h-(j+4) by unfold i;omega,show i=z.h-(j+1) by unfold i;omega] at u
  change |(z.k-(j+2:ℝ))*z.A j-z.n*z.A (j+1)+coeff 1 z.P*z.A (j+2)-
    coeff 2 z.P*z.A (j+3)+coeff 3 z.P*z.A (j+4)| ≤ _ * z.A (j+1) at u
  have pp := pp z.hd
  have xp := z.xp
  have aa := z.Ap (j+1)
  have eq : z.raw j*z.A (j+1) = p d*z.x^2*
      ((z.k-(j+2:ℝ))*z.A j-z.n*z.A (j+1)+coeff 1 z.P*z.A (j+2)-
        coeff 2 z.P*z.A (j+3)+coeff 3 z.P*z.A (j+4)) := by
    rw [raw,m,c,z.link (j+3),z.link (j+2),z.link (j+1)]
    have u : z.H j*z.A (j+1) = z.x*z.A j := div_mul_cancel₀ _ aa.ne'
    have v : p d*z.k*z.x=1 := mul_one_div_cancel (mul_pos pp z.kp).ne'
    linear_combination (1-(j+2:ℝ)*p d*z.x)*u - z.x*z.A j*v
  apply le_of_mul_le_mul_right _ aa
  rw [abs_div,abs_pow,abs_of_pos xp,div_mul_eq_mul_div,←abs_of_pos aa,←abs_mul,eq,
      abs_mul,abs_of_pos aa,abs_of_pos (show 0 < p d*z.x^2 by positivity)]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u (by positivity))
    (pow_nonneg xp.le 4)).trans
  apply le_of_eq
  unfold m
  field_simp
  <;> ring

def tail (j : ℕ) := z.raw j/z.x^4 -
  3*a1 (qd d)*z.θ*p d*z.r (j+1)*z.r (j+2) -
  z.e*p d*z.x*z.r (j+1)*z.r (j+2)*z.r (j+3)
lemma bt (j : ℕ) (hj : j ≤ 6) : Bd (fun z : Test d M => z.tail j) := by
  have e : Bd (fun z : Test d M => z.e) := Bd.use fun z => z.be
  have t := rawBd (M:=M) (d:=d) j hj
  unfold tail
  with_reducible repeat' first | apply Bd.fixe | assumption | exact bx | exact ws | exact bm | exact wt | apply bh;omega | apply br;omega | apply Bd.add | apply Bd.mul | apply Bd.div | apply Bd.pow | apply Bd.sub | apply Bd.neg

def rpair (j : ℕ) := z.m*z.r (j+1)
def rtriple (j : ℕ) := z.rpair j*z.r (j+2)
def g (j : ℕ) := 2*qd d*p d*z.θ*z.r (j+1) -
  w4 (qd d) z.θ*z.rtriple j*z.r (j+3)
lemma expandH (j : ℕ) : z.H j = 1+z.x*(b d+c d j*z.H j-t2 (qd d)*z.rpair j +
    z.x*(p d*z.s+t3 (qd d)*z.rtriple j) + z.x^2*z.g j + z.x^3*z.tail j) := by
  have t : z.tail j*z.x^4 = z.raw j -
      3*a1 (qd d)*z.θ*p d*z.r (j+1)*z.r (j+2)*z.x^4 -
      z.e*p d*z.x*z.r (j+1)*z.r (j+2)*z.r (j+3)*z.x^4 := by
    rw [tail,sub_mul,sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ z.xp.ne')]
  rw [raw,z.one,z.two,z.three] at t
  unfold g rtriple rpair
  have e := z.mx
  unfold m at *
  linear_combination e-t
end Test
