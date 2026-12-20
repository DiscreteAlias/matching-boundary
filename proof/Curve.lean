module
public import Path
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section
noncomputable section
open Finset PowerSeries
open scoped Classical
namespace Boundary

def step (p a : S) : S := PowerSeries.mk fun j => -coeff j (p*a)/(j+1:ℝ)
lemma existsSolution (p : S) : ∃ a : S, a = 1 + X * step p a := by
  obtain ⟨g,q⟩ := fixed (fun _ : Unit => (1:S)) (fun f _ => step p (f ())) (by
    intro j f g e i
    unfold step
    rw [coeff_mk,coeff_mk,mult_eq (a:=p) (b:=p) (n:=j) (fun _ _ => rfl) (e ())])
  exact ⟨g (),q ()⟩
def sol (p : S) := (existsSolution p).choose
@[simp] lemma start (p : S) : constantCoeff (sol p) = 1 := by
  rw [show sol p = 1 + X*step p (sol p) from (existsSolution p).choose_spec]; simp
lemma advance (p : S) (j : ℕ) :
    coeff (j+1) (sol p) = -coeff j (p*sol p)/(j+1:ℝ) := by
  conv_lhs => rw [show sol p = 1 + X*step p (sol p) from (existsSolution p).choose_spec]
  simp [coeff_succ_X_mul,coeff_one,step]
lemma de (p : S) : PowerSeries.derivative (sol p) = -(p*sol p) := by
  ext j; rw [coeff_derivative,advance,div_mul_cancel₀ _ (by positivity),map_neg]
def halfP {α : Type} [Fintype α] (G : Board α) := C (1/2:ℝ)*G.press
lemma endpoint {α : Type} [Fintype α] (G : Board α) : sol (halfP G) = G.Z ∅ := by
  ext j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp
    | succ j =>
      have t := mult_eq (a:=halfP G) (b:=halfP G) (n:=j) (fun _ _ => rfl)
        (show ∀ i, i ≤ j → coeff i (sol (halfP G)) = coeff i (G.Z ∅) from fun i hi => ih i (by omega))
      rw [advance,t,halfP,mul_assoc,coeff_C_mul,G.pressZ,Board.Z,coeff_mk,pow_succ]
      field_simp
def blend (p q : S) (s : ℝ) := C (1-s)*p+C s*q
lemma blD (p q : S) (j : ℕ) (s : ℝ) :
    HasDerivAt (fun t => coeff j (blend p q t)) (coeff j (q-p)) s := by
  simp only [blend,map_add,coeff_C_mul]
  rw [map_sub]
  refine ((((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id' s)).mul_const (coeff j p)).add
    ((hasDerivAt_id' s).mul_const (coeff j q))).congr_deriv ?_
  ring
set_option maxHeartbeats 700000 in
lemma curve (p q r : S) (z : constantCoeff r = 0) (dr : PowerSeries.derivative r = p-q)
    (j : ℕ) (s : ℝ) : HasDerivAt (fun t => coeff j (sol (blend p q t)))
    (coeff j (r*sol (blend p q s))) s := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simpa [z] using hasDerivAt_const s (1:ℝ)
    | succ j =>
      let u := blend p q s
      let a := sol u
      have g : HasDerivAt (fun t => coeff j (blend p q t * sol (blend p q t)))
          (coeff j ((q-p)*a+u*(r*a))) s := by
        simp only [map_add,Boundary.conv (blend _ _ _) _,Boundary.conv (q-p) _,Boundary.conv u _,← sum_add_distrib]
        apply HasDerivAt.fun_sum (A:=fun i t => coeff i (blend p q t) * coeff (j-i) (sol (blend p q t)))
        exact fun i _ => (blD p q i s).mul (ih (j-i) (by omega))
      simp only [advance]
      apply (g.neg.div_const (↑j+1)).congr_deriv
      have eq : PowerSeries.derivative (r*a) = -((q-p)*a+u*(r*a)) := by
        rw [Derivation.leibniz,dr,show PowerSeries.derivative a = -(u*a) from de u]
        simp only [smul_eq_mul]; ring
      have e := congrArg (coeff j) eq
      rw [coeff_derivative,map_neg] at e
      exact (div_eq_iff (by positivity : (↑j+1:ℝ) ≠ 0)).mpr e.symm

def integ (u : S) := X*(X*(PowerSeries.mk fun i => coeff i u/(i+2:ℝ)))
lemma di (u : S) : PowerSeries.derivative (integ u) = X*u := by
  ext j; rw [coeff_derivative,integ,coeff_succ_X_mul]
  cases j with
  | zero => simp
  | succ j =>
    rw [coeff_succ_X_mul,coeff_mk,coeff_succ_X_mul,Nat.cast_succ]
    rw [show (↑j+1+1:ℝ) = ↑j+2 by ring,div_mul_cancel₀ _ (by positivity)]

def ac (p : S) (i : ℕ) := (-1:ℝ)^i * coeff i (sol p)
lemma signprod (j i : ℕ) (hi : i ≤ j) : (-1:ℝ)^j = (-1:ℝ)^i * (-1:ℝ)^(j-i) := by
  rw [←pow_add,Nat.add_sub_of_le hi]
variable {α β : Type} [Fintype α] [Fintype β] {d : ℕ} {G : Board α} {R : Board β}
def Limits (d : ℕ) (n : ℝ) (p : S) :=
  constantCoeff p = n ∧ Pos p ∧ p ≪ₚ C n * (U d * U d)
lemma boundsP (cap : G.Cap d) : Limits d G.size (halfP G) := by
  have t := posC (show (0:ℝ) ≤ 1/2 by norm_num)
  refine ⟨by simp [halfP],t.mulP cap.pressBounds.1,?_⟩
  apply (cap.pressBounds.2.scale t).trans
  rw [←mul_assoc,←map_mul,show (1/2:ℝ)*(2*G.size)=G.size by ring]
  exact Dom.refl _
lemma Limits.mix {n s : ℝ} {p q : S} (a : Limits d n p) (b : Limits d n q)
    (l : 0 ≤ s) (u : s ≤ 1) : Limits d n (blend p q s) := by
  have x := posC (sub_nonneg.mpr u)
  have y := posC l
  refine ⟨by simp [blend,a.1,b.1]; ring,(x.mulP a.2.1).addP (y.mulP b.2.1),?_⟩
  apply ((a.2.2.scale x).add (b.2.2.scale y)).trans
  rw [←add_mul,←map_add,sub_add_cancel,map_one,one_mul]; exact Dom.refl _

def term (h : ℕ) (u v p : S) (i : ℕ) : ℝ :=
  (-1:ℝ)^i * (coeff i u - coeff i v) / (i+2:ℝ) * ac p (h-i)

set_option maxHeartbeats 600000 in
theorem interpolate (cap : G.Cap d) (r : R.Full d) (eq : G.size = R.size) (h : ℕ) :
    ∃ p, Limits d G.size p ∧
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
  refine ⟨b s,nr.mix (boundsP cap) hs.1.le hs.2.le,?_⟩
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
