module
public import Series
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Period
@[expose] public section
noncomputable section
namespace Two
open Boundary PowerSeries
set_option maxHeartbeats 1800000
def R : S := 1-X
def g : S := geom 1
def Y : S := X*g^2
def K (k : ℕ) : S := (1+X)*g*R^(2*k)
lemma cancel : R*g=1 := by
  unfold R g geom
  rw [mul_one,PowerSeries.mul_inv_cancel _ (by simp)]

lemma skip (k : ℕ) : coeff (k+1) (K (k+1)) = 0 := by
  let t := k+1
  have key : (t:S) * K t = (t:S) * R^(2*t) - X*derivative (R^(2*t)) := by
    rw [K,derivative_pow, show derivative R = -1 by simp [R]]
    have l : R^(2*t)=R^(2*t-1)*R := by rw [←pow_succ];congr 1
    rw [l]
    push_cast
    rw [show (t:S)*((1+X)*g*(R^(2*t-1)*R)) = (t:S)*(1+X)*R^(2*t-1)*(R*g) by ring,cancel]
    unfold R
    ring
  have h := congrArg (coeff t) key
  simp only [map_sub,coeff_natCast_mul] at h
  change (↑(k+1 : ℕ):ℝ)*coeff (k+1) (K (k+1)) = _ - coeff (k+1) (X*derivative (R^(2*t))) at h
  rw [coeff_succ_X_mul,coeff_derivative] at h
  unfold t at h
  push_cast at h
  exact (mul_eq_zero.mp (show ((k:ℝ)+1)*coeff (k+1) (K (k+1)) = 0 by linarith)).resolve_left (by positivity)

def pulls (f : S → S) : Prop := ∀ k, coeff k (K k*f Y) = coeff k (f X)
inductive Word : (S → S) → Prop
  | one : Word (fun _ => 1)
  | add {f h} : Word f → Word h → Word (fun x => f x + h x)
  | shift {f} : Word f → Word (fun x => x * f x)
lemma Word.mul {f h} (a : Word f) (b : Word h) : Word (fun x => f x * h x) := by
  induction a with
  | one => simpa
  | add _ _ i j => simp only [add_mul]; exact .add i j
  | shift _ i => simp only [mul_assoc]; exact .shift i

theorem transfer {f : S → S} (a : Word f) : pulls f := by
  induction a with
  | one =>
    rintro (_|k)
    · simp [K,g]
    · simp [skip,coeff_one]
  | add _ _ i j =>
    intro k
    rw [mul_add,map_add,map_add,i k,j k]
  | shift _ i =>
    rintro (_|k)
    · simp [Y]
    have v : K (k+1)*Y = X*K k := by
      unfold K Y
      rw [Nat.mul_add,pow_add,mul_one]
      calc
        _ = X*((1+X)*g*R^(2*k))*(R*g)^2 := by ring
        _ = _ := by rw [cancel];ring
    rw [← mul_assoc,v,mul_assoc,coeff_succ_X_mul,coeff_succ_X_mul,i k]

def pathZ : ℕ → S → S
  | 0, _ => 1
  | 1, x => 1+x
  | j+2, x => pathZ (j+1) x + x*pathZ j x

def cycleZ (j : ℕ) (x : S) := pathZ (j-1) x + x*pathZ (j-3) x
def many (f : ℕ → S → S) (ls : List ℕ) (x : S) := (ls.map fun j => f j x).prod

lemma wp (e : ℕ) : Word (pathZ e) := by
  induction e using Nat.twoStepInduction with
  | zero => exact .one
  | one =>
    have h := Word.add .one (.shift .one)
    simpa [show pathZ 1 = fun x => 1+x by rfl] using h
  | more i a b => exact .add b (.shift a)
lemma wc (e : ℕ) : Word (cycleZ e) := .add (wp _) (.shift (wp _))
lemma wm {f : ℕ → S → S} (h : ∀ i, Word (f i)) (ls : List ℕ) :
    Word (many f ls) := by
  induction ls with
  | nil => exact .one
  | cons a ls ih => exact (h a).mul ih

def p (e : ℕ) := R^e * pathZ e Y
lemma bez : R^2 * Y = X := by
  unfold Y
  rw [show R^2*(X*g^2) = X*(R*g)^2 by ring,cancel];ring

lemma prec (e : ℕ) : p (e+2) = R*p (e+1)+X*p e := by
  unfold p
  rw [pathZ]
  calc
    _ = R*(R^(e+1)*pathZ (e+1) Y)+ R^2*Y * (R^e*pathZ e Y) := by ring
    _ = _ := by rw [bez]

lemma p0 : p 0 = 1 := by simp [p,pathZ]
lemma p1 : R*p 1=1-X+X^2 := by
  rw [p,pathZ,pow_one,← mul_assoc,←pow_two,mul_add,mul_one,bez]
  unfold R; ring

lemma plus2 (j : ℕ) : p (j+2) = 1 + X^2 * p j := by
  induction j using Nat.twoStepInduction with
  | zero => rw [prec,p1,p0];ring
  | one =>
    rw [prec,prec,p1,p0]
    have v := p1
    unfold R at *
    linear_combination X*v
  | more i a b =>
    rw [prec (i+2),show p (i+2+1)=1+X^2*p (i+1) from b]
    conv_rhs => rw [prec i]
    rw [a]
    unfold R;ring

lemma ppos (e : ℕ) : Pos (p e) ∧ (0 < e → (1+X^2:S) ≪ₚ p e) := by
  have xx := posX.powP 2
  have u := pos1.addP xx
  induction e using Nat.twoStepInduction with
  | zero => simp [p0,pos1]
  | one =>
    have f : p 1 = (1+X^2) + X^3*g := by
      calc
        _ = (R*p 1)*g := by rw [mul_right_comm,cancel,one_mul]
        _ = (1+X^2)*(R*g)+X^3*g := by rw [p1];unfold R;ring
        _ = _ := by rw [cancel,mul_one]
    rw [f]
    have v := (posX.powP 3).mulP (geom_pos pos1)
    exact ⟨u.addP v,fun _ => u.tail v⟩
  | more i a b =>
    rw [plus2]
    have o : (1:S) ≪ₚ p i := by
      by_cases h : i=0
      · rw [h,p0]; exact .refl _
      exact (pos1.tail xx).trans (a.2 (by omega))
    exact ⟨pos1.addP (xx.mulP a.1),fun _ => (Dom.refl 1).add (by simpa using o.scale xx)⟩

lemma ceven (e : ℕ) (he : 4 ≤ e) (h : e%2=0) :
    R^e * cycleZ e Y = 1+X^e := by
  have mid (j : ℕ) : R^(j+3) * cycleZ (j+3) Y = R*(p (j+2)+X*p j) := by
    simp only [cycleZ,Nat.add_sub_cancel,show j+3-1=j+2 by omega]
    unfold p
    calc
      _ = R*(R^(j+2)*pathZ (j+2) Y+R^2*Y*(R^j*pathZ j Y)) := by ring
      _ = _ := by rw [bez]
  have core (i : ℕ) : R*(p (2*i+3) + X*p (2*i+1)) = 1 + X^(2*i+4) := by
    induction i with
    | zero =>
      change R*(p (1+2)+X*p 1)=1+X^4
      rw [plus2]
      calc
        _ = R+(X^2+X)*(R*p 1) := by ring
        _ = _ := by rw [p1]; unfold R;ring
    | succ i ih =>
      rw [show 2*(i+1)+3=2*i+3+2 by omega,show 2*(i+1)+1=2*i+1+2 by omega,plus2 (2*i+1),plus2 (2*i+3)]
      calc
        _ = R*(1+X) + X^2*(R*(p (2*i+3)+X*p (2*i+1))) := by ring
        _ = _ := by rw [ih];unfold R; ring
  obtain ⟨i,rfl⟩ : ∃ i, e=2*i+4 := ⟨e/2-2,by omega⟩
  exact (mid (2*i+1)).trans (core i)
