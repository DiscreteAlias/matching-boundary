module
public import GraphInputs
public import ThresholdSigns
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
open Boundary Boundary.Board
namespace Universal.Bridge
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {d : ℕ} {M : ℝ}

def Bd {ι : Type*} (f : ι → ℝ) := ∃ b : ℝ, 0 ≤ b ∧ ∀ i, |f i| ≤ b
namespace Bd
variable {ι : Type*} {f g : ι → ℝ}
theorem fixe (a : ℝ) : Bd (fun _ : ι => a) := ⟨|a|,abs_nonneg _,fun _ => le_rfl⟩
theorem use {a : ℝ} (h : ∀ i, |f i| ≤ a) : Bd f :=
  ⟨|a|,abs_nonneg _,fun i => (h i).trans (le_abs_self a)⟩
theorem byEq (h : Bd f) (e : ∀ z, f z = g z) : Bd g := funext e ▸ h
theorem dom (h : Bd f) (e : ∀ z, |g z| ≤ f z) : Bd g := by
  obtain ⟨a,p,w⟩ := h
  exact ⟨a,p,fun z => (e z).trans ((le_abs_self _).trans (w z))⟩
theorem add (h : Bd f) (e : Bd g) : Bd (fun z => f z + g z) := by
  obtain ⟨a,p,w⟩ := h;obtain ⟨b,q,v⟩ := e
  exact ⟨a+b,by positivity,fun i => (abs_add_le ..).trans (add_le_add (w i) (v i))⟩
theorem sub (h : Bd f) (e : Bd g) : Bd (fun z => f z - g z) := by
  obtain ⟨a,p,w⟩ := h;obtain ⟨b,q,v⟩ := e
  exact ⟨a+b,by positivity,fun i => (abs_sub ..).trans (add_le_add (w i) (v i))⟩
theorem mul (h : Bd f) (e : Bd g) : Bd (fun z => f z * g z) := by
  obtain ⟨a,p,w⟩ := h;obtain ⟨b,q,v⟩ := e
  exact ⟨a*b,by positivity,fun i => by rw [abs_mul];exact mul_le_mul (w i) (v i) (abs_nonneg _) p⟩
theorem pow (h : Bd f) (n : ℕ) : Bd (fun z => f z ^ n) := by
  obtain ⟨a,p,w⟩ := h
  exact ⟨a^n,by positivity,fun z => by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (w z) _⟩
theorem div (h : Bd f) (a : ℝ) : Bd (fun z => f z / a) := by
  simp only [div_eq_mul_inv]
  exact h.mul (fixe _)
theorem neg (h : Bd f) : Bd (fun z => -f z) := by
  exact ((fixe (-1)).mul h).byEq fun z => by ring
end Bd
def p (d : ℕ) := qd d/4
def b (d : ℕ) := 3-9*p d
def t2 (q : ℝ) := 2*q+1
def w4 (q θ : ℝ) := t4 q-(1-θ)*q^2
def a1 (q : ℝ) := q*(3*q+1)
def c6 (q : ℝ) := (134*q^3-12*q^2+10*q)/3
def c7 (q : ℝ) := 2*(756*q^4-196*q^3+196*q^2-28*q)/7
def head0 (q s D : ℝ) := D/8-73*q^3/24+q^2*s/4+15*q^2/4-4*q/3
def head1 (q s D θ : ℝ) := -D*q+713*q^4/24-9*q^3*s/4-q^3*θ-1175*q^3/24+3*q^2*s/4+89*q^2/3-14*q/3
structure Test (d : ℕ) (M : ℝ) where
  hd : 4 ≤ d
  h : ℕ
  hh : 24 ≤ h
  n : ℝ
  y : ℝ
  t : ℝ
  P : S
  tr : Track h d n (width d) (h/n) y t P
  u : S
  v : S
  cost : Cost d (2*qd d) (2*n*(qd d)^2) u v
  s : ℝ
  win : n = mainTerm d (h+2)+s
  bs : |s| ≤ M
  θ : ℝ
  th : 0 ≤ θ ∧ θ ≤ 1
  D : ℝ
  bd : |D| ≤ M
  e : ℝ
  be : |e| ≤ M
  one : coeff 1 P = t2 (qd d)*n-2*qd d*θ
  two : coeff 2 P = t3 (qd d)*n-3*a1 (qd d)*θ
  three : coeff 3 P = w4 (qd d) θ*n+e
  first : coeff 1 u - coeff 1 v = 6*a1 (qd d)
  hv2 : coeff 2 v = 2*qd d^2*n-D
  hv3 : coeff 3 v = 20*qd d^3*n-10*qd d*D
  hv4 : |coeff 4 v - l6 (qd d)*n| ≤ M
  hv5 : |coeff 5 v - l7 (qd d)*n| ≤ M
  ue : cFour (qd d) ≤ coeff 2 u
  ub : coeff 3 u ≤ cFive (qd d)+M*(coeff 2 u-cFour (qd d))
  uc : coeff 5 u ≤ M*(1+coeff 4 u)
namespace Test
variable (z : Test d M)
def k : ℝ := (z.h:ℝ)+2
def x : ℝ := 1/(p d*z.k)
def m : ℝ := p d*z.n*z.x^2
def A (i : ℕ) : ℝ := ac z.P (z.h-i)
def H (i : ℕ) := z.x*z.A i/z.A (i+1)
def r (i : ℕ) := z.A (i+1)/(z.A i*z.x)
lemma kp : 0 < z.k := by unfold k;positivity
lemma pp (hd : 4 ≤ d) : 0 < p d := by
  have a : (4:ℝ) ≤ d := by exact_mod_cast hd
  unfold p qd;linarith
lemma xp : 0 < z.x := by have := pp z.hd;have := z.kp;unfold x;positivity
lemma Ap (j : ℕ) : 0 < z.A j := z.tr.pos (Nat.sub_le ..)
lemma Hr (j : ℕ) : z.H j*z.r j=1 := by
  have := z.xp;have := z.Ap j;have := z.Ap (j+1)
  unfold H r;field_simp
lemma link (j : ℕ) : z.A (j+1) = z.A j * z.x * z.r j := by
  have := z.xp;have := z.Ap j;unfold r;field_simp
lemma mx : z.m = 1+b d*z.x+p d*z.s*z.x^2 := by
  have w : z.n = p d*z.k^2+b d*z.k+z.s := by
    rw [z.win];unfold mainTerm k b p qd;push_cast;ring
  have := pp z.hd;have := z.kp
  unfold m x;rw [w];field_simp

lemma bx : Bd (fun z : Test d M => z.x) := by
  apply Bd.use (a:=1/p d)
  intro z
  rw [abs_of_pos z.xp]
  have k : 1 ≤ z.k := by unfold k;linarith [Nat.cast_nonneg (α:=ℝ) z.h]
  exact one_div_le_one_div_of_le (pp z.hd) (le_mul_of_one_le_right (pp z.hd).le k)
lemma ws : Bd (fun z : Test d M => z.s) := Bd.use fun z => z.bs
lemma wt : Bd (fun z : Test d M => z.θ) := Bd.use fun z => by rw [abs_of_nonneg z.th.1];exact z.th.2
lemma bm : Bd (fun z : Test d M => z.m) := by
  simp_rw [mx]
  exact ((Bd.fixe 1).add ((Bd.fixe _).mul bx)).add (((Bd.fixe _).mul ws).mul (bx.pow 2))
lemma bxr : Bd (fun z : Test d M => ((z.h:ℝ)/z.n)/z.x) := by
  apply Bd.use (a:=16*p d)
  intro z
  have hp := pp z.hd
  have hh : z.k ≤ 2*(z.h:ℝ) := by unfold k;linarith [z.tr.band.hn]
  have hz : 0 ≤ (z.h:ℝ)/z.n := z.tr.band.xp.le
  rw [abs_of_nonneg (div_nonneg hz z.xp.le),x,one_div,div_inv_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hp.le) hz,
    mul_le_mul_of_nonneg_left z.tr.band.hx hp.le]
lemma rp (i : ℕ) : 0 < z.r i := div_pos (z.Ap _) (mul_pos (z.Ap _) z.xp)
lemma br (i : ℕ) (hi : i ≤ 10) : Bd (fun z : Test d M => z.r i) := by
  apply ((Bd.fixe 2).mul bxr).dom
  intro z
  have a := z.tr.scale.back (z.tr.scale.good z.tr.bound) le_rfl
    (Nat.sub_le z.h i) 1 (by have := z.hh;omega)
  rw [abs_of_pos (z.rp i),r,div_le_iff₀ (mul_pos (z.Ap _) z.xp)]
  rw [pow_one,show z.h-i-1 = z.h-(i+1) by omega] at a
  change z.A (i+1) ≤ z.A i * z.t at a
  apply (a.trans (mul_le_mul_of_nonneg_left (z.tr.band.st z.tr.scale) (z.Ap _).le)).trans
  exact le_of_eq (by have := z.xp;field_simp)
lemma bh (i : ℕ) (hi : i ≤ 10) : Bd (fun z : Test d M => z.H i) := by
  apply ((Bd.fixe 4).mul bm).dom
  intro z
  let j := z.h-i-1
  have u := ((z.tr.scale.good z.tr.bound).2 j (by have := z.hh;unfold j;omega)).2
  have a : j+1=z.h-i := by have := z.hh;unfold j;omega
  have l : z.k ≤ 2*((j:ℝ)+1) := by
    unfold k;exact_mod_cast (show z.h+2 ≤ 2*(j+1) by have := z.hh;unfold j;omega)
  rw [a] at u
  change ((j:ℝ)+1)*z.A i ≤ z.n*(1+3*z.y)*z.A (i+1) at u
  have e : z.k * z.A i ≤ 4*z.n*z.A (i+1) := by
    linarith only [u,mul_le_mul_of_nonneg_right l (z.Ap i).le,
      mul_le_mul_of_nonneg_left z.tr.scale.yh (mul_pos z.tr.band.np (z.Ap (i+1))).le,
      mul_pos z.tr.band.np (z.Ap (i+1))]
  have xp := z.xp;have kp := z.kp;have pp := pp z.hd
  rw [H,abs_of_pos (div_pos (mul_pos xp (z.Ap i)) (z.Ap _)),div_le_iff₀ (z.Ap _)]
  unfold m x;field_simp;linarith only [e]
end Test

