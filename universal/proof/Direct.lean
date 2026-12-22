module
public import Least
@[expose] public section
noncomputable section
namespace Universal.Direct
set_option maxHeartbeats 5000000
variable {q : ℝ}

def p (q : ℝ) := q/4
def a (q : ℝ) := q^2/4
def b (q : ℝ) := (12-9*q)/4
def f4 (q : ℝ) := q^2*(q-3/2)
def f5 (q : ℝ) := (q^5-(q-1)^5-1)/5-q*(q-1)
def b6 (q : ℝ) := q^2*(q-1)*(q-5)/6
def b7 (q : ℝ) := 2*q^2*(q-1)^2
def C (q : ℝ) := (73*q^2-90*q+32)/(6*q)
def J (q s t : ℝ) :=
  (-24*t*q^2+129*q^3-6*q^2*s-455*q^2+18*q*s+456*q-112)/6

-- Predicted coefficients of x A_(k-j) / A_(k-j-1), x=1/k.
def l (q j : ℝ) := b q-1+j*p q
def m (q s j : ℝ) := s+1-(2*q-1)*j+j*l q j
def v (q s j : ℝ) := 8*(1+(q-1)*j)+j*m q s j

-- The first three coefficients in r_(k-j)/x.
def r0 (q : ℝ) := 1/p q
def r1 (q j : ℝ) := -l q j / (p q)^2
def r2 (q s j : ℝ) := (l q j)^2/(p q)^3-m q s j/(p q)^2

theorem inverse_coefficients (h : 0 < q) (s j : ℝ) :
    p q*r0 q = 1 ∧ l q j*r0 q+p q*r1 q j = 0 ∧
    m q s j*r0 q+l q j*r1 q j+p q*r2 q s j = 0 := by
  have e : 0 < p q := by unfold p;positivity
  unfold r0 r1 r2
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

-- Scaled b_i, from the regular graph alone, in the recurrence
-- (1-jx) H_j = B_1 + x B_2/H_(j+1) + x^2 B_3/(H_(j+1)H_(j+2)) + ...
def b20 (q : ℝ) := (2*q-1)*p q
def b21 (q : ℝ) := (2*q-1)*b q-2*q^2
def b22 (q s : ℝ) := (2*q-1)*s
def b30 (q : ℝ) := (2*q^2-2*q+1)*p q
def b31 (q : ℝ) := (2*q^2-2*q+1)*b q - 2*q^3
def b40 (q : ℝ) := (2*q^3-2*q^2+2*q-1+q^2)*p q

theorem recurrence_coefficients (h : 0 < q) (s j : ℝ) :
    l q j-j*p q = b q-2*q + b20 q*r0 q ∧
    m q s j-j*l q j = s+2*q + b21 q*r0 q + b20 q*r1 q (j+1) + b30 q*(r0 q)^2 ∧
    v q s j-j*m q s j =
      b22 q s*r0 q + b21 q*r1 q (j+1) + b20 q*r2 q s (j+1) +
      b31 q*(r0 q)^2 + b30 q*r0 q*(r1 q (j+1)+r1 q (j+2)) + b40 q*(r0 q)^3 := by
  unfold v m r2 r1 r0 b20 b21 b22 b30 b31 b40
  simp only [m,l,p,b]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

def pair1 (q j : ℝ) := b q*(r0 q)^2+p q*r0 q*(r1 q j+r1 q (j+1))

theorem divergent_cancel (q : ℝ) :
    q*(p q)^2-a q*p q = 0 ∧
    q*p q*(l q 2+l q 3)+q*(q-1)*p q-a q*b q = 0 := by
  unfold l p b a
  constructor <;> ring

theorem linear_terms (h : 0 < q) (s D : ℝ) :
    q*((m q s 2+m q s 3)*p q+l q 2*l q 3)+q*(q-1)*l q 3+
       f4 q+D-a q*s-b6 q*p q*(r0 q)^2 = a q*(s-C q)+D ∧
    q*((v q s 2+v q s 3)*p q+m q s 2*l q 3+m q s 3*l q 2)+
       q*(q-1)*m q s 3+f5 q*r0 q-b6 q*pair1 q 4-b7 q*p q*(r0 q)^3 = J q s 0 := by
  simp only [m,v,pair1,r1,r0,l,p,b,a,b6,b7,f4,f5,C,J]
  constructor <;> field_simp <;> ring

theorem quadratic_terms (h : 0 < q) :
    q^2/2-q*a q*p q*(r0 q)^2+(a q)^2/2*(p q*(r0 q)^2)^2 = 0 ∧
    q^2*(q-1)*r0 q-q*a q*pair1 q 4-q*(q-1)*a q*p q*(r0 q)^3+
      (a q)^2/2*(p q*(r0 q)^2)*(pair1 q 4+pair1 q 6) = -2*q^2 := by
  simp only [pair1,r1,r0,l,p,b,a]
  constructor <;> field_simp <;> ring

theorem midpoint (q s : ℝ) : J q s 0 - 2*q^2 = J q s (1/2) := by
  unfold J
  ring

theorem strict_buffer (h : 3 ≤ q) (D : ℝ) (hd : 0 ≤ D) :
    268/3 ≤ J q (C q-D/a q) (1/2) := by
  have y : 0 < q := by linarith
  have w : J q (C q-D/a q) (1/2) =
      (28*q^3-79*q^2+77*q-8)/3+4*D*(q-3)/q := by
    unfold J C a
    field_simp
    ring
  rw [w]
  have z := sub_nonneg.mpr h
  have v : 0 ≤ 4*D*(q-3)/q := by positivity
  have t : 0 ≤ 359*(q-3)+173*(q-3)^2+28*(q-3)^3 := by positivity
  linarith only [t,v]
