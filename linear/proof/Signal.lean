module
public import Products
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary
variable {h d : ℕ} {n x W y t : ℝ} {p u v : S}
set_option maxHeartbeats 1200000

variable {a b c : ℝ}
def slack (d : ℕ) (n c : ℝ) (u v : S) :=
  let M := 2*n*((d:ℝ)-1)^2
  (coeff 2 u + (M-coeff 2 v))/4 - (coeff 3 u + (10*((d:ℝ)-1)*M-coeff 3 v))/5*(c/n)

lemma Track.sample (tr : Track h d n W x y t p) :
    Terms h d n W x (stepQ p n (h-1)) (stepQ p n (h-2)) (stepQ p n (h-3)) := by
  have hh := tr.band.hh
  refine ⟨tr.band,tr.basic (by omega) (by omega),tr.basic (by omega) (by omega),
    tr.basic (by omega) (by omega),?_,?_⟩
  · have l := tr.fine (j:=h-1) (by omega) (by omega)
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel] at l;exact l
  have l := tr.fine (j:=h-2) (by omega) (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_ofNat,show (h:ℝ)-2+1=h-1 by ring] at l
  exact l

lemma expandLead (np : 0 < n) (ap : 0 < ac p h)
    (l1 : a*ac p h=n*ac p (h-1)) (l2 : b*ac p (h-1)=n*ac p (h-2))
    (l3 : c*ac p (h-2)=n*ac p (h-3))
    (q : Cost d (2*((d:ℝ)-1)) (2*n*((d:ℝ)-1)^2) u v)
    (f : coeff 1 u = 6*((d:ℝ)-1)*(3*d-2)) (g : coeff 1 v = 0) :
    n*lead h p u v / ac p h = bulk d n a b c + (a*b/n)*slack d n c u v := by
  have p1 : ac p (h-1) = a * ac p h / n := (eq_div_iff np.ne').mpr (by linarith)
  have p2 : ac p (h-2) = b * ac p (h-1) / n := (eq_div_iff np.ne').mpr (by linarith)
  have p3 : ac p (h-3) = c * ac p (h-2) / n := (eq_div_iff np.ne').mpr (by linarith)
  rw [lead,q.first]
  simp only [term,p3,p2,p1,f,g,bulk,slack]
  push_cast
  field_simp
  ring

theorem Track.signal (tr : Track h d n W x y t p)
    (q : Cost d (2*((d:ℝ)-1)) (2*n*((d:ℝ)-1)^2) u v)
    (f : coeff 1 u = 6*((d:ℝ)-1)*(3*d-2)) (g : coeff 1 v = 0) :
    ∃ a b c, Terms h d n W x a b c ∧
      |n*delta h p u v / ac p h - (2*((d:ℝ)-1)*(n-line d h) + (a*b/n)*slack d n c u v)| ≤
        tailFee d W + centerFee d W := by
  have z := tr.band
  have hh := z.hh
  have ap := tr.pos (show h ≤ h from le_rfl)
  have np := z.np
  have l1 := tr.step_eq (show h-1<h by omega)
  have l2 := tr.step_eq (show h-2<h by omega)
  have l3 := tr.step_eq (show h-3<h by omega)
  rw [Nat.sub_add_cancel (by omega)] at l1
  rw [show h-2+1=h-1 by omega] at l2
  rw [show h-3+1=h-2 by omega] at l3
  refine ⟨_,_,_,tr.sample,?_⟩
  apply (abs_sub_le _ (n*lead h p u v / ac p h) _).trans
  apply add_le_add
  · rw [←sub_div,←mul_sub,abs_div,abs_mul,abs_of_pos np,abs_of_pos ap]
    apply (div_le_iff₀ ap).mpr
    apply (mul_le_mul_of_nonneg_left (z.rest tr.scale (tr.scale.good tr.bound) q) np.le).trans
    rw [←mul_assoc];exact mul_le_mul_of_nonneg_right z.price ap.le
  rw [expandLead np ap l1 l2 l3 q f g,add_sub_add_right_eq_sub]
  exact tr.sample.center

namespace Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β}

lemma slackBelow (s : Terms h d n W x a b c) (g : G.Cap d) (r : R.Full d)
    (e : R.size = n) :
    G.loops + R.exceptions ≤ 32*d*((a*b/n)*slack d n c (G.loss d) (R.loss d) + 32*G.V d) := by
  let M := 2*n*((d:ℝ)-1)^2
  have nn := div_nonneg s.three.pos s.np.le
  have j := r.faults
  rw [e] at j
  have l : (R.exceptions:ℝ) ≤ M-R.loops := by unfold M;linarith
  have m := (Nat.cast_nonneg (α:=ℝ) R.exceptions).trans l
  have g3 := (g.local3 s.hd).trans (mul_le_mul_of_nonneg_right s.wf (add_nonneg g.Vnn G.loops_nn))
  have x1 : coeff 3 (G.loss d)*(c/n) ≤ (G.V d + G.loops)/8 := by
    linarith only [mul_le_mul_of_nonneg_right g3 nn,
      mul_le_mul_of_nonneg_right s.small3.1 (add_nonneg g.Vnn G.loops_nn)]
  have x2 := mul_le_mul_of_nonneg_right s.small3.2 m
  have sl : (G.loops + R.exceptions)/8 - G.V d ≤ slack d n c (G.loss d) (R.loss d) := by
    unfold slack
    rw [r.cubic,r.second]
    unfold M at *
    linarith only [x1,x2,g.Vnn,G.loops_nn,l,m,loops_le g s.hd]
  have ma := mul_le_mul_of_nonneg_left sl s.weight.2.2
  have mb := mul_le_mul_of_nonneg_right s.weight.2.1 g.Vnn
  have mc := mul_le_mul_of_nonneg_right s.weight.1 (add_nonneg G.loops_nn (Nat.cast_nonneg (α:=ℝ) R.exceptions))
  linarith only [mc,mul_le_mul_of_nonneg_left ma s.dp.le,mul_le_mul_of_nonneg_left mb s.dp.le]

lemma slackAbove (s : Terms h d n W x a b c) (g : G.Cap d) (r : R.Full d)
    (e : R.size = n) (o : G.Sparse) (cl : R.Dense) :
    (a*b/n)*slack d n c (G.loss d) (R.loss d) ≤ 16*G.V d*coeff 2 (H d) := by
  have i := r.maximal s.hd cl
  rw [e] at i
  have m := g.openBound s.hd o
  have k : slack d n c (G.loss d) (R.loss d) ≤ G.V d*coeff 2 (H d)/2 := by
    unfold slack;rw [r.second,r.cubic,i]
    linarith only [m,mul_nonneg ((g.loss_pos s.hd).nn 3) (div_nonneg s.three.pos s.np.le)]
  linarith only [mul_le_mul_of_nonneg_left k s.weight.2.2,
    mul_le_mul_of_nonneg_right s.weight.2.1 (mul_nonneg g.Vnn ((hp d).nn 2))]
