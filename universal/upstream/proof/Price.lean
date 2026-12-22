module
public import SquareCost
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary.Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}
set_option maxHeartbeats 1500000

variable {h : ℕ} {n W x a b c : ℝ}

/-- The scaled displacement, corrected by the two square counts. -/
def score (d h : ℕ) (n Q T : ℝ) :=
    2*((d:ℝ)-1)^2*(n-line d h) + (Q + (2*n*((d:ℝ)-1)^2-T))
def distanceFee (d : ℕ) (W : ℝ) := 8*(W+|4-(d:ℝ)|)
def adjustFee (d : ℕ) (W : ℝ) := (((d:ℝ)-1)*150*d+5*W)*distanceFee d W
def localFee (d : ℕ) (W : ℝ) :=
    (1+squareFee d)*2*((d:ℝ)-1) + 4*((d:ℝ)-1)^2*W*distanceFee d W

lemma near_line (s : Terms h d n W x a b c) :
    x*|n-line d h| ≤ distanceFee d W := by
  have wp : 0 ≤ W := by linarith [s.wp]
  have i : |n-line d h| ≤ (W+|4-(d:ℝ)|)*h := by
    rw [line,←sub_sub,add_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) h)]
    exact add_le_add s.win le_rfl
  apply (mul_le_mul_of_nonneg_left i s.xp.le).trans
  unfold distanceFee
  linarith only [mul_le_mul_of_nonneg_left s.hx (add_nonneg wp (abs_nonneg (4-(d:ℝ))))]

lemma weighted (s : Terms h d n W x a b c) :
    |(4-((d:ℝ)-1)*(a*b/n))*(n-line d h)| ≤ adjustFee d W := by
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

  rw [abs_mul,abs_sub_comm 4]
  apply (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans
  unfold adjustFee
  linarith only [mul_le_mul_of_nonneg_left (near_line s)
    (show 0 ≤ ((d:ℝ)-1)*150*d+5*W by positivity)]

lemma localPrice (s : Terms h d n W x a b c) (g : G.Cap d) (pins : G.Pins d) (r : R.Full d)
    (e : R.size = n) :
    |4*slack d n c (G.loss d) (R.loss d) -
       (G.loops + (2*n*((d:ℝ)-1)^2-R.loops))| ≤
       localFee d W + |score d h n G.loops R.loops|/2 := by
  let D := (d:ℝ)-1
  let M := 2*n*D^2
  let U := G.loops + (M-R.loops)
  let P := score d h n G.loops R.loops
  have dp : 0 ≤ D := by unfold D;linarith [s.dr]
  have wp : 0 ≤ W := by linarith [s.wp]
  have m := r.faults
  rw [e] at m
  have mg : 0 ≤ M-R.loops := by unfold M D;linarith [Nat.cast_nonneg (α:=ℝ) R.exceptions]
  have l := g.squareCost s.hd
  have j := g.local3 s.hd
  have i := g.Vnn
  rw [pins.values.1] at l j i
  have nn := div_nonneg s.three.pos s.np.le
  have r1 : coeff 3 (G.loss d) + 10*D*(M-R.loops) ≤ W*(2*D+U) := by
    have l1 := j.trans (mul_le_mul_of_nonneg_right s.wf (add_nonneg i G.loops_nn))
    have l2 := mul_le_mul_of_nonneg_right (show 10*D ≤ W by unfold D;linarith [s.wd,s.dr]) mg
    unfold U D at *
    linarith only [l1,l2]
  have r2 : W*(c/n)*U ≤ |P|/8 + 4*D^2*W*distanceFee d W := by
    have y : U ≤ |P|+2*D^2*|n-line d h| := by
      have ii : P = 2*D^2*(n-line d h)+U := rfl
      linarith only [ii,le_abs_self P,mul_le_mul_of_nonneg_left (neg_le_abs (n-line d h)) (sq_nonneg D)]
    have v : c/n ≤ 2*x := (div_le_iff₀ s.np).mpr (by linarith [s.nx,s.three.high])
    apply (mul_le_mul_of_nonneg_left y (mul_nonneg wp nn)).trans
    have x2 := (mul_le_mul_of_nonneg_right v (abs_nonneg (n-line d h))).trans
      (show 2*x*|n-line d h| ≤ 2*distanceFee d W by linarith only [near_line s])
    linarith only [mul_le_mul_of_nonneg_right s.small3.1 (abs_nonneg P),
      mul_le_mul_of_nonneg_left x2 (mul_nonneg (sq_nonneg D) wp)]
  have r3 : (coeff 3 (G.loss d)+10*D*(M-R.loops))*(c/n) ≤
      2*D/8+|P|/8+4*D^2*W*distanceFee d W := by
    linarith only [mul_le_mul_of_nonneg_right r1 nn,r2,mul_le_mul_of_nonneg_right s.small3.1 dp]
  have r4 := mul_nonneg (add_nonneg ((g.loss_pos s.hd).nn 3)
    (mul_nonneg (show 0 ≤ 10*D by positivity) mg)) nn
  have pos : 0 ≤ 4*D^2*W*distanceFee d W := by unfold distanceFee;positivity
  have l0 := mul_nonneg (squareFee_nn d) i
  rw [abs_le,slack,r.cubic,r.second]
  unfold localFee
  have bp := abs_nonneg P
  unfold P M D at *
  constructor <;> linarith only [loops_le g s.hd,r3,r4,bp,l,l0,pos,dp]


def priceFee (d : ℕ) (W : ℝ) :=
    4*|tailFee d W+centerFee d W| + 2*((d:ℝ)-1)*|adjustFee d W| + 32*|localFee d W|+1

lemma price_pos (hd : 2 ≤ d) (W : ℝ) : 0 < priceFee d W := by
  have t : 0 < (d:ℝ)-1 := by linarith [(wide hd).dr]
  unfold priceFee;positivity

lemma adjust_score (s : Terms h d n W x a b c) (g : G.Cap d) (pins : G.Pins d) (r : R.Full d)
    (e : R.size=n) {z : ℝ}
    (i : |z-(2*((d:ℝ)-1)*(n-line d h)+(a*b/n)*slack d n c (G.loss d) (R.loss d))| ≤
        tailFee d W + centerFee d W) :
    |4*z-(a*b/n)*score d h n G.loops R.loops| ≤
      priceFee d W + (a*b/n)*|score d h n G.loops R.loops|/2 := by
  let D := (d:ℝ)-1
  have dp : 0 ≤ D := by unfold D;linarith [s.dr]
  have f := localPrice s g pins r e
  have b1 := mul_le_mul_of_nonneg_left (abs_le.mp f).1 s.weight.2.2
  have b2 := mul_le_mul_of_nonneg_left (abs_le.mp f).2 s.weight.2.2
  have m := (mul_le_mul_of_nonneg_left (le_abs_self (localFee d W)) s.weight.2.2).trans
    (mul_le_mul_of_nonneg_right s.weight.2.1 (abs_nonneg _))
  have l := (weighted s).trans (le_abs_self _)
  have l1 := mul_le_mul_of_nonneg_left (abs_le.mp l).1 dp
  have l2 := mul_le_mul_of_nonneg_left (abs_le.mp l).2 dp
  have t := abs_le.mp (i.trans (le_abs_self _))
  unfold priceFee
  unfold score at *
  unfold D at *
  rw [abs_le]
  constructor <;> linarith only [b1,b2,m,l1,l2,t.1,t.2]

lemma force_score {w p z C : ℝ} (u : 1 ≤ 4*d*w)
    (l : |4*z-w*p| ≤ C+w*|p|/2) (v : z ≤ 0) (cp : 0 ≤ C) :
    p ≤ 8*d*C := by
  rcases le_total p 0 with neg|pos
  · exact neg.trans (by positivity)
  rw [abs_of_nonneg pos] at l
  have j : w*p ≤ 2*C := by linarith only [(abs_le.mp l).1,v]
  linarith only [mul_le_mul_of_nonneg_right u pos,
    mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) d)]

/-- The same square penalty is necessary and sufficient, up to a bounded
displacement in edges, in any fixed linear band. -/
theorem band_price (z : Zone h d n W x) (g : G.Cap d) (u : G.Under d) (r : R.Full d)
    (e : G.size = n) (f : R.size = n) :
    (G.count (h+2) ≤ R.count (h+2) →
      G.Pins d ∧ score d h n G.loops R.loops ≤ 8*d*priceFee d W) ∧
    (G.Pins d → score d h n G.loops R.loops < -(8*d*priceFee d W) →
      G.count (h+2) < R.count (h+2)) := by
  have eq := e.trans f.symm
  obtain ⟨y,t,s⟩ := scale_of z.hd (by have := z.hh;omega : 1 ≤ h) z.fan
  obtain ⟨p,q,w,b⟩ := interpolate2 g r eq h
  have c := setup z.hd g r eq
  rw [e] at c w q
  have cp := (price_pos z.hd W).le
  let F := delta h p (G.loss d) (R.loss d)
  have val : F = 2*(G.m ∅ (h+2)-R.m ∅ (h+2)) := b.symm
  constructor
  · intro fail
    have m : F ≤ 0 := by
      rw [val]
      have a : G.m ∅ (h+2) ≤ R.m ∅ (h+2) := by unfold m;unfold count at fail;exact_mod_cast fail
      linarith
    have k := force_pins z.hd g r eq u (z.pin s (s.good q) c m)
    refine ⟨k,?_⟩
    rw [k.values.1] at c w
    have tr : Track h d n W x y t p := ⟨z,s,q,w⟩
    obtain ⟨a,b',j,A,bound⟩ := tr.signal c k.first r.first
    exact force_score A.weight.1 (adjust_score A g k r f bound)
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos z.np.le m) (tr.pos le_rfl).le) cp
  intro k lo
  rw [k.values.1] at c w
  have tr : Track h d n W x y t p := ⟨z,s,q,w⟩
  obtain ⟨a,b',j,A,bound⟩ := tr.signal c k.first r.first
  have l := adjust_score A g k r f bound
  by_contra! v
  have m : 0 ≤ F := by
    rw [val]
    have a : R.m ∅ (h+2) ≤ G.m ∅ (h+2) := by unfold m;unfold count at v;exact_mod_cast v
    linarith
  have j1 := force_score (p:=-score d h n G.loops R.loops) A.weight.1
    (by rw [abs_neg,mul_neg,mul_neg,neg_sub_neg,abs_sub_comm];exact l)
    (neg_nonpos.mpr (div_nonneg (mul_nonneg z.np.le m) (tr.pos le_rfl).le)) cp
  linarith only [lo,j1]

/-- In every fixed linear window, the corrected score controls the comparison on both sides.
The uncertainty is bounded independently of k and of the graphs. -/
theorem square_price (hd : 2 ≤ d) (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∀ (α β : Type) (_ : Fintype α) (_ : Fintype β) (G : Board α) (R : Board β),
      G.Cap d → G.Under d → R.Full d → G.count 1=R.count 1 →
      |(G.count 1:ℝ)-((d:ℝ)-1)/4*(k:ℝ)^2| ≤ B*k →
      (G.count k ≤ R.count k → G.Pins d ∧
        score d (k-2) G.size G.loops R.loops ≤ C) ∧
      (G.Pins d → score d (k-2) G.size G.loops R.loops < -C → G.count k < R.count k) := by
  let W := width d + 3*B
  have w : Wide d W := by
    unfold W
    exact ⟨hd,by linarith [(wide hd).wd],by linarith [(wide hd).wf]⟩
  obtain ⟨m,e⟩ := exists_nat_gt (8192*W*d)
  have dp := w.dp
  have pp := price_pos hd W
  refine ⟨8*d*priceFee d W,by positivity,m+3,fun k hk α β fa fb G R g bad r eq b => ?_⟩
  obtain ⟨h,rfl⟩ : ∃ h,k=h+2 := ⟨k-2,by omega⟩
  have p : (m:ℝ) ≤ h := by exact_mod_cast (show m ≤ h by omega)
  have a : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  rw [←G.edge_count] at b
  push_cast at b
  have win : |G.size-critical d h| ≤ W*h := by
    obtain ⟨l,u⟩ := abs_le.mp b
    have t := (wide hd).wd
    have t' := w.dr
    unfold W critical
    rw [abs_le]
    constructor <;> linarith only [l,u,a,t',hb,mul_le_mul_of_nonneg_left a hb,
      mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) h),
      mul_le_mul_of_nonneg_right t' (Nat.cast_nonneg (α:=ℝ) h),mul_le_mul_of_nonneg_left a w.dp.le]
  exact band_price (w.zone (e.le.trans p) win) g bad r rfl
    (by rw [G.edge_count,R.edge_count,eq])
