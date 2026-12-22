module
public import Converse
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary.Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}
set_option maxHeartbeats 1500000


lemma one_term {f : S} (p : Pos f) (i : ℕ) : coeff i f ≤ ev i 1 f := by
  simp only [ev,one_pow,mul_one]
  exact single_le_sum (fun j _ => p.nn j) (mem_range.mpr (by omega : i < i+1))

lemma frame2 {f g a w : S} {x : ℝ} (pf : Pos f) (pg : Pos g) (pa : Pos a) (pw : Pos w)
    (hf : f ≪ₚ U d) (hg : g ≪ₚ U d) (ha : a ≪ₚ C x * (U d * U d)) (hx : 0 ≤ x)
    (o : constantCoeff (f*g) = 1) :
    coeff 2 (f*g*(a+w)) ≤ coeff 2 w + boxK d*(x + ev 1 1 w) := by
  have m : Pos (0:S) := by intro i;simp
  have q := frame pf pg pa m hf hg ha hx (by decide : 2 ≤ 3)
  have q' : coeff 2 (f*g*a) ≤ boxK d*x := by
    apply (one_term ((pf.mulP pg).mulP pa) 2).trans
    simpa [ev] using q
  have fg := pf.mulP pg
  have p := minor pf hf (le_refl 3)
  have r := minor pg hg (le_refl 3)
  have b : ev 3 1 (f*g) ≤ boxK d := by
    apply (ev_mul _ zero_le_one pf pg).trans
    have u := ev_nn 3 zero_le_one (udp d)
    apply (mul_le_mul p.2 r.2 r.1 u).trans
    unfold boxK;linarith [pow_nonneg u 3,pow_nonneg u 4]
  have b1 := (one_term fg 1).trans ((ev_mono zero_le_one (by decide : 1 ≤ 3) fg).trans b)
  have b2 := (one_term fg 2).trans ((ev_mono zero_le_one (by decide : 2 ≤ 3) fg).trans b)
  have s : ev 1 1 w = constantCoeff w + coeff 1 w := by simp [ev,sum_range_succ]
  have w0 := pw.nn 0
  rw [coeff_zero_eq_constantCoeff_apply] at w0
  rw [mul_add,map_add,mul2 (f*g) w,o,s]
  linarith only [q',mul_le_mul_of_nonneg_right b1 (pw.nn 1),mul_le_mul_of_nonneg_right b2 w0]

lemma Cap.proj2 (g : G.Cap d) (hd : 2 ≤ d) (a : α) :
    coeff 2 (G.short d a) ≤ (∑ b ∈ G.N a, coeff 2 (G.D d {a} b)) +
    boxK d*(G.tax d a+∑ b ∈ G.N a, ev 1 1 (G.D d {a} b)) := by
  rw [short,←evSum,←map_sum]
  have z := g.lag_nonneg a
  have p : Pos (G.A ∅ a) := Dom.sumP fun _ _ => (g.bounds _ _).1
  apply frame2 (qp hd) (g.bounds _ _).1 ((posC z).mulP ((bp hd).mulP p))
    (Dom.sumP fun _ i => g.Dpos hd (single_link i)) (qu hd) (g.bounds _ _).2 _ (g.tax_nn a) (by simp)
  apply ((((bu hd).mul (g.Asum a) (bp hd) p).scale (posC z))).trans
  rw [tax,map_mul];convert Dom.refl _ using 1;ring

lemma Cap.stepTwo (g : G.Cap d) (hd : 2 ≤ d) {a b} (i : b ∈ G.N a) :
    coeff 2 (G.D d {a} b) ≤ (∑ c ∈ G.free {a} b, coeff 1 (G.D d {b,a} c)) +
    boxK d*(G.lag d b + ∑ c ∈ G.free {a} b, G.lag d c) := by
  have z := g.miss_nn (single_link i)
  have t : B d ≪ₚ U d * U d := (bu hd).trans (unit_scale (udp d) (by simp) (udp d))
  have u := frame2 (bp hd) (g.bounds {a} b).1 ((posC z).mulP (bp hd))
    (posX.mulP (Dom.sumP fun _ j => g.Dpos hd (next_link (s:={a}) (v:=b) j)))
    (bu hd) (g.bounds _ _).2 (t.scale (posC z)) z (by simp)
  rw [step2,G.byOne d i]
  rw [show (2:ℕ) = 1+1 from rfl,coeff_succ_X_mul,map_sum,ev_X,one_mul,ev_zero,map_sum,G.byOne d i] at u
  simp only [dc] at u
  simpa only [sum_congr (s₁:=G.free {a} b) rfl (g:=G.lag d)
    (fun c j => G.byTwo d i (mem_sdiff.mp j).1)] using u

lemma Cap.small1 (g : G.Cap d) (hd : 2 ≤ d) {a b} (i : b ∈ G.N a) :
    ev 1 1 (G.D d {a} b) ≤ boxK d*(G.lag d b + ∑ c ∈ G.free {a} b, G.lag d c) := by
  have m := g.push hd (single_link i) (j:=0) (by decide)
  simp only [ev_zero,dc,G.byOne d i] at m
  simpa only [sum_congr (s₁:=G.free {a} b) rfl (g:=G.lag d)
    (fun c j => G.byTwo d i (mem_sdiff.mp j).1)] using m

def squareFee (d : ℕ) :=
  4*(d:ℝ)^2+boxK d*(1+d)+boxK d*(1+boxK d*(1+d))
lemma squareFee_nn (d : ℕ) : 0 ≤ squareFee d := by
  have := kcost d;unfold squareFee;positivity

/-- The closing edge contributes exactly one at this order.
All other contributions are controlled by degree deficit alone. -/
theorem Cap.squareCost (g : G.Cap d) (hd : 2 ≤ d) :
    coeff 2 (G.loss d) ≤ G.loops + squareFee d * G.V d := by
  have pre : G.pairs (fun a b c => coeff 1 (G.D d {b,a} c)) ≤
      3*d*(d*G.V d)+((d:ℝ)^2*G.V d+G.loops) := by
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left g.pairbound (by positivity : 0 ≤ 3*(d:ℝ))) g.tripbound)
    simp only [pairs,trips,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun a _ => sum_le_sum fun b i => sum_le_sum fun c j => ?_
    rw [d1 (next_link j),G.byTwo d i (mem_sdiff.mp j).1]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_right _ (g.lag_nonneg c)
      have t : ((G.free {b,a} c).card:ℝ) ≤ d := by
        exact_mod_cast (card_le_card (sdiff_subset (s:=G.N c) (t:={b,a}))).trans (g c)
      linarith
    exact le_of_eq (sum_congr rfl fun _ z => thirds i j z d)
  have h : (∑ a, ∑ b ∈ G.N a, (G.lag d b + ∑ c ∈ G.free {a} b, G.lag d c)) ≤
      G.V d + d*G.V d := by
    simp only [sum_add_distrib]
    exact add_le_add (G.lagTotal d).le g.pairbound
  have u := mul_le_mul_of_nonneg_left h (kcost d)
  have l : (∑ a, ∑ b ∈ G.N a, coeff 2 (G.D d {a} b)) ≤
      3*d*(d*G.V d)+((d:ℝ)^2*G.V d+G.loops) + boxK d*(G.V d + d*G.V d) := by
    apply le_trans _ (add_le_add pre u)
    simp only [pairs,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ i => g.stepTwo hd i
  have t : (∑ a, (G.tax d a + ∑ b ∈ G.N a, ev 1 1 (G.D d {a} b))) ≤
      G.V d + boxK d*(G.V d+d*G.V d) := by
    rw [sum_add_distrib]
    apply add_le_add (le_refl (G.V d))
    apply le_trans _ u
    simp only [mul_sum]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ i => g.small1 hd i
  rw [loss,map_sum]
  apply le_trans (sum_le_sum fun a _ => g.proj2 hd a)
  rw [sum_add_distrib,←mul_sum]
  apply le_trans (add_le_add l (mul_le_mul_of_nonneg_left t (kcost d)))
  unfold squareFee;exact le_of_eq (by ring)
