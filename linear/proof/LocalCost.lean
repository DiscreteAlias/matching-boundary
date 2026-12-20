module
public import Walks
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary.Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}
set_option maxHeartbeats 1500000

def boxK (d : ℕ) := 1 + ev 3 1 (U d) + ev 3 1 (U d) ^ 2 + ev 3 1 (U d) ^ 3 + ev 3 1 (U d) ^ 4
lemma kcost (d : ℕ) : 0 ≤ boxK d := by
  have := ev_nn 3 (show (0:ℝ) ≤ 1 by norm_num) (udp d)
  unfold boxK;positivity
lemma evSum {ι : Type} (s : Finset ι) (f : ι → S) (j : ℕ) :
    ev j 1 (∑ i ∈ s, f i) = ∑ i ∈ s, ev j 1 (f i) := by
  simp only [ev,map_sum,one_pow,mul_one];rw [sum_comm]
lemma minor {f : S} (p : Pos f) (h : f ≪ₚ U d) {i : ℕ} (hi : i ≤ 3) :
    0 ≤ ev i 1 f ∧ ev i 1 f ≤ ev 3 1 (U d) :=
  ⟨ev_nn _ zero_le_one p,(ev_le _ zero_le_one h).trans (ev_mono zero_le_one hi (udp d))⟩

lemma frame {f g a w : S} {x : ℝ} (pf : Pos f) (pg : Pos g) (pa : Pos a) (pw : Pos w)
    (hf : f ≪ₚ U d) (hg : g ≪ₚ U d) (ha : a ≪ₚ C x * (U d * U d)) (hx : 0 ≤ x)
    {i : ℕ} (hi : i ≤ 3) :
    ev i 1 (f*g*(a+w)) ≤ boxK d*(x + ev i 1 w) := by
  have p := minor pf hf hi
  have q := minor pg hg hi
  have u := minor (udp d) (Dom.refl _) hi
  have ww := ev_nn i zero_le_one pw
  have uu := ev_nn 3 zero_le_one (udp d)
  have l : ev i 1 (f*g) ≤ ev 3 1 (U d)^2 := by
    rw [pow_two];exact (ev_mul _ zero_le_one pf pg).trans (mul_le_mul p.2 q.2 q.1 uu)
  have j := ev_le i zero_le_one ha
  rw [ev_C] at j
  have b := j.trans (mul_le_mul_of_nonneg_left ((ev_mul _ zero_le_one (udp d) (udp d)).trans
    (mul_le_mul u.2 u.2 u.1 uu)) hx)
  apply (ev_mul _ zero_le_one (pf.mulP pg) (pa.addP pw)).trans
  apply (mul_le_mul l (show ev i 1 (a+w) ≤ x*(ev 3 1 (U d)*ev 3 1 (U d))+ev i 1 w by
    rw [ev_add];exact add_le_add b le_rfl) (ev_nn _ zero_le_one (pa.addP pw)) (sq_nonneg _)).trans
  have k2 : ev 3 1 (U d)^2 ≤ boxK d := by unfold boxK; linarith [pow_nonneg uu 3,pow_nonneg uu 4]
  have k4 : ev 3 1 (U d)^4 ≤ boxK d := by unfold boxK; linarith [pow_nonneg uu 3,pow_nonneg uu 2]
  linarith only [mul_le_mul_of_nonneg_right k4 hx,mul_le_mul_of_nonneg_right k2 ww]

lemma Cap.project (g : G.Cap d) (hd : 2 ≤ d) (a : α) :
    ev 3 1 (G.short d a) ≤ boxK d*(G.tax d a+∑ b ∈ G.N a, ev 3 1 (G.D d {a} b)) := by
  rw [short,←evSum]
  have z := g.lag_nonneg a
  have p : Pos (G.A ∅ a) := Dom.sumP fun _ _ => (g.bounds _ _).1
  apply frame (qp hd) (g.bounds _ _).1 ((posC z).mulP ((bp hd).mulP p))
    (Dom.sumP fun _ i => g.Dpos hd (single_link i)) (qu hd) (g.bounds _ _).2 _ (g.tax_nn a) le_rfl
  apply ((((bu hd).mul (g.Asum a) (bp hd) p).scale (posC z))).trans
  rw [tax,map_mul];convert Dom.refl _ using 1;ring

lemma Cap.push (g : G.Cap d) (hd : 2 ≤ d) {s a} (l : G.linked s a) {j} (i : j+1 ≤ 3) :
    ev (j+1) 1 (G.D d s a) ≤ boxK d*(G.miss d s a +
       ∑ b ∈ G.free s a, ev j 1 (G.D d (insert a s) b)) := by
  have z := g.miss_nn l
  have t : B d ≪ₚ U d * U d := (bu hd).trans (unit_scale (udp d) (by simp) (udp d))
  rw [step2,←evSum,←one_mul (ev j 1 _),←ev_X]
  exact frame (bp hd) (g.bounds _ _).1 ((posC z).mulP (bp hd))
    (posX.mulP (Dom.sumP fun _ i => g.Dpos hd (next_link i))) (bu hd) (g.bounds _ _).2
    (t.scale (posC z)) z i

lemma Cap.shrink (g : G.Cap d) (f : α → ℝ) (nn : ∀ x, 0 ≤ f x) :
    (∑ a, ∑ b ∈ G.N a, f b) ≤ d * ∑ a, f a := by
  rw [G.flip (fun _ b => f b),mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast g b) (nn b)
def hops (G : Board α) (f : α → ℝ) (v : α) := ∑ u ∈ G.N v, f u
omit [Fintype α] in
lemma hopsnn {f : α → ℝ} (h : ∀ x, 0 ≤ f x) (x) : 0 ≤ G.hops f x := sum_nonneg fun _ _ => h _
lemma lagTotal (G : Board α) (d : ℕ) : (∑ a, G.hops (G.lag d) a) = G.V d := by
  unfold hops
  rw [G.flip (fun _ b => G.lag d b)]
  simp [V,deg]
def pairs (G : Board α) (f : α → α → α → ℝ) :=
  ∑ a, ∑ b ∈ G.N a, ∑ c ∈ G.free {a} b, f a b c
lemma Cap.pairbound (g : G.Cap d) :
    G.pairs (fun _ _ c => G.lag d c) ≤ d * G.V d := by
  rw [←G.lagTotal]
  apply le_trans _ (g.shrink _ (hopsnn g.lag_nonneg))
  refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
  exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun c _ _ => g.lag_nonneg c

lemma Cap.tripbound (g : G.Cap d) :
    G.trips (fun a _ _ e => G.lag d e+G.shut a e) ≤ (d:ℝ)^2 * G.V d + G.loops := by
  simp only [loops,trips,sum_add_distrib]
  apply add_le_add_left
  rw [pow_two,mul_assoc,←G.lagTotal]
  apply le_trans _ ((g.shrink _ (hopsnn (hopsnn g.lag_nonneg))).trans
    (mul_le_mul_of_nonneg_left (g.shrink _ (hopsnn g.lag_nonneg)) (by positivity)))
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=G.hops (G.lag d)) (sdiff_subset (s:=G.N b) (t:={a}))
    (fun c _ _ => hopsnn g.lag_nonneg c))
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ => g.lag_nonneg i

lemma Cap.quadbound (g : G.Cap d) :
    (G.trips fun a b c e => ∑ f ∈ G.free {c,b,a} e, G.miss d {e,c,b,a} f) ≤
      d * ((d:ℝ)^2 * G.V d + G.loops) := by
  have t : (G.trips fun a b c e => ∑ f ∈ G.free {c,b,a} e, G.miss d {e,c,b,a} f) =
      (G.trips fun a b c e => ∑ f ∈ G.free {c,b,a} e, (G.lag d f + G.shut b f)) := by
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ i => sum_congr rfl fun _ j =>
      sum_congr rfl fun _ k => sum_congr rfl fun _ l => fourths i j k l d
  rw [t,G.trips_flip (fun _ b _ _ f => G.lag d f + G.shut b f)]
  apply le_trans _ (mul_le_mul_of_nonneg_left g.tripbound (by positivity))
  simp only [trips,mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b i => sum_le_sum fun c j => sum_le_sum fun e k => ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (g.lag_nonneg _) ?_)
  · exact_mod_cast (card_le_card (sdiff_subset (s:=G.N a) (t:={b,e}))).trans (g a)
  unfold shut;split <;>norm_num


def fee (d : ℕ) := let k := boxK d;
                    k*(1+k*(1+k*(d+k*((d:ℝ)^2+1 + d*((d:ℝ)^2+1)))))
lemma fee_nn (d : ℕ) : 0 ≤ fee d := by have := kcost d;unfold fee;dsimp;positivity

theorem Cap.localCost (g : G.Cap d) (hd : 2 ≤ d) :
    ev 3 1 (G.loss d) ≤ fee d * (G.V d + G.loops) := by
  let k := boxK d
  have kn := kcost d
  let z := G.V d + G.loops
  have v := g.Vnn
  have l := G.loops_nn
  have vz : G.V d ≤ z := by unfold z;linarith
  have lz : G.loops ≤ z := by unfold z;linarith
  have tq := add_le_add (mul_le_mul_of_nonneg_left vz (sq_nonneg (d:ℝ))) lz
  have t3 : (G.trips fun a b c e => ev 1 1 (G.D d {c,b,a} e)) ≤
      k * (((d:ℝ)^2+1) * z + d*(((d:ℝ)^2+1) * z)) := by
    have z' := add_le_add (g.tripbound.trans tq)
      (g.quadbound.trans (mul_le_mul_of_nonneg_left tq (by positivity)))
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (show _ ≤ ((d:ℝ)^2+1) * z + d*(((d:ℝ)^2+1) * z) from z'.trans (by apply le_of_eq;ring)) kn)
    simp only [trips,←sum_add_distrib,mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b i => sum_le_sum fun c j => sum_le_sum fun e u => ?_
    have p := g.push hd (next_link u) (j:=0) (by decide)
    simpa only [ev_zero,dc,thirds i j u] using p
  have t2 : (G.pairs fun a b c => ev 2 1 (G.D d {b,a} c)) ≤
      k * (d*z + k * (((d:ℝ)^2+1) * z + d*(((d:ℝ)^2+1) * z))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (add_le_add (g.pairbound.trans (mul_le_mul_of_nonneg_left vz (by positivity))) t3) kn)
    simp only [pairs,trips,←sum_add_distrib,mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b i => sum_le_sum fun c j => ?_
    simpa only [G.byTwo d i (mem_sdiff.mp j).1] using g.push hd (next_link j) (j:=1) (by decide)
  have t1 : (∑ a, ∑ b ∈ G.N a, ev 3 1 (G.D d {a} b)) ≤
      k * (z + k * (d*z + k * (((d:ℝ)^2+1) * z + d*(((d:ℝ)^2+1) * z)))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add ((G.lagTotal d).le.trans vz) t2) kn)
    simp only [pairs,hops,←sum_add_distrib,mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b i => ?_
    simpa only [G.byOne d i] using g.push hd (single_link i) (j:=2) (by decide)
  rw [loss,evSum]
  apply (sum_le_sum (fun a _ => g.project hd a)).trans
  rw [←mul_sum,sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add (show (∑ a, G.tax d a) ≤ z from vz) t1) kn).trans
  unfold fee k z
  exact le_of_eq (by dsimp;ring)

theorem Cap.through (g : G.Cap d) (hd : 2 ≤ d) {i : ℕ} (hi : i ≤ 3) :
    coeff i (G.loss d) ≤ fee d * (G.V d + G.loops) := by
  apply le_trans _ (g.localCost hd)
  unfold ev
  simp only [one_pow,mul_one]
  exact single_le_sum (fun j _ => (g.loss_pos hd).nn j) (mem_range.mpr (by omega : i<3+1))

theorem Cap.local3 (g : G.Cap d) (hd : 2 ≤ d) :
    coeff 3 (G.loss d) ≤ fee d * (G.V d + G.loops) := g.through hd le_rfl
