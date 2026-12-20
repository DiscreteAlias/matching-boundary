module
public import Tree

@[expose] public section
open Finset PowerSeries
noncomputable section
open scoped Classical
namespace Boundary
variable {α : Type} [Fintype α] {d : ℕ}

lemma scale_contract {p a t : S} (ph : Pos p) (h : a ≪ₚ t + X*(p*a)) :
    a ≪ₚ t * geom p := by
  have e : t * geom p = t + X * (p * (t * geom p)) := by
    conv_lhs => rw [geom_eq]
    ring
  apply dom_all
  intro k
  induction k with
  | zero =>
    refine (h.atN 0).trans ?_
    rw [e]; apply zero_pre; simp
  | succ k ih =>
    refine (h.atN _).trans ?_
    rw [e]
    exact (pre.refl _).add (ih.scale (ph.atN k)).shift

namespace Board
variable (G : Board α)
def flow (d : ℕ) (f : α → S) (i : α) := U d ^ 2 * ∑ j ∈ G.N i, f j
omit [Fintype α] in
lemma existsK (d : ℕ) : ∃ f : α → S, ∀ i, f i =
    C (G.lag d i) * U d ^ 3 + X * G.flow d f i := by
  apply fixed
  intro j f g e i
  unfold flow
  refine mult_eq (fun _ _ => rfl) ?_
  intro n hn
  simp only [map_sum]
  exact sum_congr rfl fun v _ => e v n hn

def K (d : ℕ) := (G.existsK d).choose
omit [Fintype α] in
lemma K_eq (d : ℕ) (v : α) : G.K d v =
    C (G.lag d v) * U d ^ 3 + X * (U d ^ 2 * ∑ j ∈ G.N v, G.K d j) := (G.existsK d).choose_spec v

variable {G}
omit [Fintype α] in
lemma Cap.Kpos (cap : G.Cap d) (v : α) : Pos (G.K d v) := by
  apply dom_all; intro k
  induction k generalizing v with
  | zero => rw [G.K_eq]; apply zero_pre; simp [cap.lag_nonneg v]
  | succ k ih =>
    rw [G.K_eq]
    exact (((posC (cap.lag_nonneg v)).mulP ((udp d).powP _)).atN _).addP
       ((((udp d).powP 2).atN _).mulP (pre.sumP fun w _ => ih w)).XP

lemma Cap.Vnn (cap : G.Cap d) : 0 ≤ G.V d :=
  sum_nonneg fun v _ => mul_nonneg (by positivity) (cap.lag_nonneg v)

lemma Cap.ksum (cap : G.Cap d) :
    (∑ i, ∑ j ∈ G.N i, G.K d j) ≪ₚ C (G.V d) * U d ^ 3 * J d := by
  apply scale_contract (wp d)
  let T (v : α) := ∑ j ∈ G.N v, G.K d j
  have pos (v : α) : Pos (T v) := Dom.sumP fun w _ => cap.Kpos w
  have sub : (∑ i, ∑ j ∈ G.N i, T j) ≪ₚ C (d:ℝ) * ∑ i, T i := by
    rw [G.flip (fun _ j => T j),mul_sum]
    apply Dom.summ; intro i _
    rw [copies]
    exact (const_le (show ((G.N i).card:ℝ) ≤ (d:ℝ) by exact_mod_cast cap i)).scaleR (pos i)
  have r : (∑ i, ∑ j ∈ G.N i, G.K d j) =
      C (G.V d) * U d^3 + X * (U d^2 * ∑ i, ∑ j ∈ G.N i, T j) := by
    have part : (∑ i, ∑ j ∈ G.N i, C (G.lag d j)) = C (G.V d) := by
      rw [G.flip (fun _ j => C (G.lag d j))]
      simp only [copies, V, map_sum, map_mul,deg]
    rw [← part]
    simp only [sum_mul,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => G.K_eq d j
  conv_lhs => rw [r]
  apply (Dom.refl _).add
  have q := (sub.scale ((udp d).powP 2)).scale posX
  unfold W
  rw [← pow_two, mul_assoc (C (d:ℝ)), mul_left_comm (C (d:ℝ)) (U d^2)]; exact q

lemma Cap.Asum (cap : G.Cap d) (v : α) : G.A ∅ v ≪ₚ C (G.deg v:ℝ) * U d := by
  rw [A,free,sdiff_empty,deg,←copies]
  exact Dom.summ fun i _ => (cap.bounds _ _).2

lemma Cap.total (cap : G.Cap d) (hd : 2 ≤ d) (r : S)
    (h : ∀ v, ∀ w ∈ G.N v, G.D d {v} w ≪ₚ G.K d w + r) :
    G.loss d ≪ₚ C (2*G.V d)*U d^5*J d + C (2*G.size)*U d^2*r := by
  let L (v : α) := C (G.lag d v) * (U d * (C (G.deg v:ℝ) * U d))
  have a : ∀ v, G.short d v ≪ₚ U d ^ 2 * (L v + ∑ w ∈ G.N v, (G.K d w + r)) := by
    intro v
    rw [short,pow_two]
    have p : Pos (G.A ∅ v) := Dom.sumP fun _ _ => (cap.bounds _ _).1
    have g := (qu hd).mul (cap.bounds ∅ v).2 (qp hd) (cap.bounds _ _).1
    refine g.mul (((((bu hd).mul (cap.Asum v) (bp hd) p).scale (posC
      (cap.lag_nonneg v)))).add (Dom.summ (h v))) ((qp hd).mulP (cap.bounds _ _).1) ?_
    exact ((posC (cap.lag_nonneg v)).mulP ((bp hd).mulP p)).addP
      (Dom.sumP fun _ hw => cap.Dpos hd (single_link hw))
  have b : (∑ v, L v) = C (G.V d) * U d ^2 := by
    rw [V,map_sum,sum_mul]
    exact sum_congr rfl fun _ _ => by unfold L; rw [map_mul]; ring
  have c : (∑ v, ∑ _w ∈ G.N v, r) = C (2*G.size)*r := by
    simp only [copies,←sum_mul,←map_sum,size,deg]
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply (Dom.summ (s:=univ) (fun i _ => a i)).trans
  rw [←mul_sum]; simp only [sum_add_distrib,b,c]
  have u := udp d
  have ej : U d^2 ≪ₚ U d^3 * J d := by
    have hu : (1:S) ≪ₚ U d := by
      conv_rhs => rw [U_eq]
      exact pos1.tail (posX.mulP (wp d))
    have hj : (1:S) ≪ₚ J d := by
      conv_rhs => rw [jstep]
      exact pos1.tail (posX.mulP ((wp d).mulP (jp d)))
    have z := ((hu.mul hj pos1 pos1).scale (u.powP 2))
    rw [mul_one,mul_one,←mul_assoc,←pow_succ] at z
    exact z
  have z := (((ej.scale (posC cap.Vnn)).add (cap.ksum.add (Dom.refl (C (2*G.size)*r)))).scale (u.powP 2))
  apply z.trans
  simp only [map_mul,map_ofNat]
  convert Dom.refl _ using 1
  ring
