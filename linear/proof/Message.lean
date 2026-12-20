module
public import Series
public import Degree

@[expose] public section
noncomputable section
open Finset PowerSeries
open scoped Classical
namespace Boundary.Board
variable {α : Type} [Fintype α] (G : Board α)

/-- Z evaluated at -X. -/
def Z (s : Finset α) : S := PowerSeries.mk fun j => (-1)^j * G.m s j
@[simp] lemma zc (s : Finset α) : constantCoeff (G.Z s) = 1 := by simp [Z]
lemma zunit (s : Finset α) : G.Z s * (G.Z s)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)
def F (s : Finset α) (v : α) := G.Z (insert v s) * (G.Z s)⁻¹
@[simp] lemma fc (s : Finset α) (v : α) : constantCoeff (G.F s v) = 1 := by simp [F]
def A (s : Finset α) (v : α) := ∑ w ∈ G.free s v, G.F (insert v s) w

lemma deletion {s : Finset α} {v : α} (hv : v ∉ s) :
    G.Z s = G.Z (insert v s) - X * ∑ w ∈ G.free s v, G.Z (insert w (insert v s)) := by
  apply PowerSeries.ext
  rintro (_|n)
  · simp
  rw [map_sub,coeff_succ_X_mul,map_sum]
  simp only [Z,coeff_mk,← mul_sum,pow_succ]
  rw [G.del hv n]
  conv_rhs =>
    rhs; rhs; arg 2; ext w
    rw [insert_comm w v]
  ring

lemma mulF (s : Finset α) (v : α) : G.F s v * G.Z s = G.Z (insert v s) := by
  rw [F, mul_assoc,mul_comm _ (G.Z s),zunit,mul_one]

lemma fstep {s : Finset α} {v : α} (hv : v ∉ s) :
    G.F s v = 1+X*(G.F s v * G.A s v) := by
  have r : G.F s v * G.A s v * G.Z s = ∑ w ∈ G.free s v, G.Z (insert w (insert v s)) := by
    rw [mul_right_comm, mulF, A, mul_sum]
    exact sum_congr rfl fun w _ => by rw [mul_comm, mulF]
  have e : G.F s v * G.Z s = (1+X*(G.F s v * G.A s v)) * G.Z s := by
    rw [mulF, add_mul, one_mul, mul_assoc X,r,G.deletion hv]
    ring
  exact mul_right_cancel₀ (show G.Z s ≠ 0 by intro h; simpa [h] using G.zc s) e

variable {G} {d : ℕ}
lemma Cap.bounds (cap : G.Cap d) (s : Finset α) (v : α) :
    Pos (G.F s v) ∧ G.F s v ≪ₚ U d := by
  suffices h : ∀ k s v, P k (G.F s v) ∧ pre k (G.F s v) (U d) from
    ⟨dom_all fun k => (h k s v).1,dom_all fun k => (h k s v).2⟩
  intro k
  induction k with
  | zero =>
    intro s v; constructor <;> apply zero_pre <;> simp
  | succ k ih =>
    intro s v
    by_cases hv : v ∈ s
    · rw [F, insert_eq_of_mem hv, zunit]
      refine ⟨pos1.atN _,?_⟩
      rw [U_eq]
      exact (pos1.tail (posX.mulP ((posC (by positivity)).mulP
        ((U_pos (by positivity)).mulP (U_pos (by positivity)))))).atN _
    have a : P k (G.A s v) := pre.sumP fun w _ => (ih _ w).1
    have b : pre k (G.A s v) (C (d:ℝ) * U d) := by
      have e : ((G.free s v).card : ℝ) ≤ (d:ℝ) := by
        exact_mod_cast le_trans (card_le_card sdiff_subset) (cap v)
      apply pre.trans (b:=∑ _w ∈ G.free s v, U (d:ℝ))
      · exact pre.summ fun w _ => (ih _ w).2
      rw [copies]
      exact ((const_le e).scaleR (U_pos (by positivity))).atN _
    obtain ⟨i,j⟩ := ih s v
    rw [G.fstep hv, U_eq]
    refine ⟨(pos1.atN _).addP (i.mulP a).XP, (pre.refl 1).add ?_⟩
    rw [← mul_assoc (C _) (U _) (U _), mul_comm (C _ * _)]
    exact (j.mul b i a).shift

def press (G : Board α) : S := ∑ v, G.F ∅ v * G.A ∅ v
lemma pressZ (G : Board α) (j : ℕ) :
    coeff j (G.press * G.Z ∅) = 2*(j+1:ℝ)*(-1)^j*G.m ∅ (j+1) := by
  unfold press
  rw [sum_mul,map_sum]
  simp only [mul_right_comm (G.F _ _) (G.A _ _) (G.Z ∅),mulF]
  simp only [A,free,sdiff_empty,mul_sum,map_sum,insert_empty_eq]
  have r : ∀ v w, coeff j (G.Z {v} * G.F {v} w) = (-1)^j * G.m {v,w} j := by
    intro v w
    rw [mul_comm,mulF,pair_comm,Z,coeff_mk]
  simp only [r,← mul_sum,G.derivative]
  ring

lemma Cap.pressBounds (cap : G.Cap d) : Pos G.press ∧
    G.press ≪ₚ C (2*G.size) * (U d*U d) := by
  have e : G.press = ∑ v, ∑ w ∈ G.N v, G.F ∅ v * G.F {v} w := by
    simp only [press,A,free,sdiff_empty,insert_empty_eq,mul_sum]
  rw [e]
  constructor
  · exact Dom.sumP fun i _ => Dom.sumP fun j _ => (cap.bounds _ _).1.mulP (cap.bounds _ _).1
  have t : (∑ v, ∑ _w ∈ G.N v, U d * U d) = C (2*G.size) * (U d * U d) := by
    simp only [copies,←sum_mul,←map_sum,size,deg]; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; ring
  rw [← t]
  exact Dom.summ fun i _ => Dom.summ fun j _ => (cap.bounds _ _).2.mul (cap.bounds _ _).2
    (cap.bounds _ _).1 (cap.bounds _ _).1

@[simp] lemma press0 (G : Board α) : constantCoeff G.press = 2*G.size := by
  simp [press,A,free,size,deg]; ring
