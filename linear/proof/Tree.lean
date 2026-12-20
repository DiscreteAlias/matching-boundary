module
public import Message

@[expose] public section
open Finset PowerSeries
noncomputable section
open scoped Classical
namespace Boundary

def B (d : ℕ) := U ((d:ℝ)-1)
def Q (d : ℕ) := geom (C (d:ℝ) * B d)
def W (d : ℕ) := C (d:ℝ) * (U d * U d)
def J (d : ℕ) := geom (W d)

variable {d : ℕ} {α : Type} [Fintype α]
lemma udp (d : ℕ) : Pos (U d) := U_pos (by positivity)
lemma bp (h : 2 ≤ d) : Pos (B d) := by
  have t : (2:ℝ) ≤ d := by exact_mod_cast h
  exact U_pos (by linarith)
lemma qp (h : 2 ≤ d) : Pos (Q d) := geom_pos ((posC (by positivity)).mulP (bp h))
lemma bu (h : 2 ≤ d) : B d ≪ₚ U d := by
  have : (2:ℝ) ≤ d := by exact_mod_cast h
  exact U_mono (by linarith) (by linarith)
lemma qu (h : 2 ≤ d) : Q d ≪ₚ U d :=
  geo_le (by positivity) ((posC (by positivity)).mulP (bp h)) ((bu h).scale (posC (by positivity)))
lemma wp (d : ℕ) : Pos (W d) :=
  (posC (by positivity)).mulP ((udp d).mulP (udp d))
lemma jp (d : ℕ) : Pos (J d) := geom_pos (wp d)
lemma jstep (d : ℕ) : J d = 1 + X * (W d * J d) := geom_eq _
@[simp] lemma bc (d : ℕ) : constantCoeff (B d) = 1 := U_zero _
@[simp] lemma qc (d : ℕ) : constantCoeff (Q d) = 1 := geom_zero _
@[simp] lemma jc (d : ℕ) : constantCoeff (J d) = 1 := geom_zero _
lemma B_eq (d : ℕ) : B d = 1+X*(C ((d:ℝ)-1)*(B d*B d)) := U_eq _
lemma Q_eq (d : ℕ) : Q d = 1+X*(C (d:ℝ)*B d*Q d) := geom_eq _

namespace Board

variable (G : Board α)

def miss (d : ℕ) (s : Finset α) (v : α) : ℝ :=
  ((d:ℝ)-1) - (G.free s v).card
def D (d : ℕ) (s : Finset α) (v : α) : S :=
  B d * G.F s v * (C ((d:ℝ)-1) * B d - G.A s v)
lemma step1 (d : ℕ) {s : Finset α} {v : α} (hv : v ∉ s) :
    B d - G.F s v = X * G.D d s v := by
  unfold D
  have e := B_eq d
  have a := G.fstep hv
  linear_combination G.F s v * e - B d * a

lemma step2 (d : ℕ) (s : Finset α) (v : α) :
    G.D d s v = B d * G.F s v *
    (C (G.miss d s v)*B d + X*∑ w ∈ G.free s v, G.D d (insert v s) w) := by
  unfold D at *
  apply congrArg (B d * G.F s v * ·)
  have f : X * (∑ w ∈ G.free s v, G.D d (insert v s) w) =
      C ((G.free s v).card:ℝ) * B d - G.A s v := by
    rw [mul_sum,←copies,A,←sum_sub_distrib]
    refine sum_congr rfl fun w hw => (G.step1 d ?_).symm
    obtain ⟨i,j⟩ := mem_sdiff.mp hw
    exact fun h => (mem_insert.mp h).elim (G.ne i).symm j
  unfold D at f
  rw [f]; simp only [miss,map_sub]; ring

def short (d : ℕ) (v : α) : S :=
  Q d * G.F ∅ v * (C (G.lag d v) * (B d * G.A ∅ v) + ∑ w ∈ G.N v, G.D d {v} w)
def loss (d : ℕ) : S := ∑ v, G.short d v
lemma short_eq (d : ℕ) (v : α) :
    C (G.deg v:ℝ) * (Q d * B d) - G.F ∅ v * G.A ∅ v = X * G.short d v := by
  have f : X * (∑ w ∈ G.N v, G.D d {v} w) = C (G.deg v:ℝ) * B d - G.A ∅ v := by
    rw [mul_sum,deg,← copies,A,free,sdiff_empty,←sum_sub_distrib]
    refine sum_congr rfl fun w hw => (G.step1 d ?_).symm
    exact fun h => (G.ne hw).symm (mem_singleton.mp h)
  unfold short lag
  rw [map_sub,mul_left_comm X (Q d * G.F ∅ v),mul_add X,f]
  have q := Q_eq d
  have a := G.fstep (notMem_empty v)
  linear_combination G.F ∅ v * G.A ∅ v * q - C (G.deg v:ℝ) * (Q d * B d) * a

theorem center (d : ℕ) : C (2*G.size) * (Q d*B d) - G.press = X * G.loss d := by
  rw [size,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),map_sum,sum_mul,press,
    ←sum_sub_distrib,loss,mul_sum]
  exact sum_congr rfl fun v _ => G.short_eq d v

def linked (s : Finset α) (v : α) : Prop :=
  v ∉ s ∧ ∃ u ∈ s, u ∈ G.N v

variable {G}

omit [Fintype α] in
lemma next_link {s : Finset α} {v w : α} (h : w ∈ G.free s v) :
    G.linked (insert v s) w := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  exact ⟨fun i => (mem_insert.mp i).elim (G.ne a).symm b, v, mem_insert_self ..,G.sym a⟩

omit [Fintype α] in
lemma Cap.miss_nn (cap : G.Cap d) {s v} (h : G.linked s v) : 0 ≤ G.miss d s v := by
  obtain ⟨w,hw,i⟩ := h.2
  have hu : insert w (G.free s v) ⊆ G.N v := by
    exact insert_subset i sdiff_subset
  have w0 : w ∉ G.free s v := fun k => (mem_sdiff.mp k).2 hw
  have he := (card_le_card hu).trans (cap v)
  rw [card_insert_of_notMem w0] at he
  have a : ((G.free s v).card:ℝ)+1 ≤ d := by exact_mod_cast he
  unfold miss; linarith

lemma Cap.Dpos (cap : G.Cap d) (hd : 2 ≤ d) {s v} (h : G.linked s v) : Pos (G.D d s v) := by
  apply dom_all; intro k
  induction k generalizing s v with
  | zero =>
    rw [G.step2]
    apply zero_pre; simp [cap.miss_nn h]
  | succ k ih =>
    rw [G.step2]
    apply pre.mulP (((bp hd).mulP (cap.bounds s v).1).atN _)
    apply pre.addP (((posC (cap.miss_nn h)).mulP (bp hd)).atN _)
    exact (pre.sumP fun w hw => ih (next_link hw)).XP

omit [Fintype α] in
lemma single_link {v w} (hw : w ∈ G.N v) : G.linked {v} w :=
  ⟨by simp [(G.ne hw).symm],v,mem_singleton_self _,G.sym hw⟩

lemma Cap.loss_pos (cap : G.Cap d) (hd : 2 ≤ d) : Pos (G.loss d) := by
  apply Dom.sumP; intro v _
  unfold short
  apply Dom.mulP ((qp hd).mulP (cap.bounds _ _).1)
  refine Dom.addP ((posC (cap.lag_nonneg v)).mulP ((bp hd).mulP ?_)) ?_
  · exact Dom.sumP fun _ _ => (cap.bounds _ _).1
  exact Dom.sumP fun w hw => cap.Dpos hd (single_link hw)
