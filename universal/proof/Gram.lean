module
public import Spectral
public import Correction
@[expose] public section
noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder
namespace Boundary.Board
set_option maxHeartbeats 3000000
variable {α : Type} [Fintype α] {G : Board α} {d : ℕ}

theorem Full.multiple (r : G.Full d) : d ∣ G.count 1 := by
  have h := G.half_count true
  have q : ∀ x, G.deg x = d := r
  simp only [q,sum_const,nsmul_eq_mul,G.edge_count,mul_comm] at h
  exact ⟨(G.half true).card,by exact_mod_cast h.symm⟩

def slab (G : Board α) (s : Bool) : Matrix α α ℝ :=
  Matrix.of fun a b => if G.side a = s then G.shut b a else 0
def gram (G : Board α) (s : Bool) := G.slab s * (G.slab s)ᴴ
theorem gram_psd (G : Board α) (s : Bool) : (G.gram s).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

theorem gram_apply (G : Board α) (s : Bool) (a c : α) :
    G.gram s a c = if G.side a = s then ∑ b ∈ G.N a, G.shut b c else 0 := by
  rw [gram,Matrix.mul_apply]
  simp only [slab,of_apply,conjTranspose_apply,star_trivial]
  split
  · rename_i h
    rw [←show univ.filter (fun b => b ∈ G.N a) = G.N a by ext;simp,sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases x : b ∈ G.N a
    · by_cases y : b ∈ G.N c
      · have m := G.cross x
        have l := G.cross y
        have z : G.side c = s := by grind [Bool]
        simp [shut,x,z]
      simp [shut,x,y]
    simp [shut,x]
  · rename_i h
    simp

theorem gram_trace (G : Board α) (s : Bool) : (G.gram s).trace = G.count 1 := by
  rw [←edge_count,←G.half_count s,half,sum_filter,trace]
  refine sum_congr rfl fun a _ => ?_
  rw [diag_apply,gram_apply]
  split
  · rw [show (∑ b ∈ G.N a, G.shut b a) = ∑ _ ∈ G.N a, (1:ℝ) from
        sum_congr rfl fun b h => by simp [shut,h]]
    simp [deg]
  rfl

theorem gram_sum (G : Board α) (s : Bool) (a : α) (f : α → ℝ) :
    ∑ c, G.gram s a c * f c =
    if G.side a = s then ∑ b ∈ G.N a, ∑ c ∈ G.N b, f c else 0 := by
  simp_rw [gram_apply]
  split
  · rename_i h
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [←show univ.filter (fun c => c ∈ G.N b) = G.N b by ext;simp,sum_filter]
    refine sum_congr rfl fun c _ => ?_
    have e : b ∈ G.N c ↔ c ∈ G.N b := ⟨G.sym,G.sym⟩
    simp [shut,e]
  · rename_i h
    simp

theorem Full.gram_bound (r : G.Full d) (s : Bool) (a : α) :
    ∑ c, G.gram s a c ≤ (d:ℝ)^2 := by
  have y := G.gram_sum s a (fun _ => 1)
  have q : ∀ b, (G.N b).card = d := r
  simp only [mul_one,sum_const,nsmul_eq_mul,q] at y
  rw [y]
  split
  · exact le_of_eq (by ring)
  positivity

def circuit (G : Board α) (a : α) :=
  ∑ b ∈ G.N a, ∑ c ∈ G.N b, ∑ e ∈ G.N c, G.shut a e

theorem gram_diag (G : Board α) (s : Bool) (a : α) :
    (G.gram s * G.gram s) a a = if G.side a = s then G.circuit a else 0 := by
  rw [Matrix.mul_apply,G.gram_sum s a (fun c => G.gram s c a)]
  split
  · rename_i h
    refine sum_congr rfl fun b i => sum_congr rfl fun c j => ?_
    have z : G.side c = s := by have := G.cross i;have := G.cross j;grind [Bool]
    rw [gram_apply, ite_eq_left z]
    refine sum_congr rfl fun e _ => ?_
    simp only [shut,show e ∈ G.N a ↔ a ∈ G.N e from ⟨G.sym,G.sym⟩]
  rfl

omit [Fintype α] in
theorem Full.closeCount (r : G.Full d) (a : α) :
    G.circuit a = (d:ℝ)*(2*d-1) +
    ∑ b ∈ G.N a, ∑ c ∈ G.free {a} b, ∑ e ∈ G.free {b,a} c, G.shut a e := by
  have q : ∀ b, (G.N b).card = d := r
  rw [show (d:ℝ)*(2*d-1) = ∑ _ ∈ G.N a, (2*(d:ℝ)-1) by simp [q];ring,←sum_add_distrib]
  refine sum_congr rfl fun b i => ?_
  have o : ∑ e ∈ G.N a, G.shut a e = d := by
    rw [show (∑ e ∈ G.N a, G.shut a e) = ∑ _ ∈ G.N a, (1:ℝ) from
      sum_congr rfl fun e x => by simp [shut,G.sym x]]
    simp [q]
  have cut (v w : α) (t : w ∈ G.N v) (f : α → ℝ) :
      ∑ x ∈ G.N v, f x = (∑ x ∈ G.free {w} v, f x) + f w := by
    rw [free,sdiff_singleton_eq_erase, sum_erase_add _ _ t]
  rw [cut b a (G.sym i) (fun c => ∑ e ∈ G.N c, G.shut a e),o]
  have aux : (∑ _ ∈ G.free {a} b, (1:ℝ)) + 1 = d := by
    rw [← cut b a (G.sym i) (fun _ => 1)]
    simp [q]
  have w : (∑ c ∈ G.free {a} b, ∑ e ∈ G.N c, G.shut a e) =
      ∑ c ∈ G.free {a} b, ((∑ e ∈ G.free {b,a} c, G.shut a e)+1) := by
    refine sum_congr rfl fun c j => ?_
    have y := (mem_sdiff.mp j).1
    rw [trim i y,cut c b (G.sym y) (G.shut a),show G.shut a b=1 by simp [shut,G.sym i]]
  rw [w,sum_add_distrib]
  linarith

theorem Full.traceIdentity (r : G.Full d) :
    (G.gram true*G.gram true).trace + (G.gram false*G.gram false).trace =
      2*(G.count 1:ℝ)*(2*d-1)+G.loops := by
  have e : ∑ _ : α, (d:ℝ) = 2*(G.count 1:ℝ) := by
    rw [←G.edge_count,size]
    simp only [show ∀ a, G.deg a = d from r]
    ring
  rw [←e,sum_mul,loops,trips,trace,trace,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [diag_apply,diag_apply,gram_diag,gram_diag,r.closeCount]
  cases G.side a <;> simp

theorem Full.graphGap (r : G.Full d) (hd : 2 ≤ d) :
    0 ≤ ((d:ℝ)-1)^2*G.count 1 - G.loops/2 ∧
    (¬d^2 ∣ G.count 1 → (d:ℝ)*((d:ℝ)^2-d) ≤ ((d:ℝ)-1)^2*G.count 1 - G.loops/2) := by
  have p (s : Bool) (a b : α) : 0 ≤ G.gram s a b := by
    rw [gram_apply]
    split
    · exact sum_nonneg fun w _ => by unfold shut;split <;> norm_num
    exact le_rfl
  have g (s : Bool) := Universal.matrixGap hd r.multiple _ (G.gram_psd s) (p s)
    (r.gram_bound s) (G.gram_trace s)
  constructor
  · linarith only [(g true).1,(g false).1,r.traceIdentity]
  intro e
  linarith only [(g true).2 e,(g false).2 e,r.traceIdentity]
