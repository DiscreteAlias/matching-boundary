module
public import Walks
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary.Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}
set_option maxHeartbeats 1500000

omit [Fintype β] in
lemma Full.lag0 (r : R.Full d) (a) : R.lag d a = 0 := by simp [lag,r a]

lemma Full.third (r : R.Full d) {a b c e}
    (i : b ∈ R.N a) (j : c ∈ R.free {a} b) (k : e ∈ R.free {b,a} c) :
    coeff 1 (R.D d {c,b,a} e) = (3*((d:ℝ)-1)-1)*R.shut a e +
      ∑ f ∈ R.free {c,b,a} e, R.shut b f := by
  have x := thirds i j k d
  rw [r.lag0,zero_add] at x
  have w := x
  unfold miss at w
  have f : ∀ z ∈ R.free {c,b,a} e, R.miss d {e,c,b,a} z = R.shut b z :=
    fun z l => by rw [fourths i j k l,r.lag0,zero_add]
  rw [d1 (next_link k),x,sum_congr rfl f]
  congr 1
  by_cases h : a ∈ R.N e <;> simp [shut,h] at w ⊢
  linarith

lemma Full.shift (_r : R.Full d) {s v} (_u : R.linked s v) (z : R.miss d s v = 0)
    (j : ℕ) :
    coeff (j+1) (R.D d s v) =
      coeff j (B d * R.F s v * ∑ w ∈ R.free s v, R.D d (insert v s) w) := by
  rw [step2,z,map_zero,zero_mul,zero_add,mul_left_comm,coeff_succ_X_mul]
lemma Full.mult (_r : R.Full d) {s v} (u : R.linked s v) (z : R.miss d s v = 0) :
    coeff 1 (B d * R.F s v) = 2*((d:ℝ)-1) := by
  rw [mul1,bc,fc,B1,F1 u.1];unfold miss at z;linarith

lemma Full.squareStep (r : R.Full d) {a b c} (i : b ∈ R.N a) (j : c ∈ R.free {a} b) :
    coeff 1 (R.D d {b,a} c) = ∑ e ∈ R.free {b,a} c, R.shut a e ∧
    coeff 2 (R.D d {b,a} c) = ∑ e ∈ R.free {b,a} c,
      ((5*((d:ℝ)-1)-1)*R.shut a e + ∑ f ∈ R.free {c,b,a} e, R.shut b f) := by
  have z : R.miss d {b,a} c = 0 := by rw [R.byTwo d i (mem_sdiff.mp j).1,r.lag0]
  have h : ∀ e ∈ R.free {b,a} c, R.miss d {c,b,a} e = R.shut a e :=
    fun e k => by rw [thirds i j k,r.lag0,zero_add]
  have p := r.shift (next_link j) z
  constructor
  · rw [p 0,coeff_zero_eq_constantCoeff_apply]; simp only [map_mul,map_sum,dc,bc,fc,one_mul,sum_congr rfl h]
  rw [p 1,mul1,r.mult (next_link j) z]
  simp only [map_mul,map_sum,dc,bc,fc,one_mul,sum_congr rfl h,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ k => by rw [r.third i j k];ring

lemma Full.edgeStep (r : R.Full d) {a b} (i : b ∈ R.N a) :
    coeff 1 (R.D d {a} b) = 0 ∧
    coeff 2 (R.D d {a} b) = ∑ c ∈ R.free {a} b, ∑ e ∈ R.free {b,a} c, R.shut a e ∧
    coeff 3 (R.D d {a} b) = ∑ c ∈ R.free {a} b, ∑ e ∈ R.free {b,a} c,
      ((7*((d:ℝ)-1)-1)*R.shut a e + ∑ f ∈ R.free {c,b,a} e, R.shut b f) := by
  have z : R.miss d {a} b = 0 := by rw [R.byOne d i,r.lag0]
  have h : constantCoeff (∑ c ∈ R.free {a} b, R.D d {b,a} c) = 0 := by
    rw [map_sum]; exact sum_eq_zero fun _ j => by rw [dc,R.byTwo d i (mem_sdiff.mp j).1,r.lag0]
  have p := r.shift (single_link i) z
  refine ⟨?_,?_,?_⟩
  · rw [p 0,coeff_zero_eq_constantCoeff_apply,map_mul,h,mul_zero]
  · rw [p 1,mul1,h,mul_zero,add_zero,map_mul,bc,fc,one_mul,one_mul,map_sum]
    exact sum_congr rfl fun _ j => (r.squareStep i j).1
  rw [p 2,mul2,h,mul_zero,add_zero,map_mul,bc,fc,one_mul,one_mul,r.mult (single_link i) z,
      map_sum,map_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun _ j => ?_
  rw [(r.squareStep i j).1,(r.squareStep i j).2,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma Full.rootStep (r : R.Full d) (a) :
    coeff 2 (R.short d a) = ∑ b ∈ R.N a, ∑ c ∈ R.free {a} b, ∑ e ∈ R.free {b,a} c, R.shut a e ∧
    coeff 3 (R.short d a) = ∑ b ∈ R.N a, ∑ c ∈ R.free {a} b, ∑ e ∈ R.free {b,a} c,
      ((9*(d:ℝ)-8)*R.shut a e + ∑ f ∈ R.free {c,b,a} e, R.shut b f) := by
  have z : constantCoeff (∑ b ∈ R.N a, R.D d {a} b) = 0 := by
    rw [map_sum]; exact sum_eq_zero fun _ i => by rw [dc,R.byOne d i,r.lag0]
  have t : coeff 1 (∑ b ∈ R.N a, R.D d {a} b) = 0 := by
    rw [map_sum]; exact sum_eq_zero fun _ i => (r.edgeStep i).1
  have q : coeff 1 (Q d * R.F ∅ a) = 2*(d:ℝ) := by
    rw [mul1,F1 (notMem_empty _),free,sdiff_empty,←deg,r a,qc,fc,Q1];ring
  rw [short,r.lag0,map_zero,zero_mul,zero_add,mul2,mul3,z,t,q,map_mul,qc,fc]
  simp only [mul_zero,add_zero,one_mul]
  constructor
  · rw [map_sum];exact sum_congr rfl fun _ i => (r.edgeStep i).2.1
  rw [map_sum,map_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun _ i => ?_
  rw [(r.edgeStep i).2.1,(r.edgeStep i).2.2,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  rw [mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem Full.second (r : R.Full d) : coeff 2 (R.loss d) = R.loops := by
  rw [loss,map_sum]; exact sum_congr rfl fun _ _ => (r.rootStep _).1
theorem Full.cubic (r : R.Full d) :
    coeff 3 (R.loss d) = 10*((d:ℝ)-1)*R.loops := by
  have w : (R.trips fun a b c e => ∑ f ∈ R.free {c,b,a} e, R.shut b f) = ((d:ℝ)-2)*R.loops := by
    rw [R.trips_flip (fun _ b _ _ f => R.shut b f)]
    unfold loops trips
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b i => sum_congr rfl fun c j =>
      sum_congr rfl fun e k => ?_
    by_cases l : a ∈ R.N e
    · have ne : b ≠ e := fun h => (mem_sdiff.mp k).2 (by simp [h])
      have b' := card_sdiff_add_card_eq_card (insert_subset i (singleton_subset_iff.mpr (R.sym l)))
      rw [card_pair ne,←deg,r a] at b'
      simp only [shut,l,ite_true,sum_const,nsmul_eq_mul,mul_one]
      rw [← b'];push_cast;ring
    simp [shut,l]
  rw [loss,map_sum,sum_congr rfl (fun a _ => (r.rootStep a).2)]
  simp only [sum_add_distrib,←mul_sum]
  unfold trips at w
  simp only [loops,trips] at *
  linarith only [w]
