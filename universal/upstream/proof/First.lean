module
public import Pins
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary.Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}
set_option maxHeartbeats 1500000

lemma mul1 (f g : S) : coeff 1 (f*g) = constantCoeff f*coeff 1 g + coeff 1 f*constantCoeff g := by
  rw [Boundary.conv]; simp [sum_range_succ]
lemma mul2 (f g : S) : coeff 2 (f*g) = constantCoeff f*coeff 2 g + coeff 1 f*coeff 1 g +
    coeff 2 f*constantCoeff g := by rw [Boundary.conv]; simp [sum_range_succ]
lemma mul3 (f g : S) : coeff 3 (f*g) = constantCoeff f*coeff 3 g + coeff 1 f*coeff 2 g +
    coeff 2 f*coeff 1 g + coeff 3 f*constantCoeff g := by rw [Boundary.conv]; simp [sum_range_succ]
@[simp] lemma B1 (d : ℕ) : coeff 1 (B d) = (d:ℝ)-1 := by
  rw [B_eq,map_add,coeff_succ_X_mul];simp [coeff_one]
@[simp] lemma Q1 (d : ℕ) : coeff 1 (Q d) = d := by
  rw [Q_eq,map_add,coeff_succ_X_mul];simp [coeff_one]
lemma F1 {s : Finset α} {v} (hv : v ∉ s) :
    coeff 1 (G.F s v) = (G.free s v).card := by
  rw [G.fstep hv,map_add,coeff_succ_X_mul]; simp [coeff_one,A]
omit [Fintype α] in
lemma byOne (G : Board α) (d : ℕ) {a b} (h : b ∈ G.N a) :
    G.miss d {a} b = G.lag d b := by rw [miss_eq,sing h];simp
omit [Fintype α] in
lemma byTwo (G : Board α) (d : ℕ) {a b c} (i : b ∈ G.N a) (j : c ∈ G.N b) :
    G.miss d {b,a} c = G.lag d c := by rw [miss_eq,two i j];simp
omit [Fintype α] in
lemma free1 (G : Board α) {a b} (h : b ∈ G.N a) :
    ((G.free {a} b).card:ℝ) = (G.deg b:ℝ)-1 := by
  have i := G.free_eq {a} b
  rw [sing h, card_singleton] at i
  rw [←i];push_cast;ring

lemma d1 {s v} (h : G.linked s v) (d : ℕ) :
    coeff 1 (G.D d s v) =
    (2*((d:ℝ)-1)+(G.free s v).card)*G.miss d s v +
     ∑ w ∈ G.free s v, G.miss d (insert v s) w := by
  rw [step2,mul1,mul1 _ (G.F _ _),F1 h.1,map_add,coeff_succ_X_mul,coeff_C_mul]
  simp only [coeff_zero_eq_constantCoeff_apply,map_mul,map_add,map_sum,dc,bc,fc,B1,constantCoeff_C,constantCoeff_X]
  ring
def nbrLag (G : Board α) (d : ℕ) (v : α) := ∑ w ∈ G.N v, G.lag d w

lemma firstEdge (G : Board α) (d : ℕ) {a b} (i : b ∈ G.N a) :
    coeff 1 (G.D d {a} b) =
      (2*((d:ℝ)-1)+(G.deg b-1 : ℝ))*G.lag d b + (G.nbrLag d b-G.lag d a) := by
  rw [d1 (single_link i),G.byOne d i,G.free1 i]
  congr 1
  rw [sum_congr (s₁:=G.free {a} b) rfl (g:=G.lag d) (fun c h => G.byTwo d i (mem_sdiff.mp h).1)]
  rw [nbrLag,free,sdiff_singleton_eq_erase, sum_erase_eq_sub (G.sym i)]

def Layer (G : Board α) (d : ℕ) := ∀ ⦃a b⦄, b ∈ G.N a → G.deg a ≠ d → G.deg b = d
lemma firstShort (lay : G.Layer d) (v : α) :
    coeff 1 (G.short d v) =
    (3*d+G.deg v-3 : ℝ)*G.tax d v + ∑ w ∈ G.N v,
      ((4*d+G.deg w-3 : ℝ)*G.lag d w + G.nbrLag d w) := by
  have a : constantCoeff (G.A ∅ v) = (G.deg v:ℝ) := by simp [A,free,deg]
  have b : coeff 1 (G.A ∅ v) = ∑ w ∈ G.N v, ((G.deg w:ℝ)-1) := by
    rw [A,map_sum,free,sdiff_empty]
    exact sum_congr rfl fun w hw => (F1 (single_link hw).1).trans (G.free1 hw)
  have c : (∑ w ∈ G.N v, G.miss d {v} w) = G.nbrLag d v :=
    sum_congr rfl fun _ h => G.byOne d h
  rw [short,mul1,mul1 _ (G.F _ _),F1 (notMem_empty _),map_add (coeff 1),coeff_C_mul,
    mul1 _ (G.A ∅ v),b,map_sum (coeff 1),sum_congr rfl (fun _ hw => G.firstEdge d hw)]
  simp only [map_mul,map_add,map_sum,constantCoeff_C,bc,fc,qc,B1,Q1,a,dc,c,free,sdiff_empty]
  have x : G.lag d v * (∑ w ∈ G.N v, ((G.deg w:ℝ)-1)) = G.tax d v * (d-1:ℝ) := by
    rw [mul_sum]
    have h : ∀ w ∈ G.N v, G.lag d v*((G.deg w:ℝ)-1) = G.lag d v*((d:ℝ)-1) := by
      intro w i
      by_cases j : G.deg v = d
      · simp [lag,j]
      rw [lay i j]
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,tax,deg];ring
  have y : (G.deg v:ℝ)*G.nbrLag d v = d*G.nbrLag d v := by
    unfold nbrLag
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun w i => ?_
    by_cases j : G.deg w = d
    · simp [lag,j]
    rw [lay (G.sym i) j]
  have q : (∑ w ∈ G.N v, ((4*d+G.deg w-3 : ℝ)*G.lag d w + G.nbrLag d w)) =
      (∑ w ∈ G.N v, ((2*((d:ℝ)-1)+(G.deg w-1:ℝ))*G.lag d w + (G.nbrLag d w-G.lag d v))) +
        (2*d:ℝ)*G.nbrLag d v + G.tax d v := by
    unfold nbrLag tax
    rw [mul_sum,←sum_add_distrib,deg,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
    exact sum_congr rfl fun w _ => by ring
  rw [q]
  unfold tax deg at *
  linarith only [x,y]

lemma lossOne (g : G.Layer d) :
    coeff 1 (G.loss d) = ∑ v, ((7*d+2*G.deg v-6 : ℝ)*G.tax d v + G.deg v*G.nbrLag d v) := by
  rw [loss,map_sum]
  simp_rw [firstShort g]
  rw [sum_add_distrib,G.flip (fun _ w => ((4*d+G.deg w-3 : ℝ)*G.lag d w + G.nbrLag d w)),←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [sum_const,nsmul_eq_mul,tax,deg];ring

lemma Pins.first (g : G.Pins d) : coeff 1 (G.loss d) = 6*((d:ℝ)-1)*(3*d-2) := by
  have z : ∑ v, (G.deg v : ℝ)*G.nbrLag d v = (d:ℝ)*G.V d := by
    unfold nbrLag
    simp only [mul_sum]
    rw [G.flip (fun v w => (G.deg v:ℝ)*G.lag d w)]
    unfold V
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    have e : ∀ v ∈ G.N w, (G.deg v:ℝ)*G.lag d w = d*G.lag d w := by
      intro v i
      by_cases j : G.deg w = d
      · simp [lag,j]
      rw [g.across i j]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,deg];ring
  have a : ∑ v, G.tax d v = 2*((d:ℝ)-1) := g.values.1
  rw [lossOne (G:=G) (d:=d) (fun _ _ i => g.across i),sum_add_distrib,z,g.values.1]
  simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,←mul_sum,a,mul_assoc]
  have u : (∑ v, (G.deg v:ℝ)*G.tax d v) = ((d:ℝ)-1)*d := by
    simpa only [mul_comm (G.tax d _) _] using g.values.2
  rw [u]; ring
lemma Full.first (r : R.Full d) : coeff 1 (R.loss d) = 0 := by
  rw [lossOne (G:=R) (d:=d) (fun _ _ _ _ => r _)]
  simp [tax,nbrLag,lag,show ∀ v,R.deg v = d from r]
