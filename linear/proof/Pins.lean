module
public import Boundary
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary.Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}
set_option maxHeartbeats 1500000

def Pins (G : Board α) (d : ℕ) : Prop :=
  ∃ x v, x ≠ v ∧ G.side x = G.side v ∧ G.deg x = 1 ∧ G.deg v + 1 = d ∧
    ∀ w, w ≠ x → w ≠ v → G.deg w = 0 ∨ G.deg w = d

theorem partner (r : R.Full d)
    (cap : G.Cap d) (eq : G.size = R.size)
    (bad : ∃ v, 0 < G.deg v ∧ G.deg v < d) :
    ∃ v w, w ≠ v ∧ G.side w = G.side v ∧ 0 < G.deg v ∧ G.deg v < d ∧ 0 < G.deg w ∧ G.deg w < d := by
  obtain ⟨v,hv,lt⟩ := bad
  let T := (G.half (G.side v)).erase v
  have ex : ∃ w ∈ T, 0 < G.deg w ∧ G.deg w < d := by
    by_contra hn
    let U := T.filter (fun a => 0 < G.deg a)
    have hb : ∑ a ∈ T, (G.deg a:ℝ) = U.card * (d:ℝ) := by
      have u : ∑ a ∈ T, (G.deg a:ℝ) = ∑ _a ∈ U, (d:ℝ) := by
        rw [show U = T.filter (fun a => 0 < G.deg a) from rfl,sum_filter]
        refine sum_congr rfl fun w hw => ?_
        split
        · rename_i h
          have t := cap w
          have s : ¬G.deg w < d := fun l => hn ⟨w,hw,h,l⟩
          exact_mod_cast (le_antisymm t (le_of_not_gt s))
        · rename_i h
          simp [Nat.eq_zero_of_not_pos h]
      simpa using u
    have x := G.half_count (G.side v)
    rw [← add_sum_erase _ _ (show v ∈ G.half (G.side v) by simp [half]),hb,eq,
      ← R.half_count true] at x
    have hr : ∀ i, R.deg i = d := r
    simp only [hr,sum_const,nsmul_eq_mul] at x
    have m : G.deg v + U.card*d = (R.half true).card*d := by exact_mod_cast x
    have c : U.card < (R.half true).card := by
      by_contra! hi
      have := Nat.mul_le_mul_right d hi
      omega
    have := Nat.mul_le_mul_right d (show U.card + 1 ≤ _ from c)
    change (U.card + 1)*d ≤ _ at this
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
  obtain ⟨w,hw,ha,hb⟩ := ex
  exact ⟨v,w,(mem_erase.mp hw).1,(mem_filter.mp (mem_erase.mp hw).2).2,hv,lt,ha,hb⟩

def tax (G : Board α) (d : ℕ) (w : α) := (G.deg w:ℝ)*G.lag d w
omit [Fintype α] in
lemma Cap.tax_nn (cap : G.Cap d) (w : α) : 0 ≤ G.tax d w :=
  mul_nonneg (by positivity) (cap.lag_nonneg w)
omit [Fintype α] in
lemma Cap.endTax (_cap : G.Cap d) {x} (a : 0 < G.deg x) (b : G.deg x < d)
    (h : G.tax d x < d) : G.deg x = 1 ∨ G.deg x + 1 = d := by
  by_contra! ne
  have l : (2:ℝ) ≤ G.deg x := by exact_mod_cast (show 2 ≤ G.deg x by omega)
  have r : (G.deg x:ℝ)+2 ≤ d := by exact_mod_cast (show G.deg x+2 ≤ d by omega)
  unfold tax lag at h
  nlinarith
theorem force_pins (hd : 2 ≤ d) (cap : G.Cap d) (r : R.Full d) (eq : G.size = R.size)
    (bad : G.Under d) (low : G.V d < 2*((d:ℝ)-1)+1) : G.Pins d := by
  obtain ⟨v,w,ne,sw,a,b,c,e⟩ := partner r cap eq bad
  have two' : G.tax d v + G.tax d w ≤ G.V d := by
    have p := sum_le_sum_of_subset_of_nonneg (f:=G.tax d) (subset_univ ({v,w}:Finset α))
      (fun i _ _ => cap.tax_nn i)
    rw [sum_pair ne.symm] at p
    exact p
  have vl : (d:ℝ)-1 ≤ G.tax d v := cap.one _ a b
  have wl : (d:ℝ)-1 ≤ G.tax d w := cap.one _ c e
  have rest : ∀ z, z ≠ v → z ≠ w → G.deg z = 0 ∨ G.deg z = d := by
    intro z zv zw
    by_contra! nz
    have zl : (d:ℝ)-1 ≤ G.tax d z := cap.one _ (by omega) (by have := cap z;omega)
    have p := sum_le_sum_of_subset_of_nonneg (f:=G.tax d) (subset_univ ({z,v,w}:Finset α))
      (fun i _ _ => cap.tax_nn i)
    rw [sum_insert (by simp [zv,zw]),sum_pair ne.symm] at p
    change _ ≤ G.V d at p
    linarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  have pair : G.deg v + G.deg w = d := by
    let T := ((G.half (G.side v)).erase v).erase w
    let U := T.filter (fun z => 0 < G.deg z)
    have h : ∑ i ∈ T, (G.deg i:ℝ) = U.card * (d:ℝ) := by
      suffices ∑ i ∈ T, (G.deg i:ℝ) = ∑ _ ∈ U, (d:ℝ) by simpa using this
      unfold U
      rw [sum_filter]
      apply sum_congr rfl
      intro i hi
      rcases mem_erase.mp hi with ⟨iw,t⟩
      rcases rest i (mem_erase.mp t).1 iw with x|x <;> simp [x,show 0 < d by omega]
    have p := G.half_count (G.side v)
    rw [← add_sum_erase _ _ (show v ∈ G.half (G.side v) by simp [half]),
      ← add_sum_erase _ _ (show w ∈ (G.half (G.side v)).erase v by simp [half,sw,ne]),h,
      eq,← R.half_count true] at p
    have hr : ∀ i, R.deg i = d := r
    simp only [hr,sum_const,nsmul_eq_mul] at p
    have m : G.deg v + (G.deg w + U.card*d) = (R.half true).card*d := by exact_mod_cast p
    have lt : U.card < (R.half true).card := by
      by_contra! f; have := Nat.mul_le_mul_right d f; omega
    have u := Nat.mul_le_mul_right d (show U.card+1 ≤ _ from lt)
    rw [Nat.add_mul,Nat.one_mul] at u
    by_contra L
    have j : U.card+1 < (R.half true).card := by
      by_contra! f; have t := Nat.mul_le_mul_right d f;rw [Nat.add_mul,Nat.one_mul] at t;omega
    have t := Nat.mul_le_mul_right d (show U.card+1+1 ≤ _ from j)
    simp only [Nat.add_mul,Nat.one_mul] at t
    omega
  rcases cap.endTax a b (by linarith) with x|x
  · exact ⟨v,w,ne.symm,sw.symm,x,by omega,rest⟩
  exact ⟨w,v,ne,sw,by omega,x,fun i iw iv => rest i iv iw⟩

theorem Pins.values (h : G.Pins d) :
    G.V d = 2*((d:ℝ)-1) ∧ (∑ v, G.tax d v * G.deg v) = ((d:ℝ)-1)*d := by
  obtain ⟨v,w,ne,_,a,b,h⟩ := h
  have p : (G.deg w:ℝ)+1=d := by exact_mod_cast b
  have t (i) (_ : i ∈ univ) (n : i ∉ ({v,w}:Finset α)) : G.tax d i = 0 := by
    simp at n
    rcases h i n.1 n.2 with j|j <;> simp [tax,lag,j]
  change (∑ i, G.tax d i) = _ ∧ _
  rw [← sum_subset (subset_univ _) t, ← sum_subset (f:=fun i => G.tax d i * G.deg i)
    (subset_univ {v,w}) (fun i hi n => by rw [t i hi n,zero_mul]),sum_pair ne,sum_pair ne]
  simp only [tax,lag,a,Nat.cast_one,← p]
  constructor <;> ring

omit [Fintype α] in
lemma Pins.across (h : G.Pins d) {a b} (i : b ∈ G.N a) (f : G.deg a ≠ d) :
    G.deg b = d := by
  obtain ⟨v,w,_,e,_,_,h⟩ := h
  have aa : G.side a = G.side v := by
    by_cases av : a=v
    · rw [av]
    by_cases aw : a=w
    · rw [aw,e]
    have p : 0 < G.deg a := card_pos.mpr ⟨_,i⟩
    rcases h _ av aw with g|g <;> omega
  have x := G.cross i
  have p : 0 < G.deg b := card_pos.mpr ⟨_,G.sym i⟩
  exact (h b (by rintro rfl; exact x aa) (by rintro rfl; exact x (aa.trans e))).resolve_left (by omega)
