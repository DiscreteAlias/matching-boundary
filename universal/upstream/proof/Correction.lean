module
public import Window2
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary.Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}
set_option maxHeartbeats 1500000

open Filter
open scoped Topology

def linearMain (d k : ℕ) : ℝ :=
    ((d:ℝ)-1)/4*(k:ℝ)^2 + (21-9*(d:ℝ))/4*k
lemma expand_line (d h : ℕ) :
    line d h = linearMain d (h+2) + (7*(d:ℝ)-19)/2 := by
  unfold line critical linearMain;push_cast;ring
-- (d-1)*6/4 - 2*(4-d) = (7d-19)/2.

lemma cutoff (hd : 2 ≤ d) {A : ℝ} (ha : 0 ≤ A) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ h, k=h+2 ∧ Large d h ∧ 2*A ≤ (h:ℝ) := by
  obtain ⟨m,u⟩ := exists_nat_gt (8192*width d*d + 2*room d + 2*A)
  have a : 0 ≤ 8192*width d*d := by
    have t : 0 < width d := by linarith [(wide hd).wp]
    positivity
  refine ⟨m+2,fun k l => ⟨k-2,by omega,?_,?_⟩⟩
  · have v : (m:ℝ) ≤ (↑(k-2:ℕ):ℝ) := by exact_mod_cast (show m ≤ k-2 by omega)
    exact ⟨hd,by linarith [room_pos d],by linarith⟩
  have v : (m:ℝ) ≤ (↑(k-2:ℕ):ℝ) := by exact_mod_cast (show m ≤ k-2 by omega)
  linarith [room_pos d]

/-- The asserted coefficient with a bounded error, even after extending the
bound over the finite initial segment. Ties are failures. -/
theorem linear_correction (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
    |(lastFailure d k:ℝ) - (((d:ℝ)-1)/4*(k:ℝ)^2 + (21-9*(d:ℝ))/4*k)| ≤ C := by
  obtain ⟨m,e⟩ := cutoff hd (A:=0) le_rfl
  let f := fun k => |(lastFailure d k:ℝ)-linearMain d k|
  have nn (k) : 0 ≤ f k := abs_nonneg _
  have a := sum_nonneg (s:=range m) (fun i _ => nn i)
  have b := room_pos d
  refine ⟨room d + |(7*(d:ℝ)-19)/2| + ∑ i ∈ range m, f i,by positivity,fun k _ => ?_⟩
  change f k ≤ _
  by_cases l : m ≤ k
  · obtain ⟨h,rfl,s,_⟩ := e k l
    unfold f
    apply le_trans (abs_sub_le _ (line d h) _)
    apply le_trans _ (le_add_of_nonneg_right a)
    apply add_le_add s.bounds.2
    rw [expand_line,add_sub_cancel_left]
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  exact single_le_sum (fun i _ => nn i) (mem_range.mpr (lt_of_not_ge l))

theorem linear_limit (hd : 2 ≤ d) :
    Tendsto (fun k : ℕ => ((lastFailure d k:ℝ) - ((d:ℝ)-1)/4*(k:ℝ)^2)/k)
      atTop (𝓝 ((21-9*(d:ℝ))/4)) := by
  obtain ⟨C,c,b⟩ := linear_correction hd
  apply Metric.tendsto_atTop.mpr
  intro ε ep
  obtain ⟨m,t⟩ := exists_nat_gt (C/ε)
  refine ⟨m+2,fun k hk => ?_⟩
  have m1 : (m:ℝ) < k := by exact_mod_cast (show m < k by omega)
  have kp : (0:ℝ) < k := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  rw [Real.dist_eq,div_sub' kp.ne',abs_div,abs_of_pos kp,sub_sub]
  apply (div_lt_iff₀ kp).mpr
  rw [mul_comm ε]
  apply lt_of_le_of_lt _ ((div_lt_iff₀ ep).mp (t.trans m1))
  simpa only [mul_comm (k:ℝ) ((21-9*(d:ℝ))/4)] using b k (by omega)

/-- The finite inequality gives additional information for a window increasing
with k. The cost of missing squares or extra squares is linear in the distance. -/
theorem quantitative (hd : 2 ≤ d) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, Fails d k (lastFailure d k) ∧
      ∀ (α β : Type) (_ : Fintype α) (_ : Fintype β) (G : Board α) (R : Board β),
      G.Cap d → G.Under d → R.Full d → G.size=R.size → G.count k ≤ R.count k →
      (lastFailure d k:ℝ) ≤ G.size + ((k:ℝ)-2)/2 →
      G.Pins d ∧ G.loops + R.exceptions ≤ 32*d*(toll d (width d) +
        2*((d:ℝ)-1)*(room d + ((lastFailure d k:ℝ)-G.size))) := by
  obtain ⟨m,u⟩ := cutoff hd (A:=0) le_rfl
  refine ⟨m,fun k hk => ?_⟩
  obtain ⟨h,rfl,s,_⟩ := u k hk
  refine ⟨s.bounds.1,?_⟩
  intro α β i j G R g bad r e f low
  push_cast at low
  have v := (abs_le.mp s.bounds.2).1
  obtain ⟨pin,c⟩ := s.every g bad r e f (by linarith [s.gap])
  refine ⟨pin,c.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ (d:ℝ)-1 by linarith [(wide hd).dr])]

/-- For each fixed A, every failing pair within A edges below the last failure
has two underfilled active vertices and bounded square and edge exceptions. -/
theorem boundary_rigidity (hd : 2 ≤ d) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, Fails d k (lastFailure d k) ∧
      ∀ (α β : Type) (_ : Fintype α) (_ : Fintype β) (G : Board α) (R : Board β),
      G.Cap d → G.Under d → R.Full d → G.count 1=R.count 1 → G.count k ≤ R.count k →
      (lastFailure d k:ℝ) ≤ (G.count 1:ℝ)+A →
      G.Pins d ∧ G.loops + R.exceptions ≤ C := by
  obtain ⟨m,q⟩ := quantitative hd
  obtain ⟨l,t⟩ := cutoff hd hA
  have dp := (wide hd).dp
  have e : 0 < (d:ℝ)-1 := by linarith [(wide hd).dr]
  have rp := room_pos d
  have tp := toll_pos d (width d)
  refine ⟨32*d*(toll d (width d)+2*((d:ℝ)-1)*(room d+A)),by positivity,max m l,fun k i => ?_⟩
  obtain ⟨a,b⟩ := q k (by omega)
  obtain ⟨h,kh,_,j⟩ := t k (by omega)
  refine ⟨a,?_⟩
  intro α β fa fb G R g bad r eq f low
  rw [←G.edge_count] at low
  obtain ⟨pin,c⟩ := b α β fa fb G R g bad r
    (by rw [G.edge_count,R.edge_count,eq]) f (by
      have w : (k:ℝ) = h+2 := by exact_mod_cast kh
      linarith)
  refine ⟨pin,c.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (by linarith)) (by positivity))


/-- The degree pattern holds throughout any fixed linear window around the
leading term. No condition on the intersection of the two neighborhoods. -/
theorem degree_window (hd : 2 ≤ d) (B : ℝ) (hb : 0 ≤ B) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∀ (α β : Type) (_ : Fintype α) (_ : Fintype β) (G : Board α) (R : Board β),
      G.Cap d → G.Under d → R.Full d → G.count 1=R.count 1 → G.count k ≤ R.count k →
      |(G.count 1:ℝ)-((d:ℝ)-1)/4*(k:ℝ)^2| ≤ B*k → G.Pins d := by
  let W := width d + 3*B
  have w : Wide d W := by
    unfold W
    exact ⟨hd,by linarith [(wide hd).wd],by linarith [(wide hd).wf]⟩
  obtain ⟨m,e⟩ := exists_nat_gt (8192*W*d)
  refine ⟨m+3,fun k hk α β fa fb G R g bad r eq f b => ?_⟩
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
  exact (band_cost (w.zone (e.le.trans p) win) g bad r rfl
    (by rw [G.edge_count,R.edge_count,eq]) f).1

/-- The lower estimate is realized by strict reversals for every large k. -/
theorem near_strict (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ n,
      StrictPair d k n ∧ (n:ℝ) ≤ lastFailure d k ∧ (lastFailure d k:ℝ) < n+C := by
  obtain ⟨m,u⟩ := cutoff hd (A:=0) le_rfl
  have w := room_pos d
  refine ⟨2*room d,by positivity,m,fun k hk => ?_⟩
  obtain ⟨h,rfl,l,_⟩ := u k hk
  obtain ⟨n,p,e,_⟩ := l.lower
  exact ⟨n,p,by exact_mod_cast (maximum hd l.pos).2 n p.fail,
    by linarith [(abs_le.mp l.bounds.2).2]⟩
