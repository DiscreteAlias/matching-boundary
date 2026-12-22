module
public import ThresholdSigns
@[expose] public section
noncomputable section
open Boundary Boundary.Board
open scoped Classical
namespace Universal
set_option maxHeartbeats 3200000
variable {d k : ℕ} {α β : Type} [Fintype α] [Fintype β]

def scaled (k : ℕ) (G : Board α) (R : Board β) :=
  (k:ℝ)*((G.count k:ℝ)-R.count k)/(R.count (k-4):ℝ)

/-- These are explicit mathematical hypotheses. No assertion of them for
general d is included in this file. Each uses genuine matching counts. -/
def LocalLower (d : ℕ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ (M : ℝ) (K : ℕ), 0 ≤ M ∧ ∀ k ≥ K,
    ∀ (α β : Type) (_ : Fintype α) (_ : Fintype β) (G : Board α) (R : Board β),
    G.Cap d → G.Pins d → R.Full d → G.count 1 = R.count 1 →
    |(R.count 1:ℝ)-mainTerm d k| ≤ B → G.loops+R.exceptions ≤ B →
      (k:ℝ)*(slope d*margin d k R)-M ≤ scaled k G R ∧
      (margin d k R = 0 → (4 ≤ d ∨ cost d R = 0) →
        (k:ℝ)*correction ((d:ℝ)-1) (constant d-cost d R) 1 - M ≤ k*scaled k G R)

def LocalWitness (d : ℕ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ (M : ℝ) (K : ℕ), 0 ≤ M ∧ ∀ k ≥ K,
    ∀ (β : Type) (_ : Fintype β) (R : Board β), R.Full d →
    |(R.count 1:ℝ)-mainTerm d k| ≤ B → cost d R ≤ B →
    ∃ (α : Type) (_ : Fintype α) (G : Board α),
      G.Cap d ∧ G.Under d ∧ G.count 1 = R.count 1 ∧
      scaled k G R ≤ (k:ℝ)*(slope d*margin d k R)+M

theorem slope_pos (hd : 2 ≤ d) : 0 < slope d := by
  have t : (1:ℝ) < d := by exact_mod_cast (show 1<d by omega)
  unfold slope
  positivity

theorem separate {R : Board β} (hd : 2 ≤ d) (r : R.Full d)
    {M : ℝ} (_m : 0 ≤ M) (e : 48*M < k) :
    (margin d k R > 0 → M < (k:ℝ)*(slope d*margin d k R)) ∧
    (margin d k R < 0 → (k:ℝ)*(slope d*margin d k R)+M < 0) := by
  obtain ⟨w,v⟩ := lattice hd r k
  have t := slope_pos hd
  constructor
  · intro z
    have x : 0 < w := by
      have f : (0:ℝ) < w := by rw [←v];positivity
      exact_mod_cast f
    have y : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
    rw [←v] at y
    nlinarith only [e,mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) k)]
  intro z
  have x : w < 0 := by
    have f : (w:ℝ) < 0 := by rw [←v];exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg t z)
    exact_mod_cast f
  have y : (w:ℝ) ≤ -1 := by exact_mod_cast (show w ≤ -1 by omega)
  rw [←v] at y
  nlinarith only [e,mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) k)]

theorem upper (hd : 2 ≤ d) (nc : d ≠ 3) (H : LocalLower d) :
    ∃ K, ∀ k ≥ K, (lastFailure d k:ℤ) ≤ prediction hd k := by
  obtain ⟨B,b,w⟩ := linear_correction hd
  obtain ⟨C,c,L,l⟩ := boundary_rigidity hd 0 le_rfl
  obtain ⟨M,K,m,u⟩ := H (B+C) (by linarith)
  obtain ⟨N,h⟩ := exists_nat_gt (48*M)
  refine ⟨L+K+N+3,fun k hk => ?_⟩
  obtain ⟨f,v⟩ := l k (by omega)
  obtain ⟨α,β,i,j,G,R,g,a,r,y,z,t⟩ := f
  rw [G.edge_count] at y
  rw [R.edge_count] at z
  have eg : G.count 1 = lastFailure d k := by exact_mod_cast y
  have er : R.count 1 = lastFailure d k := by exact_mod_cast z
  obtain ⟨pin,e⟩ := v α β i j G R g a r (eg.trans er.symm) t (by rw [eg,add_zero])
  have x : |(R.count 1:ℝ)-mainTerm d k| ≤ B := by rw [er];exact w k (by omega)
  obtain ⟨p,q⟩ := u k (by omega) α β i j G R g pin r (eg.trans er.symm)
    (by linarith) (by linarith)
  have low : scaled k G R ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (by exact_mod_cast t))) (by positivity)
  have big : 48*M < k := h.trans_le (by exact_mod_cast (show N ≤ k by omega))
  rw [←er]
  by_contra! gt
  have nn : 0 ≤ margin d k R := by
    by_contra! ne
    have h1 : (profile hd).ok (mainTerm d k+constant d) (R.count 1) := by
      refine ⟨cost d R,⟨β,j,R,r,by simp,rfl⟩,?_⟩
      push_cast
      exact sub_neg.mp ne
    exact (not_lt_of_ge (((profile hd).spec hd _).2 _ h1)) gt
  rcases nn.eq_or_lt with eq | lt
  · have h2 : 4 ≤ d ∨ cost d R = 0 := by
      by_cases g4 : 4 ≤ d
      · exact Or.inl g4
      have : d=2 := by omega
      subst d
      exact Or.inr (gapAtTwo r gt eq.symm)
    have sign := tie_positive hd (cost_bound hd r).1 h2 le_rfl
    linarith only [q eq.symm h2,m,big,mul_le_mul_of_nonneg_left sign (Nat.cast_nonneg (α:=ℝ) k),
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) k) low]
  linarith only [(separate hd r m big).1 lt,p,low]

theorem grows (hd : 2 ≤ d) (M : ℕ) :
    ∃ K, ∀ k ≥ K, (M:ℤ) ≤ prediction hd k := by
  obtain ⟨N,h⟩ := exists_nat_gt ((M:ℝ)+(d:ℝ)^2-constant d)
  refine ⟨N+10,fun k hk => ?_⟩
  have t : (10:ℝ) ≤ k := by exact_mod_cast (show 10 ≤ k by omega)
  have u : (N:ℝ) ≤ k := by exact_mod_cast (show N ≤ k by omega)
  have b : (2:ℝ) ≤ d := by exact_mod_cast hd
  have e : (k:ℝ) ≤ mainTerm d k := by
    unfold mainTerm
    nlinarith only [mul_nonneg (show 0 ≤ (d:ℝ)-1 by linarith)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (show 0 ≤ (k:ℝ)-9 by linarith)),t]
  have a := (profile hd).lower hd (mainTerm d k+constant d)
  change _ ≤ (prediction hd k:ℝ) at a
  exact_mod_cast (show (M:ℝ) ≤ (prediction hd k:ℝ) by linarith)

theorem lower (hd : 2 ≤ d) (H : LocalWitness d) :
    ∃ K, ∀ k ≥ K, ∃ n : ℕ, (n:ℤ) = prediction hd k ∧ StrictPair d k n := by
  let B := |constant d|+(d:ℝ)^2+1
  obtain ⟨U,a⟩ := eventual_attainment hd
  obtain ⟨L,l⟩ := grows hd U
  obtain ⟨M,K,m,v⟩ := H B (by unfold B; positivity)
  obtain ⟨N,h⟩ := exists_nat_gt (48*M)
  refine ⟨L+K+N,fun k hk => ?_⟩
  have t := l k (by omega)
  let n := (prediction hd k).toNat
  have p : (n:ℤ) = prediction hd k := Int.toNat_of_nonneg (by omega)
  obtain ⟨c,r,w⟩ := ((profile hd).spec hd (mainTerm d k+constant d)).1
  change realized d (prediction hd k) c at r
  change (prediction hd k:ℝ)+c < _ at w
  have x := (profile hd).lower hd (mainTerm d k+constant d)
  change _ ≤ (prediction hd k:ℝ) at x
  rw [←p] at r w x
  push_cast at w x
  obtain ⟨s,⟨β,j,R,g,e,rfl⟩,u⟩ := a n (by omega) c r
  have nn := (cost_bound hd g).1
  have win : |(R.count 1:ℝ)-mainTerm d k| ≤ B := by
    unfold B
    rw [e,abs_le]
    constructor <;> linarith [le_abs_self (constant d),neg_le_abs (constant d),sq_nonneg (d:ℝ)]
  obtain ⟨α,i,G,y,b,z,q⟩ := v k (by omega) β j R g win (by unfold B;linarith [abs_nonneg (constant d)])
  have big : 48*M < k := h.trans_le (by exact_mod_cast (show N ≤ k by omega))
  have neg : margin d k R < 0 := by unfold margin; rw [e];linarith
  have small := q.trans_lt ((separate hd g m big).2 neg)
  refine ⟨n,p,α,β,i,j,G,R,y,b,g,by rw [G.edge_count,z,e],by rw [R.edge_count,e],?_⟩
  by_contra! no
  exact (not_lt_of_ge (div_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
    (sub_nonneg.mpr (by exact_mod_cast no : (R.count k:ℝ) ≤ G.count k)))
    (Nat.cast_nonneg (α:=ℝ) (R.count (k-4))))) small

theorem reduction (hd : 2 ≤ d) (nc : d ≠ 3) (H : LocalLower d) (V : LocalWitness d) :
    (∃ K, ∀ k ≥ K, (lastFailure d k:ℤ) = prediction hd k ∧ StrictPair d k (lastFailure d k)) ∧
    (∀ p, Periodic (residual d) p ↔ period d ∣ p) := by
  obtain ⟨L,l⟩ := lower hd V
  obtain ⟨U,u⟩ := upper hd nc H
  have a : ∃ K, ∀ k ≥ K, (lastFailure d k:ℤ) = prediction hd k ∧ StrictPair d k (lastFailure d k) := by
    refine ⟨L+U+3,fun k hk => ?_⟩
    obtain ⟨n,p,r⟩ := l k (by omega)
    have w := (maximum hd (h:=k-2) (by omega)).2
    rw [Nat.sub_add_cancel (by omega : 2 ≤ k)] at w
    have b := w n r.fail
    have c := u k (by omega)
    have e : lastFailure d k = n := by omega
    rw [e]
    exact ⟨p,r⟩
  refine ⟨a,actual_periods_of_formula hd ?_⟩
  obtain ⟨K,t⟩ := a
  exact ⟨K,fun k hk => (t k hk).1⟩
