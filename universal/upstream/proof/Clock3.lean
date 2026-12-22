module
public import Mathlib.Tactic.IntervalCases
public import Compare3
public import Assemble
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
namespace Boundary.Cubic
open Board
set_option maxHeartbeats 2500000
def grid (k : ℕ) := 9*((k*(k-3)+24)/18)
def tick (k : ℕ) : ℕ :=
  match k%9 with
  | 0 => 9
  | 1 => 10
  | 2 => 10
  | 3 => 9
  | 4 => 7
  | 5 => 4
  | 6 => 9
  | 7 => 4
  | _ => 7

lemma tickRange (k : ℕ) : 4 ≤ tick k ∧ tick k ≤ 10 := by
  unfold tick;split <;> decide
lemma tick9 (k : ℕ) : tick (k+9)=tick k := by unfold tick;rw [Nat.add_mod_right]
lemma gridDvd (k : ℕ) : 9 ∣ grid k := dvd_mul_right _ _
lemma digitLaw (k : ℕ) : (k*(k+15)+2*tick k)%18 = 0 := by
  have v : k%9=k%18%9 := by omega
  unfold tick;rw [v,Nat.add_mod,Nat.mul_mod k (k+15),Nat.add_mod k 15]
  have b : k%18 < 18 := Nat.mod_lt _ (by decide)
  generalize k%18 = x at *
  interval_cases x <;> decide
lemma double (k : ℕ) (h : 3 ≤ k) :
    2*grid k=k*(k-3)+2*tick k := by
  have s := digitLaw k
  have u : k*(k+15)=k*(k-3)+18*k := by
    rw [show k+15=k-3+18 by omega,Nat.mul_add, Nat.mul_comm k 18]
  rw [u] at s
  have t := tickRange k
  unfold grid;omega
lemma gridE (k : ℕ) (h : 3 ≤ k) : (grid k:ℝ) - F k = tick k := by
  have a := congrArg (Nat.cast : ℕ → ℝ) (double k h)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h,Nat.cast_mul] at a
  unfold F;push_cast at a;linarith
lemma gridLarge (k : ℕ) (h : 500 ≤ k) : 69000 ≤ grid k := by
  have a := double k (by omega)
  have b := Nat.mul_le_mul h (show 497 ≤ k-3 by omega)
  omega

theorem upper : ∃ k₀, ∀ k ≥ k₀, lastFailure 3 k ≤ grid k := by
  have hd : 2 ≤ 3 := by decide
  obtain ⟨l,lp,lim⟩ := linear_correction hd
  obtain ⟨m,mp,h,r⟩ := boundary_rigidity hd 0 le_rfl
  obtain ⟨j,b⟩ := compareBound (show 0 ≤ l+4*m by linarith)
  refine ⟨max (max h j) 3,fun k e => ?_⟩
  obtain ⟨⟨α,β,fa,fb,G,R,cap,bad,full,gsize,rsize,fail⟩,ctrl⟩ := r k (by omega)
  have eq : G.count 1=R.count 1 := by
    rw [G.edge_count] at gsize;rw [R.edge_count] at rsize
    exact_mod_cast gsize.trans rsize.symm
  have eqR : R.count 1=lastFailure 3 k := by rw [R.edge_count] at rsize;exact_mod_cast rsize
  obtain ⟨pins,small⟩ := ctrl α β fa fb G R cap bad full eq fail (by simp [eq,eqR])
  have q : |G.size-F k| ≤ l+4*m := by
    have y := lim k (by omega)
    rw [gsize]
    change |(lastFailure 3 k:ℝ)-linearMain 3 k| ≤ l at y
    rw [show F k=linearMain 3 k by unfold linearMain F;push_cast;ring]
    linarith
  have sm := full.missUpper
  norm_num at sm
  have w := (b k (by omega) α β fa fb G R cap pins full (gsize.trans rsize.symm) q
    (by linarith [Nat.cast_nonneg (α:=ℝ) R.exceptions])
    (by linarith [G.loops_nn])).1 fail
  rw [gsize] at w
  have t : 3 ∣ lastFailure 3 k := by
    have a := R.half_count true
    rw [rsize] at a
    have u : ∀ x, R.deg x=3 := full
    simp only [u,sum_const,nsmul_eq_mul] at a
    refine ⟨(R.half true).card,?_⟩
    rw [mul_comm];exact_mod_cast a.symm
  have lo : F k+4 ≤ grid k := by
    linarith only [gridE k (by omega),show (4:ℝ) ≤ tick k by exact_mod_cast (tickRange k).1]
  have dvd := gridDvd k
  by_contra! f
  by_cases a : 9 ∣ lastFailure 3 k
  · have x := full.faults
    norm_num at x
    have q : (grid k:ℝ)+9 ≤ lastFailure 3 k := by exact_mod_cast (show grid k+9 ≤ lastFailure 3 k by omega)
    linarith [Nat.cast_nonneg (α:=ℝ) R.exceptions]
  have x := full.sixGap (by rwa [eqR])
  have q : (grid k:ℝ)+3 ≤ lastFailure 3 k := by exact_mod_cast (show grid k+3 ≤ lastFailure 3 k by omega)
  linarith

theorem lower : ∃ k₀, ∀ k ≥ k₀, StrictPair 3 k (grid k) := by
  obtain ⟨j,q⟩ := compareBound (show (0:ℝ) ≤ 720 by norm_num)
  refine ⟨max j 500,fun k hk => ?_⟩
  have l := gridLarge k (by omega)
  obtain ⟨⟨β,fb,R,r,s,r2,r4⟩,⟨α,fa,G,g,p,e,g2,g4⟩⟩ := combine _ (gridDvd k) (by omega)
  have a : G.size - F k = tick k := by rw [e,gridE k (by omega)]
  have y : (tick k:ℝ) ≤ 10 := by exact_mod_cast (tickRange k).2
  have x : R.loops = 8*R.size := r.second.symm.trans r2
  have u : G.Under 3 := by
    obtain ⟨v,_,_,_,h,_⟩ := p;exact ⟨v,by omega,by omega⟩
  refine ⟨α,β,fa,fb,G,R,g,u,r,e,s,?_⟩
  have b := (loops_le g (by decide : 2 ≤ 3)).trans g2.le
  have w : |G.size-F k| ≤ 720 := by rw [a,abs_of_nonneg (Nat.cast_nonneg _)];linarith
  have o := (q k (by omega) α β fa fb G R g p r (e.trans s.symm) w b (by rw [x];linarith)).2
  have h : (69000:ℝ) ≤ grid k := by exact_mod_cast l
  exact o (a.le.trans y) x g2 r4 (by linarith only [g4,e,h])

theorem eventual :
    ∃ k₀, ∀ k ≥ k₀, lastFailure 3 k = 9*((k*(k-3)+24)/18) ∧
      StrictPair 3 k (lastFailure 3 k) ∧ (lastFailure 3 k:ℝ)-F k = tick k := by
  obtain ⟨m,r⟩ := lower
  obtain ⟨j,u⟩ := upper
  refine ⟨max (max m j) 3,fun k hk => ?_⟩
  have p := r k (by omega)
  have f := p.fail
  have v := (maximum (by decide : 2 ≤ 3) (h:=k-2) (by omega)).2
  rw [Nat.sub_add_cancel (by omega : 2 ≤ k)] at v
  have eq := (u k (by omega)).antisymm (v _ f)
  rw [eq]; exact ⟨rfl,p,gridE k (by omega)⟩

def err (k : ℕ) := (lastFailure 3 k:ℝ)-F k
def repeats (p t : ℕ) := ∀ k ≥ t, err (k+p) = err k
lemma nextTick (p k : ℕ) (m : 9 ∣ p) : tick (k+p)=tick k := by
  obtain ⟨n,rfl⟩ := m
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add,mul_one,←add_assoc,tick9,ih]

theorem periods (p : ℕ) : (∃ t, repeats p t) ↔ 9 ∣ p := by
  obtain ⟨m,b⟩ := eventual
  constructor
  · rintro ⟨t,i⟩
    have x := i (9*(t+m)) (by omega)
    unfold err at x
    rw [(b _ (by omega)).2.2,(b _ (by omega)).2.2] at x
    have y : tick (9*(t+m)+p) = tick (9*(t+m)) := by exact_mod_cast x
    have h (k : ℕ) : tick k = 9 → 3 ∣ k := by
      unfold tick;split <;> omega
    have g : 3 ∣ p := by
      have a : tick (9*(t+m))=9 := by rw [←zero_add (9*(t+m)),nextTick _ _ (dvd_mul_right _ _)];rfl
      have u := h _ (y.trans a);omega
    have v := i (9*(t+m)+1) (by omega)
    unfold err at v
    have l : tick (9*(t+m)+1+p)= tick (9*(t+m)+1) := by
      rw [(b _ (by omega)).2.2,(b _ (by omega)).2.2] at v
      exact_mod_cast v
    have z : tick (9*(t+m)+1)=10 := by rw [add_comm,nextTick _ _ (dvd_mul_right _ _)];rfl
    rw [z] at l
    unfold tick at l;split at l <;> omega
  · intro d
    refine ⟨m, fun k h => ?_⟩
    unfold err
    rw [(b (k+p) (by omega)).2.2,(b k h).2.2,nextTick p k d]
theorem least : (∃ t, repeats 9 t) ∧ ∀ p, 0 < p → (∃ t, repeats p t) → 9 ≤ p :=
  ⟨(periods 9).mpr dvd_rfl,fun p hp h => Nat.le_of_dvd hp ((periods p).mp h)⟩
theorem noThree : ∀ t, ¬repeats 3 t := by
  intro t h
  exact absurd ((periods 3).mp ⟨t,h⟩) (by decide)
