module
public import Normalise
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
open Boundary Boundary.Board
namespace Universal.Bridge
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {d : ℕ} {M : ℝ}
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β}
variable {h : ℕ} {L y t : ℝ}

theorem joint (hd : 4 ≤ d) (L : ℝ) :
    ∃ (W : ℝ) (K : ℕ), 0 ≤ W ∧ ∀ k ≥ K,
    ∀ (α β : Type) (_ : Fintype α) (_ : Fintype β) (G : Board α) (R : Board β),
    G.Cap d → G.Pins d → R.Full d → G.size = R.size →
    |G.size-mainTerm d k| ≤ L → G.loops ≤ L → (R.exceptions:ℝ) ≤ L →
    (k:ℝ)*(slope d*margin d k R)-W ≤ scaled k G R ∧
    (margin d k R = 0 →
      (k:ℝ)*correction (qd d) (constant d-Universal.cost d R) 1 - W ≤ k*scaled k G R) ∧
    (coeff 2 (G.loss d)=cFour (qd d) → coeff 4 (G.loss d) ≤ budget d L →
      scaled k G R ≤ (k:ℝ)*(slope d*margin d k R)+W) := by
  obtain ⟨C,c,cb⟩ := Test.derivativeBound (d:=d) (M:=budget d L)
  obtain ⟨J,f⟩ := late2 hd C
  obtain ⟨W,K,pos,z⟩ := Rel.uniform hd (budget d L) (2*C)
  have hd2 : 2 ≤ d := by omega
  obtain ⟨I,u⟩ := cutoff hd2 (abs_nonneg (|L|+|(7*(d:ℝ)-19)/2|))
  refine ⟨W,I+J+K+26,pos,fun k hk α β fa fb G R g pins r sz win loop exc => ?_⟩
  obtain ⟨h,rfl,a,j⟩ := u k (by omega)
  have zone : Zone h d G.size (width d) (h/G.size) := by
    have e : line d h = mainTerm d (h+2) + (7*(d:ℝ)-19)/2 := expand_line d h
    have bound : |G.size-line d h| ≤ h := by
      have x := abs_sub (G.size-mainTerm d (h+2)) ((7*(d:ℝ)-19)/2)
      rw [e,←sub_sub]
      linarith only [x,win,j,le_abs_self L,le_abs_self (|L|+|(7*(d:ℝ)-19)/2|),Nat.cast_nonneg (α:=ℝ) h]
    obtain ⟨l,m⟩ := abs_le.mp bound
    apply a.inside (by linarith only [l])
    unfold line at m
    linarith only [m,mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ d by exact_mod_cast hd2)
      (Nat.cast_nonneg (α:=ℝ) h),Nat.cast_nonneg (α:=ℝ) h]
  have w : Pair d h L G R := ⟨hd,by omega,g,pins,r,sz,win,loop,exc,zone⟩
  obtain ⟨y,t,sc⟩ := scale_of hd2 a.pos zone.fan
  obtain ⟨θ,hs,v,ev,nv⟩ := w.linkRel sc c cb (f h (by omega))
  obtain ⟨l,o,m⟩ := z v (by rw [ev];change K ≤ h;omega)
  have kv : v.z.k = ((h+2:ℕ):ℝ) := by rw [ev];push_cast;rfl
  rw [kv,nv,ev,w.leading sc] at l o m
  refine ⟨l,fun tie => ?_,fun eq cap => m (sub_eq_zero.mpr eq) cap⟩
  rw [tie,mul_zero,mul_zero,sub_zero] at o
  exact (sub_le_sub (mul_le_mul_of_nonneg_left (w.tie sc θ hs tie) (Nat.cast_nonneg _)) (le_refl W)).trans o

