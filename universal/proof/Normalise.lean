module
public import MakeTest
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

lemma atZero (G : Board α) (R : Board β) (j : ℕ) :
    ac (blend (halfP R) (halfP G) 0) j = (R.count j:ℝ) := by
  have q : blend (halfP R) (halfP G) 0 = halfP R := by simp [blend]
  rw [ac,q,endpoint,Board.Z,coeff_mk,←mul_assoc,←mul_pow]
  norm_num
  <;> rfl

namespace Pair
variable (w : Pair d h L G R) (sc : Scale h d G.size y t)
include w sc
lemma relative {C : ℝ} (c : 0 ≤ C)
    (cb : ∀ z : Test d (budget d L), |z.lowRate| ≤ C)
    (late : C*(1/(p d*((h:ℝ)+2)))^2 ≤ 1/2)
    (θ : ℝ) (hs : θ ∈ Set.Icc (0:ℝ) 1) :
    |(w.toTest sc θ hs).A 2/(R.count (h-2):ℝ)-1| ≤ 2*(C*(w.toTest sc θ hs).x^2) := by
  let F := fun s => ac (blend (halfP R) (halfP G) s) (h-2)
  let D := fun s => delta (h-4) (blend (halfP R) (halfP G) s) (G.loss d) (R.loss d)/2
  have dr (s : ℝ) : HasDerivAt F (D s) s := by
    have a := deriv w.sz d (h-4) s
    rw [show h-4+2=h-2 by have := w.hh;omega] at a
    exact a
  have ps (s : ℝ) (i : s ∈ Set.Icc (0:ℝ) 1) : 0 < F s := (w.toTest sc s i).Ap 2
  have u (s : ℝ) (i : s ∈ Set.Icc (0:ℝ) 1) :
      |D s| ≤ C*(1/(p d*((h:ℝ)+2)))^2*F s := by
    let z := w.toTest sc s i
    have a := cb z
    have := z.Ap 2; have := z.xp
    rw [Test.lowRate,abs_div,abs_of_pos (by positivity : 0 < 2*z.A 2*z.x^2),div_le_iff₀ (by positivity)] at a
    change |delta (z.h-4) z.P z.u z.v/2| ≤ C*z.x^2*z.A 2
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [a]
  have a := interpolateControl dr (mul_nonneg c (sq_nonneg _)) late ps u θ hs
  rw [show F 0=(R.count (h-2):ℝ) by exact atZero G R _] at a
  exact a

lemma linkRel {C : ℝ} (c : 0 ≤ C)
    (cb : ∀ z : Test d (budget d L), |z.lowRate| ≤ C)
    (late : C*(1/(p d*((h:ℝ)+2)))^2 ≤ 1/2) :
    ∃ (θ : ℝ) (hs : θ ∈ Set.Icc (0:ℝ) 1) (r : Rel d (budget d L) (2*C)),
      r.z = w.toTest sc θ hs ∧ r.num = scaled (h+2) G R := by
  obtain ⟨θ,a,b,eq⟩ := witnessBlend w.g w.r w.sz h
  have hs : θ ∈ Set.Icc (0:ℝ) 1 := ⟨a,b⟩
  let z := w.toTest sc θ hs
  let N : ℝ := R.count (h-2)
  have n : 0 < N := by
    unfold N;rw [←atZero G R];exact (w.toTest sc 0 ⟨le_rfl,zero_le_one⟩).Ap 2
  have u := z.xp
  have v := z.Ap 2
  let l := (z.A 2/N-1)/z.x^2
  have sh : 1+z.x^2*l = z.A 2/N := by unfold l;field_simp;ring
  have k : |l| ≤ 2*C := by
    unfold l
    rw [abs_div,abs_of_pos (by positivity : 0 < z.x^2),div_le_iff₀ (by positivity),mul_assoc]
    exact w.relative sc c cb late θ hs
  let r : Rel d (budget d L) (2*C) := ⟨z,l,k,by rw [sh];positivity⟩
  refine ⟨θ,hs,r,rfl,?_⟩
  change z.k*((1+z.x^2*l)*z.total) = _
  have e : 2*((G.count (h+2):ℝ)-R.count (h+2)) = delta z.h z.P z.u z.v := eq
  rw [sh,Test.total,←e,scaled,show h+2-4=h-2 by omega,show z.k=((h+2:ℕ):ℝ) by push_cast;rfl]
  unfold N
  unfold N at n
  field_simp

