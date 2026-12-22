module
public import WindowPair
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

namespace Pair
variable (w : Pair d h L G R) (sc : Scale h d G.size y t)
def toTest (θ : ℝ) (hs : θ ∈ Set.Icc (0:ℝ) 1) : Test d (budget d L) where
  hd := w.hd
  h := h
  hh := w.hh
  n := G.size
  y := y
  t := t
  P := blend (halfP R) (halfP G) θ
  tr := by
    have nr := boundsP w.r.cap
    rw [←w.sz] at nr
    refine ⟨w.zone,sc,nr.mix (boundsP w.g) hs.1 hs.2,?_⟩
    rw [blend,map_add,coeff_C_mul,coeff_C_mul,halfOne R d,halfOne G d,←w.sz,w.r.noLag,
      ←w.pins.values.1,abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right hs.2 w.g.Vnn,mul_nonneg hs.1 w.g.Vnn,w.g.Vnn]
  u := G.loss d
  v := R.loss d
  cost := by
    have a := setup w.hd2 w.g w.r w.sz
    rw [w.pins.values.1] at a
    exact a
  s := G.size-mainTerm d (h+2)
  win := by ring
  bs := w.win.trans (budget_ge ..)
  θ := θ
  th := hs
  D := deficit d R
  bd := by rw [abs_of_nonneg w.boundD.1];exact w.boundD.2
  e := (1-θ)*deficit d R/2-θ*coeff 2 (G.loss d)/2
  be := w.err θ hs
  one := by
    rw [blend,map_add,coeff_C_mul,coeff_C_mul,halfOne R d,halfOne G d,←w.sz,w.r.noLag,w.pins.values.1]
    unfold t2 qd;ring
  two := by
    rw [blend,map_add,coeff_C_mul,coeff_C_mul,halfMore R d 1,halfMore G d 1,
      (treeVals d).1,w.r.first,w.pins.first,←w.sz]
    unfold a1 qd;ring
  three := by
    rw [blend,map_add,coeff_C_mul,coeff_C_mul,halfMore R d 2,halfMore G d 2,
      (treeVals d).2.1,w.r.second,deficit,←w.sz]
    unfold w4;ring
  first := by rw [w.r.first,w.pins.first];unfold a1 qd;ring
  hv2 := by rw [w.r.second,deficit,w.sz];ring
  hv3 := by rw [w.r.cubic,deficit,w.sz];unfold qd;ring
  hv4 := w.regHigh.1
  hv5 := w.regHigh.2
  ue := w.pin.1
  ub := w.pin.2.2
  uc := w.capHigh

include sc
lemma leading (θ : ℝ) (hs : θ ∈ Set.Icc (0:ℝ) 1) :
    (w.toTest sc θ hs).value = slope d*margin d (h+2) R := by
  change head0 (qd d) (G.size-mainTerm d (h+2)) (deficit d R) = _
  have x : (1:ℝ) < d := by exact_mod_cast (show 1 < d by have := w.hd;omega)
  unfold head0 deficit qd slope margin Universal.cost constant
  rw [w.sz,R.edge_count]
  dsimp
  field_simp
  <;> ring
lemma tie (θ : ℝ) (hs : θ ∈ Set.Icc (0:ℝ) 1) (a : margin d (h+2) R = 0) :
    correction (qd d) (constant d-Universal.cost d R) 1 ≤ (w.toTest sc θ hs).next / p d := by
  have e : (w.toTest sc θ hs).s = constant d-Universal.cost d R := by
    change G.size - mainTerm d (h+2) = _
    rw [w.sz,R.edge_count]
    unfold margin at a;linarith
  rw [Test.nextFormula,w.leading sc θ hs,a,e,mul_zero,mul_zero,sub_zero,mul_div_cancel_left₀ _ (Test.pp w.hd).ne']
  rw [show (w.toTest sc θ hs).θ = θ by rfl]
  unfold correction
  linarith only [mul_le_mul_of_nonneg_right hs.2 (sq_nonneg (qd d))]

