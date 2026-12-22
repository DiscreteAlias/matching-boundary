module
public import BlockCost
public import Shallow
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}

def blockFee (d j : ℕ) (t : ℝ) := coeff j (U d)+d*t
def bFee6 (d : ℕ) := blockFee d 6 (t6 (qd d)-l6 (qd d)/2)
def bFee7 (d : ℕ) := blockFee d 7 (t7 (qd d)-l7 (qd d)/2)
theorem Full.high (r : R.Full d) (hd : 2 ≤ d) :
    |coeff 4 (R.loss d) - l6 (qd d)*R.size| ≤ bFee6 d * R.exceptions ∧
    |coeff 5 (R.loss d) - l7 (qd d)*R.size| ≤ bFee7 d * R.exceptions := by
  have q : 0 ≤ qd d := by
    unfold qd
    have h : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have pos : 0 ≤ t6 (qd d)-l6 (qd d)/2 := by unfold t6 l6;ring_nf;positivity
  have pos' : 0 ≤ t7 (qd d)-l7 (qd d)/2 := by unfold t7 l7;ring_nf;positivity
  rw [R.treeTo6,R.treeTo7]
  constructor
  · rw [←abs_neg]
    convert r.nearBlock hd pos (allBlocks d).1 using 2 <;> first | rfl | ring
  rw [←abs_neg]
  convert r.nearBlock hd pos' (allBlocks d).2 using 2 <;> first | rfl | ring

def sc7 (d : ℕ) := (d:ℝ)*|t7 (qd d)|
def cp7 (d : ℕ) := sc7 d*(1+d)
lemma cpPos (d : ℕ) : 0 ≤ cp7 d := by unfold cp7 sc7; positivity
theorem Cap.high (g : G.Cap d) (hd : 2 ≤ d) :
    coeff 5 (G.loss d) ≤ cp7 d*(fee d*(G.V d+G.loops)+coeff 4 (G.loss d)) := by
  let f := fun a => ev 4 1 (G.short d a)
  have pn (a) : 0 ≤ f a := ev_nn _ zero_le_one (g.sp hd a).1
  have bnd (a : α) : coeff 5 (G.short d a) ≤ sc7 d*(f a + G.hops f a) := by
    have nn : 0 ≤ sc7 d := by unfold sc7;positivity
    have y := hopsnn (G:=G) pn a
    by_cases u : 1 ≤ f a+G.hops f a
    · apply le_trans _ (le_mul_of_one_le_right nn u)
      have e := congrArg (coeff 6) (G.short_eq d a)
      rw [map_sub,coeff_C_mul,coeff_succ_X_mul,(treeVals d).2.2.2.2] at e
      have v : Pos (G.A ∅ a) := Dom.sumP fun _ _ => (g.bounds _ _).1
      rw [←e]
      exact (sub_le_self _ (((g.bounds ∅ a).1.mulP v).nn _)).trans
        (mul_le_mul (by exact_mod_cast g a : (G.deg a:ℝ) ≤ d) (le_abs_self _)
          (by
              unfold t7 qd
              have : (2:ℝ) ≤ d := by exact_mod_cast hd
              have : 0 ≤ (d:ℝ)-1 := by linarith
              positivity) (by positivity))
    have h := lt_of_not_ge u
    have t : ∀ b ∈ G.N a, f b < 1 := by
      intro b i
      have q : f b ≤ G.hops f a := single_le_sum (fun b _ => pn b) i
      linarith [pn a]
    rw [g.sharp7 hd a ((le_add_of_nonneg_right y).trans_lt h) t]
    exact mul_nonneg nn (add_nonneg (pn _) y)
  have l := sum_le_sum (s:=univ) fun a _ => bnd a
  rw [←mul_sum,sum_add_distrib] at l
  have e : ∑ a, f a = ev 3 1 (G.loss d)+coeff 4 (G.loss d) := by
    unfold f;rw [loss,←evSum]
    unfold ev;rw [sum_range_succ];simp
  have m : (∑ a, G.hops f a) ≤ d*∑ a,f a := g.shrink f pn
  rw [loss,map_sum]
  apply l.trans
  rw [cp7,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold sc7;positivity)
  apply (add_le_add le_rfl m).trans
  rw [←one_add_mul,e]
  exact mul_le_mul_of_nonneg_left (add_le_add (g.localCost hd) le_rfl) (by positivity)

