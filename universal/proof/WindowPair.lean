module
public import Uniform
public import UniversalPeriod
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

structure Pair (d h : ℕ) (L : ℝ) (G : Board α) (R : Board β) : Prop where
  hd : 4 ≤ d
  hh : 24 ≤ h
  g : G.Cap d
  pins : G.Pins d
  r : R.Full d
  sz : G.size = R.size
  win : |G.size-mainTerm d (h+2)| ≤ L
  loop : G.loops ≤ L
  exc : (R.exceptions:ℝ) ≤ L
  zone : Zone h d G.size (width d) (h/G.size)

def budget (d : ℕ) (L : ℝ) : ℝ :=
  max L <| max (qd d^2*L) <| max (cFour (qd d)+L+8*qd d) <|
  max (70*qd d^2+10*qd d) <| max (10*(d:ℝ)-8) <|
  max (cp7 d*(fee d*(2*qd d+L))) <| max (cp7 d) <|
  max (|bFee6 d| * L) (|bFee7 d| * L)
macro "inBudget" : tactic => `(tactic| (unfold budget; simp [le_max_iff]))
lemma budget_ge (d : ℕ) (L : ℝ) : L ≤ budget d L := by inBudget
namespace Pair
variable (w : Pair d h L G R)
include w
lemma hd2 : 2 ≤ d := by have := w.hd;omega
lemma q3 : 3 ≤ qd d := by
  have z : (4:ℝ) ≤ d := by exact_mod_cast w.hd
  unfold qd;linarith
lemma pin :
    cFour (qd d) ≤ coeff 2 (G.loss d) ∧
    coeff 2 (G.loss d) ≤ budget d L ∧
    coeff 3 (G.loss d) ≤ cFive (qd d)+budget d L*(coeff 2 (G.loss d)-cFour (qd d)) := by
  obtain ⟨x,y,a,b,c,e,f⟩ := w.pins
  have v : G.Partial d x y := ⟨a,b,c,e,f⟩
  have i := sub_nonneg.mpr v.hit
  have j : 0 ≤ qd d := by linarith [w.q3]
  have k := mul_nonneg j i
  have t := G.loops_nn
  have l : 0 ≤ G.overlap x y := by unfold overlap;positivity
  have m : 0 ≤ budget d L := t.trans (w.loop.trans (budget_ge ..))
  rw [v.pin4]
  refine ⟨by linarith only [k,t], le_trans ?_ (show cFour (qd d)+L+8*qd d ≤ budget d L by inBudget),?_⟩
  · linarith only [w.loop,mul_nonneg j l]
  have s : 70*qd d^2+10*qd d ≤ budget d L := by inBudget
  have o : 10*(d:ℝ)-8 ≤ budget d L := by inBudget
  have u : 1-G.overlap x y ≤ 8*qd d*(1-G.overlap x y) := by
    linarith only [i,mul_le_mul_of_nonneg_right w.q3 i]
  linarith only [v.pin5 w.g,mul_le_mul_of_nonneg_right s i,
    mul_le_mul_of_nonneg_right o t,mul_le_mul_of_nonneg_left u m]
lemma capHigh :
    coeff 5 (G.loss d) ≤ budget d L*(1+coeff 4 (G.loss d)) := by
  have m := w.g.high w.hd2
  rw [w.pins.values.1] at m
  have a : cp7 d*(fee d*(2*qd d+L)) ≤ budget d L := by inBudget
  have b : cp7 d ≤ budget d L := by inBudget
  have i := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w.loop (fee_nn d)) (cpPos d)
  unfold qd at a
  linarith only [m,a,i,mul_le_mul_of_nonneg_right b ((w.g.loss_pos w.hd2).nn 4)]
lemma regHigh :
    |coeff 4 (R.loss d) - l6 (qd d)*G.size| ≤ budget d L ∧
    |coeff 5 (R.loss d) - l7 (qd d)*G.size| ≤ budget d L := by
  rw [w.sz]
  obtain ⟨a,b⟩ := w.r.high w.hd2
  exact ⟨a.trans ((mul_le_mul (le_abs_self _) w.exc (Nat.cast_nonneg _) (abs_nonneg _)).trans
    (show |bFee6 d| * L ≤ budget d L by inBudget)),
    b.trans ((mul_le_mul (le_abs_self _) w.exc (Nat.cast_nonneg _) (abs_nonneg _)).trans
    (show |bFee7 d| * L ≤ budget d L by inBudget))⟩
def deficit (d : ℕ) (R : Board β) := 2*R.size*(qd d)^2-R.loops
lemma boundD : 0 ≤ deficit d R ∧ deficit d R ≤ budget d L := by
  have s : qd d^2*L ≤ budget d L := by inBudget
  unfold deficit qd
  exact ⟨by linarith only [w.r.faults,Nat.cast_nonneg (α:=ℝ) R.exceptions],
    w.r.missUpper.trans ((mul_le_mul_of_nonneg_left w.exc (sq_nonneg _)).trans s)⟩
lemma err (θ : ℝ) (hs : θ ∈ Set.Icc (0:ℝ) 1) :
    |(1-θ)*deficit d R/2-θ*coeff 2 (G.loss d)/2| ≤ budget d L := by
  have u := (w.g.loss_pos w.hd2).nn 2
  obtain ⟨a,b⟩ := w.boundD
  rw [abs_le]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hs.2) a,mul_le_mul_of_nonneg_right hs.2 u,w.pin.2.1,u]
  linarith only [a,b,mul_nonneg hs.1 a,mul_nonneg hs.1 u]
end Pair
lemma halfMore (G : Board α) (d j : ℕ) :
    coeff (j+1) (halfP G) = G.size*coeff (j+1) (Q d*B d)-coeff j (G.loss d)/2 := by
  have e := congrArg (coeff (j+1)) (G.center d)
  rw [map_sub,coeff_C_mul,coeff_succ_X_mul] at e
  rw [halfP,coeff_C_mul]
  linarith

