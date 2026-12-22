module
public import Asym
public import RootBound
public import Gap
public import PinCost
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
namespace Boundary.Cubic
open Board Trial
set_option maxHeartbeats 3000000
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β}
variable {k h : ℕ} {M : ℝ}

theorem comparison (M : ℝ) :
    ∃ k₀, ∀ k ≥ k₀, ∀ (α β : Type) (_fa : Fintype α) (_fb : Fintype β)
    (G : Board α) (R : Board β),
    G.Cap 3 → G.Pins 3 → R.Full 3 → G.size=R.size →
    |G.size-F k| ≤ M → |drift G.size (G.loss 3) (R.loss 3)| ≤ M →
    |fee3 G.size (G.loss 3) (R.loss 3)| ≤ M →
    (G.count k ≤ R.count k → G.size-F k+(8*R.size-R.loops)/8 < 13) ∧
    (G.size-F k ≤ 10 → R.loops = 8*R.size → coeff 2 (G.loss 3)=720 →
      coeff 4 (R.loss 3)=2088*R.size → coeff 4 (G.loss 3) ≤ 10*G.size →
      G.count k < R.count k) := by
  obtain ⟨b,y⟩ := Trial.uniform M
  have hd : 2 ≤ 3 := by decide
  obtain ⟨m,u⟩ := cutoff hd (abs_nonneg (|M|+3))
  refine ⟨max (b+2) m,fun k hk α β fa fb G R g t r e w d f => ?_⟩
  obtain ⟨h,rfl,s,p⟩ := u k (by omega)
  have far := le_abs_self (|M|+3)
  have near := le_abs_self M
  have z : Zone h 3 G.size (width 3) (h/G.size) := by
    obtain ⟨l,v⟩ := abs_le.mp w
    unfold F at l v; push_cast at l v
    apply s.inside
    · unfold line critical;push_cast;linarith
    unfold critical;push_cast;linarith
  have p1 : coeff 1 (G.loss 3) = 84 := by rw [t.first];norm_num
  have p2 : |coeff 2 (halfP G)-29*G.size| ≤ 42 := by rw [G.halfTwo,p1]; norm_num
  have r2 : coeff 2 (halfP R)=29*G.size := by rw [R.halfTwo,r.first,e];ring
  have pv : G.V 3 = 4 := by have j := t.values.1;norm_num at j;exact j
  obtain ⟨v,j,l⟩ := scale_of hd (by have := z.hh;omega : 1 ≤ h) z.fan
  obtain ⟨a,o,b1,b2,x⟩ := cubicInterpolate g r e h p2 r2
  rw [pv] at b1
  have tr : Track h 3 G.size (width 3) (h/G.size) v j a := ⟨z,l,o,by norm_num at b1 ⊢;exact b1⟩
  let P : Trial M := ⟨h,G.size,h/G.size,v,j,a,tr,b2,w⟩
  have cost : Cost 3 4 (8*G.size) (G.loss 3) (R.loss 3) := by
    have q := setup hd g r e
    rw [pv,show 2*G.size*((3:ℕ)-1:ℝ)^2=8*G.size by norm_num;ring] at q;exact q
  obtain ⟨upper,lower⟩ := P.signs cost p1 r.first d f (y P (show b ≤ h by omega))
  change 2*((G.count (h+2):ℝ) - R.count (h+2)) = delta h a (G.loss 3) (R.loss 3) at x
  constructor
  · intro fail
    have low : -2089 ≤ sixth G.size (G.loss 3) (R.loss 3) := by
      rw [sixth,le_div_iff₀ z.np]
      linarith only [z.np,r.six_upper,(cost.a.nn 4),e]
    have le : (G.count (h+2):ℝ) ≤ R.count (h+2) := by exact_mod_cast fail
    have o := upper (show 0 ≥ delta h a (G.loss 3) (R.loss 3) by linarith) low
    change G.size-F (h+2)+(drift G.size (G.loss 3) (R.loss 3)-720)/8 < 13 at o
    rw [drift,r.second] at o
    linarith only [o,cubicPin g t,e]
  · intro c bR g2 r4 g4
    have d2 : drift G.size (G.loss 3) (R.loss 3) = 720 := by
      rw [drift,g2,r.second,bR,e];ring
    have w4 : sixth G.size (G.loss 3) (R.loss 3) ≤ -2078 := by
      rw [sixth,div_le_iff₀ z.np];linarith only [r4,g4,e]
    have t : delta h a (G.loss 3) (R.loss 3) < 0 := lower c d2 w4
    exact_mod_cast (show (G.count (h+2):ℝ)<R.count (h+2) by linarith)

theorem compareBound {C : ℝ} (pos : 0 ≤ C) :
    ∃ k₀, ∀ k ≥ k₀, ∀ (α β : Type) (_fa : Fintype α) (_fb : Fintype β)
    (G : Board α) (R : Board β),
    G.Cap 3 → G.Pins 3 → R.Full 3 → G.size=R.size →
    |G.size-F k| ≤ C → G.loops ≤ C → 8*R.size-R.loops ≤ C →
    (G.count k ≤ R.count k → G.size-F k+(8*R.size-R.loops)/8 < 13) ∧
    (G.size-F k ≤ 10 → R.loops = 8*R.size → coeff 2 (G.loss 3)=720 →
      coeff 4 (R.loss 3)=2088*R.size → coeff 4 (G.loss 3) ≤ 10*G.size →
      G.count k < R.count k) := by
  let M := 20*C+4*squareFee 3+Board.fee 3*(4+C)
  obtain ⟨j,p⟩ := comparison M
  refine ⟨j,fun k hk α β fa fb G R g pins r eq a b c => ?_⟩
  have hd : 2 ≤ 3 := by decide
  have x := g.local3 hd
  have u := g.squareCost hd
  have v : G.V 3=4 := by rw [pins.values.1];norm_num
  rw [v] at x u
  have d := r.faults
  have cb := r.cubic
  norm_num at d cb
  have low : 0 ≤ 8*R.size-R.loops := by linarith only [d,Nat.cast_nonneg (α:=ℝ) R.exceptions]
  have m := squareFee_nn 3
  have t := mul_nonneg (fee_nn 3) (show 0 ≤ 4+C by linarith)
  apply p k hk α β fa fb G R g pins r eq
  · unfold M;linarith
  · rw [drift,r.second,eq,abs_le];unfold M
    have := (g.loss_pos hd).nn 2
    constructor <;> linarith
  rw [fee3,eq,cb,abs_le];unfold M
  have := (g.loss_pos hd).nn 3
  have v1 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (4:ℝ)) b) (fee_nn 3)
  constructor <;> linarith
