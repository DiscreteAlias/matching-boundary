module
public import Signal
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary.Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}
set_option maxHeartbeats 1500000

variable {h : ℕ} {n W x : ℝ}
def toll (d : ℕ) (W : ℝ) := |tailFee d W + centerFee d W| + |64*((d:ℝ)-1)| +
    |32*((d:ℝ)-1)*coeff 2 (H d)| + 1
lemma toll_pos (d : ℕ) (W : ℝ) : 0 < toll d W := by unfold toll;positivity

theorem band_cost (z : Zone h d n W x) (g : G.Cap d) (u : G.Under d) (r : R.Full d)
    (e : G.size = n) (f : R.size = n) (fail : G.count (h+2) ≤ R.count (h+2)) :
    G.Pins d ∧ G.loops + R.exceptions ≤ 32*d*(toll d W - 2*((d:ℝ)-1)*(n-line d h)) := by
  have eq := e.trans f.symm
  obtain ⟨y,t,s⟩ := scale_of z.hd (by have := z.hh;omega : 1 ≤ h) z.fan
  obtain ⟨p,q,w,v⟩ := interpolate2 g r eq h
  have c := setup z.hd g r eq
  rw [e] at c q w
  have m : delta h p (G.loss d) (R.loss d) ≤ 0 := by
    unfold delta;rw [←v]
    have a : G.m ∅ (h+2) ≤ R.m ∅ (h+2) := by unfold m;unfold count at fail;exact_mod_cast fail
    linarith
  have k := force_pins z.hd g r eq u (z.pin s (s.good q) c m)
  refine ⟨k,?_⟩
  rw [k.values.1] at c w
  have tr : Track h d n W x y t p := ⟨z,s,q,w⟩
  obtain ⟨a,b,j,A,bound⟩ := tr.signal c k.first r.first
  have l := slackBelow A g r f
  rw [k.values.1] at l
  apply l.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have low := (abs_le.mp bound).1
  have t0 : n*delta h p (G.loss d) (R.loss d) / ac p h ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos z.np.le m) (tr.pos le_rfl).le
  unfold toll
  linarith only [low,t0,le_abs_self (tailFee d W + centerFee d W),le_abs_self (64*((d:ℝ)-1)),
    abs_nonneg (32*((d:ℝ)-1)*coeff 2 (H d))]

theorem band_reverse (z : Zone h d n W x) (g : G.Cap d) (u : G.Under d) (r : R.Full d)
    (e : G.size = n) (f : R.size = n)
    (v : G.V d = 2*((d:ℝ)-1)) (o : G.Sparse) (cl : R.Dense)
    (lo : n+toll d W ≤ line d h) : G.count (h+2) < R.count (h+2) := by
  have eq := e.trans f.symm
  have k := force_pins z.hd g r eq u (by linarith)
  obtain ⟨y,t,s⟩ := scale_of z.hd (by have := z.hh;omega : 1 ≤ h) z.fan
  obtain ⟨p,q,w,b⟩ := interpolate2 g r eq h
  have c := setup z.hd g r eq
  rw [e,v] at c w
  rw [e] at q
  have tr : Track h d n W x y t p := ⟨z,s,q,w⟩
  obtain ⟨a,b',j,A,bound⟩ := tr.signal c k.first r.first
  have l := slackAbove A g r f o cl
  rw [v] at l
  have neg : n*delta h p (G.loss d) (R.loss d) / ac p h < 0 := by
    have y1 := (abs_le.mp bound).2
    have y2 := mul_le_mul_of_nonneg_left (show n-line d h ≤ -toll d W by linarith)
      (show 0 ≤ 2*((d:ℝ)-1) by linarith [z.dr])
    have y3 : toll d W ≤ 2*((d:ℝ)-1)*toll d W := by
      exact le_mul_of_one_le_left (toll_pos _ _).le (by linarith [z.dr])
    have y4 : tailFee d W + centerFee d W + 32*((d:ℝ)-1)*coeff 2 (H d) < toll d W := by
      unfold toll
      linarith only [le_abs_self (tailFee d W + centerFee d W),abs_nonneg (64*((d:ℝ)-1)),
        le_abs_self (32*((d:ℝ)-1)*coeff 2 (H d))]
    linarith only [y1,y2,y3,y4,l]
  have neg' : delta h p (G.loss d) (R.loss d) < 0 := by
    by_contra! a
    exact not_le.mpr neg (div_nonneg (mul_nonneg z.np.le a) (tr.pos le_rfl).le)
  unfold delta at neg'
  rw [←b] at neg'
  have a : G.m ∅ (h+2) < R.m ∅ (h+2) := by linarith
  unfold m at a
  unfold count;exact_mod_cast a

theorem witness2 {p : ℕ} (pp : 0 < p) (z : Zone h d (↑(block d*p)) W x)
    (lo : ↑(block d*p)+toll d W ≤ line d h) : StrictPair d (h+2) (block d*p) := by
  have hd := z.hd
  have : NeZero d := ⟨by omega⟩
  let R := groupBoard ((3^d)*p) (id : ZMod d → ZMod d)
  let A := groupBoard (d*p) (@axis d)
  have r : R.Full d := by
    have v := regular ((3^d)*p) (Function.injective_id (α:=ZMod d))
    rw [ZMod.card] at v;exact v
  have a : A.Full d := by simpa only [Fintype.card_fin] using regular (d*p) (axes d)
  have er : R.size = ↑(block d*p) := by
    unfold R;rw [groupSize _ Function.injective_id,ZMod.card]
    unfold block; push_cast; ring
  have ea : A.size = ↑(block d*p) := by
    unfold A;rw [groupSize _ (axes d), Fintype.card_fun,ZMod.card,Fintype.card_fin]
    unfold block; push_cast; ring
  let x : Place (d*p) (Space d) := (true,⟨0,Nat.mul_pos (by omega) pp⟩,0)
  let i : Fin d := ⟨0,by omega⟩
  have edge : move (axis i) x ∈ A.N x := groupmem.mpr ⟨i,rfl⟩
  obtain ⟨cap,bad,g,v⟩ := a.splitInfo hd edge
  have sizeG := g.trans ea
  refine ⟨_,_,inferInstance,inferInstance,split edge,R,cap,bad,r,sizeG,er,?_⟩
  exact band_reverse z cap bad r sizeG er v ((forest _ _).lift edge) (complete _) lo
