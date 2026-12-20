module
public import Correction
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary.Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}
set_option maxHeartbeats 1500000

variable {h : ℕ} {n W x a b c : ℝ}

lemma Full.missUpper (r : R.Full d) :
    2*R.size*((d:ℝ)-1)^2-R.loops ≤ ((d:ℝ)-1)^2*R.exceptions := by
  rw [←r.missTotal,add_sub_cancel_right,exceptions,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [←sum_boole,mul_sum]
  refine sum_le_sum fun b i => ?_
  unfold misses
  split
  · rw [mul_one]
    apply le_trans (b:=(∑ c ∈ R.free {a} b, ∑ _ ∈ R.free {b,a} c, (1:ℝ)))
    · refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
      unfold shut;split <;> norm_num
    apply le_of_eq
    have y := r.free_one (show (R.N b ∩ {a}).card = 1 by rw [sing i,card_singleton])
    have p : (∑ _ ∈ R.free {a} b, ((d:ℝ)-1)) = ((d:ℝ)-1)^2 := by simp [y,pow_two];ring
    rw [←p]
    refine sum_congr rfl fun c j => ?_
    simp [r.free_one (show (R.N c ∩ {b,a}).card = 1 by rw [two i (mem_sdiff.mp j).1,card_singleton])]
  rename_i t
  have o := not_not.mp t
  rw [mul_zero]
  apply le_of_eq
  refine sum_eq_zero fun c j => sum_eq_zero fun e k => ?_
  have ne : e ∈ R.N a := by
    rw [←o.1 c (mem_sdiff.mp j).1]
    exact (mem_sdiff.mp k).1
  rw [shut,ite_eq_left (R.sym ne),sub_self]

lemma slackAny (s : Terms h d n W x a b c) (g : G.Cap d) (r : R.Full d)
    (e : R.size = n) :
    (a*b/n)*slack d n c (G.loss d) (R.loss d) ≤
      8*(fee d*(G.V d+G.loops)+((d:ℝ)-1)^2*R.exceptions) := by
  have i := r.missUpper
  have j := r.faults
  rw [e] at i j
  have m := g.through s.hd (by decide : 2 ≤ 3)
  have l : 0 ≤ (10*((d:ℝ)-1)*(2*n*((d:ℝ)-1)^2) - 10*((d:ℝ)-1)*R.loops) := by
    rw [←mul_sub]
    exact mul_nonneg (by linarith [s.dr]) (by linarith [Nat.cast_nonneg (α:=ℝ) R.exceptions])
  have k : slack d n c (G.loss d) (R.loss d) ≤
      (fee d*(G.V d+G.loops)+((d:ℝ)-1)^2*R.exceptions)/4 := by
    unfold slack;rw [r.second,r.cubic]
    linarith only [m,i,mul_nonneg (add_nonneg ((g.loss_pos s.hd).nn 3) l)
      (div_nonneg s.three.pos s.np.le)]
  have q := mul_nonneg (fee_nn d) (add_nonneg g.Vnn G.loops_nn)
  linarith only [mul_le_mul_of_nonneg_left k s.weight.2.2,
    mul_le_mul_of_nonneg_right s.weight.2.1
      (add_nonneg q (mul_nonneg (sq_nonneg ((d:ℝ)-1)) (Nat.cast_nonneg (α:=ℝ) R.exceptions)))]


def charge (d : ℕ) (W Q E : ℝ) :=
  toll d W + 8*(fee d*(2*((d:ℝ)-1)+Q)+((d:ℝ)-1)^2*E)
lemma charge_pos (hd : 2 ≤ d) {Q E : ℝ} (q : 0 ≤ Q) (j : 0 ≤ E) :
    0 < charge d W Q E := by
  have w : 0 < (d:ℝ)-1 := by linarith [(wide hd).dr]
  have := toll_pos d W
  have := fee_nn d
  unfold charge;positivity

theorem band_sufficient (z : Zone h d n W x) (g : G.Cap d) (k : G.Pins d) (r : R.Full d)
    (e : G.size = n) (f : R.size = n)
    (lo : n+charge d W G.loops R.exceptions ≤ line d h) : G.count (h+2) < R.count (h+2) := by
  have eq := e.trans f.symm
  have v := k.values.1
  let C := charge d W G.loops R.exceptions
  have cp : 0 < C := charge_pos z.hd G.loops_nn (Nat.cast_nonneg _)
  obtain ⟨y,t,s⟩ := scale_of z.hd (by have := z.hh;omega : 1 ≤ h) z.fan
  obtain ⟨p,q,w,b⟩ := interpolate2 g r eq h
  have c := setup z.hd g r eq
  rw [e,v] at c w
  rw [e] at q
  have tr : Track h d n W x y t p := ⟨z,s,q,w⟩
  obtain ⟨a,b',j,A,bound⟩ := tr.signal c k.first r.first
  have l := slackAny A g r f
  rw [v] at l
  have neg : n*delta h p (G.loss d) (R.loss d) / ac p h < 0 := by
    have y1 := (abs_le.mp bound).2
    have y2 := mul_le_mul_of_nonneg_left (show n-line d h ≤ -C by unfold C;linarith)
      (show 0 ≤ 2*((d:ℝ)-1) by linarith [z.dr])
    have y3 : C ≤ 2*((d:ℝ)-1)*C := by
      exact le_mul_of_one_le_left cp.le (by linarith [z.dr])
    have y4 : tailFee d W + centerFee d W + 8*(fee d*(2*((d:ℝ)-1)+G.loops)+
        ((d:ℝ)-1)^2*R.exceptions) < C := by
      unfold C charge toll
      linarith only [le_abs_self (tailFee d W + centerFee d W),abs_nonneg (64*((d:ℝ)-1)),
        abs_nonneg (32*((d:ℝ)-1)*coeff 2 (H d))]
    linarith only [y1,y2,y3,y4,l]
  have neg' : delta h p (G.loss d) (R.loss d) < 0 := by
    by_contra! a
    exact not_le.mpr neg (div_nonneg (mul_nonneg z.np.le a) (tr.pos le_rfl).le)
  unfold delta at neg'
  rw [←b] at neg'
  have a : G.m ∅ (h+2) < R.m ∅ (h+2) := by linarith
  unfold m at a
  unfold count;exact_mod_cast a


lemma charge_bound (hd : 2 ≤ d) {Q E : ℝ} (q : 0 ≤ Q) (j : 0 ≤ E) :
    room d + charge d W Q E ≤ (room d + charge d W 1 1)*(1+Q+E) := by
  apply sub_nonneg.mp
  have i : 0 ≤ (d:ℝ)-1 := by linarith [(wide hd).dr]
  have := toll_pos d W
  have := room_pos d
  have := fee_nn d
  have z : (room d + charge d W 1 1)*(1+Q+E) - (room d + charge d W Q E) =
      (room d + toll d W + 16*fee d*((d:ℝ)-1))*(Q+E)+
      8*fee d*(1+E)+8*((d:ℝ)-1)^2*(1+Q) := by unfold charge;ring
  rw [z];positivity

/-- A sufficient condition with the same linear dependence on the defects.
The constants on the two sides need not coincide. -/
theorem converse (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∀ (α β : Type) (_ : Fintype α) (_ : Fintype β) (G : Board α) (R : Board β),
      G.Cap d → G.Pins d → R.Full d → G.count 1=R.count 1 →
      (lastFailure d k:ℝ) ≤ (G.count 1:ℝ)+((k:ℝ)-2)/2 →
      (G.count 1:ℝ)+C*(1+G.loops+R.exceptions) ≤ lastFailure d k →
      G.count k < R.count k := by
  obtain ⟨m,u⟩ := cutoff hd (A:=0) le_rfl
  have p := room_pos d
  have j : 0 < charge d (width d) 1 1 := charge_pos hd (by norm_num) (by norm_num)
  refine ⟨room d + charge d (width d) 1 1,by positivity,m,fun k hk => ?_⟩
  obtain ⟨h,rfl,s,_⟩ := u k hk
  intro α β fa fb G R g pins r eq low high
  rw [←G.edge_count] at low high
  push_cast at low
  have v := abs_le.mp s.bounds.2
  have b := charge_bound (W:=width d) hd G.loops_nn (Nat.cast_nonneg (α:=ℝ) R.exceptions)
  have lo : G.size + charge d (width d) G.loops R.exceptions ≤ line d h := by linarith
  have cp : 0 < charge d (width d) G.loops R.exceptions :=
    charge_pos hd G.loops_nn (Nat.cast_nonneg _)
  have top : G.size ≤ critical d h + 32*d*(h:ℝ) := by
    unfold line at lo
    linarith [mul_le_mul_of_nonneg_right (wide hd).dr (Nat.cast_nonneg (α:=ℝ) h),
      Nat.cast_nonneg (α:=ℝ) h]
  exact band_sufficient (s.inside (by linarith [s.gap]) top) g pins r rfl
    (by rw [G.edge_count,R.edge_count,eq]) lo
