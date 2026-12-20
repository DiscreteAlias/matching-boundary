module
public import Control
@[expose] public section
open Finset PowerSeries
open scoped Classical
noncomputable section
namespace Boundary.Board
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}
set_option maxHeartbeats 1500000

variable {h m : ℕ}
def width (d : ℕ) := 128*(d:ℝ) + fee d
lemma wide (hd : 2 ≤ d) : Wide d (width d) := by
  unfold width;refine ⟨hd,?_,?_⟩ <;> linarith [fee_nn d,Nat.cast_nonneg (α:=ℝ) d]
def room (d : ℕ) := toll d (width d) + block d
lemma room_pos (d : ℕ) : 0 < room d := by unfold room;have := toll_pos d (width d);positivity
structure Large (d h : ℕ) : Prop where
  hd : 2 ≤ d
  big : 8192*width d*d ≤ (h:ℝ)
  gap : 2*room d ≤ (h:ℝ)

namespace Large
variable (l : Large d h)
include l
lemma pos : 1 ≤ h := by
  have a : (0:ℝ) < h := by linarith [l.gap,room_pos d]
  exact_mod_cast (show (0:ℝ) < h from a)
lemma inside {n : ℝ} (a : line d h - h ≤ n) (b : n ≤ critical d h+32*d*(h:ℝ)) :
    Zone h d n (width d) (h/n) := by
  apply (wide l.hd).zone l.big
  have w := (wide l.hd).wd
  have p := (wide l.hd).dr
  rw [abs_le]
  unfold line at a
  constructor <;> linarith only [a,b,mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℝ) h),
    mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (α:=ℝ) h),Nat.cast_nonneg (α:=ℝ) h]
lemma leftEdge : 0 < line d h - h := by
  have w := (wide l.hd).dr
  have p := mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℝ) h)
  have i : line d h ≤ critical d h+32*d*(h:ℝ) := by
    unfold line;linarith [Nat.cast_nonneg (α:=ℝ) h]
  exact (l.inside (n:=line d h-h) le_rfl (by linarith [Nat.cast_nonneg (α:=ℝ) h])).np

theorem lower :
    ∃ n, StrictPair d (h+2) n ∧ line d h - room d < (n:ℝ) ∧
      (n:ℝ)+toll d (width d) ≤ line d h := by
  have a := l.hd
  have dh : 0 < d := by omega
  have b : 0 < (block d:ℝ) := by unfold block;positivity
  have r := l.gap
  unfold room at r
  have e := l.leftEdge
  let x := (line d h - toll d (width d)) / block d
  let p := ⌊x⌋₊
  have xp : 1 ≤ x := (le_div_iff₀ b).mpr (by linarith [toll_pos d (width d)])
  have pp : 1 ≤ p := Nat.le_floor (by simpa using xp)
  have fl := (le_div_iff₀ b).mp (show (p:ℝ) ≤ x from Nat.floor_le (by linarith))
  have ce := (div_lt_iff₀ b).mp (show x < (p:ℝ)+1 from Nat.lt_floor_add_one x)
  have he : (↑(block d*p):ℝ)+toll d (width d) ≤ line d h := by push_cast;linarith
  have t : line d h - room d < (↑(block d*p):ℝ) := by unfold room;push_cast;linarith
  refine ⟨block d*p,witness2 pp (l.inside ?_ ?_) he,t,he⟩
  · linarith [l.gap,room_pos d]
  unfold line at he
  linarith [mul_le_mul_of_nonneg_right (wide l.hd).dr (Nat.cast_nonneg (α:=ℝ) h),
    Nat.cast_nonneg (α:=ℝ) h,toll_pos d (width d)]

theorem every (g : G.Cap d) (u : G.Under d) (r : R.Full d)
    (eq : G.size = R.size) (f : G.count (h+2) ≤ R.count (h+2))
    (hi : line d h - h ≤ G.size) :
    G.Pins d ∧ G.loops + R.exceptions ≤
    32*d*(toll d (width d) - 2*((d:ℝ)-1)*(G.size-line d h)) := by
  have top : G.size ≤ critical d h+32*d*(h:ℝ) := by
    by_contra! j
    exact not_lt_of_ge f (separation l.hd l.pos g r eq u j.le)
  exact band_cost (l.inside hi top) g u r rfl eq.symm f

lemma right (f : Fails d (h+2) m) : (m:ℝ) ≤ line d h + toll d (width d) := by
  obtain ⟨α,β,i,j,G,R,g,u,r,e,v,s⟩ := f
  by_contra! a
  have t := toll_pos d (width d)
  have cost := (l.every g u r (e.trans v.symm) s
    (by linarith [Nat.cast_nonneg (α:=ℝ) h])).2
  have p := (wide l.hd).dp
  have z : 0 ≤ toll d (width d) - 2*((d:ℝ)-1)*(G.size-line d h) := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 32*(d:ℝ))
    exact (add_nonneg G.loops_nn (Nat.cast_nonneg (α:=ℝ) R.exceptions)).trans cost
  linarith [mul_le_mul_of_nonneg_right (wide l.hd).dr
    (show 0 ≤ G.size-line d h by linarith)]

theorem bounds :
    Fails d (h+2) (lastFailure d (h+2)) ∧
    |(lastFailure d (h+2):ℝ) - line d h| ≤ room d := by
  obtain ⟨m,f,s,_⟩ := l.lower
  obtain ⟨a,b⟩ := maximum l.hd l.pos
  have x : (m:ℝ) ≤ lastFailure d (h+2) := by exact_mod_cast b _ f.fail
  have v : Fails d (h+2) (lastFailure d (h+2)) := by
    refine a.resolve_left fun ne => ?_
    rw [ne,Nat.cast_zero] at x
    linarith [l.leftEdge,l.gap,room_pos d]
  refine ⟨v,abs_le.mpr ⟨by linarith,?_⟩⟩
  unfold room
  linarith [l.right v,Nat.cast_nonneg (α:=ℝ) (block d)]
end Large
