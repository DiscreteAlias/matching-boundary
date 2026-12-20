module
public import Clock
@[expose] public section
open PowerSeries Boundary
open scoped Classical
noncomputable section
namespace Two
set_option maxHeartbeats 2400000
variable {k n : ℕ}

/-- The same square construction wins strictly from k=6 on. -/
lemma atSquares (h : 6 ≤ k) :
    boundary k % 4 = 0 ∧
    1 < ↑(boundary k/4:ℕ) * W k (boundary k) 4 +
      pair (boundary k/4:ℕ) * W k (boundary k) 8 := by
  by_cases e : k < 16
  · have en : k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 := by omega
    rcases en with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [boundary,grid,sq,pair,W,step]
  by_cases ex : k=21 ∨ k=24 ∨ k=37
  · rcases ex with rfl|rfl|rfl <;> norm_num [boundary,grid,sq,pair,W,step]
  rw [boundary,ite_eq_right (by omega : k ≠ 2),ite_eq_right (by omega : k ≠ 5),
    ite_eq_right (by omega : ¬(k=8 ∨ k=11 ∨ k=21 ∨ k=24 ∨ k=37))]
  exact ⟨(gridFacts k).2.2,strictTouch (by omega) (by omega) (by omega) (by omega)⟩

theorem strictHit (h : 6 ≤ k) :
    Board.StrictPair 2 k (Board.lastFailure 2 k) := by
  rw [graph_formula (by omega)]
  let b := boundary k
  let c := List.replicate (b/4) 4
  have bn : 2*k ≤ b := ends (by omega)
  have ⟨he,p⟩ := atSquares h
  have ve : valid c := by
    intro i z
    have := (List.mem_replicate.mp z).2
    omega
  have cs : c.sum = b := by
    have : b%4=0 := he
    simp [c];omega
  have vt : valid [b-2] := by intro i z; simp at z; unfold b at *;omega
  have a : 1 < cycles (W k b) c 0 := lt_of_lt_of_le p (sqLower bn (b/4)).1
  have lt : count k [b-2] [2] < count k c [] := by
    rw [best (by omega) bn (by omega),regular (by omega) bn ve cs]
    exact add_lt_add_right (lt_mul_of_one_lt_right (positive (by omega) b) a) _
  obtain ⟨α,f,J,cap,u,y⟩ := buildP (l:=[2]) vt (by simp)
  obtain ⟨β,g,T,full,x⟩ := buildC ve
  have x' : gen T ∅ = poly c [] X := by simpa [poly,many] using x
  refine ⟨α,β,f,g,J,T,cap,u (by simp),full,?_,?_,?_⟩
  · rw [readSize y vt]; simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
    have : b-2+2=boundary k := by change b-2+2=b; omega
    rw [this]
  · simp [readSize x' ve,cs,b]
  · rw [← readCount y,← readCount x'] at lt
    exact_mod_cast lt

lemma short {c : List ℕ} (v : valid c) (h : c.sum ≤ 10) :
    c=[] ∨ c=[4] ∨ c=[6] ∨ c=[8] ∨ c=[10] ∨ c=[4,4] ∨ c=[4,6] ∨ c=[6,4] := by
  rcases c with _|⟨x,xs⟩
  · simp
  have vx := v x (by simp)
  rcases xs with _|⟨y,ys⟩
  · simp at h ⊢; omega
  have vy := v y (by simp)
  have a := (pack v).1
  have : ys=[] := List.length_eq_zero_iff.mp (by simp at a h;omega)
  subst ys
  simp at h ⊢
  omega

lemma smallZero {c : List ℕ} (v : valid c) (h : c.sum < 2*k) (u : k ≤ 5) :
    count k c [] = 0 := by
  have b := short v (by omega)
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at h
  all_goals try omega
  all_goals
    have r : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases r with rfl|rfl|rfl|rfl|rfl <;> first | omega | simp [count,poly,many,cycleZ,pathZ,mul_add,add_mul,coeff_one,coeff_succ_X_mul,coeff_X, mul_assoc]

lemma smallScore {c : List ℕ} (v : valid c) (r : c.sum = n)
    (h : 2 ≤ k) (u : k ≤ 5) (t : 2*k ≤ n) (e : n ≤ boundary k) :
    cycles (W k n) c 0 ≤ 1 := by
  subst n
  have z : k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  have g : c.sum ≤ 10 := by
    rcases z with rfl|rfl|rfl|rfl <;> norm_num [boundary,grid,sq] at e <;> omega
  have y : k=4 ∨ k=5 := by
    rcases z with rfl|rfl|rfl|rfl <;> norm_num [boundary,grid,sq] at e <;> omega
  rcases y with rfl|rfl <;> rcases short v g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [boundary,grid,sq] at t <;> norm_num [boundary,grid,sq] at e
  all_goals norm_num [cycles,W,step]

theorem strictThreshold (h : 2 ≤ k) :
    (∃ n, Board.StrictPair 2 k n) ↔ 6 ≤ k := by
  refine ⟨?_,fun l => ⟨_,strictHit l⟩⟩
  rintro ⟨n,st⟩
  by_contra! u
  have bound := (board_last h).2 n st.fail
  obtain ⟨α,β,f,g,J,T,cap,under,r,a,b,z⟩ := st
  obtain ⟨c,l,v,_,t,x⟩ := decompose (G:=T) (fun i => (r i).le) ∅
  obtain ⟨d,p,j,s,e,y⟩ := decompose cap ∅
  have h0 : ¬ Leaf T ∅ := by
    rintro ⟨i,_,q⟩
    have w := r i
    simp [Board.free] at q
    unfold Board.deg at w;omega
  have r0 : l=[] := by by_contra hh;exact h0 (t.mpr hh)
  subst l
  have h1 : Leaf J ∅ := by
    obtain ⟨i,m,o⟩ := under
    refine ⟨i,by simp,?_⟩
    unfold Board.deg at m o
    simp [Board.free]; omega
  rw [readSize x v,List.sum_nil,Nat.add_zero] at b
  rw [readSize y j] at a
  have length : c.sum = n := by exact_mod_cast b
  have f' : d.sum+p.sum=n := by exact_mod_cast a
  have q : (J.count k:ℝ) < T.count k := by exact_mod_cast z
  by_cases hn : 2*k ≤ n
  · rw [readCount x,readCount y,regular h hn v length] at q
    have bound' := smallScore v length h (by omega) hn bound
    have le := mul_le_of_le_one_right (positive h n).le bound'
    linarith [challenger f' hn j (e.mp h1) s]
  · rw [readCount x,smallZero v (by omega) (by omega)] at q
    exact (Nat.cast_nonneg _).not_gt q
