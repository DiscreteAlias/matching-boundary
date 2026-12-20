module
public import Pieces
@[expose] public section
open PowerSeries Boundary Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
namespace Two
variable {α : Type} [Fintype α] {G : Board α} {k n : ℕ}

def sizeAt (f : S) (s : ℕ) := constantCoeff f = 1 ∧ coeff 1 f = s
lemma sizeMul {a b : S} {i j : ℕ} (u : sizeAt a i) (v : sizeAt b j) : sizeAt (a*b) (i+j) := by
  simp [sizeAt,coeff_one_mul,u.1,u.2,v.1,v.2]
lemma pathSize (i : ℕ) : sizeAt (pathZ i X) i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [sizeAt,pathZ,coeff_one]
  | one => simp [sizeAt,pathZ,coeff_one]
  | more j a b =>
    rw [pathZ]
    simp [sizeAt,a.1,b.1,b.2]
    ring

lemma cycSize (i : ℕ) (h : 4 ≤ i) : sizeAt (cycleZ i X) i := by
  have a := pathSize (i-1)
  have b := pathSize (i-3)
  simp [cycleZ,sizeAt,a.1,b.1,a.2,Nat.cast_sub (by omega : 1 ≤ i)]
lemma manySize (f : ℕ → S → S) (l : List ℕ) (u : ∀ i ∈ l, sizeAt (f i X) i) :
    sizeAt (many f l X) l.sum := by
  induction l with
  | nil => simp [many,sizeAt,coeff_one]
  | cons a l ih =>
    rw [List.sum_cons]
    exact sizeMul (u a (by simp)) (ih fun i h => u i (by simp [h]))

lemma readCount {c l : List ℕ} (p : gen G ∅ = poly c l X) (i : ℕ) :
    (G.count i : ℝ) = count i c l := by
  have t := congrArg (coeff i) p
  simpa [gen,Board.m,Board.count,count] using t
lemma readSize {c l : List ℕ} (p : gen G ∅ = poly c l X) (v : valid c) :
    G.size = ((c.sum+l.sum:ℕ):ℝ) := by
  have a := manySize pathZ l (fun i _ => pathSize i)
  have b := manySize cycleZ c (fun i h => cycSize i (v i h).1)
  rw [Board.edge_count,readCount p,add_comm]
  exact (sizeMul a b).2

theorem interpretation : Board.Fails 2 k n ↔ HasPair k n := by
  constructor
  · rintro ⟨α,β,f,g,J,T,u,w,r,a,b,z⟩
    obtain ⟨c,l,v,_,t,x⟩ := decompose (G:=T) (fun i => (r i).le) ∅
    obtain ⟨d,p,h,s,e,y⟩ := decompose u ∅
    have h0 : ¬ Leaf T ∅ := by
      rintro ⟨i,_,q⟩
      have f := r i
      simp [Board.free] at q
      unfold Board.deg at f;omega
    have r0 : l=[] := by by_contra hh;exact h0 (t.mpr hh)
    subst l
    have h1 : Leaf J ∅ := by
      obtain ⟨i,m,o⟩ := w
      refine ⟨i,by simp,?_⟩
      unfold Board.deg at m o
      simp [Board.free]; omega
    rw [readSize x v] at b
    rw [readSize y h] at a
    have q : (J.count k:ℝ) ≤ T.count k := by exact_mod_cast z
    rw [readCount x,readCount y] at q
    refine ⟨c,d,p,v,h,e.mp h1,s,?_,?_,q⟩
    · rw [List.sum_nil,Nat.add_zero] at b; exact_mod_cast b
    · exact_mod_cast a
  · rintro ⟨c,d,p,v,h,e,s,r,a,z⟩
    obtain ⟨α,f,J,cap,leaf,y⟩ := buildP h s
    obtain ⟨β,g,T,full,x⟩ := buildC v
    have x' : gen T ∅ = poly c [] X := by simpa [poly,many] using x
    refine ⟨α,β,f,g,J,T,cap,leaf e,full,?_,?_,?_⟩
    · rw [readSize y h,a]
    · simp [readSize x' v,r]
    · rw [←readCount y,←readCount x'] at z
      exact_mod_cast z

theorem board_last (hk : 2 ≤ k) :
    (boundary k = 0 ∨ Board.Fails 2 k (boundary k)) ∧
    ∀ n, Board.Fails 2 k n → n ≤ boundary k := by
  by_cases big : 4 ≤ k
  · have m := last_match big
    exact ⟨Or.inr (interpretation.mpr m.1),fun n h => m.2 n (interpretation.mp h)⟩
  have g := exact_boundary hk
  have t : ∀ n, Board.Fails 2 k n → n ≤ boundary k := by
    intro n h
    by_cases y : 2*k ≤ n
    · exact g.2 n (necessary hk y (interpretation.mp h))
    have : k=2 ∨ k=3 := by omega
    have hx := interpretation.mp h
    obtain ⟨c,_,_,v,_,_,_,a,_,_⟩ := hx
    have pack' := pack v
    rcases this with rfl|rfl
    · have u : c=[] := List.length_eq_zero_iff.mp (by omega)
      subst c
      have b := interpretation.mp h
      obtain ⟨_,j,l,_,_,d,o,_,e,_⟩ := b
      cases l with
      | nil => contradiction
      | cons w l =>
        have i := o w (by simp)
        simp at a e
        omega
    · change n ≤ 4; omega
  refine ⟨?_,t⟩
  have : k=2 ∨ k=3 := by omega
  rcases this with rfl|rfl
  · exact Or.inl rfl
  right
  apply interpretation.mpr
  refine ⟨[4],[],[4],?_,by simp [valid],by simp,by simp,by decide,by decide,?_⟩
  · intro i hi; simp at hi;omega
  change coeff 3 (poly [] [4] X) ≤ coeff 3 (poly [4] [] X)
  simp [poly,many,cycleZ,pathZ,mul_add,coeff_one,coeff_X]

theorem graph_formula (hk : 2 ≤ k) : Board.lastFailure 2 k = boundary k := by
  have a := board_last hk
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0,Or.inl rfl⟩
    rintro n (rfl|h)
    · exact Nat.zero_le _
    · exact a.2 _ h
  apply le_csSup _ a.1
  refine ⟨boundary k,?_⟩
  rintro n (rfl|h)
  · exact Nat.zero_le _
  exact a.2 _ h

def error4 (k : ℕ) : ℤ := 4*↑(Board.lastFailure 2 k) - ↑(k*(k+3))

lemma err (h : 2 ≤ k) : error4 k = rem4 k := by
  rw [error4,graph_formula h,rem4,sq,show k*(k+3)=k*k+3*k by ring]
theorem tail (hk : 38 ≤ k) :
    Board.lastFailure 2 k = 4*((k*(k+3)+8)/16) := by
  rw [graph_formula (by omega), formula hk,grid,sq,show k*(k+3)=k*k+3*k by ring]

theorem graphClock (p t : ℕ) (hp : 0 < p) :
    (∀ k, t ≤ k → error4 (k+p) = error4 k) ↔ 38 ≤ t ∧ 16 ∣ p := by
  constructor
  · intro w
    have h : repeats p (max t 2) := by
      intro k x; rw [← err (by omega : 2 ≤ k+p),← err (by omega : 2≤k),w _ (by omega)]
    exact ⟨by have := startOptimal hp h; omega,periodDivides h⟩
  rintro ⟨u,⟨m,rfl⟩⟩ k h
  rw [err (by omega : 2 ≤ k+16*m),err (by omega : 2 ≤ k)]
  clear hp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,period16 _ (by omega),ih]
