module
public import Glue
@[expose] public section
open PowerSeries Boundary Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
namespace Two
attribute [-instance] instDecidableEqSum
variable {α : Type} [Fintype α] {G : Board α}
variable {b : Bool} {d : ℕ} {even : b=true → d%2=0}

lemma segment (i k : ℕ) (e : i+k+1=d) (start : b=true → 0 < i) :
    Chain (attach G b d even) (lefts α d i)
      (L i (by omega)) (L (d-1) (by omega)) k (lefts α d d) := by
  induction k generalizing i with
  | zero =>
    have h : i < d := by omega
    have id : d-1=i := by omega
    rw [show (L (d-1) (by omega) : Fin d ⊕ α) = L i h by simp [L,id]]
    have eq : lefts α d d = insert (L i h) (lefts α d i) := by rw [moreLeft];congr 1;omega
    rw [eq]
    apply Chain.stop (by simp [L,lefts])
    ext a
    cases a <;>simp [Board.free,attach,blockEdge,leftEdge,lefts,L]
    cases b <;>simp_all <;>omega
  | succ k ih =>
    apply Chain.push (z:=L (i+1) (by omega)) (by simp [L,lefts])
    · ext a
      cases a <;>simp [Board.free,attach,blockEdge,leftEdge,lefts,L,Fin.ext_iff]
      cases b <;>simp_all <;>omega
    rw [moreLeft]
    exact ih (i+1) (by omega) (by omega)

lemma corner (h : 4 ≤ d) {u : d%2=0} :
    (attach G true d (fun _ => u)).N (L 0 (by omega)) =
      {L 1 (by omega),L (d-1) (by omega)} := by
  ext a;cases a <;>simp [attach,blockEdge,leftEdge,L,Fin.ext_iff]; omega

lemma fullLeft (u : d%2=0) (h : 4 ≤ d) (x : Fin d) :
    (attach G true d (fun _ => u)).deg (.inl x) = 2 := by
  unfold Board.deg
  by_cases a : x.val=0
  · rw [show (Sum.inl x : Fin d ⊕ α)=L 0 (by omega) by simp [L,Fin.ext_iff,a], corner h,
          card_pair (by simp [L,Fin.ext_iff]; omega)]
  by_cases z : x.val+1=d
  · have f : (attach G true d (fun _ => u)).N (.inl x) = {L (x.val-1) (by omega),L 0 (by omega)} := by
      ext y;cases y <;>simp [attach,blockEdge,leftEdge,L,Fin.ext_iff]; omega
    rw [f,card_pair (by simp [L,Fin.ext_iff]; omega)]
  have f : (attach G true d (fun _ => u)).N (.inl x) =
      {L (x.val-1) (by omega), L (x.val+1) (by omega)} := by
    ext y;cases y <;>simp [attach,blockEdge,leftEdge,L,Fin.ext_iff]; omega
  rw [f,card_pair (by simp [L,Fin.ext_iff])]

lemma cycleBuild (u : d%2=0) (h : 4 ≤ d) :
    gen (attach G true d (fun _ => u)) ∅ = cycleZ d X * gen G ∅ := by
  have a : (attach G true d (fun _ => u)).free ∅ (L 0 (by omega)) =
      {L 1 (by omega),L (d-1) (by omega)} := by simp [Board.free,corner h]
  have q := segment (G:=G) (b:=true) (even:=fun _ => u) 1 (d-2) (by omega) (by omega)
  rw [←moreLeft (i:=0) (by omega : 0<d),noneLeft] at q
  have e := closeCycle (s:=∅) (x:=L 0 (by omega : 0<d)) (by simp) a (by simp [L,Fin.ext_iff]; omega) q
  rw [rightGen,show d-2+2=d by omega] at e
  exact e
lemma pathBuild (h : 0<d) :
    gen (attach G false d (by simp)) ∅ = pathZ (d-1) X * gen G ∅ := by
  have a := (segment (G:=G) (b:=false) (even:=by simp) (d:=d) 0 (d-1) (by omega) (by simp)).value.1
  rw [noneLeft,rightGen] at a
  exact a
lemma rhsDeg (x : α) :
    (attach G b d even).deg (.inr x) = G.deg x := by
  unfold Board.deg
  rw [rightN,card_image_of_injective _ Sum.inr_injective]
lemma openCap (h : 2 ≤ d) (cap : G.Cap 2) :
    (attach G false d (by simp)).Cap 2 ∧ (attach G false d (by simp)).Under 2 := by
  have leaf : (attach G false d (by simp)).deg (L 0 (by omega))=1 := by
    apply card_eq_one.mpr
    refine ⟨L 1 (by omega),?_⟩
    ext a;cases a <;>simp [L,attach,blockEdge,leftEdge,Fin.ext_iff]; omega
  refine ⟨?_,L 0 (by omega),by omega,by omega⟩
  rintro (x|x)
  · by_cases a : x.val=0
    · rw [show (Sum.inl x: Fin d ⊕ α) = L 0 (by omega) by simp [L,Fin.ext_iff,a], leaf];decide
    by_cases z : x.val+1=d
    · have f : (attach G false d (by simp)).N (.inl x) = {L (x.val-1) (by omega)} := by
        ext y;cases y <;>simp [attach,blockEdge,leftEdge,L,Fin.ext_iff]; omega
      simp [Board.deg,f]
    have f : (attach G false d (by simp)).N (.inl x) =
        {L (x.val-1) (by omega), L (x.val+1) (by omega)} := by
      ext y;cases y <;>simp [attach,blockEdge,leftEdge,L,Fin.ext_iff]; omega
    rw [Board.deg,f,card_pair (by simp [L,Fin.ext_iff])]
  rw [rhsDeg];exact cap x

def emptyBoard : Board Empty where
  N := Empty.elim
  side := Empty.elim
  sym := by intro a; cases a
  cross := by intro a; cases a

theorem buildC {c : List ℕ} (v : valid c) :
    ∃ (α : Type) (_ : Fintype α) (G : Board α), G.Full 2 ∧ gen G ∅ = many cycleZ c X := by
  induction c with
  | nil =>
    refine ⟨Empty,inferInstance,emptyBoard,(by intro a;cases a),?_⟩
    have e : (∅:Finset Empty) = univ := by ext a;cases a
    rw [e,allgone];rfl
  | cons d l ih =>
    have h := v d (by simp)
    obtain ⟨β,f,J,j,w⟩ := ih (fun i a => v i (by simp [a]))
    refine ⟨Fin d ⊕ β,inferInstance,attach J true d (fun _ => h.2),?_,?_⟩
    · rintro (x|x)
      · exact fullLeft h.2 h.1 x
      rw [rhsDeg,j]
    rw [cycleBuild h.2 h.1,w];rfl

theorem buildP {c l : List ℕ} (v : valid c) (t : ∀ j ∈ l, 0 < j) :
    ∃ (α : Type) (_ : Fintype α) (G : Board α),
    G.Cap 2 ∧ (l ≠ [] → G.Under 2) ∧ gen G ∅ = poly c l X := by
  induction l with
  | nil =>
    obtain ⟨β,f,J,j,w⟩ := buildC v
    refine ⟨β,f,J,fun a => (j a).le,by simp,?_⟩
    simpa [poly,many] using w
  | cons d l ih =>
    have h := t d (by simp)
    obtain ⟨β,f,J,j,_,w⟩ := ih (fun i a => t i (by simp [a]))
    have b := openCap (show 2≤d+1 by omega) j
    refine ⟨Fin (d+1) ⊕ β,inferInstance,attach J false (d+1) (by simp),b.1,fun _ => b.2,?_⟩
    rw [pathBuild (by omega),w]
    simp [poly,many,mul_assoc]
