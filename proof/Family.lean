module
public import Split
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Boundary.Board
abbrev Place (m : ℕ) (A : Type) := Bool × Fin m × A
variable {I A : Type} [Fintype I] [AddCommGroup A] {m d : ℕ}
def move (b : A) (x : Place m A) : Place m A := (!x.1,x.2.1,b-x.2.2)
@[simp] lemma twice (a : A) (x : Place m A) : move a (move a x) = x := by simp [move]

def groupBoard (m : ℕ) (v : I → A) : Board (Place m A) where
  N x := univ.image fun i => move (v i) x
  side := Prod.fst
  sym := by
    intro x y u
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    exact mem_image.mpr ⟨i,mem_univ _,twice _ _⟩
  cross := by
    intro x y u
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    simp [move]

lemma groupmem {x y : Place m A} {v : I → A} : y ∈ (groupBoard m v).N x ↔ ∃ i, move (v i) x=y := by
  simp [groupBoard]

lemma regular (m : ℕ) {v : I → A} (z : Function.Injective v) :
    (groupBoard m v).Full (Fintype.card I) := by
  intro x
  unfold deg groupBoard
  simp only
  rw [card_image_of_injective _ (show Function.Injective (fun i => move (v i) x) from
    fun i j e => z (sub_left_inj.mp (congrArg (fun w => w.2.2) e))),card_univ]

lemma groupSize [Fintype A] (m : ℕ) {v : I → A} (z : Function.Injective v) :
    (groupBoard m v).size = (m:ℝ)*Fintype.card A*Fintype.card I := by
  have e : ∀ x, (groupBoard m v).deg x = Fintype.card I := regular m z
  simp [size,e,Place,Fintype.card_prod];ring

lemma complete [Fintype A] (m : ℕ) : (groupBoard m (id : A → A)).Dense := by
  intro a b c e x y _ z _
  obtain ⟨i,_,rfl⟩ := mem_image.mp x
  obtain ⟨j,_,rfl⟩ := mem_image.mp y
  obtain ⟨k,_,rfl⟩ := mem_image.mp z
  apply mem_image.mpr
  refine ⟨k-(j-i),mem_univ _,?_⟩
  simp [move,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

abbrev Space (d : ℕ) := Fin d → ZMod 3
def axis (i : Fin d) : Space d := fun j => if j=i then 1 else 0
lemma axes (d : ℕ) : Function.Injective (@axis d) := by
  intro i j eq
  by_contra ne
  have x := congrFun eq i
  simp [axis,ne] at x

lemma forest (m d : ℕ) : (groupBoard m (@axis d)).Sparse := by
  intro a b c e x y q z p f
  obtain ⟨i,rfl⟩ := groupmem.mp x
  obtain ⟨j,rfl⟩ := groupmem.mp y
  obtain ⟨k,rfl⟩ := groupmem.mp z
  obtain ⟨l,r⟩ := groupmem.mp f
  have ji : j ≠ i := by rintro rfl; exact q (twice _ _)
  have jk : j ≠ k := by rintro rfl; exact p (twice _ _)
  have u := congrArg (fun w : Place m (Space d) => w.2.2 j) r
  simp only [move,Pi.sub_apply,axis,ite_eq_right ji,ite_eq_right jk,ite_true] at u
  have v : (if j=l then (1:ZMod 3) else 0) = -1 := by
    apply (show ∀ q w : ZMod 3, q-a.2.2 j = w-a.2.2 j → q=w from fun _ _ e => sub_left_inj.mp e)
    exact u.trans (by simp [sub_eq_add_neg,add_comm])
  split at v <;> revert v <;> decide

def block (d : ℕ) : ℕ := d^2*3^d

def Fails (d k n : ℕ) : Prop :=
    ∃ (α β : Type) (_fa : Fintype α) (_fb : Fintype β) (G : Board α) (R : Board β),
      G.Cap d ∧ G.Under d ∧ R.Full d ∧ G.size = n ∧ R.size = n ∧ G.count k ≤ R.count k
def StrictPair (d k n : ℕ) : Prop :=
    ∃ (α β : Type) (_fa : Fintype α) (_fb : Fintype β) (G : Board α) (R : Board β),
      G.Cap d ∧ G.Under d ∧ R.Full d ∧ G.size = n ∧ R.size = n ∧ G.count k < R.count k

variable {h k n : ℕ}
lemma StrictPair.fail (a : StrictPair d k n) : Fails d k n := by
  obtain ⟨α,β,i,j,G,R,g,u,r,x,y,e⟩ := a
  exact ⟨α,β,i,j,G,R,g,u,r,x,y,e.le⟩

set_option maxHeartbeats 500000 in
theorem construction (hd : 2 ≤ d) (hh : 2 ≤ h) {p : ℕ} (pp : 0 < p)
    (lo : 32*d*(h:ℝ) ≤ ↑(block d*p)) (hi : ↑(block d*p)+64*d*(h:ℝ) ≤ critical d h) :
    StrictPair d (h+2) (block d*p) := by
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
  apply reverse_pair hd hh cap r (sizeG.trans er.symm) v ((forest _ _).lift edge) (complete _)
  · rwa [sizeG]
  rwa [sizeG]
