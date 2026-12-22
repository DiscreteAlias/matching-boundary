module
public import Peel
@[expose] public section
open PowerSeries Boundary Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace Two
variable {α : Type} [Fintype α] {G : Board α} {s t : Finset α} {x y z : α} {i : ℕ}

lemma upward (P : Finset α → Prop) (s : Finset α)
    (step : ∀ u, (∀ t, u ⊂ t → P t) → P u) : P s := by
  induction a : Fintype.card α - s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    apply step; intro t ht
    exact ih _ (by have := card_lt_card ht; have := card_le_univ t; omega) t rfl

omit [Fintype α] in
lemma drops (h : x ∉ s) (e : x ∈ G.N y) :
    (G.free (insert x s) y).card = (G.free s y).card - 1 := by
  have eq : G.free (insert x s) y = (G.free s y).erase x := by
    ext a; simp [Board.free]; tauto
  rw [eq,card_erase_of_mem (show x ∈ G.free s y from mem_sdiff.mpr ⟨e,h⟩)]
omit [Fintype α] in
lemma small (cap : G.Cap 2) (s : Finset α) (x : α) :
    (G.free s x).card ≤ 2 := (card_le_card sdiff_subset).trans (cap x)

lemma chainEx (cap : G.Cap 2) (hx : x ∉ s) (hd : (G.free s x).card ≤ 1) :
    ∃ y i t, Chain G s x y i t := by
  revert hx hd; generalize x = v; revert v
  refine upward (fun u => ∀ x, x ∉ u → (G.free u x).card ≤ 1 → ∃ y i t, Chain G u x y i t) s ?_
  intro u ih a ha d
  by_cases e : (G.free u a).card=0
  · exact ⟨a,0,insert a u,.stop ha (card_eq_zero.mp e)⟩
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (G.free u a).card=1 by omega)
  obtain ⟨p,q,r⟩ := link hb
  have l : (G.free (insert a u) b).card ≤ 1 := by
    rw [drops ha (G.sym p)]
    have := small cap u b
    omega
  obtain ⟨y,i,t,c⟩ := ih (insert a u) (ssubset_insert ha) b (by simp [Ne.symm r,q]) l
  exact ⟨y,i+1,t,.push ha hb c⟩

def Leaf (G : Board α) (s : Finset α) := ∃ v, v ∉ s ∧ (G.free s v).card = 1

lemma closeCycle (hx : x ∉ s) (e : G.free s x = {y,z}) (ne : y ≠ z)
    (a : Chain G (insert x s) y z i t) :
    gen G s = cycleZ (i+2) X * gen G t := by
  rw [peel hx,e,sum_pair ne,a.value.1,a.value.2,a.other.1]
  have p : 0 < i := Nat.pos_of_ne_zero fun h => ne (a.extn.2.2.2.2.2.1 h)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp [cycleZ,pathZ];ring

lemma loopEx (cap : G.Cap 2) (hx : x ∉ s) (hd : (G.free s x).card=2) (nl : ¬ Leaf G s) :
    ∃ i t, 4 ≤ i ∧ i%2=0 ∧ s ⊂ t ∧ ¬ Leaf G t ∧ gen G s = cycleZ i X * gen G t := by
  obtain ⟨y,z,ne,e⟩ := card_eq_two.mp hd
  have a : y ∈ G.free s x := by simp [e]
  have b : z ∈ G.free s x := by simp [e]
  obtain ⟨q,r⟩ := mem_sdiff.mp a
  have h : (G.free s y).card=2 := by
    have h1 := card_pos.mpr (show (G.free s y).Nonempty from ⟨x,mem_sdiff.mpr ⟨G.sym q,hx⟩⟩)
    have h2 := small cap s y
    have h3 : (G.free s y).card ≠ 1 := fun u => nl ⟨y,r,u⟩
    omega
  have d : (G.free (insert x s) y).card=1 := by rw [drops hx (G.sym q),h]
  obtain ⟨v,i,t,c⟩ := chainEx cap (show y ∉ insert x s by simp [Ne.symm (G.ne q),r]) d.le
  have ii : 0 < i := by
    by_contra! hp
    have : i=0 := by omega
    subst i
    cases c with | stop _ f => simp [f] at d
  have vz : v=z := by
    have hh := c.last ii
    have u := c.extn.2.2.2.1
    simp only [mem_insert,not_or] at u
    have vz : x ∈ G.N v := by
      by_contra w
      rw [shrinkFree v w] at hh
      exact nl ⟨v,u.2,hh⟩
    have mem : v ∈ G.free s x := mem_sdiff.mpr ⟨G.sym vz,u.2⟩
    simpa [e,c.extn.2.2.2.2.2.2 ii] using mem
  subst v
  have ev := c.colour.mp (by
    have u := G.cross q; have w := G.cross (mem_sdiff.mp b).1
    revert u w; cases G.side x <;> cases G.side y <;> cases G.side z <;> decide)
  have xt : x ∈ t := c.extn.2.2.1 (by simp)
  have ss : s ⊆ t := Subset.trans (subset_insert _ _) c.extn.2.2.1
  refine ⟨i+2,t,by omega,by omega,(ssubset_iff_of_subset ss).mpr ⟨x,xt,hx⟩,?_,closeCycle hx e ne c⟩
  rintro ⟨w,fw,lw⟩
  have u : w ∉ s := fun h => fw (ss h)
  have p : x ∉ G.N w := by
    intro f
    have l : w ∈ G.free s x := mem_sdiff.mpr ⟨G.sym f,u⟩
    simp [e] at l
    rcases l with rfl | rfl
    · exact fw c.extn.2.1
    · exact fw c.extn.2.2.2.2.1
  rw [c.outer w fw,shrinkFree w p] at lw
  exact nl ⟨w,u,lw⟩

theorem decompose (cap : G.Cap 2) (s : Finset α) :
    ∃ c l, valid c ∧ (∀ j ∈ l, 0 < j) ∧ (Leaf G s ↔ l ≠ []) ∧ gen G s = poly c l X := by
  revert s
  let P := fun s => ∃ c l, valid c ∧ (∀ j ∈ l, 0 < j) ∧ (Leaf G s ↔ l ≠ []) ∧ gen G s = poly c l X
  suffices ∀ u, (∀ t, u ⊂ t → P t) → P u from fun s => upward P s this
  intro u ih
  by_cases h : Leaf G u
  · obtain ⟨a,v,d⟩ := h
    obtain ⟨y,i,t,q⟩ := chainEx cap v d.le
    have ii : 0 < i := by
      by_contra! hp
      have : i=0 := by omega
      subst i
      cases q with | stop _ f => simp [f] at d
    obtain ⟨c,l,w,j,_,e⟩ := ih t ((ssubset_iff_of_subset q.extn.2.2.1).mpr ⟨a,q.extn.2.1,v⟩)
    refine ⟨c,i::l,w,?_,iff_of_true ⟨a,v,d⟩ (by simp),?_⟩
    · simpa using And.intro ii j
    · rw [q.value.1,e];simp [poly,many,mul_assoc]
  by_cases f : ∀ v, v ∈ u
  · have m := eq_univ_of_forall f
    refine ⟨[],[],by simp [valid],by simp,iff_of_false h (by simp),?_⟩
    simp [m,allgone,poly,many]
  push Not at f
  obtain ⟨x,v⟩ := f
  by_cases b : (G.free u x).card=2
  · obtain ⟨i,t,j,w,z,nl,e⟩ := loopEx cap v b h
    obtain ⟨c,l,r,o,m,a⟩ := ih t z
    refine ⟨i::c,l,?_,o,iff_of_false h (mt m.mpr nl),?_⟩
    · simpa [valid] using And.intro (And.intro j w) r
    rw [e,a];simp [poly,many];ring
  have d := small cap u x
  have e : (G.free u x).card ≠ 1 := fun z => h ⟨x,v,z⟩
  have z := card_eq_zero.mp (show (G.free u x).card=0 by omega)
  obtain ⟨c,l,r,o,m,a⟩ := ih _ (ssubset_insert v)
  have no : ¬ Leaf G (insert x u) := by
    rintro ⟨y,s,t⟩
    have q : x ∉ G.N y := by
      intro q
      have j : y ∈ G.free u x := mem_sdiff.mpr ⟨G.sym q,by simp_all⟩
      simp [z] at j
    rw [shrinkFree y q] at t
    exact h ⟨y,by simp_all,t⟩
  refine ⟨c,l,r,o,iff_of_false h (mt m.mpr no),?_⟩
  simpa [z,a] using peel (G:=G) v
