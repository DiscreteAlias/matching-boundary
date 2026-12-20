module
public import Match
public import Boundary
@[expose] public section
open PowerSeries Boundary Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
namespace Two
variable {α : Type} [Fintype α] {G : Board α} {s t : Finset α} {x y z : α} {i : ℕ}
def gen (G : Board α) (s : Finset α) : S := PowerSeries.mk (G.m s)
lemma peel (hx : x ∉ s) :
    gen G s = gen G (insert x s) + X * ∑ w ∈ G.free s x, gen G (insert w (insert x s)) := by
  apply PowerSeries.ext
  rintro (_|n)
  · simp [gen]
  rw [map_add,coeff_succ_X_mul,map_sum]
  simp only [gen,coeff_mk]
  rw [G.del hx]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [insert_comm]

lemma allgone : gen G univ = 1 := by
  apply PowerSeries.ext
  rintro (_|n)
  · simp [gen]
  have z : G.sets univ (n+1) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro M h
    obtain ⟨w,m⟩ := G.mem_sets.mp h
    obtain ⟨e,f⟩ := Finset.card_pos.mp (show 0<M.card by omega)
    obtain ⟨⟨a,b,_,rfl⟩,u⟩ := m.1 e f
    exact u a (by simp) (mem_univ a)
  simp [gen,Board.m,z,coeff_one]

omit [Fintype α] in
lemma shrinkFree (v : α) (h : x ∉ G.N v) : G.free (insert x s) v = G.free s v := by
  ext w
  by_cases a : w=x
  · subst w; simp [Board.free,h]
  simp [Board.free,a]
omit [Fintype α] in
lemma passFree (e : G.free s x = {y}) (hz : z ∉ s) (_a : z ≠ x) (b : z ≠ y) :
    G.free (insert x s) z = G.free s z := by
  apply shrinkFree
  intro h
  have m : z ∈ G.free s x := mem_sdiff.mpr ⟨G.sym h,hz⟩
  rw [e] at m
  exact b (mem_singleton.mp m)
omit [Fintype α] in
lemma link (e : G.free s x = {y}) : y ∈ G.N x ∧ y ∉ s ∧ x ≠ y := by
  have f := mem_sdiff.mp (show y ∈ G.free s x by rw [e];simp)
  exact ⟨f.1,f.2,G.ne f.1⟩

inductive Chain (G : Board α) : Finset α → α → α → ℕ → Finset α → Prop
 | stop {s : Finset α} {x : α} : x ∉ s → G.free s x = ∅ → Chain G s x x 0 (insert x s)
 | push {s : Finset α} {x y z : α} {i : ℕ} {t : Finset α} : x ∉ s → G.free s x = {z} →
     Chain G (insert x s) z y i t → Chain G s x y (i+1) t

namespace Chain
omit [Fintype α] in
lemma extn (a : Chain G s x y i t) : x ∉ s ∧ x ∈ t ∧ s ⊆ t ∧ y ∉ s ∧ y ∈ t ∧
    (i=0 → x=y) ∧ (0 < i → y≠x) := by
  induction a with
  | stop h _ => simp [h]
  | @push s x y z i t h e c ih =>
    obtain ⟨_,_,f,g,w,_⟩ := ih
    simp only [mem_insert,not_or] at g
    exact ⟨h,f (by simp),Subset.trans (subset_insert _ _) f,g.2,w,by simp,fun _ => g.1⟩

omit [Fintype α] in
lemma outer (c : Chain G s x y i t) (a : α) (ha : a ∉ t) :
    G.free t a = G.free s a := by
  induction c with
  | @stop s x h e =>
    apply shrinkFree
    intro u
    have z : a ∈ G.free s x := mem_sdiff.mpr ⟨G.sym u, by simp_all⟩
    simp [e] at z
  | @push s x y z i t h e c ih =>
    rw [ih ha]
    apply passFree e
    · exact fun u => ha (c.extn.2.2.1 (by simp [u]))
    · exact fun u => ha (c.extn.2.2.1 (by simp [u]))
    · exact fun u => ha (u.symm ▸ c.extn.2.1)

omit [Fintype α] in
lemma last (a : Chain G s x y i t) (hi : 0 < i) : (G.free s y).card = 1 := by
  induction a with
  | stop => omega
  | @push s x y z i t h e c ih =>
    by_cases j : i=0
    · have q := c.extn.2.2.2.2.2.1 j
      subst i;subst z
      have u := link e
      cases c with
      | stop _ f =>
        have b : G.free s y = {x} := by
          ext w
          simp only [Board.free,mem_sdiff,mem_singleton] at f ⊢
          constructor
          · rintro ⟨r,t'⟩; by_contra g
            have p : w ∈ G.N y \ insert x s := mem_sdiff.mpr ⟨r,by simp [g,t']⟩
            simp [f] at p
          · rintro rfl; exact ⟨G.sym u.1,h⟩
        simp [b]
    · have v := c.extn.2.2.2.1
      simp only [mem_insert,not_or] at v
      have f := ih (by omega)
      rwa [passFree e v.2 v.1 (c.extn.2.2.2.2.2.2 (by omega))] at f

omit [Fintype α] in
lemma colour (a : Chain G s x y i t) : G.side x = G.side y ↔ i%2=0 := by
  induction a with
  | stop => simp
  | @push s x y z i t h e c ih =>
    have b := G.cross (link e).1
    have : G.side x = G.side y ↔ G.side z ≠ G.side y := by
      revert b;cases G.side x <;>cases G.side y <;> cases G.side z <;>decide
    rw [this, ne_eq,ih]
    omega

lemma value (a : Chain G s x y i t) :
    gen G s = pathZ i X * gen G t ∧
    gen G (insert x s) = pathZ (i-1) X * gen G t := by
  induction a with
  | stop h e => simpa [e,pathZ] using (peel (G:=G) h)
  | @push s x y z i t h e c ih =>
    refine ⟨?_,by simpa using ih.1⟩
    rw [peel h,e,sum_singleton,ih.1,ih.2]
    cases i <;> simp only [pathZ,Nat.add_sub_cancel,Nat.zero_sub] <;>ring

lemma other (a : Chain G s x y i t) :
    gen G (insert y s) = pathZ (i-1) X * gen G t ∧
    gen G (insert x (insert y s)) = pathZ (i-2) X * gen G t := by
  induction a with
  | stop h e => simp [pathZ]
  | @push s x y z i t h e c ih =>
    have u := c.extn.2.2.2.1
    simp only [mem_insert,not_or] at u
    have eq := insert_comm x y s
    refine ⟨?_,by rw [eq];simpa using ih.1⟩
    by_cases j : i=0
    · have q := c.extn.2.2.2.2.2.1 j
      subst z; subst i
      have f : G.free (insert y s) x = ∅ := by
        ext a
        have g := congrArg (fun d : Finset α => a ∈ d) e
        simp only [Board.free,mem_sdiff,mem_insert,not_or,mem_singleton] at g ⊢
        simp; tauto
      rw [peel (show x ∉ insert y s by simp [h,Ne.symm u.1]),f,sum_empty,mul_zero,add_zero,eq,ih.1]
    · have f : G.free (insert y s) x = {z} := by
        rw [←e]; apply shrinkFree
        intro g
        have w : y ∈ G.free s x := mem_sdiff.mpr ⟨g,u.2⟩
        rw [e] at w
        exact c.extn.2.2.2.2.2.2 (by omega) (mem_singleton.mp w)
      rw [peel (show x ∉ insert y s by simp [h,Ne.symm u.1]),f,sum_singleton,eq,ih.1,ih.2]
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero j
      cases b <;>simp [pathZ] <;>ring
end Chain
