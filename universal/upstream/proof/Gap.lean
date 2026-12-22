module
public import Price
@[expose] public section
noncomputable section
open Finset PowerSeries
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 1500000
variable {α : Type} [Fintype α] {G : Board α}

def meet (G : Board α) (a c : α) := (G.N a ∩ G.N c).Nonempty
def twins (G : Board α) (a : α) := univ.filter fun c => G.N c = G.N a
def apartSet (G : Board α) (a : α) :=
  univ.filter fun c => G.meet a c ∧ G.N c ≠ G.N a
def badRows (G : Board α) (s : Bool) :=
  (G.half s).filter fun a => (G.apartSet a).Nonempty

@[simp] lemma memTwin {a c : α} : c ∈ G.twins a ↔ G.N c = G.N a := by simp [twins]
@[simp] lemma memApart {a c : α} : c ∈ G.apartSet a ↔ G.meet a c ∧ G.N c ≠ G.N a := by simp [apartSet]
@[simp] lemma badMem {a : α} {s} : a ∈ G.badRows s ↔ G.side a=s ∧ (G.apartSet a).Nonempty := by
  simp [badRows,half]
lemma twinSub {a c : α} (h : c ∈ G.N a) : G.twins a ⊆ G.N c := by
  intro v hv; apply G.sym; rwa [memTwin.mp hv]
lemma apartBad {a c : α} (h : c ∈ G.apartSet a) {s} (p : G.side a=s) : c ∈ G.badRows s := by
  obtain ⟨⟨v,q⟩,r⟩ := memApart.mp h
  obtain ⟨j,k⟩ := mem_inter.mp q
  have e := G.cross j;have f := G.cross k
  exact badMem.mpr ⟨by grind [Bool],a,memApart.mpr ⟨⟨v,mem_inter.mpr ⟨k,j⟩⟩,Ne.symm r⟩⟩
lemma beside {a c : α} (h : G.meet a c) {s} (p : a ∈ G.badRows s) : c ∈ G.badRows s := by
  by_cases v : G.N c = G.N a
  · obtain ⟨x,b⟩ := h
    have u := G.cross (mem_inter.mp b).1;have w := G.cross (mem_inter.mp b).2
    obtain ⟨y,t⟩ := badMem.mp p
    have eq : G.apartSet c = G.apartSet a := by ext; simp [meet,v]
    exact badMem.mpr ⟨by grind [Bool],by rwa [eq]⟩
  exact apartBad (memApart.mpr ⟨h,v⟩) (badMem.mp p).1

lemma Full.badCount (g : G.Full 3) {a : α} {s} (p : a ∈ G.badRows s) :
    4 ≤ (G.twins a).card+(G.apartSet a).card ∧
    (G.twins a).card+(G.apartSet a).card ≤ (G.badRows s).card ∧ (G.twins a).card ≤ 2 := by
  obtain ⟨c,m⟩ := (badMem.mp p).2
  obtain ⟨⟨v,h⟩,ne⟩ := memApart.mp m
  obtain ⟨i,j⟩ := mem_inter.mp h
  have pick {x y} (u : G.N x ≠ G.N y) : ∃ b ∈ G.N x, b ∉ G.N y := by
    by_contra! hn
    exact u (eq_of_subset_of_card_le (fun _ h => hn _ h) (by change G.deg y ≤ G.deg x;rw [g,g]))
  obtain ⟨b,w,o⟩ := pick (Ne.symm ne)
  have vne : G.N b ≠ G.N v := fun e => o (G.sym (e.symm ▸ (G.sym j) : c ∈ G.N b))
  obtain ⟨e,k,r⟩ := pick vne
  have dis : Disjoint (G.twins a) (G.apartSet a) :=
    disjoint_left.mpr fun _ l z => (memApart.mp z).2 (memTwin.mp l)
  have sub : insert e (G.N v) ⊆ G.twins a ∪ G.apartSet a := by
    intro y hy
    have y1 : G.meet a y := by
      rcases mem_insert.mp hy with rfl|t
      · exact ⟨b,mem_inter.mpr ⟨w,G.sym k⟩⟩
      exact ⟨v,mem_inter.mpr ⟨i,G.sym t⟩⟩
    by_cases f : G.N y=G.N a
    · exact mem_union_left _ (memTwin.mpr f)
    exact mem_union_right _ (memApart.mpr ⟨y1,f⟩)
  have s2 : G.twins a ∪ G.apartSet a ⊆ G.badRows s := by
    intro y hy
    apply beside _ p
    rcases mem_union.mp hy with l|l
    · exact ⟨v,mem_inter.mpr ⟨i,G.sym (twinSub i l)⟩⟩
    exact (memApart.mp l).1
  have m1 := card_le_card sub
  have m2 := card_le_card s2
  have eq : (G.N v).card=3 := g v
  rw [card_insert_of_notMem r,eq,card_union_of_disjoint dis] at m1
  rw [card_union_of_disjoint dis] at m2
  have q : insert c (G.twins a) ⊆ G.N v := insert_subset (G.sym j) (twinSub i)
  have f := card_le_card q
  rw [card_insert_of_notMem (by simpa using ne),eq] at f
  exact ⟨m1,m2,by omega⟩

lemma Full.twinFar (g : G.Full 3) {a c : α} (u : (G.twins a).card = 2)
    (h : c ∈ G.apartSet a) {s} (p : a ∈ G.badRows s) :
    (G.twins c).card ≤ 1 ∧ 5 ≤ (G.badRows s).card := by
  obtain ⟨⟨v,m⟩,ne⟩ := memApart.mp h
  obtain ⟨i,j⟩ := mem_inter.mp m
  have dis : Disjoint (G.twins a) (G.twins c) :=
    disjoint_left.mpr fun _ l z => ne ((memTwin.mp z).symm.trans (memTwin.mp l))
  have f := card_le_card (union_subset (twinSub i) (twinSub j))
  rw [card_union_of_disjoint dis,u,show (G.N v).card=3 from g v] at f
  have r : ∃ d ∈ G.N c, d ∉ G.N a := by
    by_contra! hn
    exact ne (eq_of_subset_of_card_le (fun _ h => hn _ h) (by change G.deg a ≤ G.deg c;rw [g,g]))
  obtain ⟨d,k,l⟩ := r
  have x : Disjoint (G.twins a) (G.N d) :=
    disjoint_left.mpr fun _ ht hd => l (by rw [←memTwin.mp ht];exact G.sym hd)
  have t : G.twins a ∪ G.N d ⊆ G.badRows s := by
    intro w hw
    rcases mem_union.mp hw with hj|hj
    · exact beside (G:=G) ⟨v,mem_inter.mpr ⟨i,G.sym (twinSub i hj)⟩⟩ p
    exact beside (G:=G) ⟨d,mem_inter.mpr ⟨k,G.sym hj⟩⟩ (apartBad h (badMem.mp p).1)
  have b := card_le_card t
  rw [card_union_of_disjoint x,u,show (G.N d).card=3 from g d] at b
  exact ⟨by omega,b⟩

lemma Full.nontrivial (g : G.Full 3) (s : Bool) (n : ¬9 ∣ G.count 1) :
    (G.badRows s).Nonempty := by
  by_contra hn
  let H := G.half s
  have eq : G.count 1 = H.card*3 := by
    have x := G.half_count s
    rw [G.edge_count] at x
    have u : ∀ a, G.deg a = 3 := g
    simp only [u,sum_const,nsmul_eq_mul] at x
    exact_mod_cast x.symm
  have y : Set.MapsTo G.N (H:Set α) (H.image G.N : Set (Finset α)) := fun a i => mem_image_of_mem _ i
  have l : H.card = ∑ _ ∈ H.image G.N, 3 := by
    rw [card_eq_sum_card_fiberwise y]
    refine sum_congr rfl fun J j => ?_
    obtain ⟨a,i,rfl⟩ := mem_image.mp j
    obtain ⟨v,h⟩ := card_pos.mp (show 0 < (G.N a).card by rw [show (G.N a).card = 3 from g a];decide)
    have f : H.filter (fun b => G.N b=G.N a) = G.N v := by
      ext b; rw [mem_filter]
      refine ⟨fun p => G.sym (by rwa [p.2]),fun p => ?_⟩
      have k := G.cross h;have r := G.cross (G.sym p)
      have x : G.side a = s := (mem_filter.mp i).2
      refine ⟨mem_filter.mpr ⟨mem_univ _,by grind [Bool]⟩,?_⟩
      by_contra ne
      exact hn ⟨a,badMem.mpr ⟨x,b,memApart.mpr ⟨⟨v,mem_inter.mpr ⟨h,G.sym p⟩⟩,ne⟩⟩⟩
    rw [f]; exact g v
  rw [sum_const,smul_eq_mul] at l
  exact n ⟨(H.image G.N).card,by rw [eq,l];ring⟩

lemma Full.apartCount (g : G.Full 3) (s : Bool) (n : ¬9 ∣ G.count 1) :
    12 ≤ ∑ a ∈ G.half s, (G.apartSet a).card := by
  have sub : G.badRows s ⊆ G.half s := filter_subset ..
  apply le_trans _ (sum_le_sum_of_subset sub)
  have b (a) (p : a ∈ G.badRows s) := g.badCount p
  by_cases twin : ∃ a ∈ G.badRows s, (G.twins a).card=2
  · obtain ⟨a,i,t⟩ := twin
    obtain ⟨c,e⟩ := (badMem.mp i).2
    have l := (g.twinFar t e i).2
    have sb : G.apartSet a ⊆ G.badRows s := fun _ q => apartBad q (badMem.mp i).1
    have r : (∑ x ∈ G.badRows s, (2 + if x ∈ G.apartSet a then 1 else 0)) ≤
        ∑ x ∈ G.badRows s, (G.apartSet x).card := by
      refine sum_le_sum fun x hx => ?_
      have y := b x hx
      split
      · rename_i h;have q := (g.twinFar t h i).1;omega
      omega
    have eq : ((G.badRows s).filter fun x => x ∈ G.apartSet a) = G.apartSet a := by
      ext x; simp only [mem_filter];exact and_iff_right_of_imp fun k => sb k
    rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,eq,sum_const,smul_eq_mul,mul_one] at r
    have y := b a i;omega
  obtain ⟨a,h⟩ := g.nontrivial s n
  have w := b a h
  have j : (∑ _ ∈ G.badRows s, 3) ≤ ∑ x ∈ G.badRows s, (G.apartSet x).card := by
    refine sum_le_sum fun x hx => ?_
    have q := b x hx
    have t : (G.twins x).card ≠ 2 := fun eq => twin ⟨x,hx,eq⟩
    omega
  rw [sum_const,smul_eq_mul] at j;omega

lemma missLower (G : Board α) {a b} (i : b ∈ G.N a) :
    (∑ c ∈ G.N b, (((G.N c \ G.N a).card):ℝ)) ≤ G.misses a b := by
  rw [misses,free,sdiff_singleton_eq_erase,←add_sum_erase _ _ (G.sym i)]
  simp only [sdiff_self,bot_eq_empty,card_empty,Nat.cast_zero,zero_add]
  refine sum_le_sum fun c j => ?_
  have sub : G.N c \ G.N a ⊆ G.free {b,a} c := by
    rw [trim i (mem_erase.mp j).2]
    exact sdiff_subset_sdiff (by exact le_rfl) (singleton_subset_iff.mpr i)
  apply le_trans (b:=∑ e ∈ G.N c \ G.N a, (1-G.shut a e))
  · have p (e) (h : e ∈ G.N c \ G.N a) : 1-G.shut a e = 1 := by
      have x : a ∉ G.N e := fun s => (mem_sdiff.mp h).2 (G.sym s)
      simp [shut,x]
    rw [sum_congr rfl p];simp
  refine sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => ?_)
  unfold shut;split <;> norm_num

lemma Full.pairGap (g : G.Full 3) (a : α) :
    2*((G.apartSet a).card:ℝ) ≤ ∑ b ∈ G.N a, G.misses a b := by
  apply le_trans _ (sum_le_sum fun b i => G.missLower i)
  have revN (b) : G.N b = univ.filter fun c => b ∈ G.N c := by
    ext c;simp only [mem_filter,mem_univ,true_and];exact ⟨@G.sym _ _,@G.sym _ _⟩
  have f (b) : (∑ c ∈ G.N b, ((G.N c \ G.N a).card:ℝ)) =
      ∑ c, if b ∈ G.N c then ((G.N c \ G.N a).card:ℝ) else 0 := by
    rw [←sum_filter,←revN b]
  simp_rw [f]
  rw [sum_comm, show 2*((G.apartSet a).card:ℝ) = ∑ _c ∈ G.apartSet a, (2:ℝ) by simp;ring]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (G.apartSet a))
    (fun c _ _ => sum_nonneg fun b _ => ite_nonneg (Nat.cast_nonneg _) le_rfl))
  refine sum_le_sum fun c h => ?_
  rw [←sum_filter,show ((G.N a).filter (fun b => b ∈ G.N c)) = G.N a ∩ G.N c by ext;simp only [mem_filter,mem_inter],
    sum_const,nsmul_eq_mul]
  obtain ⟨m,ne⟩ := memApart.mp h
  have r := card_pos.mpr m
  have w : 0 < (G.N c \ G.N a).card := by
    by_contra! x
    have u := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega : (G.N c \ G.N a).card=0))
    exact ne (eq_of_subset_of_card_le u (by change G.deg a ≤ G.deg c;rw [g,g]))
  have p := card_sdiff_add_card_inter (G.N c) (G.N a)
  rw [inter_comm,show (G.N c).card=3 from g c] at p
  rcases (show (G.N a ∩ G.N c).card = 1 ∨ (G.N a ∩ G.N c).card = 2 by omega) with i|i
  · rw [i,show (G.N c \ G.N a).card=2 by omega];norm_num
  rw [i,show (G.N c \ G.N a).card=1 by omega];norm_num

theorem Full.sixGap (g : G.Full 3) (n : ¬9 ∣ G.count 1) : 48 ≤ 8*G.size - G.loops := by
  have p : 24 ≤ ∑ a, (G.apartSet a).card := by
    have s := sum_fiberwise univ G.side fun a => (G.apartSet a).card
    rw [←s,Fintype.sum_bool]
    exact add_le_add (g.apartCount true n) (g.apartCount false n)
  have z : (24:ℝ) ≤ ∑ a, ((G.apartSet a).card:ℝ) := by exact_mod_cast p
  have r := sum_le_sum (s:=univ) fun a _ => g.pairGap a
  rw [←mul_sum] at r
  have x := g.missTotal
  norm_num at x; linarith
