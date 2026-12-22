module
public import Union

@[expose] public section
noncomputable section
open Finset PowerSeries Function
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 1400000
variable {α β : Type} [Fintype α] [Fintype β] (G : Board α)
def live := univ.filter fun a => 0 < G.deg a
@[simp] lemma live_iff (a) : a ∈ G.live ↔ 0 < G.deg a := by simp [live]
lemma smallLive : G.live.card ≤ 2*G.count 1 := by
  have s : (G.live.card:ℝ) ≤ ∑ v, (G.deg v:ℝ) := by
    calc
      _ = ∑ _v ∈ G.live, (1:ℝ) := by simp
      _ ≤ ∑ v ∈ G.live, (G.deg v:ℝ) := by
        refine sum_le_sum fun i hi => ?_
        exact_mod_cast (G.live_iff i).mp hi
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
  have h := G.edge_count
  unfold size at h
  exact_mod_cast (show (G.live.card:ℝ) ≤ 2*G.count 1 by linarith)
def label : Fin G.live.card ↪ α :=
  (G.live.equivFin.symm.toEmbedding).trans (Embedding.subtype _)
lemma labels : univ.map G.label = G.live := by
  ext a
  simp only [mem_map,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩;exact (G.live.equivFin.symm i).property
  intro ha
  exact ⟨G.live.equivFin ⟨a,ha⟩,by simp [label]⟩
def cut : Board (Fin G.live.card) where
  N i := univ.filter fun j => G.label j ∈ G.N (G.label i)
  side i := G.side (G.label i)
  sym := by simp only [mem_filter,mem_univ,true_and]; exact fun h => G.sym h
  cross := by simp only [mem_filter,mem_univ,true_and]; exact fun h => G.cross h
lemma labelN (i) : G.N (G.label i) = (G.cut.N i).map G.label := by
  ext a
  simp only [cut,mem_map,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    have v : a ∈ G.live := (G.live_iff a).mpr (card_pos.mpr ⟨_,G.sym h⟩)
    rw [← G.labels] at v
    obtain ⟨j,_,rfl⟩ := mem_map.mp v
    exact ⟨j,h,rfl⟩
  rintro ⟨j,h,rfl⟩; exact h
lemma cutDeg (i) : G.cut.deg i = G.deg (G.label i) := by rw [deg,deg,G.labelN,card_map]
lemma cutCount (k : ℕ) : G.cut.count k = G.count k := by
  have t : G.cut.press = G.press := by
    ext j
    rw [pressTo,pressTo,depthSum,depthSum,←sum_subset (s₁:=G.live) (subset_univ _)
      (f:=fun v => coeff (j+1) (G.F ∅ v))]
    · conv_rhs => rw [←G.labels,sum_map]
      exact sum_congr rfl fun v _ => (G.cut.transport G G.label G.labelN (j+1) ∅ v (notMem_empty _)).symm
    intro a _ q
    have h : G.N a = ∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos fun l => q ((G.live_iff a).mpr l))
    rw [G.fstep (notMem_empty a)]
    simp [A,free,h,coeff_one]
  have e : G.cut.Z ∅ = G.Z ∅ := by rw [←endpoint,←endpoint,halfP,halfP,t]
  have u := congrArg (coeff k) e
  simp only [Z,coeff_mk,m] at u
  unfold count
  exact_mod_cast mul_left_cancel₀ (show (-1:ℝ)^k ≠ 0 by simp) u
lemma cutUnder (u : G.Under 3) : G.cut.Under 3 := by
  obtain ⟨x,a,b⟩ := u
  have v := (G.live_iff x).mpr a
  rw [←G.labels] at v
  obtain ⟨i,_,rfl⟩ := mem_map.mp v
  exact ⟨i,by rwa [cutDeg],by rwa [cutDeg]⟩

/-- A code consists of a colour class and a set of arcs. Decode by
symmetrizing and discarding arcs within either colour class. -/
abbrev Code (m : ℕ) := Finset (Fin m) × Finset (Fin m × Fin m)
def decode {m} (u : Code m) : Board (Fin m) where
  side i := decide (i ∈ u.1)
  N i := univ.filter fun j => decide (i ∈ u.1) ≠ decide (j ∈ u.1) ∧ ((i,j) ∈ u.2 ∨ (j,i) ∈ u.2)
  sym := by
    intro a b; simp only [mem_filter,mem_univ,true_and]
    exact fun h => ⟨Ne.symm h.1,h.2.symm⟩
  cross := by
    intro a b; simp only [mem_filter,mem_univ,true_and];exact And.left
def encode {m} (H : Board (Fin m)) : Code m :=
  (univ.filter (fun i => H.side i),univ.filter (fun ij => ij.2 ∈ H.N ij.1))
lemma roundtrip {m} (H : Board (Fin m)) : decode (encode H) = H := by
  have s (i) : decide (i ∈ (encode H).1) = H.side i := by simp [encode]
  have t : (decode (encode H)).N = H.N := by
    ext i j
    simp only [decode,mem_filter,mem_univ,true_and,s]
    simp only [encode,mem_filter,mem_univ,true_and]
    exact ⟨fun h => h.2.elim id (fun v => H.sym v),fun h => ⟨H.cross h,Or.inl h⟩⟩
  have y : (decode (encode H)).side = H.side := funext s
  generalize decode (encode H) = K at *
  cases K;cases H;simp_all
def finiteCase (k n : ℕ) : Prop := ∃ a b : Fin (2*n+1), ∃ u : Code a.val, ∃ v : Code b.val,
  (decode u).Cap 3 ∧ (decode u).Under 3 ∧ (decode v).Full 3 ∧
  (decode u).count 1 = n ∧ (decode v).count 1 = n ∧ (decode u).count k ≤ (decode v).count k

theorem finitary (k n : ℕ) : Fails 3 k n ↔ finiteCase k n := by
  constructor
  · rintro ⟨α,β,i,j,G,R,g,u,r,x,y,c⟩
    rw [G.edge_count] at x;rw [R.edge_count] at y
    have a : G.count 1 = n := by exact_mod_cast x
    have b : R.count 1 = n := by exact_mod_cast y
    have p := G.smallLive
    have q := R.smallLive
    refine ⟨⟨_,Nat.lt_succ_of_le (a ▸ p : G.live.card ≤ 2*n)⟩,
      ⟨_,Nat.lt_succ_of_le (b ▸ q : R.live.card ≤ 2*n)⟩,encode G.cut,encode R.cut,?_⟩
    simp only [roundtrip,cutCount]
    exact ⟨fun v => by rw [cutDeg]; apply g,G.cutUnder u,fun v => by rw [cutDeg]; apply r,a,b,c⟩
  rintro ⟨a,b,u,v,g,t,r,x,y,c⟩
  exact ⟨_,_,_,_,decode u,decode v,g,t,r,by rw [edge_count,x],by rw [edge_count,y],c⟩

def ceiling3 (k : ℕ) := (k-2)*(k-3)/2 + 96*(k-2)
def finiteValue (k : ℕ) :=
  ((range (ceiling3 k + 1)).filter fun n => finiteCase k n).sup id

theorem exactFinite (k : ℕ) (hk : 2 ≤ k) : lastFailure 3 k = finiteValue k := by
  have v (n : ℕ) (h : Fails 3 k n) : n ≤ ceiling3 k := by
    rcases h with ⟨α,β,i,j,G,R,g,u,r,x,y,c⟩
    rw [G.edge_count] at x;rw [R.edge_count] at y
    have a : G.count 1 = n := by exact_mod_cast x
    have b : R.count 1 = n := by exact_mod_cast y
    by_contra! t
    apply not_lt_of_ge c
    apply all_k (by decide : 2 ≤ 3) hk g r (a.trans b.symm) u
    rw [a]
    unfold ceiling3 at t
    have z : (k-2)*(k-3)+192*(k-2) < 2*n := by omega
    have w : ((k:ℝ)-2)*(k-3)+192*(k-2) < 2*n := by
      by_cases i : 3 ≤ k
      · have y : ((↑(k-2:ℕ)):ℝ)*(↑(k-3:ℕ))+192*(↑(k-2:ℕ)) < 2*n := by exact_mod_cast z
        simpa [Nat.cast_sub hk,Nat.cast_sub i] using y
      have i : k=2 := by omega
      subst k;norm_num;omega
    norm_num;linarith
  have b : BddAbove (casesAt 3 k) := by
    refine ⟨ceiling3 k,fun a h => ?_⟩
    rcases h with rfl|h
    · exact Nat.zero_le _
    exact v _ h
  apply le_antisymm
  · have h := Nat.sSup_mem (s:=casesAt 3 k) ⟨0,Or.inl rfl⟩ b
    change lastFailure 3 k = 0 ∨ Fails 3 k (lastFailure 3 k) at h
    rcases h with h|h
    · rw [h];exact Nat.zero_le _
    exact le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (v _ h)),(finitary _ _).mp h⟩)
  refine Finset.sup_le fun n hn => ?_
  exact le_csSup b (Or.inr ((finitary _ _).mpr (mem_filter.mp hn).2))

section Initial
variable {G} {R : Board β} {d : ℕ}
lemma capShort (cap : G.Cap d) (v : α) :
    coeff 1 (G.short d v) ≤
    (3*d+G.deg v-3 : ℝ)*G.tax d v + ∑ w ∈ G.N v,
      ((4*d+G.deg w-3 : ℝ)*G.lag d w + G.nbrLag d w) := by
  have a : constantCoeff (G.A ∅ v) = (G.deg v:ℝ) := by simp [A,free,deg]
  have b : coeff 1 (G.A ∅ v) = ∑ w ∈ G.N v, ((G.deg w:ℝ)-1) := by
    rw [A,map_sum,free,sdiff_empty]
    exact sum_congr rfl fun w hw => (F1 (single_link hw).1).trans (G.free1 hw)
  have c : (∑ w ∈ G.N v, G.miss d {v} w) = G.nbrLag d v :=
    sum_congr rfl fun _ h => G.byOne d h
  rw [short,mul1,mul1 _ (G.F _ _),F1 (notMem_empty _),map_add (coeff 1),coeff_C_mul,
    mul1 _ (G.A ∅ v),b,map_sum (coeff 1),sum_congr rfl (fun _ hw => G.firstEdge d hw)]
  simp only [map_mul,map_add,map_sum,constantCoeff_C,bc,fc,qc,B1,Q1,a,dc,c,free,sdiff_empty]
  have x : G.lag d v * (∑ w ∈ G.N v, ((G.deg w:ℝ)-1)) ≤ G.tax d v * (d-1:ℝ) := by
    rw [tax,deg,mul_comm ((G.N v).card:ℝ),mul_assoc,←nsmul_eq_mul,←sum_const]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun w _ =>
      sub_le_sub_right (by exact_mod_cast cap w) _) (cap.lag_nonneg v)
  have y : (G.deg v:ℝ)*G.nbrLag d v ≤ d*G.nbrLag d v :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast cap v)
      (sum_nonneg fun i _ => cap.lag_nonneg i)
  have q : (∑ w ∈ G.N v, ((4*d+G.deg w-3 : ℝ)*G.lag d w + G.nbrLag d w)) =
      (∑ w ∈ G.N v, ((2*((d:ℝ)-1)+(G.deg w-1:ℝ))*G.lag d w + (G.nbrLag d w-G.lag d v))) +
        (2*d:ℝ)*G.nbrLag d v + G.tax d v := by
    unfold nbrLag tax
    rw [mul_sum,←sum_add_distrib,deg,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
    exact sum_congr rfl fun w _ => by ring
  rw [q]
  unfold tax deg at *
  linarith only [x,y]

lemma capFirst (g : G.Cap 3) : coeff 1 (G.loss 3) ≤ 24*G.V 3 := by
  rw [loss,map_sum]
  refine (sum_le_sum fun v _ => capShort g v).trans ?_
  rw [sum_add_distrib,G.flip (fun _ w => ((4*↑(3:ℕ)+G.deg w-3 : ℝ)*G.lag 3 w + G.nbrLag 3 w)),←sum_add_distrib]
  have y : ∑ v, G.nbrLag 3 v = G.V 3 := by
    unfold nbrLag
    rw [G.flip (fun _ w => G.lag 3 w)]
    simp [sum_const,nsmul_eq_mul,V,deg]
  calc
    _ ≤ ∑ v, (21*G.tax 3 v + 3*G.nbrLag 3 v) := by
      apply sum_le_sum
      intro v _
      have a : (G.deg v:ℝ) ≤ 3 := by exact_mod_cast g v
      have b := mul_le_mul_of_nonneg_right a
        (show 0 ≤ G.tax 3 v from mul_nonneg (Nat.cast_nonneg _) (g.lag_nonneg v))
      have c := mul_le_mul_of_nonneg_right a
        (show 0 ≤ G.nbrLag 3 v from sum_nonneg fun i _ => g.lag_nonneg i)
      simp only [sum_const,nsmul_eq_mul,Nat.cast_ofNat]
      unfold tax deg at *
      linarith only [b,c]
    _ = _ := by rw [sum_add_distrib,←mul_sum,←mul_sum,y];unfold V tax;ring

lemma startThree (g : G.Cap 3) (r : R.Full 3) (e : G.size = R.size) (u : G.Under 3) :
    R.count 3 < G.count 3 := by
  have h : 9 ≤ G.size := by
    rw [e]
    have ex : Nonempty β := by
      by_contra! i
      have j : R.size=0 := by simp [size]
      obtain ⟨a,h,_⟩ := u
      have w : (G.deg a:ℝ) ≤ ∑ b, (G.deg b:ℝ) :=
        single_le_sum (f:=fun v => (G.deg v:ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ a)
      unfold size at e j
      linarith [show 0 < (G.deg a:ℝ) by exact_mod_cast h]
    obtain ⟨a⟩ := ex
    have sub : R.N a ⊆ R.half (!R.side a) := by
      intro w hw
      have z := R.cross hw
      simp [half]
      cases h : R.side a <;> cases i : R.side w <;> simp_all
    have q : 3 ≤ (R.half (!R.side a)).card := (r a).symm.le.trans (card_le_card sub)
    rw [←R.half_count (!R.side a)]
    simp only [show ∀ v, R.deg v=3 from r,sum_const,nsmul_eq_mul,Nat.cast_ofNat]
    linarith [show (3:ℝ) ≤ (R.half (!R.side a)).card by exact_mod_cast q]
  obtain ⟨p,t,f⟩ := interpolate g r e 1
  have l : ac p 1=G.size := by
    unfold ac
    rw [advance p 0]
    simp [t.1]
  rw [sum_range_succ,sum_range_one,(setup (by decide : 2 ≤ 3) g r e).first,l] at f
  have w : term 1 (G.loss 3) (R.loss 3) p 1 = -coeff 1 (G.loss 3)/3 := by
    rw [term,r.first,Nat.sub_self,ac0];norm_num
  rw [w] at f
  have v := gap r g e u
  norm_num at v
  have a : R.m ∅ 3 < G.m ∅ 3 := by
    linarith [capFirst g,mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ G.V 3)]
  unfold m at a;unfold count;exact_mod_cast a

theorem initialValues (k : ℕ) (h : k=2 ∨ k=3) : lastFailure 3 k = 0 := by
  have u : casesAt 3 k = {0} := by
    ext n
    refine ⟨?_,fun t => Or.inl t⟩
    rintro (f|⟨α,β,i,j,G,R,g,b,r,x,y,c⟩)
    · exact f
    exfalso
    apply not_lt_of_ge c
    rcases h with rfl|rfl
    · exact two_strict (by decide : 2 ≤ 3) g r (x.trans y.symm) b
    exact startThree g r (x.trans y.symm) b
  simp [lastFailure,u]
end Initial
