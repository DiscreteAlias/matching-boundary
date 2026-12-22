module
public import TreeVals
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}

def Fine (G : Board α) (d : ℕ) (s : Finset α) (v : α) (t : ℕ) : Prop :=
  G.miss d s v = 0 ∧ ∀ w ∈ G.free s v, ∀ i < t, G.Fine d (insert v s) w i
termination_by t

lemma fine_zero {v s t} (e : G.Fine d s v t) (j) (h : j ≤ t) :
    coeff j (G.D d s v) = 0 := by
  induction j using Nat.strong_induction_on generalizing v s t with
  | ind j ih =>
    rw [Fine] at e
    rw [step2,e.1,map_zero,zero_mul,zero_add,mul_left_comm]
    cases j with
    | zero => simp
    | succ j =>
      rw [coeff_succ_X_mul,Boundary.conv]
      refine sum_eq_zero fun i hi => ?_
      rw [map_sum,sum_eq_zero,mul_zero]
      exact fun w hw => ih (j-i) (by omega) (e.2 w hw (j-i) (by omega)) le_rfl

lemma fine_of_small (hd : 2 ≤ d) (g : G.Cap d) {s v t} (l : G.linked s v)
    (h : ∀ j ≤ t, coeff j (G.D d s v) < 1) : G.Fine d s v t := by
  induction t using Nat.strong_induction_on generalizing s v with
  | ind t ih =>
    rw [Fine]
    constructor
    · have m := h 0 (Nat.zero_le _)
      have b := g.miss_nn l
      rw [coeff_zero_eq_constantCoeff_apply,dc] at m
      unfold miss at b m ⊢
      have v1 : d < (G.free s v).card + 2 := by
        exact_mod_cast (show (d:ℝ) < (G.free s v).card + 2 by linarith)
      have v2 : (G.free s v).card+1 ≤ d := by
        exact_mod_cast (show ((G.free s v).card:ℝ)+1 ≤ d by linarith)
      have v3 : ((G.free s v).card:ℝ)+1 = d := by
        exact_mod_cast (show (G.free s v).card+1=d by omega)
      linarith
    intro w hw i hi
    apply ih i hi (next_link hw)
    intro j hj
    exact lt_of_le_of_lt (single_le_sum (f:=fun y => coeff j (G.D d (insert v s) y))
      (fun _ k => (g.Dpos hd (next_link k)).nn _) hw)
      ((descend hd g l j).trans_lt (h (j+1) (by omega)))

lemma Cap.sp (g : G.Cap d) (hd : 2 ≤ d) (a : α) :
    Pos (G.short d a) ∧ ((C (G.lag d a)*(B d*G.A ∅ a)) + ∑ b ∈ G.N a, G.D d {a} b)
      ≪ₚ G.short d a := by
  have h := ((posC (g.lag_nonneg a)).mulP ((bp hd).mulP
    (show Pos (G.A ∅ a) from Dom.sumP fun _ _ => (g.bounds _ _).1))).addP
    (Dom.sumP (s:=G.N a) fun _ k => g.Dpos hd (single_link k))
  rw [short]
  have w := unit_scale ((qp hd).mulP (g.bounds ∅ a).1) (by simp) h
  exact ⟨h.trans w,w⟩

lemma Cap.toFine (g : G.Cap d) (hd : 2 ≤ d) {a : α}
    (u : ev 4 1 (G.short d a) < 1) :
    (G.deg a = d ∨ G.deg a = 0) ∧ ∀ b ∈ G.N a, G.Fine d {a} b 4 := by
  have bnd (j : ℕ) (hj : j ≤ 4) :
      G.lag d a * coeff j (B d * G.A ∅ a) +
      ∑ b ∈ G.N a, coeff j (G.D d {a} b) < 1 := by
    have f := (g.sp hd a).2 j
    rw [map_add,map_sum,coeff_C_mul] at f
    apply f.trans_lt
    apply lt_of_le_of_lt _ u
    simp only [ev,one_pow,mul_one]
    exact single_le_sum (fun i _ => (g.sp hd a).1.nn i) (mem_range.mpr (by omega))
  constructor
  · have t := bnd 0 (by decide)
    have w := sum_nonneg (s:=G.N a) (f:=fun b => coeff 0 (G.D d {a} b))
      (fun _ i => (g.Dpos hd (single_link i)).nn 0)
    have p : G.lag d a * (G.deg a:ℝ) < 1 := by
      have q := (le_add_of_nonneg_right w).trans_lt t
      simpa [A,free,deg] using q
    by_contra! z
    have : (1:ℝ) ≤ G.deg a := by exact_mod_cast (show 1 ≤ G.deg a by omega)
    have y : (G.deg a:ℝ)+1 ≤ d := by exact_mod_cast (show G.deg a + 1 ≤ d by have := g a;omega)
    exact (not_lt_of_ge (one_le_mul_of_one_le_of_one_le (by unfold lag;linarith) this)) p
  intro b i
  apply fine_of_small hd g (single_link i)
  intro j hj
  have p : Pos (G.A ∅ a) := Dom.sumP fun _ _ => (g.bounds _ _).1
  exact (single_le_sum (f:=fun y => coeff j (G.D d {a} y))
    (fun _ k => (g.Dpos hd (single_link k)).nn _) i).trans_lt
      ((le_add_of_nonneg_left (mul_nonneg (g.lag_nonneg a)
        (((bp hd).mulP p).nn _))).trans_lt (bnd j hj))

lemma vanishes {a : α} (t : ℕ) (z : G.deg a = d ∨ G.deg a = 0)
    (u : ∀ b ∈ G.N a, G.Fine d {a} b t) :
    coeff t (G.short d a) = 0 := by
  rcases z with h|h
  · rw [short,lag,h,sub_self,map_zero,zero_mul,zero_add,Boundary.conv]
    refine sum_eq_zero fun i hi => ?_
    rw [map_sum,sum_eq_zero,mul_zero]
    exact fun b k => fine_zero (u _ k) _ (by omega)
  have em : G.N a = ∅ := card_eq_zero.mp h
  simp [short,A,free,em]

lemma Cap.sharp7 (g : G.Cap d) (hd : 2 ≤ d) (a : α)
    (e : ev 4 1 (G.short d a)<1)
    (v : ∀ b ∈ G.N a, ev 4 1 (G.short d b)<1) : coeff 5 (G.short d a) = 0 := by
  obtain ⟨z,h⟩ := g.toFine hd e
  apply vanishes 5 z
  intro b i
  have p := h b i
  have t := (g.toFine hd (v b i)).2
  rw [Fine] at p ⊢
  refine ⟨p.1,fun c j s hs => ?_⟩
  have q := p.2 c j 3 (by decide)
  have l := t c (mem_sdiff.mp j).1
  rw [Fine] at q l ⊢
  refine ⟨q.1,fun e k r hr => ?_⟩
  have u := q.2 e k 2 (by decide)
  have ke : e ∈ G.free {b} c := mem_sdiff.mpr ⟨(mem_sdiff.mp k).1,
    fun h => (mem_sdiff.mp k).2 (by simpa using (Or.inl (mem_singleton.mp h) : e=b ∨ e=a))⟩
  have m := l.2 e ke 3 (by decide)
  rw [Fine] at u m ⊢
  refine ⟨u.1,fun f n t ht => ?_⟩
  have y := u.2 f n 1 (by decide)
  have nf : f ∈ G.free {c,b} e := mem_sdiff.mpr ⟨(mem_sdiff.mp n).1,by
    simp only [mem_insert,mem_singleton];have z := (mem_sdiff.mp n).2
    simp only [mem_insert,mem_singleton] at z;tauto⟩
  have o := m.2 f nf 2 (by decide)
  rw [Fine] at y o ⊢
  refine ⟨y.1,fun g w i' hi => ?_⟩
  have h := y.2 g w 0 (by decide)
  have wg : g ∈ G.free {e,c,b} f := mem_sdiff.mpr ⟨(mem_sdiff.mp w).1,by
    simp only [mem_insert,mem_singleton];have z := (mem_sdiff.mp w).2
    simp only [mem_insert,mem_singleton] at z;tauto⟩
  have b' := o.2 g wg 1 (by decide)
  rw [Fine] at h b' ⊢
  refine ⟨h.1,fun z p j' hj => ?_⟩
  have pz : z ∈ G.free {f,e,c,b} g := mem_sdiff.mpr ⟨(mem_sdiff.mp p).1,by
    simp only [mem_insert,mem_singleton];have z := (mem_sdiff.mp p).2
    simp only [mem_insert,mem_singleton] at z;tauto⟩
  have last := b'.2 z pz 0 (by decide)
  have same {a b c : α} (i : b ∈ G.N a) (j : c ∈ G.N b) : G.side a = G.side c := by
    have r := G.cross i
    have t := G.cross j
    revert r t;cases G.side a <;> cases G.side b <;> cases G.side c <;> decide
  have col := ((same i (mem_sdiff.mp j).1).trans
    (same (mem_sdiff.mp k).1 (mem_sdiff.mp n).1)).trans
    (same (mem_sdiff.mp w).1 (mem_sdiff.mp p).1)
  have out : a ∉ G.N z := fun h => G.cross h col.symm
  rw [Fine] at last ⊢
  have eq : G.free {g,f,e,c,b,a} z = G.free {g,f,e,c,b} z := by ext; simp [free];grind
  exact ⟨by rw [miss,eq];exact last.1,fun _ _ _ k => by omega⟩

