module
public import Flow

@[expose] public section
noncomputable section
open Finset PowerSeries
open scoped Classical
namespace Boundary
def E (d : ℕ) := U d ^ 3 * J d
def L (d : ℕ) := U d ^ 3 * J d ^ 2
def T (d : ℕ) := X * (C ((d:ℝ)-1) * U d ^ 2)
def H (d : ℕ) := U d ^ 5 * J d
def Y (d : ℕ) := U d ^ 9 * J d ^ 2
lemma ep (d : ℕ) : Pos (E d) := ((udp d).powP _).mulP (jp d)
lemma lp (d : ℕ) : Pos (L d) := ((udp d).powP _).mulP ((jp d).powP _)
lemma hp (d : ℕ) : Pos (H d) := ((udp d).powP _).mulP (jp d)
lemma yp (d : ℕ) : Pos (Y d) := ((udp d).powP _).mulP ((jp d).powP _)
variable {d : ℕ}
lemma tp (hd : 2 ≤ d) : Pos (T d) := by
  have i : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact posX.mulP ((posC (by linarith)).mulP ((udp d).powP _))
lemma leq (d : ℕ) (a : ℝ) :
    C (a+1) * U d^3 + X * W d * (L d + C (a+1) * E d) = L d + C a * E d := by
  unfold L E
  simp only [map_add,map_one]
  linear_combination -(U d^3 * (J d + C a + 1)) * jstep d

namespace Board
variable {α : Type} [Fintype α] {G : Board α}
lemma Cap.transfer (cap : G.Cap d) (hd : 2 ≤ d) {s v} (h : G.linked s v)
    {b : ℝ} (hb : G.miss d s v ≤ G.lag d v + b)
    {r : S} (hr : Pos r) (ht : ∀ w ∈ G.free s v,
        G.D d (insert v s) w ≪ₚ G.K d w + r) :
    G.D d s v ≪ₚ G.K d v + (C b * U d ^ 3 + T d * r) := by
  have i := cap.miss_nn h
  have k : (∑ w ∈ G.free s v, G.K d w) ≪ₚ ∑ w ∈ G.N v, G.K d w := by
    intro n; simp only [map_sum]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun w _ _ => (cap.Kpos w).nn n
  have j := Dom.summ ht
  rw [sum_add_distrib,copies] at j
  have j' := j.trans (k.add ((const_le (show ((G.free s v).card : ℝ) ≤ ↑d - 1 by
    unfold miss at i; linarith)).scaleR hr))
  rw [G.step2,G.K_eq d v]
  have p := cap.bounds s v
  have f := (bu hd).mul p.2 (bp hd) p.1
  have a := (const_le hb).mul (bu hd) (posC i) (bp hd)
  apply (f.mul (a.add (j'.scale posX)) ((bp hd).mulP p.1)
    (((posC i).mulP (bp hd)).addP (posX.mulP (Dom.sumP fun _ hw => cap.Dpos hd (next_link hw))))).trans
  unfold T
  rw [map_add]; convert Dom.refl _ using 1; ring

omit [Fintype α] in
lemma free_eq (G : Board α) (s : Finset α) (v : α) :
    (G.free s v).card + (G.N v ∩ s).card = G.deg v := card_sdiff_add_card_inter _ _
omit [Fintype α] in
lemma miss_eq (G : Board α) (d : ℕ) (s : Finset α) (v : α) :
    G.miss d s v = G.lag d v + ((G.N v ∩ s).card:ℝ) - 1 := by
  have e : ((G.free s v).card:ℝ) + (G.N v ∩ s).card = G.deg v := by exact_mod_cast G.free_eq s v
  unfold miss lag; linarith
omit [Fintype α] in
lemma sing {a b} (h : b ∈ G.N a) : G.N b ∩ {a} = {a} := by
  ext; simp [G.sym h]
omit [Fintype α] in
lemma apart {a b c} (h : b ∈ G.N a) (i : c ∈ G.N b) : a ∉ G.N c := by
  intro j
  have x := G.cross h
  have y := G.cross i
  have z := G.cross j
  cases h₁ : G.side a <;> cases h₂ : G.side b <;> cases h₃ : G.side c <;> simp_all
omit [Fintype α] in
lemma two {a b c} (h : b ∈ G.N a) (i : c ∈ G.N b) : G.N c ∩ {b,a} = {b} := by
  have x := G.sym i
  have y := apart h i
  ext; simp; grind

lemma Cap.long (cap : G.Cap d) (hd : 2 ≤ d) {s v} (h : G.linked s v)
    (e : ∃ u ∈ s, u ∉ G.N v) (len : 3 ≤ s.card) :
    G.D d s v ≪ₚ G.K d v + (L d + C ((s.card:ℝ)-3)*E d) := by
  have l : (3:ℝ) ≤ s.card := by exact_mod_cast len
  have p : Pos (L d + C ((s.card:ℝ)-3+1)*E d) :=
    (lp d).addP ((posC (by linarith)).mulP (ep d))
  have b : G.miss d s v ≤ G.lag d v + ((s.card:ℝ)-3+1) := by
    obtain ⟨u,hu,nu⟩ := e
    have t : (G.N v ∩ s).card < s.card :=
      card_lt_card ⟨inter_subset_right, fun f => nu (mem_inter.mp (f hu)).1⟩
    have t' : ((G.N v ∩ s).card:ℝ) + 1 ≤ s.card := by exact_mod_cast t
    rw [miss_eq]; linarith
  apply (cap.transfer hd h b p ?_).trans
  · apply (Dom.refl _).add
    rw [← leq d ((s.card:ℝ)-3)]
    apply (Dom.refl _).add
    refine Dom.scaleR ?_ p
    unfold T W
    rw [pow_two]
    exact ((const_le (by linarith)).scaleR ((udp d).mulP (udp d))).scale posX
  intro w hw
  obtain ⟨u,hu,i⟩ := h.2
  have a := card_insert_of_notMem h.1
  have j := cap.long hd (next_link hw)
    ⟨u,mem_insert_of_mem hu,apart (G.sym i) (mem_sdiff.mp hw).1⟩ (by omega)
  rw [a,Nat.cast_add,Nat.cast_one,show (s.card:ℝ)+1-3 = s.card-3+1 by ring] at j
  exact j
termination_by Fintype.card α - s.card
decreasing_by
  have x := card_le_univ (insert v s)
  rw [card_insert_of_notMem h.1] at x ⊢
  omega

def Sparse (G : Board α) := ∀ ⦃a b c e⦄, b ∈ G.N a → c ∈ G.N b → c ≠ a →
  e ∈ G.N c → e ≠ b → e ∉ G.N a
def Dense (G : Board α) := ∀ ⦃a b c e⦄, b ∈ G.N a → c ∈ G.N b → c ≠ a →
  e ∈ G.N c → e ≠ b → e ∈ G.N a

lemma Cap.carry (cap : G.Cap d) (hd : 2 ≤ d) {s v} (h : G.linked s v)
    (b : (G.N v ∩ s).card = 1) {r : S} (hr : Pos r)
    (ht : ∀ w ∈ G.free s v, G.D d (insert v s) w ≪ₚ G.K d w + r) :
    G.D d s v ≪ₚ G.K d v + T d * r := by
  simpa using cap.transfer hd h (b:=0) (by rw [miss_eq,b]; simp) hr ht

lemma Cap.beginning (cap : G.Cap d) (hd : 2 ≤ d) {r : S} (hr : Pos r)
    (ht : ∀ a b, b ∈ G.N a → ∀ c ∈ G.free {a} b,
       ∀ e ∈ G.free {b,a} c, G.D d {c,b,a} e ≪ₚ G.K d e + r) :
    G.loss d ≪ₚ C (2*G.V d)*H d + C (2*G.size*((d:ℝ)-1)^2)*(X^2*(U d^6*r)) := by
  apply (cap.total hd (T d * (T d * r)) ?_).trans
  · unfold T H; simp only [map_mul,map_pow]; convert Dom.refl _ using 1; ring
  intro a b i
  apply cap.carry hd (single_link i) (by rw [sing i,card_singleton]) ((tp hd).mulP hr)
  intro c j
  exact cap.carry hd (next_link j) (by rw [two i (mem_sdiff.mp j).1,card_singleton]) hr (ht a b i c j)

omit [Fintype α] in
lemma three {a b c} (i : b ∈ G.N a) (j : c ∈ G.free {a} b) : (insert c {b,a} : Finset α).card = 3 := by
  have x := (next_link j).1
  rw [card_insert_of_notMem x,card_insert_of_notMem (single_link i).1,card_singleton]

theorem Cap.envelope (cap : G.Cap d) (hd : 2 ≤ d) :
    G.loss d ≪ₚ C (2*G.V d)*H d + C (2*G.size*((d:ℝ)-1)^2)*(X^2*Y d) := by
  have g : Y d = U d^6 * L d := by unfold Y L; ring
  rw [g]
  apply cap.beginning hd (lp d)
  intro a b i c j e f
  have l := three i j
  have t := cap.long hd (next_link f)
    ⟨b,by simp,apart (mem_sdiff.mp j).1 (mem_sdiff.mp f).1⟩ l.ge
  rw [l] at t; norm_num at t; exact t

lemma Cap.openBound (cap : G.Cap d) (hd : 2 ≤ d) (o : G.Sparse) :
    coeff 2 (G.loss d) ≤ 2*G.V d * coeff 2 (H d) := by
  have j := cap.beginning hd ((tp hd).mulP ((lp d).addP ((posC (show (0:ℝ) ≤ 1 by norm_num)).mulP (ep d))))
  have p : G.loss d ≪ₚ _ := j (by
    intro a b i c k e u
    have w := mem_sdiff.mp k
    have y := mem_sdiff.mp u
    have n : a ∉ G.N e := fun t => o i w.1 (by simpa using w.2) y.1
      (by intro r; exact y.2 (by simp [r])) (G.sym t)
    have r := apart w.1 y.1
    have z := G.sym y.1
    have eq : G.N e ∩ {c,b,a} = {c} := by ext; simp; grind
    apply cap.carry hd (next_link u) (by rw [eq,card_singleton]) ((lp d).addP ((posC (show (0:ℝ) ≤ 1 by norm_num)).mulP (ep d)))
    intro v hv
    have l := three i k
    have f := card_insert_of_notMem (next_link u).1
    have h := cap.long hd (next_link hv)
      ⟨c,by simp,apart y.1 (mem_sdiff.mp hv).1⟩ (by omega)
    rw [f,l] at h; norm_num at h
    simpa using h)
  have t := p 2
  rw [map_add,coeff_C_mul,coeff_C_mul,pow_two (X:S),mul_assoc (X:S),coeff_succ_X_mul,coeff_succ_X_mul] at t
  simpa [T] using t

@[simp] lemma dc (G : Board α) (d : ℕ) (s : Finset α) (v : α) :
    constantCoeff (G.D d s v) = G.miss d s v := by rw [step2]; simp

lemma loss0 (G : Board α) (d : ℕ) : constantCoeff (G.loss d) = 2*G.V d := by
  have a : ∀ v, constantCoeff (G.A ∅ v) = (G.deg v:ℝ) := by simp [A,free,deg]
  have l : ∀ v, ∑ w ∈ G.N v, G.miss d {v} w = ∑ w ∈ G.N v, G.lag d w := by
    intro v; exact sum_congr rfl fun w h => by rw [miss_eq,sing h]; simp
  simp only [loss,short,map_sum,map_mul,map_add,a,dc,l,qc,fc,bc,one_mul,constantCoeff_C,
    sum_add_distrib,G.flip (fun _ w => G.lag d w)]
  simp [V,deg,mul_comm]; ring

lemma unit_scale {a f : S} (ha : Pos a) (z : constantCoeff a = 1) (hf : Pos f) :
    f ≪ₚ a * f := by
  have t : (1:S) ≪ₚ a := by
    intro j; cases j with
    | zero => simp [z]
    | succ j => simpa [coeff_one] using ha.nn (j+1)
  simpa using t.scaleR hf

lemma descend (hd : 2 ≤ d) (cap : G.Cap d) {s v} (h : G.linked s v) (j : ℕ) :
    (∑ w ∈ G.free s v, coeff j (G.D d (insert v s) w)) ≤ coeff (j+1) (G.D d s v) := by
  have a := (posC (cap.miss_nn h)).mulP (bp hd)
  have b := posX.mulP (Dom.sumP (s:=G.free s v) fun w hw => cap.Dpos hd (next_link hw))
  have t := unit_scale ((bp hd).mulP (cap.bounds s v).1) (by simp) (a.addP b)
  rw [G.step2 d s v]
  have l := t (j+1)
  rw [map_add,coeff_succ_X_mul,map_sum] at l
  exact le_trans (le_add_of_nonneg_left (a.nn _)) l

omit [Fintype α] in
lemma Full.free_one (r : G.Full d) {s v} (u : (G.N v ∩ s).card = 1) :
    ((G.free s v).card:ℝ) = (d:ℝ)-1 := by
  have g := G.free_eq s v
  rw [u,r] at g
  have x : ((G.free s v).card:ℝ)+1 = d := by exact_mod_cast g
  linarith

set_option maxHeartbeats 850000 in
theorem Full.closedBound (r : G.Full d) (hd : 2 ≤ d) (cl : G.Dense) :
    2*G.size*((d:ℝ)-1)^2 ≤ coeff 2 (G.loss d) := by
  have e : ∀ a, ∀ b ∈ G.N a, ((d:ℝ)-1)^2 ≤ coeff 2 (G.D d {a} b) := by
    intro a b i
    apply le_trans _ (descend hd r.cap (single_link i) 1)
    have q := r.free_one (show (G.N b ∩ {a}).card = 1 by rw [sing i,card_singleton])
    have x : ((d:ℝ)-1)^2 = ∑ _ ∈ G.free {a} b, ((d:ℝ)-1) := by simp [q,pow_two];ring
    rw [x]
    refine sum_le_sum fun c k => le_trans ?_ (descend hd r.cap (next_link k) 0)
    have w := mem_sdiff.mp k
    have u := r.free_one (show (G.N c ∩ {b,a}).card = 1 by rw [two i w.1,card_singleton])
    have y : (d:ℝ)-1 = ∑ _ ∈ G.free {b,a} c, (1:ℝ) := by simp [u]
    rw [y]
    refine sum_le_sum fun f p => ?_
    have z := mem_sdiff.mp p
    have o := G.sym (cl i w.1 (by simpa using w.2) z.1 (fun t => z.2 (by simp [t])))
    have sub : ({c,a}:Finset α) ⊆ G.N f ∩ {c,b,a} :=
      subset_inter (insert_subset (G.sym z.1) (singleton_subset_iff.mpr o)) (by simp)
    have t := card_le_card sub
    rw [card_insert_of_notMem w.2,card_singleton] at t
    have l : (2:ℝ) ≤ (G.N f ∩ {c,b,a}).card := by exact_mod_cast t
    simp only [coeff_zero_eq_constantCoeff_apply,dc,miss_eq,lag,r f]; linarith
  rw [size,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sum_mul,loss,map_sum]
  refine sum_le_sum fun a _ => ?_
  let f := ∑ b ∈ G.N a, G.D d {a} b
  have p : Pos f := Dom.sumP fun _ hw => r.cap.Dpos hd (single_link hw)
  have j := unit_scale ((qp hd).mulP (r.cap.bounds ∅ a).1) (by simp) p 2
  have la : G.lag d a = 0 := by simp [lag,r a]
  rw [short,la,map_zero,zero_mul,zero_add]
  apply le_trans _ j
  unfold f
  rw [map_sum,deg,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum (e a)
