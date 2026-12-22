module
public import Dial
@[expose] public section
noncomputable section
namespace Two
set_option maxHeartbeats 1500000
variable {k n : ℕ}
def pair (t : ℝ) := t*(t-1)/2
lemma pack {l : List ℕ} (h : valid l) : 4*l.length ≤ l.sum ∧ l.sum%2=0 ∧
    (l.sum = 4*l.length ∨ ∃ i ∈ l, 6 ≤ i) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have a := h x (by simp)
    have ⟨b,c,d⟩ := ih (fun j h' => h j (by simp [h']))
    rw [List.sum_cons,List.length_cons]
    refine ⟨by omega,by omega,?_⟩
    by_cases u : 6 ≤ x
    · exact Or.inr ⟨x,by simp,u⟩
    rcases d with d | ⟨y,t,g⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨y,by simp [t],g⟩

def cost (w : ℕ → ℝ) (l : List ℕ) := (l.map w).sum
lemma bill {l : List ℕ} (hn : 2*k ≤ n) (v : valid l) :
    cost (W k n) l ≤ l.length * W k n 4 ∧
    ((∃ i ∈ l, 6 ≤ i) → cost (W k n) l ≤ (l.length-1:ℝ) * W k n 4 + W k n 6) := by
  induction l with
  | nil => simp [cost]
  | cons x l ih =>
    have vx := (v x (by simp)).1
    have a := down hn (by decide : 2 ≤ 4) vx
    have ⟨b,c⟩ := ih (fun j h => v j (by simp [h]))
    rw [show cost (W k n) (x::l) = W k n x + cost (W k n) l by simp [cost],List.length_cons]
    push_cast
    refine ⟨by linarith,?_⟩
    rintro ⟨y,hy,u⟩
    rcases List.mem_cons.mp hy with rfl|t
    · linarith [down hn (by decide : 2 ≤ 6) u]
    · linarith [c ⟨y,t,u⟩]

structure Major (k n : ℕ) (T z : ℝ) : Prop where
  hn : 2*k ≤ n
  pos : 0 ≤ z
  den : 0 < 1-T*z
  shrink : ∀ j, 4 ≤ j → W k n (j+4) ≤ W k n j * z

variable {T z : ℝ} {l : List ℕ}
namespace Major
variable (m : Major k n T z)
include m
lemma high (v : valid l) (c : (l.length:ℝ) ≤ T) (i : ℕ) (h : 4 ≤ i) :
    cycles (W k n) l i * (1-T*z) ≤ W k n i * (1-T*z+l.length*z) := by
  induction l generalizing i with
  | nil => simp [cycles]
  | cons x l ih =>
    have a := (v x (by simp)).1
    have b : valid l := fun j h' => v j (by simp [h'])
    rw [List.length_cons] at c ⊢
    push_cast at c ⊢
    have d : (l.length:ℝ) ≤ T := by linarith
    have e := ih b d (i+x) (by omega)
    have f : 1-T*z+l.length*z ≤ 1 := by linarith [mul_le_mul_of_nonneg_right d m.pos]
    have g := (e.trans (mul_le_of_le_one_right (nn m.hn _) f)).trans
      ((down m.hn (show 2 ≤ i+4 by omega) (show i+4 ≤ i+x by omega)).trans (m.shrink i h))
    rw [cycles]
    linarith [ih b d i h]

lemma middle (v : valid l) (c : (l.length:ℝ) ≤ T) (i : ℕ) (h : 4 ≤ i) :
    cycles (W k n) l i * (1-T*z) ≤ W k n i * (1-T*z) + l.length * W k n 8 := by
  induction l generalizing i with
  | nil => simp [cycles]
  | cons x l ih =>
    have a := (v x (by simp)).1
    have b : valid l := fun j h' => v j (by simp [h'])
    rw [List.length_cons] at c ⊢
    push_cast at c ⊢
    have d : (l.length:ℝ) ≤ T := by linarith
    have f : 1-T*z+l.length*z ≤ 1 := by linarith [mul_le_mul_of_nonneg_right d m.pos]
    have g := ((m.high b d (i+x) (by omega)).trans
      (mul_le_of_le_one_right (nn m.hn _) f)).trans (down m.hn (by decide : 2 ≤ 8) (by omega))
    rw [cycles]
    linarith [ih b d i h]

lemma early (v : valid l) (c : (l.length:ℝ) ≤ T) :
    cycles (W k n) l 0 * (1-T*z) ≤ cost (W k n) l * (1-T*z) + pair l.length * W k n 8 := by
  induction l with
  | nil => simp [W,cycles,cost,pair]
  | cons x l ih =>
    have a := (v x (by simp)).1
    have b : valid l := fun j h' => v j (by simp [h'])
    rw [List.length_cons] at c ⊢
    push_cast at c ⊢
    have d : (l.length:ℝ) ≤ T := by linarith
    rw [cycles,zero_add,show cost (W k n) (x::l) = W k n x + cost (W k n) l by simp [cost]]
    have e := ih b d
    unfold pair at *
    linarith [m.middle b d x a]

lemma endgame (v : valid l) (c : (l.length:ℝ) ≤ T) (ht : 1 ≤ T)
    (D : ℝ) (bound : cost (W k n) l ≤ D)
    (sign : D*(1-T*z)+pair T * W k n 8 < 1-T*z) :
    cycles (W k n) l 0 < 1 := by
  have pc : pair l.length ≤ pair T := by
    unfold pair; nlinarith [mul_nonneg (sub_nonneg.mpr c)
      (show 0 ≤ T + (l.length:ℝ) - 1 by linarith)]
  apply (mul_lt_mul_iff_of_pos_right m.den).mp
  linarith [m.early v c, mul_le_mul_of_nonneg_right bound m.den.le,
    mul_le_mul_of_nonneg_right pc (nn m.hn 8)]
end Major

def price (k n b : ℕ) : ℝ := ((n/4:ℕ)-(b:ℝ)) * W k n 4 + b * W k n 6

theorem win (hn : 2*k ≤ n) (h : 4 ≤ n) (he : n%2=0) (hz : 0 ≤ z)
    (hz' : 0 < 1-↑(n/4:ℕ)*z)
    (rat : ∀ j, 4 ≤ j → W k n (j+4) ≤ W k n j * z)
    (sign : price k n (n%4/2)*(1-↑(n/4:ℕ)*z) + pair (n/4:ℕ) * W k n 8 <
      1-↑(n/4:ℕ)*z) : ¬ Race k n := by
  apply noRace hn
  intro l v e
  have m : Major k n (n/4:ℕ) z := ⟨hn,hz,hz',rat⟩
  have ⟨a,_,b⟩ := pack v
  have f : (l.length:ℝ) ≤ ↑(n/4:ℕ) := by exact_mod_cast (by omega : l.length ≤ n/4)
  apply m.endgame v f (by exact_mod_cast (by omega : 1 ≤ n/4)) _ _ sign
  unfold price
  have u := mul_le_mul_of_nonneg_right f (nn hn 4)
  by_cases o : n%4/2=0
  · rw [o]; push_cast; linarith [(bill hn v).1]
  · rw [show n%4/2=1 by omega]; push_cast
    linarith [(bill hn v).2 (b.resolve_left (by omega))]

lemma sqLower (hn : 2*k ≤ n) (a : ℕ) :
    a * W k n 4 + pair a * W k n 8 ≤ cycles (W k n) (List.replicate a 4) 0 ∧
    W k n 4 + a * W k n 8 ≤ cycles (W k n) (List.replicate a 4) 4 := by
  induction a with
  | zero => simp [W, pair, cycles]
  | succ a ih =>
    have u := cbase (nn hn) (List.replicate a 4) 8
    rw [List.replicate_succ,cycles,zero_add,show cycles (W k n) (4 :: List.replicate a 4) 4 = cycles (W k n) (List.replicate a 4) 4 + cycles (W k n) (List.replicate a 4) 8 by rfl]
    push_cast
    unfold pair at *
    constructor <;> linarith [ih.1,ih.2]

theorem lose (hn : 2*k ≤ n) (hk : 3 ≤ k) (h : n%4=0)
    (s : 1 ≤ ↑(n/4:ℕ) * W k n 4 + pair (n/4:ℕ) * W k n 8) : Race k n := by
  apply realize hn hk (by omega) (List.replicate (n/4) 4) _ _ (s.trans (sqLower hn _).1)
  · intro t g
    have := (List.mem_replicate.mp g).2
    omega
  · rw [List.sum_replicate,smul_eq_mul]; omega
