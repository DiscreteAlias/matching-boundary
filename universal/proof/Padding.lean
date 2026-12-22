module
public import Profile
public import Union
@[expose] public section
noncomputable section
open Finset Boundary Boundary.Board Function
open scoped Classical
namespace Universal
set_option maxHeartbeats 3000000
variable {d n : ℕ} {α β : Type} [Fintype α] [Fintype β]

theorem loops_integer (R : Board α) : ∃ v : ℕ, R.loops = v := by
  refine ⟨∑ a, ∑ b ∈ R.N a, ∑ c ∈ R.free {a} b,
     ∑ e ∈ R.free {b,a} c, if a ∈ R.N e then 1 else 0,?_⟩
  simp [loops,trips,shut,Nat.cast_sum]

theorem cost_discrete (hd : 2 ≤ d) (R : Board α) (r : R.Full d) :
    ∃ v : ℕ, 2*((d:ℝ)-1)^2 * cost d R = v := by
  obtain ⟨a,h⟩ := loops_integer R
  let w := 2*((d:ℤ)-1)^2*(R.count 1)-a
  have b : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have e : 2*((d:ℝ)-1)^2 * cost d R = w := by
    unfold cost w
    rw [h]
    push_cast
    field_simp
  have u : 0 ≤ w := by
    have t : (0:ℝ) ≤ w := by rw [←e];exact mul_nonneg (by positivity) (cost_bound hd r).1
    exact_mod_cast t
  refine ⟨w.toNat,e.trans ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg u).symm

omit [Fintype α] [Fintype β] in
theorem transport_circuit (R : Board α) (S : Board β) (e : α ↪ β)
    (eq : ∀ v, S.N (e v) = (R.N v).map e) (a : α) : S.circuit (e a) = R.circuit a := by
  simp only [circuit,eq,sum_map]
  simp only [shut,eq,mem_map,EmbeddingLike.apply_eq_iff_eq,exists_eq_right]

theorem circuit_sum (R : Board α) (r : R.Full d) :
    ∑ a, R.circuit a = 2*R.size*(2*d-1)+R.loops := by
  simp_rw [r.closeCount]
  rw [sum_add_distrib]
  unfold loops trips size
  simp only [show ∀ a, R.deg a = d from r,sum_const,nsmul_eq_mul]
  ring

theorem pad (hd : 2 ≤ d) (R : Board α) (r : R.Full d) (m : ℕ) :
    ∃ (β : Type) (_ : Fintype β) (S : Board β), S.Full d ∧
      S.count 1 = R.count 1 + d^2*m ∧ cost d S = cost d R := by
  have : NeZero d := ⟨by omega⟩
  let H := groupBoard m (id : ZMod d → ZMod d)
  let S := R.union3 H
  have p : H.Full d := by
    have v := regular m (Function.injective_id (α:=ZMod d))
    rw [ZMod.card] at v
    exact v
  have a : H.size = ↑(d^2*m) := by
    unfold H
    rw [groupSize _ Function.injective_id,ZMod.card]
    push_cast
    ring
  have f : S.Full d := by
    rintro (x|y)
    · exact (degL R H x).trans (r x)
    exact (degR R H y).trans (p y)
  have b : S.size = R.size + H.size := sizeUnion R H
  refine ⟨_,inferInstance,S,f,?_,?_⟩
  · rw [a,S.edge_count,R.edge_count] at b
    exact_mod_cast b
  have u : ∑ a, S.circuit a = ∑ a, R.circuit a + ∑ a, H.circuit a := by
    rw [Fintype.sum_sum_type]
    apply congrArg₂ (·+·)
    · exact sum_congr rfl fun x _ => transport_circuit R S Embedding.inl (fun _ => rfl) x
    exact sum_congr rfl fun x _ => transport_circuit H S Embedding.inr (fun _ => rfl) x
  rw [circuit_sum S f,circuit_sum R r,circuit_sum H p,b,p.maximal hd (complete _)] at u
  unfold cost
  rw [←S.edge_count,←R.edge_count,b,show S.loops=R.loops+2*H.size*((d:ℝ)-1)^2 by linarith]
  ring

def Achieved (d n : ℕ) (c : ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (R : Board α), R.Full d ∧ R.count 1 = n ∧ cost d R = c

theorem cheap (hd : 2 ≤ d) (b : ℕ) :
    ∃ M : ℕ, ∀ n ≥ M, n % (d^2) = b → ∀ c, realized d n c →
      ∃ u, Achieved d n u ∧ u ≤ c := by
  let Q (v : ℕ) := ∃ c, realized d b c ∧ 2*((d:ℝ)-1)^2*c = v
  have get {n : ℕ} (x : n % (d^2) = b) (c : ℝ) (h : realized d n c) :
      ∃ v, Q v ∧ 2*((d:ℝ)-1)^2*c = v := by
    obtain ⟨α,i,R,r,e,rfl⟩ := h
    obtain ⟨v,t⟩ := cost_discrete hd R r
    have m : (n:ℤ) = (b:ℤ)+(d:ℤ)^2*↑(n/d^2) := by
      exact_mod_cast ((Nat.mod_add_div n (d^2)).symm.trans (by rw [x]))
    rw [m,add_sub_right_comm] at e
    exact ⟨v,⟨_,⟨α,i,R,r,(dvd_add_left (dvd_mul_right _ _)).mp e,rfl⟩,t⟩,t⟩
  by_cases f : ∃ v, Q v
  · obtain ⟨c,⟨α,i,R,r,y,rfl⟩,t⟩ := Nat.find_spec f
    refine ⟨R.count 1,fun n hn x c z => ?_⟩
    obtain ⟨w,g,u⟩ := get x c z
    have m : (n:ℤ) = (b:ℤ)+(d:ℤ)^2*↑(n/d^2) := by
      exact_mod_cast ((Nat.mod_add_div n (d^2)).symm.trans (by rw [x]))
    have v : d^2 ∣ n-R.count 1 := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.natCast_sub hn,m,add_sub_right_comm]
      push_cast
      exact dvd_add y (dvd_mul_right _ _)
    obtain ⟨l,e⟩ := v
    obtain ⟨β,j,S,p,a,o⟩ := pad hd R r l
    refine ⟨cost d R,⟨β,j,S,p,by omega,o⟩,?_⟩
    have dp : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<2*((d:ℝ)-1)^2 by positivity)
    rw [t,u]
    exact_mod_cast Nat.find_min' f g
  exact ⟨0,fun n _ x c h => by obtain ⟨v,g,_⟩ := get x c h;exact (f ⟨v,g⟩).elim⟩

theorem eventual_attainment (hd : 2 ≤ d) :
    ∃ M : ℕ, ∀ n ≥ M, ∀ c, realized d n c → ∃ u, Achieved d n u ∧ u ≤ c := by
  choose m h using cheap hd
  refine ⟨∑ b ∈ range (d^2),m b,fun n hn => h (n%(d^2)) n ?_ rfl⟩
  exact le_trans (single_le_sum (f:=m) (fun i _ => Nat.zero_le _) (mem_range.mpr
    (Nat.mod_lt _ (by positivity)))) hn
