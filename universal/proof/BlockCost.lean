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

def recBlock (d : ℕ) (j : ℕ) (a b : ℕ) : ℝ :=
  match j with
  | 0 => 1
  | t+1 => ∑ i : Fin (t+1), recBlock d i.val a b *
      (((d:ℝ)-b) * recBlock d (t-i.val) b (a+1))
termination_by j
decreasing_by all_goals omega

lemma Full.recBlock_eq (r : R.Full d) (j : ℕ) {s : Finset β} {v w}
    (h : w ∈ R.N v) (f : R.BlockAt v w) (n : v ∉ s) :
    coeff j (R.F s v) = recBlock d j (R.N w ∩ s).card (R.N v ∩ s).card := by
  induction j using Nat.strong_induction_on generalizing s v w with
  | ind j ih =>
    cases j with
    | zero => rw [recBlock];simp
    | succ t =>
      rw [recF n,recBlock,←Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      rw [ih i.val i.isLt h f n]
      congr 1
      have eq : (d:ℝ) - (R.N v ∩ s).card = (R.free s v).card := by
        rw [sub_eq_iff_eq_add]; exact_mod_cast (r v).symm.trans (R.free_eq s v).symm
      rw [eq,←nsmul_eq_mul,←sum_const]
      refine sum_congr rfl fun u hu => ?_
      have a := (mem_sdiff.mp hu).1
      have e := f.2 u a
      have b : R.BlockAt u v := ⟨fun z m => (f.2 z m).trans e.symm,by rw [e];exact f.1⟩
      have vv : v ∉ R.N v := fun m => R.ne m rfl
      have c : R.N v ∩ insert v s = R.N v ∩ s := by ext; simp;grind
      have k : R.N u ∩ insert v s = insert v (R.N w ∩ s) := by
        rw [e];have := R.sym h; ext; simp; grind
      rw [ih _ (by omega) (R.sym a) b (next_link hu).1,c,k,card_insert_of_notMem (by simp [n])]

lemma Full.nearBlock (r : R.Full d) (hd : 2 ≤ d) {j : ℕ} {t : ℝ} (pos : 0 ≤ t)
    (e : recBlock d j 0 0 = d*t) :
    |R.depthSum j - 2*R.size*t| ≤ (coeff j (U d)+d*t)*R.exceptions := by
  rw [depthSum,size,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sum_mul,
    ←sum_sub_distrib,exceptions,Nat.cast_sum,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun v _ => ?_
  rw [r v]
  by_cases a : ∃ w ∈ R.N v, R.BlockAt v w
  · obtain ⟨w,h,f⟩ := a
    have u := r.recBlock_eq j h f (notMem_empty v)
    simp only [inter_empty,card_empty,e] at u
    rw [u,sub_self,abs_zero]
    have := (udp d).nn j
    positivity
  push Not at a
  rw [filter_true_of_mem a,←deg,r]
  have nn := (udp d).nn j
  have p : 0 ≤ (d:ℝ)*t := by positivity
  have dd : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  apply le_trans _ (le_mul_of_one_le_right (by positivity) dd)
  have l := r.cap.bounds ∅ v
  exact abs_le.mpr ⟨by linarith only [l.1.nn j,nn],by linarith only [l.2 j,p]⟩


lemma rec_z (d a b : ℕ) : recBlock d 0 a b = 1 := by rw [recBlock]
lemma allBlocks (d : ℕ) :
    recBlock d 6 0 0 = (d:ℝ)*(t6 (qd d)-l6 (qd d)/2) ∧
    recBlock d 7 0 0 = (d:ℝ)*(t7 (qd d)-l7 (qd d)/2) := by
  have b10 : recBlock d 1 0 0 = (d:ℝ) := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z] <;> ring
  have b11 : recBlock d 1 0 1 = (d:ℝ) - 1 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z] <;> ring
  have b12 : recBlock d 1 1 1 = (d:ℝ) - 1 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z] <;> ring
  have b13 : recBlock d 1 1 2 = (d:ℝ) - 2 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z] <;> ring
  have b14 : recBlock d 1 2 2 = (d:ℝ) - 2 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z] <;> ring
  have b15 : recBlock d 1 2 3 = (d:ℝ) - 3 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z] <;> ring
  have b16 : recBlock d 1 3 3 = (d:ℝ) - 3 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z] <;> ring
  have b20 : recBlock d 2 0 0 = 2*(d:ℝ)^2 - (d:ℝ) := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b10,b11] <;> ring
  have b21 : recBlock d 2 0 1 = 2*(d:ℝ)^2 - 4*(d:ℝ) + 2 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b11,b12] <;> ring
  have b22 : recBlock d 2 1 1 = 2*(d:ℝ)^2 - 5*(d:ℝ) + 3 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b12,b13] <;> ring
  have b23 : recBlock d 2 1 2 = 2*(d:ℝ)^2 - 8*(d:ℝ) + 8 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b13,b14] <;> ring
  have b24 : recBlock d 2 2 2 = 2*(d:ℝ)^2 - 9*(d:ℝ) + 10 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b14,b15] <;> ring
  have b25 : recBlock d 2 2 3 = 2*(d:ℝ)^2 - 12*(d:ℝ) + 18 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b15,b16] <;> ring
  have b30 : recBlock d 3 0 0 = 5*(d:ℝ)^3 - 6*(d:ℝ)^2 + 2*(d:ℝ) := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b10,b11,b20,b21] <;> ring
  have b31 : recBlock d 3 0 1 = 5*(d:ℝ)^3 - 16*(d:ℝ)^2 + 17*(d:ℝ) - 6 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b11,b12,b21,b22] <;> ring
  have b32 : recBlock d 3 1 1 = 5*(d:ℝ)^3 - 21*(d:ℝ)^2 + 29*(d:ℝ) - 13 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b12,b13,b22,b23] <;> ring
  have b33 : recBlock d 3 1 2 = 5*(d:ℝ)^3 - 31*(d:ℝ)^2 + 64*(d:ℝ) - 44 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b13,b14,b23,b24] <;> ring
  have b34 : recBlock d 3 2 2 = 5*(d:ℝ)^3 - 36*(d:ℝ)^2 + 86*(d:ℝ) - 68 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b14,b15,b24,b25] <;> ring
  have b40 : recBlock d 4 0 0 = 14*(d:ℝ)^4 - 29*(d:ℝ)^3 + 22*(d:ℝ)^2 - 6*(d:ℝ) := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b10,b11,b20,b21,b30,b31] <;> ring
  have b41 : recBlock d 4 0 1 = 14*(d:ℝ)^4 - 64*(d:ℝ)^3 + 110*(d:ℝ)^2 - 84*(d:ℝ) + 24 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b11,b12,b21,b22,b31,b32] <;> ring
  have b42 : recBlock d 4 1 1 = 14*(d:ℝ)^4 - 85*(d:ℝ)^3 + 193*(d:ℝ)^2 - 193*(d:ℝ) + 71 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b12,b13,b22,b23,b32,b33] <;> ring
  have b43 : recBlock d 4 1 2 = 14*(d:ℝ)^4 - 120*(d:ℝ)^3 + 386*(d:ℝ)^2 - 552*(d:ℝ) + 296 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b13,b14,b23,b24,b33,b34] <;> ring
  have b50 : recBlock d 5 0 0 = 42*(d:ℝ)^5 - 130*(d:ℝ)^4 + 165*(d:ℝ)^3 - 100*(d:ℝ)^2 + 24*(d:ℝ) := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b10,b11,b20,b21,b30,b31,b40,b41] <;> ring
  have b51 : recBlock d 5 0 1 = 42*(d:ℝ)^5 - 256*(d:ℝ)^4 + 630*(d:ℝ)^3 - 780*(d:ℝ)^2 + 484*(d:ℝ) - 120 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b11,b12,b21,b22,b31,b32,b41,b42] <;> ring
  have b52 : recBlock d 5 1 1 = 42*(d:ℝ)^5 - 340*(d:ℝ)^4 + 1105*(d:ℝ)^3 - 1795*(d:ℝ)^2 + 1449*(d:ℝ) - 461 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b12,b13,b22,b23,b32,b33,b42,b43] <;> ring
  have b60 : recBlock d 6 0 0 = 132*(d:ℝ)^6 - 562*(d:ℝ)^5 + 1044*(d:ℝ)^4 - 1041*(d:ℝ)^3 + 548*(d:ℝ)^2 - 120*(d:ℝ) := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b10,b11,b20,b21,b30,b31,b40,b41,b50,b51] <;> ring
  have b61 : recBlock d 6 0 1 = 132*(d:ℝ)^6 - 1024*(d:ℝ)^5 + 3360*(d:ℝ)^4 - 5952*(d:ℝ)^3 + 5980*(d:ℝ)^2 - 3216*(d:ℝ) + 720 := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b11,b12,b21,b22,b31,b32,b41,b42,b51,b52] <;> ring
  have b70 : recBlock d 7 0 0 = 429*(d:ℝ)^7 - 2380*(d:ℝ)^6 + 5992*(d:ℝ)^5 - 8638*(d:ℝ)^4 + 7406*(d:ℝ)^3 - 3528*(d:ℝ)^2 + 720*(d:ℝ) := by
    rw [recBlock]
    norm_num [Fin.sum_univ_succ,rec_z,b10,b11,b20,b21,b30,b31,b40,b41,b50,b51,b60,b61] <;> ring
  rw [b60,b70];unfold t6 t7 l6 l7 qd; constructor <;> ring
