module
public import PairBounds
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
open Boundary Boundary.Board
namespace Universal
open Bridge
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {d : ℕ} {M : ℝ}

variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β}

theorem localLower (hd : 4 ≤ d) : LocalLower d := by
  intro L _
  obtain ⟨W,K,p,u⟩ := joint hd L
  refine ⟨W,K,p,fun k hk α β fa fb G R g pins r e win sum => ?_⟩
  have sz : G.size = R.size := by rw [G.edge_count,R.edge_count,e]
  rw [←R.edge_count,←sz] at win
  have t := u k hk α β fa fb G R g pins r sz win
    (by linarith only [sum,Nat.cast_nonneg (α:=ℝ) R.exceptions]) (by linarith only [sum,G.loops_nn])
  exact ⟨t.1,fun a _ => t.2.1 a⟩

lemma exactSeed (hd : 4 ≤ d) (pins : G.Pins d) (eq : coeff 2 (G.loss d)=cFour (qd d)) :
    G.Under d ∧ G.loops = 0 := by
  obtain ⟨x,y,a,b,c,e,f⟩ := pins
  have v : G.Partial d x y := ⟨a,b,c,e,f⟩
  have u : (4:ℝ) ≤ d := by exact_mod_cast hd
  have t : 0 ≤ qd d := by unfold qd;linarith
  refine ⟨⟨x,by omega,by omega⟩,le_antisymm ?_ G.loops_nn⟩
  linarith only [eq,v.pin4,mul_nonneg t (sub_nonneg.mpr v.hit)]

lemma faultsBound (hd : 4 ≤ d) (r : R.Full d) {H : ℝ} (c : cost d R ≤ H) :
    (R.exceptions:ℝ) ≤ 2*(qd d)^2*H := by
  have q : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have z : 0 < ((d:ℝ)-1)^2 := by positivity
  have v := r.faults
  rw [R.edge_count] at v
  unfold cost at c
  unfold qd
  linarith only [v,(div_le_iff₀ z).mp c]

theorem localWitness (hd : 4 ≤ d) : LocalWitness d := by
  intro H pos
  have hd2 : 2 ≤ d := by omega
  obtain ⟨M,N,u⟩ := supply hd2
  let L := max H (max M (2*qd d^2*H))
  obtain ⟨W,K,p,v⟩ := joint hd L
  obtain ⟨I,i⟩ := exists_nat_gt ((↑(d*N):ℝ)+H)
  refine ⟨W,K+I+10,p,fun k hk β fb R r win c => ?_⟩
  obtain ⟨m,e⟩ := r.multiple
  have lo : N ≤ m := by
    have t : (10:ℝ) ≤ k := by exact_mod_cast (show 10 ≤ k by omega)
    have j : (I:ℝ) ≤ k := by exact_mod_cast (show I ≤ k by omega)
    have b : (2:ℝ) ≤ d := by exact_mod_cast hd2
    have l : (k:ℝ) ≤ mainTerm d k := by
      unfold mainTerm
      nlinarith only [mul_nonneg (show 0 ≤ (d:ℝ)-1 by linarith)
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (show 0 ≤ (k:ℝ)-9 by linarith)),t]
    have x : ((d*N:ℕ):ℝ) ≤ R.count 1 := by linarith only [(abs_le.mp win).1,i,j,l]
    rw [e] at x
    exact Nat.le_of_mul_le_mul_left (by exact_mod_cast x : d*N ≤ d*m) (by omega)
  obtain ⟨α,fa,G,g,pins,size,e4,e6⟩ := u m lo
  obtain ⟨under,zero⟩ := exactSeed hd pins e4
  have sz : G.size=R.size := by rw [size,R.edge_count,e]
  have eg : G.count 1=R.count 1 := by rw [G.edge_count,R.edge_count] at sz;exact_mod_cast sz
  have hl : H ≤ L := le_max_left ..
  have ml : M ≤ L := le_trans (le_max_left ..) (le_max_right ..)
  have ex : (R.exceptions:ℝ) ≤ L := (faultsBound hd r c).trans ((le_max_right ..).trans (le_max_right ..))
  rw [←R.edge_count,←sz] at win
  exact ⟨α,fa,G,g,under,eg,(v k (by omega) α β fa fb G R g pins r sz (win.trans hl)
    (zero.le.trans (pos.le.trans hl)) ex).2.2 e4 (e6.trans (ml.trans (budget_ge ..)))⟩

