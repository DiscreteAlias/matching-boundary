module
public import PinSeed
@[expose] public section
noncomputable section
open Finset PowerSeries Filter Topology
open scoped Classical
namespace Boundary.Board
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {α β : Type} [Fintype α] [Fintype β] {G : Board α} {R : Board β} {d : ℕ}

def Spare (d n : ℕ) (M : ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (G : Board α), G.Cap d ∧ G.Pins d ∧ G.size = ↑(d*n) ∧
    coeff 2 (G.loss d) = cFour (qd d) ∧ coeff 4 (G.loss d) ≤ M

lemma lossAdd (G : Board α) (R : Board β) (j d : ℕ) :
    coeff j ((G.union3 R).loss d) = coeff j (G.loss d)+coeff j (R.loss d) := by
  rw [treeTo,treeTo,treeTo,sizeUnion,depthUnion];ring

lemma Spare.more {n m : ℕ} {M : ℝ} (a : Spare d n M) (r : R.Full d)
    (t : R.size = ↑(d*m)) (s : R.Sparse) (f : R.NoSix) (l : ℕ) :
    Spare d (n+m*l) M := by
  induction l with
  | zero => simpa
  | succ l ih =>
    obtain ⟨α,fa,G,g,⟨x,y,ne,h,i,j,u⟩,v,o,b⟩ := ih
    refine ⟨_,inferInstance,G.union3 R,?_,⟨.inl x,.inl y,by simp [ne],h,by rwa [degL],
      by rwa [degL],?_⟩,?_,?_,?_⟩
    · rintro (a|a)
      · rw [degL];exact g a
      rw [degR];exact r.cap a
    · rintro (a|a) e p
      · rw [degL];exact u a (fun h => e (congrArg _ h)) (fun h => p (congrArg _ h))
      exact Or.inr (by rw [degR,r])
    · rw [sizeUnion,v,t];push_cast;ring
    · rw [lossAdd,o,r.second,s.zero,add_zero]
    rw [lossAdd,r.noSixCost s f,add_zero];exact b

lemma coins {a b n : ℕ} (pa : 0<a) (c : a.Coprime b) (h : a*b ≤ n) :
    ∃ i j, n = b*i+a*j := by
  let f := fun i : Fin a => (⟨b*i.val%a,Nat.mod_lt _ pa⟩ : Fin a)
  have inj : Function.Injective f := by
    intro i j e
    have t : b*i.val ≡ b*j.val [MOD a] := congrArg Fin.val e
    have y := Nat.ModEq.cancel_left_of_coprime c t
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using y)
  obtain ⟨i,e⟩ := Finite.surjective_of_injective inj ⟨n%a,Nat.mod_lt _ pa⟩
  have u : b*i.val ≤ n := (Nat.mul_le_mul_left b i.isLt.le).trans (by rwa [mul_comm])
  have v : b*i.val ≡ n [MOD a] := congrArg Fin.val e
  obtain ⟨j,p⟩ := (Nat.modEq_iff_dvd' u).mp v
  exact ⟨i.val,j,by omega⟩

theorem supply (hd : 2 ≤ d) :
    ∃ (M : ℝ) (N : ℕ), ∀ n ≥ N, Spare d n M := by
  obtain ⟨p,hp,rp⟩ := Nat.exists_infinite_primes d
  obtain ⟨q,hq,rq⟩ := Nat.exists_infinite_primes (p+1)
  letI : Fact p.Prime := ⟨rp⟩
  letI : Fact q.Prime := ⟨rq⟩
  obtain ⟨I⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin d) (β:=ZMod p)
    (by rw [Fintype.card_fin,ZMod.card];exact hp)
  obtain ⟨J⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin d) (β:=ZMod q)
    (by rw [Fintype.card_fin,ZMod.card];omega)
  let A := Cage.board I
  have r := Cage.full I
  have nn (a) : 1 < (A.N a).card := by change 1 < A.deg a;rw [show A.deg a=d from r a];omega
  let z : Cage.Pt p := (true,0,0,0)
  obtain ⟨u,i⟩ := card_pos.mp (lt_trans Nat.zero_lt_one (nn z))
  obtain ⟨y,j,zy⟩ := exists_mem_ne (nn u) z
  obtain ⟨v,k,uv⟩ := exists_mem_ne (nn y) u
  have s : A.Shift z u y v := ⟨i,j,k,zy,uv,Cage.sparse I,Cage.noSix I⟩
  obtain ⟨cap,w,e,b⟩ := s.facts r hd
  let M := coeff 4 (s.graph.loss d)
  have a : Spare d (p^3) M := by
    refine ⟨_,inferInstance,s.graph,cap,w.pins,b.trans (Cage.edges I),?_,le_rfl⟩
    rw [w.pin4,e,s.squarefree.zero];ring
  refine ⟨M,p^3+p^3*q^3,fun n hn => ?_⟩
  have co := ((Nat.coprime_primes rp rq).mpr (by omega)).pow 3 3
  obtain ⟨l,o,u⟩ := coins (pow_pos rp.pos 3) co (show p^3*q^3 ≤ n-p^3 by omega)
  rw [show n = p^3+q^3*l+p^3*o by omega]
  exact (a.more (Cage.full J) (Cage.edges J) (Cage.sparse J) (Cage.noSix J) l).more
    r (Cage.edges I) (Cage.sparse I) (Cage.noSix I) o

