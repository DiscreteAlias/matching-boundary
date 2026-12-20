"""Write the small cases and their univariate tails. No generated fact is trusted."""
from pathlib import Path
def last(k):
    return {2:0,5:10,8:20,11:36,21:124,24:160,37:368}.get(k,4*((k*k+3*k+8)//16))
ends=dict(enumerate([10,12,16,20,24,30,36,42,48,54,62,70],4))
cases=range(4,16)
out=['''module
public import Round
public import Low
@[expose] public section
noncomputable section
namespace Two
set_option maxHeartbeats 3000000

theorem start2 : Last 2 0 := by
  refine ⟨Or.inl rfl,?_⟩
  intro n h
  exact (tinyTail (by decide : 2 ≤ 2) (by decide) h.1 h).elim

theorem start3 : Last 3 4 := by
  refine ⟨Or.inr ⟨by decide,by decide,Or.inl (by decide)⟩,?_⟩
  intro n h
  have e := h.2.1
  by_contra! w
  exact tinyTail (by decide : 2 ≤ 3) (by decide) (by omega) h
''']
for k in list(cases)+[21,24,37]:
    b=last(k)
    end=ends.get(k,b+6)
    out.append(f'theorem start{k} : Last {k} {b} := by\n  refine ⟨Or.inr ?_,?_⟩')
    if k==5:
        out.append('''  · apply realize (by decide) (by decide) (by decide) [4,6] _ (by decide)
    · norm_num [cycles,W,step]
    · intro i hi; simp at hi; omega''')
    else:
        out.append('''  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]''')
    out.append(f'''  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : {end} ≤ n''')
    if k<16:
        out.append(f'''  · have h : ({end}:ℝ) ≤ n := by exact_mod_cast f
    have x : 0 ≤ (n:ℝ)-{end} := sub_nonneg.mpr h''')
        if k<8:
            out.append(f'''    have a := end{k} _ x
    rw [sub_add_cancel] at a
    exact smallTail (by decide : 4 ≤ {k}) (by decide) (n:=n) (by omega) (by simpa using a) r''')
        else:
            out.append(f'''    have a := end{k}V _ x
    have t := end{k}C _ x
    rw [sub_add_cancel] at a t
    exact exclude (by decide : 8 ≤ {k}) (n:=n) (by omega) (castLe n)
      (by simpa using a) (by simpa using t) r''')
    else:
        out.append(f'''  · exact above (by decide : 16 ≤ {k}) (n:=n) (lt_of_lt_of_le (by decide : grid {k} < {end}) f) r''')
    for n in range(b+2,end,2):
        out.append(f'''  by_cases m{n} : n = {n}
  · subst n''')
        if k<8:
            out.append(f'''    refine win (k:={k}) (n:={n}) (by decide) (by decide) (by decide) (z:=0) le_rfl (by norm_num) ?_ ?_ r
    · intro j hj
      simp [gone (n:={n}) (by decide : 2 ≤ {k}) (show {k} < j+4 by omega)]
    · norm_num [price,pair,W,step]''')
        else:
            out.append(f'''    refine win (k:={k}) (n:={n}) (by decide) (by decide) (by decide) (z:=Z {k} {n})
      ?_ ?_ (shrink (by decide) (by decide)) ?_ r
    all_goals norm_num [price,pair,W,step,Z,U,V]''')
    out.append('  omega\n')
out.append('''theorem exact_boundary {k : ℕ} (hk : 2 ≤ k) : Last k (boundary k) := by''')
for k in list(range(2,16))+[21,24,37]:
    out.append(f'  by_cases h{k} : k={k}\n  · subst k; exact start{k}')
out.append('''  have g : 16 ≤ k := by omega
  rw [boundary,ite_eq_right h2,ite_eq_right h5,ite_eq_right (by omega : ¬(k=8 ∨ k=11 ∨ k=21 ∨ k=24 ∨ k=37))]
  refine ⟨Or.inr (touch g h21 h24 h37),?_⟩
  intro n e
  by_contra! h
  exact above g h e''')
Path('proof/Finite.lean').write_text('\n'.join(out)+'\n')
