module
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

theorem start4 : Last 4 8 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 10 ≤ n
  · have h : (10:ℝ) ≤ n := by exact_mod_cast f
    have x : 0 ≤ (n:ℝ)-10 := sub_nonneg.mpr h
    have a := end4 _ x
    rw [sub_add_cancel] at a
    exact smallTail (by decide : 4 ≤ 4) (by decide) (n:=n) (by omega) (by simpa using a) r
  omega

theorem start5 : Last 5 10 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply realize (by decide) (by decide) (by decide) [4,6] _ (by decide)
    · norm_num [cycles,W,step]
    · intro i hi; simp at hi; omega
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 12 ≤ n
  · have h : (12:ℝ) ≤ n := by exact_mod_cast f
    have x : 0 ≤ (n:ℝ)-12 := sub_nonneg.mpr h
    have a := end5 _ x
    rw [sub_add_cancel] at a
    exact smallTail (by decide : 4 ≤ 5) (by decide) (n:=n) (by omega) (by simpa using a) r
  omega

theorem start6 : Last 6 12 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 16 ≤ n
  · have h : (16:ℝ) ≤ n := by exact_mod_cast f
    have x : 0 ≤ (n:ℝ)-16 := sub_nonneg.mpr h
    have a := end6 _ x
    rw [sub_add_cancel] at a
    exact smallTail (by decide : 4 ≤ 6) (by decide) (n:=n) (by omega) (by simpa using a) r
  by_cases m14 : n = 14
  · subst n
    refine win (k:=6) (n:=14) (by decide) (by decide) (by decide) (z:=0) le_rfl (by norm_num) ?_ ?_ r
    · intro j hj
      simp [gone (n:=14) (by decide : 2 ≤ 6) (show 6 < j+4 by omega)]
    · norm_num [price,pair,W,step]
  omega

theorem start7 : Last 7 16 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 20 ≤ n
  · have h : (20:ℝ) ≤ n := by exact_mod_cast f
    have x : 0 ≤ (n:ℝ)-20 := sub_nonneg.mpr h
    have a := end7 _ x
    rw [sub_add_cancel] at a
    exact smallTail (by decide : 4 ≤ 7) (by decide) (n:=n) (by omega) (by simpa using a) r
  by_cases m18 : n = 18
  · subst n
    refine win (k:=7) (n:=18) (by decide) (by decide) (by decide) (z:=0) le_rfl (by norm_num) ?_ ?_ r
    · intro j hj
      simp [gone (n:=18) (by decide : 2 ≤ 7) (show 7 < j+4 by omega)]
    · norm_num [price,pair,W,step]
  omega

theorem start8 : Last 8 20 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 24 ≤ n
  · have h : (24:ℝ) ≤ n := by exact_mod_cast f
    have x : 0 ≤ (n:ℝ)-24 := sub_nonneg.mpr h
    have a := end8V _ x
    have t := end8C _ x
    rw [sub_add_cancel] at a t
    exact exclude (by decide : 8 ≤ 8) (n:=n) (by omega) (castLe n)
      (by simpa using a) (by simpa using t) r
  by_cases m22 : n = 22
  · subst n
    refine win (k:=8) (n:=22) (by decide) (by decide) (by decide) (z:=Z 8 22)
      ?_ ?_ (shrink (by decide) (by decide)) ?_ r
    all_goals norm_num [price,pair,W,step,Z,U,V]
  omega

theorem start9 : Last 9 28 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 30 ≤ n
  · have h : (30:ℝ) ≤ n := by exact_mod_cast f
    have x : 0 ≤ (n:ℝ)-30 := sub_nonneg.mpr h
    have a := end9V _ x
    have t := end9C _ x
    rw [sub_add_cancel] at a t
    exact exclude (by decide : 8 ≤ 9) (n:=n) (by omega) (castLe n)
      (by simpa using a) (by simpa using t) r
  omega

theorem start10 : Last 10 32 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 36 ≤ n
  · have h : (36:ℝ) ≤ n := by exact_mod_cast f
    have x : 0 ≤ (n:ℝ)-36 := sub_nonneg.mpr h
    have a := end10V _ x
    have t := end10C _ x
    rw [sub_add_cancel] at a t
    exact exclude (by decide : 8 ≤ 10) (n:=n) (by omega) (castLe n)
      (by simpa using a) (by simpa using t) r
  by_cases m34 : n = 34
  · subst n
    refine win (k:=10) (n:=34) (by decide) (by decide) (by decide) (z:=Z 10 34)
      ?_ ?_ (shrink (by decide) (by decide)) ?_ r
    all_goals norm_num [price,pair,W,step,Z,U,V]
  omega

theorem start11 : Last 11 36 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 42 ≤ n
  · have h : (42:ℝ) ≤ n := by exact_mod_cast f
    have x : 0 ≤ (n:ℝ)-42 := sub_nonneg.mpr h
    have a := end11V _ x
    have t := end11C _ x
    rw [sub_add_cancel] at a t
    exact exclude (by decide : 8 ≤ 11) (n:=n) (by omega) (castLe n)
      (by simpa using a) (by simpa using t) r
  by_cases m38 : n = 38
  · subst n
    refine win (k:=11) (n:=38) (by decide) (by decide) (by decide) (z:=Z 11 38)
      ?_ ?_ (shrink (by decide) (by decide)) ?_ r
    all_goals norm_num [price,pair,W,step,Z,U,V]
  by_cases m40 : n = 40
  · subst n
    refine win (k:=11) (n:=40) (by decide) (by decide) (by decide) (z:=Z 11 40)
      ?_ ?_ (shrink (by decide) (by decide)) ?_ r
    all_goals norm_num [price,pair,W,step,Z,U,V]
  omega

theorem start12 : Last 12 44 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 48 ≤ n
  · have h : (48:ℝ) ≤ n := by exact_mod_cast f
    have x : 0 ≤ (n:ℝ)-48 := sub_nonneg.mpr h
    have a := end12V _ x
    have t := end12C _ x
    rw [sub_add_cancel] at a t
    exact exclude (by decide : 8 ≤ 12) (n:=n) (by omega) (castLe n)
      (by simpa using a) (by simpa using t) r
  by_cases m46 : n = 46
  · subst n
    refine win (k:=12) (n:=46) (by decide) (by decide) (by decide) (z:=Z 12 46)
      ?_ ?_ (shrink (by decide) (by decide)) ?_ r
    all_goals norm_num [price,pair,W,step,Z,U,V]
  omega

theorem start13 : Last 13 52 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 54 ≤ n
  · have h : (54:ℝ) ≤ n := by exact_mod_cast f
    have x : 0 ≤ (n:ℝ)-54 := sub_nonneg.mpr h
    have a := end13V _ x
    have t := end13C _ x
    rw [sub_add_cancel] at a t
    exact exclude (by decide : 8 ≤ 13) (n:=n) (by omega) (castLe n)
      (by simpa using a) (by simpa using t) r
  omega

theorem start14 : Last 14 60 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 62 ≤ n
  · have h : (62:ℝ) ≤ n := by exact_mod_cast f
    have x : 0 ≤ (n:ℝ)-62 := sub_nonneg.mpr h
    have a := end14V _ x
    have t := end14C _ x
    rw [sub_add_cancel] at a t
    exact exclude (by decide : 8 ≤ 14) (n:=n) (by omega) (castLe n)
      (by simpa using a) (by simpa using t) r
  omega

theorem start15 : Last 15 68 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 70 ≤ n
  · have h : (70:ℝ) ≤ n := by exact_mod_cast f
    have x : 0 ≤ (n:ℝ)-70 := sub_nonneg.mpr h
    have a := end15V _ x
    have t := end15C _ x
    rw [sub_add_cancel] at a t
    exact exclude (by decide : 8 ≤ 15) (n:=n) (by omega) (castLe n)
      (by simpa using a) (by simpa using t) r
  omega

theorem start21 : Last 21 124 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 130 ≤ n
  · exact above (by decide : 16 ≤ 21) (n:=n) (lt_of_lt_of_le (by decide : grid 21 < 130) f) r
  by_cases m126 : n = 126
  · subst n
    refine win (k:=21) (n:=126) (by decide) (by decide) (by decide) (z:=Z 21 126)
      ?_ ?_ (shrink (by decide) (by decide)) ?_ r
    all_goals norm_num [price,pair,W,step,Z,U,V]
  by_cases m128 : n = 128
  · subst n
    refine win (k:=21) (n:=128) (by decide) (by decide) (by decide) (z:=Z 21 128)
      ?_ ?_ (shrink (by decide) (by decide)) ?_ r
    all_goals norm_num [price,pair,W,step,Z,U,V]
  omega

theorem start24 : Last 24 160 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 166 ≤ n
  · exact above (by decide : 16 ≤ 24) (n:=n) (lt_of_lt_of_le (by decide : grid 24 < 166) f) r
  by_cases m162 : n = 162
  · subst n
    refine win (k:=24) (n:=162) (by decide) (by decide) (by decide) (z:=Z 24 162)
      ?_ ?_ (shrink (by decide) (by decide)) ?_ r
    all_goals norm_num [price,pair,W,step,Z,U,V]
  by_cases m164 : n = 164
  · subst n
    refine win (k:=24) (n:=164) (by decide) (by decide) (by decide) (z:=Z 24 164)
      ?_ ?_ (shrink (by decide) (by decide)) ?_ r
    all_goals norm_num [price,pair,W,step,Z,U,V]
  omega

theorem start37 : Last 37 368 := by
  refine ⟨Or.inr ?_,?_⟩
  · apply lose (by decide) (by decide) (by decide)
    norm_num [pair,W,step]
  intro n r
  have e := r.2.1
  by_contra! w
  by_cases f : 374 ≤ n
  · exact above (by decide : 16 ≤ 37) (n:=n) (lt_of_lt_of_le (by decide : grid 37 < 374) f) r
  by_cases m370 : n = 370
  · subst n
    refine win (k:=37) (n:=370) (by decide) (by decide) (by decide) (z:=Z 37 370)
      ?_ ?_ (shrink (by decide) (by decide)) ?_ r
    all_goals norm_num [price,pair,W,step,Z,U,V]
  by_cases m372 : n = 372
  · subst n
    refine win (k:=37) (n:=372) (by decide) (by decide) (by decide) (z:=Z 37 372)
      ?_ ?_ (shrink (by decide) (by decide)) ?_ r
    all_goals norm_num [price,pair,W,step,Z,U,V]
  omega

theorem exact_boundary {k : ℕ} (hk : 2 ≤ k) : Last k (boundary k) := by
  by_cases h2 : k=2
  · subst k; exact start2
  by_cases h3 : k=3
  · subst k; exact start3
  by_cases h4 : k=4
  · subst k; exact start4
  by_cases h5 : k=5
  · subst k; exact start5
  by_cases h6 : k=6
  · subst k; exact start6
  by_cases h7 : k=7
  · subst k; exact start7
  by_cases h8 : k=8
  · subst k; exact start8
  by_cases h9 : k=9
  · subst k; exact start9
  by_cases h10 : k=10
  · subst k; exact start10
  by_cases h11 : k=11
  · subst k; exact start11
  by_cases h12 : k=12
  · subst k; exact start12
  by_cases h13 : k=13
  · subst k; exact start13
  by_cases h14 : k=14
  · subst k; exact start14
  by_cases h15 : k=15
  · subst k; exact start15
  by_cases h21 : k=21
  · subst k; exact start21
  by_cases h24 : k=24
  · subst k; exact start24
  by_cases h37 : k=37
  · subst k; exact start37
  have g : 16 ≤ k := by omega
  rw [boundary,ite_eq_right h2,ite_eq_right h5,ite_eq_right (by omega : ¬(k=8 ∨ k=11 ∨ k=21 ∨ k=24 ∨ k=37))]
  refine ⟨Or.inr (touch g h21 h24 h37),?_⟩
  intro n e
  by_contra! h
  exact above g h e
