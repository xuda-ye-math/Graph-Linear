import GraphLinear.BlocksMachine.Contracts

/-!
# The contract of Thin on the machine

refinement def::thin and lem::thin on the machine: from routines meeting `Contracts`, the stage
`thinStage` writes the rows of `thin J univ c` of a symmetric compact matrix `J`, their number of
ones and the kept colours `roundsOn J univ c 2`, in at most `thinCost u h = 2200 (u + h + 1)`
operations with `80 (u + h + 1)` free cells (`thinStage_wp`). The first change is computed on
the rows of `J` and read transposed (`thinR_eq_transp`).
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured

/-- The body of `thinStage`, after the allocation of its six scratch arrays. -/
theorem thinBody_wp {R : Procs} (hR : Contracts R) {w v e OFF ADJ COL OFF2 ADJ2 COL2 u : ℕ}
    {J : Mat u} {c : Fin u → ℕ} {ρ : HState} (hJ : IsSymmOn J univ)
    (hu : ρ.var v = u) (hh : ρ.var (v + 1) = onesOn J univ) (hrows : RowsAt J OFF ADJ ρ)
    (hcol : ColAt c COL ρ) (hlt : ∀ x, c x < u) (hoff2 : u + 1 ≤ (ρ.arr OFF2).length)
    (hadj2 : 2 * onesOn J univ ≤ (ρ.arr ADJ2).length) (hcol2 : u ≤ (ρ.arr COL2).length)
    (hl0 : u ≤ (ρ.arr e).length) (hl1 : onesOn J univ ≤ (ρ.arr (e + 1)).length)
    (hl2 : onesOn J univ ≤ (ρ.arr (e + 2)).length) (hl3 : onesOn J univ ≤ (ρ.arr (e + 3)).length)
    (hl4 : onesOn J univ ≤ (ρ.arr (e + 4)).length) (hl5 : onesOn J univ ≤ (ρ.arr (e + 5)).length)
    (hnd : [OFF, ADJ, COL, OFF2, ADJ2, COL2].Nodup)
    (hout : ∀ B ∈ [OFF, ADJ, COL, OFF2, ADJ2, COL2], B < e ∨ e + 80 ≤ B)
    (hdead : Dead (e + 16) 64 ρ) (hcap : ρ.used + 64 * (u + onesOn J univ + 1) < 2 ^ w) :
    WP w (.seq (R.roundStage v (e + 16) OFF ADJ COL e) <|
      .seq (R.roundStage v (e + 16) OFF ADJ e COL2) <|
      .seq (R.rowIdx v OFF (e + 1)) <|
      .seq (R.blockStage true v (e + 16) (v + 1) (e + 1) ADJ COL (v + 5) (e + 2) (e + 3)) <|
      .seq (R.blockStage true v (e + 16) (v + 5) (e + 3) (e + 2) e (v + 6) (e + 4) (e + 5)) <|
      R.symStage v (e + 16) (v + 6) (e + 4) (e + 5) COL2 OFF2 ADJ2 (v + 3))
    (fun k τ => k ≤ 2110 * (u + onesOn J univ + 1) ∧ RowsAt (thin J univ c) OFF2 ADJ2 τ ∧
      τ.var (v + 3) = onesOn (thin J univ c) univ ∧ ColAt (roundsOn J univ c 2) COL2 τ ∧
      Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80) ρ τ) ρ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := hout
  have wv : ¬ win v 40 200 v := by simp only [win]; omega
  have wv1 : ¬ win v 40 200 (v + 1) := by simp only [win]; omega
  have wv3 : ¬ win v 40 200 (v + 3) := by simp only [win]; omega
  have wv5 : ¬ win v 40 200 (v + 5) := by simp only [win]; omega
  have wv6 : ¬ win v 40 200 (v + 6) := by simp only [win]; omega
  have hR1 : ∀ x, round J univ c x < u := round_lt J c
  have hR2 : ∀ x, roundsOn J univ c 2 x < u := round_lt J _
  have hn1 : onesOn (rowMaj J c) univ ≤ onesOn J univ := onesOn_rowMaj_le J c
  have hnT : onesOn (thinR J univ c) univ ≤ onesOn J univ := by
    rw [thinR_eq_transp hJ, onesOn_transp]; exact hn1
  have hnU : onesOn (thinU J univ c) univ ≤ onesOn J univ :=
    (onesOn_rowMaj_le (thinR J univ c) (round J univ c)).trans hnT
  -- the first round: `Q⁺` into `e`
  rw [wp_seq]
  refine (hR.round w v (e + 16) OFF ADJ COL e u J c ρ hu hh hrows hcol hlt hl0 (by omega)
    (by omega) (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]; omega) hdead (by omega)).mono ?_
  rintro k₁ τ₁ ⟨hk₁, hq₁, f₁⟩
  have u₁ := f₁.used
  have d₁ := hdead.of_fr f₁
  have a₁ : ∀ B, B ≠ e → (B < e + 16 ∨ e + 80 ≤ B) → τ₁.arr B = ρ.arr B := fun B h1 h2 =>
    f₁.arr B (by omega)
  -- the second round: `Q⁺⁺` into `COL2`
  rw [wp_seq]
  refine (hR.round w v (e + 16) OFF ADJ e COL2 u J (round J univ c) τ₁
    (by rw [f₁.var v wv, hu]) (by rw [f₁.var _ wv1, hh])
    (hrows.of_eq (a₁ OFF (by omega) (by omega)) (a₁ ADJ (by omega) (by omega))) hq₁ hR1
    (by rw [f₁.len]; exact hcol2) (by rintro rfl; simp at hnd) (by rintro rfl; simp at hnd)
    (by omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega) d₁ (by omega)).mono ?_
  rintro k₂ τ₂ ⟨hk₂, hq₂, f₂⟩
  have u₂ := f₂.used
  have d₂ := d₁.of_fr f₂
  have a₂ : ∀ B, B ≠ COL2 → (B < e + 16 ∨ e + 80 ≤ B) → τ₂.arr B = τ₁.arr B := fun B h1 h2 =>
    f₂.arr B (by omega)
  have r₂ : RowsAt J OFF ADJ τ₂ := (hrows.of_eq (a₁ OFF (by omega) (by omega))
    (a₁ ADJ (by omega) (by omega))).of_eq (a₂ OFF (by rintro rfl; simp at hnd) (by omega))
    (a₂ ADJ (by rintro rfl; simp at hnd) (by omega))
  have v₂ : τ₂.var v = u := by rw [f₂.var v wv, f₁.var v wv, hu]
  have h₂ : τ₂.var (v + 1) = onesOn J univ := by rw [f₂.var _ wv1, f₁.var _ wv1, hh]
  -- the row indices of `J` into `e + 1`
  rw [wp_seq]
  refine (hR.rowIdx w v OFF ADJ (e + 1) u J τ₂ v₂ h₂ r₂
    (by rw [f₂.len, f₁.len]; exact hl1) (by omega) (by omega)).mono ?_
  rintro k₃ τ₃ ⟨hk₃, hq₃, f₃⟩
  have u₃ := f₃.used
  have d₃ := d₂.of_fr f₃
  have a₃ : ∀ B, B ≠ e + 1 → τ₃.arr B = τ₂.arr B := fun B h1 => f₃.arr B h1
  have r₃ : RowsAt J OFF ADJ τ₃ := r₂.of_eq (a₃ OFF (by omega)) (a₃ ADJ (by omega))
  have v₃ : τ₃.var v = u := by rw [f₃.var v wv, v₂]
  have p₃ : PairsAt J (v + 1) (e + 1) ADJ τ₃ :=
    r₃.pairsAt (by rw [f₃.var _ wv1, h₂]) hq₃
  have c₃ : ColAt c COL τ₃ := ((hcol.of_eq (a₁ COL (by omega) (by omega))).of_eq
    (a₂ COL (by rintro rfl; simp at hnd) (by omega))).of_eq (a₃ COL (by omega))
  -- the first change: the pairs of `rowMaj J c` (the transpose of `thinR`) into `e + 2, e + 3`
  rw [wp_seq]
  refine (hR.block w true v (e + 16) (v + 1) (e + 1) ADJ COL (v + 5) (e + 2) (e + 3) u J c τ₃
    v₃ p₃ c₃ hlt (by rw [f₃.len, f₂.len, f₁.len]; exact hl2)
    (by rw [f₃.len, f₂.len, f₁.len]; exact hl3) (by omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega) (by omega) wv5 wv1 d₃ (by omega)).mono ?_
  rintro k₄ τ₄ ⟨hk₄, hq₄, f₄⟩
  have u₄ := f₄.used
  have d₄ := d₃.of_fr f₄
  have a₄ : ∀ B, B ≠ e + 2 → B ≠ e + 3 → (B < e + 16 ∨ e + 80 ≤ B) → τ₄.arr B = τ₃.arr B :=
    fun B h1 h2 h3 => f₄.arr B (by omega)
  have v₄ : τ₄.var v = u := by rw [f₄.var v (by simp only [win]; omega), v₃]
  have p₄ : PairsAt (thinR J univ c) (v + 5) (e + 3) (e + 2) τ₄ := by
    rw [thinR_eq_transp hJ]; exact hq₄.swap
  have q₄ : ColAt (round J univ c) e τ₄ := ((hq₁.of_eq (a₂ e (by omega) (by omega))).of_eq
    (a₃ e (by omega))).of_eq (a₄ e (by omega) (by omega) (by omega))
  -- the second change: the pairs of `thinU` into `e + 4, e + 5`
  rw [wp_seq]
  refine (hR.block w true v (e + 16) (v + 5) (e + 3) (e + 2) e (v + 6) (e + 4) (e + 5) u
    (thinR J univ c) (round J univ c) τ₄ v₄ p₄ q₄ hR1
    (by rw [f₄.len, f₃.len, f₂.len, f₁.len]; omega)
    (by rw [f₄.len, f₃.len, f₂.len, f₁.len]; omega) (by omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega) (by omega) wv6 wv5 d₄ (by omega)).mono ?_
  rintro k₅ τ₅ ⟨hk₅, hq₅, f₅⟩
  have u₅ := f₅.used
  have d₅ := d₄.of_fr f₅
  have a₅ : ∀ B, B ≠ e + 4 → B ≠ e + 5 → (B < e + 16 ∨ e + 80 ≤ B) → τ₅.arr B = τ₄.arr B :=
    fun B h1 h2 h3 => f₅.arr B (by omega)
  have v₅ : τ₅.var v = u := by rw [f₅.var v (by simp only [win]; omega), v₄]
  have p₅ : PairsAt (thinU J univ c) (v + 6) (e + 4) (e + 5) τ₅ := by
    rw [thinU_eq_rowMaj]; exact hq₅
  have q₅ : ColAt (roundsOn J univ c 2) COL2 τ₅ := ((hq₂.of_eq (a₃ COL2 (by omega))).of_eq
    (a₄ COL2 (by omega) (by omega) (by omega))).of_eq (a₅ COL2 (by omega) (by omega) (by omega))
  -- the symmetrization by `Q⁺⁺`: the rows of `thin J univ c` into `OFF2`, `ADJ2`
  refine (hR.sym w v (e + 16) (v + 6) (e + 4) (e + 5) COL2 OFF2 ADJ2 (v + 3) u (thinU J univ c)
    (roundsOn J univ c 2) τ₅ v₅ p₅ q₅ hR2
    (by rw [f₅.len, f₄.len, f₃.len, f₂.len, f₁.len]; exact hoff2)
    (by rw [f₅.len, f₄.len, f₃.len, f₂.len, f₁.len]; omega) (by rintro rfl; simp at hnd)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨by omega, by omega, by rintro rfl; simp at hnd⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨by omega, by omega, by rintro rfl; simp at hnd⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega) (by omega) wv3 wv6 d₅ (by omega)).mono ?_
  rintro k₆ τ₆ ⟨hk₆, hq₆, hv₆, f₆⟩
  have a₆ : ∀ B, B ≠ OFF2 → B ≠ ADJ2 → (B < e + 16 ∨ e + 80 ≤ B) → τ₆.arr B = τ₅.arr B :=
    fun B h1 h2 h3 => f₆.arr B (by omega)
  have hW : ∀ x, win v 40 200 x → win v 3 200 x := fun x hx => by simp only [win] at hx ⊢; omega
  refine ⟨?_, hq₆, hv₆, q₅.of_eq (a₆ COL2 (by rintro rfl; simp at hnd)
    (by rintro rfl; simp at hnd) (by omega)), ?_⟩
  · have e₅ : 300 * (u + onesOn (thinR J univ c) univ + 1) ≤ 300 * (u + onesOn J univ + 1) := by
      have := hnT; omega
    have e₆ : 300 * (u + onesOn (thinU J univ c) univ + 1) ≤ 300 * (u + onesOn J univ + 1) := by
      have := hnU; omega
    omega
  · refine ((((((f₁.mono hW fun B hB => ?_).trans (f₂.mono hW fun B hB => ?_)).trans
      (f₃.mono hW fun B hB => ?_)).trans (f₄.mono (fun x hx => ?_) fun B hB => ?_)).trans
      (f₅.mono (fun x hx => ?_) fun B hB => ?_)).trans (f₆.mono (fun x hx => ?_) fun B hB => ?_))
    all_goals first | omega | (simp only [win] at hx ⊢; omega)

/-- **The contract of Thin** (refinement lem::thin on the machine): on a symmetric compact
matrix `J`, the rows of `thin J univ c` and the kept colours `roundsOn J univ c 2`, in at most
`2200 (u + h + 1)` operations, with `80 (u + h + 1)` free cells. -/
theorem thinStage_wp {R : Procs} (hR : Contracts R) {w v e OFF ADJ COL OFF2 ADJ2 COL2 u : ℕ}
    {J : Mat u} {c : Fin u → ℕ} {σ : HState} (hJ : IsSymmOn J univ)
    (hp : StagePre v e OFF ADJ COL OFF2 ADJ2 COL2 J c σ)
    (hcap : σ.used + 80 * (u + onesOn J univ + 1) < 2 ^ w) :
    WP w (thinStage R v e OFF ADJ COL OFF2 ADJ2 COL2) (fun k τ =>
      k ≤ thinCost u (onesOn J univ) ∧ RowsAt (thin J univ c) OFF2 ADJ2 τ ∧
      τ.var (v + 3) = onesOn (thin J univ c) univ ∧ ColAt (roundsOn J univ c 2) COL2 τ ∧
      Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80) σ τ) σ := by
  obtain ⟨hu, hh, hrows, hcol, hlt, hoff2, hadj2, hcol2, hnd, hout, hdead⟩ := hp
  have hout' := hout
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout'
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := hout'
  have dl : ∀ i, i < 80 → e + i ∉ σ.live := fun i hi => (hdead i hi).1
  have da : ∀ i, i < 80 → σ.arr (e + i) = [] := fun i hi => (hdead i hi).2
  have l0 := dl 0 (by omega)
  have l1 := dl 1 (by omega)
  have l2 := dl 2 (by omega)
  have l3 := dl 3 (by omega)
  have l4 := dl 4 (by omega)
  have l5 := dl 5 (by omega)
  have z0 := da 0 (by omega)
  have z1 := da 1 (by omega)
  have z2 := da 2 (by omega)
  have z3 := da 3 (by omega)
  have z4 := da 4 (by omega)
  have z5 := da 5 (by omega)
  simp only [Nat.add_zero] at l0 z0
  suffices H : WP w (thinStage R v e OFF ADJ COL OFF2 ADJ2 COL2) (fun k τ =>
      (k ≤ thinCost u (onesOn J univ) ∧ RowsAt (thin J univ c) OFF2 ADJ2 τ ∧
        τ.var (v + 3) = onesOn (thin J univ c) univ ∧ ColAt (roundsOn J univ c 2) COL2 τ) ∧
      Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80) σ τ) σ from
    H.mono fun k τ ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩
  have hfree : ∀ (τ : HState) (B : ℕ), (B < e ∨ e + 80 ≤ B) →
      ((((((τ.free (e + 5)).free (e + 4)).free (e + 3)).free (e + 2)).free (e + 1)).free e).arr B =
        τ.arr B := by
    intro τ B hB
    simp only [HState.free_arr]
    split_ifs <;> first | omega | rfl
  unfold thinStage
  refine wp_scope_fr (N := u) l0 z0 hu (by omega) ?_
  refine wp_scope_fr (N := onesOn J univ) (by simp; omega) (by simpa using z1) (by simpa using hh)
    (by rw [HState.used_alloc _ l0]; omega) ?_
  refine wp_scope_fr (N := onesOn J univ) (by simp; omega) (by simpa using z2) (by simpa using hh)
    (by rw [HState.used_alloc _ (by simp; omega), HState.used_alloc _ l0]; omega) ?_
  refine wp_scope_fr (N := onesOn J univ) (by simp; omega) (by simpa using z3) (by simpa using hh)
    (by rw [HState.used_alloc _ (by simp; omega), HState.used_alloc _ (by simp; omega),
      HState.used_alloc _ l0]; omega) ?_
  refine wp_scope_fr (N := onesOn J univ) (by simp; omega) (by simpa using z4) (by simpa using hh)
    (by rw [HState.used_alloc _ (by simp; omega), HState.used_alloc _ (by simp; omega),
      HState.used_alloc _ (by simp; omega), HState.used_alloc _ l0]; omega) ?_
  refine wp_scope_fr (N := onesOn J univ) (by simp; omega) (by simpa using z5) (by simpa using hh)
    (by rw [HState.used_alloc _ (by simp; omega), HState.used_alloc _ (by simp; omega),
      HState.used_alloc _ (by simp; omega), HState.used_alloc _ (by simp; omega),
      HState.used_alloc _ l0]; omega) ?_
  set ρ := (((((σ.alloc e u).alloc (e + 1) (onesOn J univ)).alloc (e + 2) (onesOn J univ)).alloc
    (e + 3) (onesOn J univ)).alloc (e + 4) (onesOn J univ)).alloc (e + 5) (onesOn J univ) with hρ
  have ρa : ∀ B, (B < e ∨ e + 6 ≤ B) → ρ.arr B = σ.arr B := by
    intro B hB
    simp only [hρ, HState.alloc_arr]
    split_ifs <;> first | omega | rfl
  have ρu : ρ.used = σ.used + u + 5 * onesOn J univ := by
    rw [hρ, HState.used_alloc _ (by simp; omega), HState.used_alloc _ (by simp; omega),
      HState.used_alloc _ (by simp; omega), HState.used_alloc _ (by simp; omega),
      HState.used_alloc _ (by simp; omega), HState.used_alloc _ l0]
    omega
  have ρd : Dead (e + 16) 64 ρ := by
    intro i hi
    refine ⟨?_, ?_⟩
    · simp only [hρ, HState.alloc_live, List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        by simpa [Nat.add_assoc] using dl (16 + i) (by omega)⟩
    · rw [ρa (e + 16 + i) (by omega)]
      simpa [Nat.add_assoc] using da (16 + i) (by omega)
  refine (thinBody_wp hR hJ (ρ := ρ) (by simpa [hρ] using hu) (by simpa [hρ] using hh)
    (hrows.of_eq (ρa OFF (by omega)) (ρa ADJ (by omega))) (hcol.of_eq (ρa COL (by omega))) hlt
    (by rw [ρa OFF2 (by omega)]; exact hoff2) (by rw [ρa ADJ2 (by omega)]; exact hadj2)
    (by rw [ρa COL2 (by omega)]; exact hcol2) (by simp [hρ]) (by simp [hρ]) (by simp [hρ])
    (by simp [hρ]) (by simp [hρ]) (by simp [hρ]) hnd hout ρd (by omega)).mono ?_
  rintro k τ ⟨hk, hq, hv, hc, f⟩
  refine ⟨⟨?_, hq.of_eq (hfree τ OFF2 o3) (hfree τ ADJ2 o4), by simpa using hv,
    hc.of_eq (hfree τ COL2 o5)⟩, f⟩
  unfold thinCost
  omega

end GraphLinear.BlocksMachine
