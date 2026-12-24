import GraphLinear.BlocksMachine.Rounds

/-!
# The contract of Cut on the machine

refinement def::cut and lem::cut on the machine: after its rounds, `cutStage` computes the row
indices, the change of majority with the cells of `Q_t`, the clearing with the cells of
`Q_{5t}` and the symmetrization by `Q_{5t+1}` (`cutChanges_wp`). From routines meeting
`Contracts`, it writes the rows of `cut A univ c t`, their number of ones and the kept colours
`roundsOn A univ c (5 t + 1)`, in at most `cutCost t u h = (3200 t + 2200) (u + h + 1)`
operations with `80 (u + h + 1)` free cells (`cutStage_wp`). `A` need not be symmetric.
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured

/-- The changes of `cutStage`, after its rounds. -/
theorem cutChanges_wp {R : Procs} (hR : Contracts R) {w v e OFF ADJ COL OFF2 ADJ2 COL2 u t : ℕ}
    {A : Mat u} {c : Fin u → ℕ} {ρ : HState}
    (hu : ρ.var v = u) (hh : ρ.var (v + 1) = onesOn A univ) (hrows : RowsAt A OFF ADJ ρ)
    (q₂ : ColAt (roundsOn A univ c t) (e + 2) ρ) (q₃ : ColAt (roundsOn A univ c (5 * t)) (e + 3) ρ)
    (q₄ : ColAt (roundsOn A univ c (5 * t + 1)) COL2 ρ) (hlt : ∀ x, c x < u)
    (hoff2 : u + 1 ≤ (ρ.arr OFF2).length) (hadj2 : 2 * onesOn A univ ≤ (ρ.arr ADJ2).length)
    (hl4 : onesOn A univ ≤ (ρ.arr (e + 4)).length) (hl5 : onesOn A univ ≤ (ρ.arr (e + 5)).length)
    (hl6 : onesOn A univ ≤ (ρ.arr (e + 6)).length) (hl7 : onesOn A univ ≤ (ρ.arr (e + 7)).length)
    (hl8 : onesOn A univ ≤ (ρ.arr (e + 8)).length)
    (hnd : [OFF, ADJ, COL, OFF2, ADJ2, COL2].Nodup)
    (hout : ∀ B ∈ [OFF, ADJ, COL, OFF2, ADJ2, COL2], B < e ∨ e + 80 ≤ B)
    (hdead : Dead (e + 16) 64 ρ) (hcap : ρ.used + 64 * (u + onesOn A univ + 1) < 2 ^ w) :
    WP w (cutChanges R v e OFF ADJ COL2 OFF2 ADJ2)
    (fun k τ => k ≤ 910 * (u + onesOn A univ + 1) ∧
      RowsAt (cut A univ c t) OFF2 ADJ2 τ ∧
      τ.var (v + 3) = onesOn (cut A univ c t) univ ∧
      ColAt (roundsOn A univ c (5 * t + 1)) COL2 τ ∧
      Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80) ρ τ) ρ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := hout
  have W40 : ∀ x, win v 40 200 x → win v 3 200 x := fun x hx => by
    simp only [win] at hx ⊢; omega
  have xv : ¬ win v 40 200 v := by simp only [win]; omega
  have xv1 : ¬ win v 40 200 (v + 1) := by simp only [win]; omega
  have xv3 : ¬ win v 40 200 (v + 3) := by simp only [win]; omega
  have xv5 : ¬ win v 40 200 (v + 5) := by simp only [win]; omega
  have xv6 : ¬ win v 40 200 (v + 6) := by simp only [win]; omega
  have hn1 : onesOn (cutR A univ c t) univ ≤ onesOn A univ := onesOn_rowMaj_le A _
  have hn2 : onesOn (cutC A univ c t) univ ≤ onesOn A univ :=
    (onesOn_rowClear_le _ _).trans hn1
  -- the row indices of `A` into `e + 4`
  unfold cutChanges
  rw [wp_seq]
  refine (hR.rowIdx w v OFF ADJ (e + 4) u A ρ hu hh hrows hl4 (by omega) (by omega)).mono ?_
  rintro k₁ τ₁ ⟨hk₁, hq₁, f₁⟩
  have p₁ : PairsAt A (v + 1) (e + 4) ADJ τ₁ :=
    (hrows.of_eq (f₁.arr OFF (by omega)) (f₁.arr ADJ (by omega))).pairsAt
      (by rw [f₁.var _ xv1, hh]) hq₁
  -- the change of majority with the cells of `Q_t`: the pairs of `cutR` into `e + 5, e + 6`
  rw [wp_seq]
  refine (hR.block w true v (e + 16) (v + 1) (e + 4) ADJ (e + 2) (v + 5) (e + 5) (e + 6) u A
    (roundsOn A univ c t) τ₁ (by rw [f₁.var v xv, hu]) p₁ (q₂.of_eq (f₁.arr _ (by omega)))
    (roundsOn_lt A hlt t) (by rw [f₁.len]; exact hl5) (by rw [f₁.len]; exact hl6) (by omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega) (by omega) xv5 xv1 (hdead.of_fr f₁) (by rw [f₁.used]; omega)).mono ?_
  rintro k₂ τ₂ ⟨hk₂, hq₂, f₂⟩
  have p₂ : PairsAt (cutR A univ c t) (v + 5) (e + 5) (e + 6) τ₂ := hq₂
  -- the clearing with the cells of `Q_{5t}`: the pairs of `cutC` into `e + 7, e + 8`
  rw [wp_seq]
  refine (hR.block w false v (e + 16) (v + 5) (e + 5) (e + 6) (e + 3) (v + 6) (e + 7) (e + 8) u
    (cutR A univ c t) (roundsOn A univ c (5 * t)) τ₂
    (by rw [f₂.var v (by simp only [win]; omega), f₁.var v xv, hu]) p₂
    ((q₃.of_eq (f₁.arr _ (by omega))).of_eq (f₂.arr _ (by omega))) (roundsOn_lt A hlt _)
    (le_trans hn1 (by rw [f₂.len, f₁.len]; exact hl7))
    (le_trans hn1 (by rw [f₂.len, f₁.len]; exact hl8)) (by omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega) (by omega) xv6 xv5 ((hdead.of_fr f₁).of_fr f₂)
    (by rw [f₂.used, f₁.used]; omega)).mono ?_
  rintro k₃ τ₃ ⟨hk₃, hq₃, f₃⟩
  have p₃ : PairsAt (cutC A univ c t) (v + 6) (e + 7) (e + 8) τ₃ := hq₃
  have c₃ : ColAt (roundsOn A univ c (5 * t + 1)) COL2 τ₃ :=
    ((q₄.of_eq (f₁.arr _ (by omega))).of_eq (f₂.arr _ (by omega))).of_eq (f₃.arr _ (by omega))
  -- the symmetrization by `Q_{5t+1}`: the rows of `cut A univ c t` into `OFF2`, `ADJ2`
  refine (hR.sym w v (e + 16) (v + 6) (e + 7) (e + 8) COL2 OFF2 ADJ2 (v + 3) u
    (cutC A univ c t) (roundsOn A univ c (5 * t + 1)) τ₃
    (by rw [f₃.var v (by simp only [win]; omega), f₂.var v (by simp only [win]; omega),
      f₁.var v xv, hu]) p₃ c₃ (roundsOn_lt A hlt _)
    (by rw [f₃.len, f₂.len, f₁.len]; exact hoff2)
    (le_trans (Nat.mul_le_mul_left 2 hn2) (by rw [f₃.len, f₂.len, f₁.len]; exact hadj2))
    (by rintro rfl; simp at hnd)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨by omega, by omega, by rintro rfl; simp at hnd⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨by omega, by omega, by rintro rfl; simp at hnd⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega) (by omega) xv3 xv6 (((hdead.of_fr f₁).of_fr f₂).of_fr f₃)
    (by rw [f₃.used, f₂.used, f₁.used]; omega)).mono ?_
  rintro k₄ τ₄ ⟨hk₄, hq₄, hv₄, f₄⟩
  refine ⟨?_, hq₄, hv₄, c₃.of_eq (f₄.arr _ (by
      simp only [not_or, not_and, not_lt]
      exact ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, fun h => by omega⟩)), ?_⟩
  · have c3 : 300 * (u + onesOn (cutR A univ c t) univ + 1) ≤ 300 * (u + onesOn A univ + 1) := by
      omega
    have c4 : 300 * (u + onesOn (cutC A univ c t) univ + 1) ≤ 300 * (u + onesOn A univ + 1) := by
      omega
    omega
  · exact ((((f₁.mono W40 fun B hB => by omega).trans
      (f₂.mono (fun x hx => by simp only [win] at hx ⊢; omega) fun B hB => by omega)).trans
      (f₃.mono (fun x hx => by simp only [win] at hx ⊢; omega) fun B hB => by omega)).trans
      (f₄.mono (fun x hx => by simp only [win] at hx ⊢; omega) fun B hB => by omega))

set_option maxHeartbeats 800000 in
/-- **The contract of Cut** (refinement lem::cut on the machine): for `1 ≤ t` (in `v + 2`), the
rows of `cut A univ c t` and the kept colours `roundsOn A univ c (5 t + 1)`, in at most
`(3200 t + 2200) (u + h + 1) ≤ 5400 t (u + h + 1)` operations, with `80 (u + h + 1)` free
cells. `A` need not be symmetric. -/
theorem cutStage_wp {R : Procs} (hR : Contracts R) {w v e OFF ADJ COL OFF2 ADJ2 COL2 u t : ℕ}
    {A : Mat u} {c : Fin u → ℕ} {σ : HState}
    (hp : StagePre v e OFF ADJ COL OFF2 ADJ2 COL2 A c σ) (ht : σ.var (v + 2) = t)
    (ht1 : 1 ≤ t) (htw : 5 * t + 2 < 2 ^ w)
    (hcap : σ.used + 80 * (u + onesOn A univ + 1) < 2 ^ w) :
    WP w (cutStage R v e OFF ADJ COL OFF2 ADJ2 COL2) (fun k τ =>
      k ≤ cutCost t u (onesOn A univ) ∧ RowsAt (cut A univ c t) OFF2 ADJ2 τ ∧
      τ.var (v + 3) = onesOn (cut A univ c t) univ ∧
      ColAt (roundsOn A univ c (5 * t + 1)) COL2 τ ∧
      Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80) σ τ) σ := by
  obtain ⟨hu, hh, hrows, hcol, hlt, hoff2, hadj2, hcol2, hnd, hout, hdead⟩ := hp
  have hout' := hout
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout'
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := hout'
  have dl : ∀ i, i < 80 → e + i ∉ σ.live := fun i hi => (hdead i hi).1
  have da : ∀ i, i < 80 → σ.arr (e + i) = [] := fun i hi => (hdead i hi).2
  have l0 := dl 0 (by omega)
  have z0 := da 0 (by omega)
  simp only [Nat.add_zero] at l0 z0
  suffices H : WP w (cutStage R v e OFF ADJ COL OFF2 ADJ2 COL2) (fun k τ =>
      (k ≤ cutCost t u (onesOn A univ) ∧ RowsAt (cut A univ c t) OFF2 ADJ2 τ ∧
        τ.var (v + 3) = onesOn (cut A univ c t) univ ∧
        ColAt (roundsOn A univ c (5 * t + 1)) COL2 τ) ∧
      Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80) σ τ) σ from
    H.mono fun k τ ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩
  have hfree : ∀ (τ : HState) (B : ℕ), (B < e ∨ e + 80 ≤ B) →
      (((((((((τ.free (e + 8)).free (e + 7)).free (e + 6)).free (e + 5)).free (e + 4)).free
        (e + 3)).free (e + 2)).free (e + 1)).free e).arr B = τ.arr B := by
    intro τ B hB
    simp only [HState.free_arr]
    split_ifs <;> first | omega | rfl
  have hl : ∀ i, 1 ≤ i → i < 80 → ∀ (ρ : HState), ρ.live = σ.live → e + i ∉ ρ.live :=
    fun i h1 h2 ρ hρ => by rw [hρ]; exact dl i h2
  unfold cutStage
  refine wp_scope_fr (N := u) l0 z0 hu (by omega) ?_
  refine wp_scope_fr (N := u) (by live_tac; exact ⟨by omega, dl 1 (by omega)⟩)
    (by simpa using da 1 (by omega)) (by simpa using hu)
    (by rw [HState.used_alloc _ l0]; omega) ?_
  refine wp_scope_fr (N := u) (by live_tac; exact ⟨by omega, by omega, dl 2 (by omega)⟩)
    (by simpa using da 2 (by omega)) (by simpa using hu)
    (by rw [HState.used_alloc _ (by live_tac; exact ⟨by omega, dl 1 (by omega)⟩),
      HState.used_alloc _ l0]; omega) ?_
  refine wp_scope_fr (N := u) (by live_tac; exact ⟨by omega, by omega, by omega, dl 3 (by omega)⟩)
    (by simpa using da 3 (by omega)) (by simpa using hu)
    (by rw [HState.used_alloc _ (by live_tac; exact ⟨by omega, by omega, dl 2 (by omega)⟩),
      HState.used_alloc _ (by live_tac; exact ⟨by omega, dl 1 (by omega)⟩),
      HState.used_alloc _ l0]; omega) ?_
  set σ₄ := (((σ.alloc e u).alloc (e + 1) u).alloc (e + 2) u).alloc (e + 3) u with hσ₄
  have σ₄u : σ₄.used = σ.used + 4 * u := by
    rw [hσ₄,
      HState.used_alloc _ (by live_tac; exact ⟨by omega, by omega, by omega, dl 3 (by omega)⟩),
      HState.used_alloc _ (by live_tac; exact ⟨by omega, by omega, dl 2 (by omega)⟩),
      HState.used_alloc _ (by live_tac; exact ⟨by omega, dl 1 (by omega)⟩),
      HState.used_alloc _ l0]
    omega
  have σ₄l : ∀ i, 4 ≤ i → i < 80 → e + i ∉ σ₄.live := fun i h1 h2 => by
    rw [hσ₄]
    simp only [HState.alloc_live, List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, by omega, dl i h2⟩
  have σ₄a : ∀ i, 4 ≤ i → i < 80 → σ₄.arr (e + i) = [] := fun i h1 h2 => by
    rw [hσ₄]
    simp only [HState.alloc_arr]
    split_ifs <;> first | omega | exact da i h2
  refine wp_scope_fr (N := onesOn A univ) (σ₄l 4 (by omega) (by omega))
    (σ₄a 4 (by omega) (by omega)) (by simpa [hσ₄] using hh) (by omega) ?_
  refine wp_scope_fr (N := onesOn A univ)
    (by live_tac; exact ⟨by omega, σ₄l 5 (by omega) (by omega)⟩)
    (by simpa using σ₄a 5 (by omega) (by omega)) (by simpa [hσ₄] using hh)
    (by rw [HState.used_alloc _ (σ₄l 4 (by omega) (by omega))]; omega) ?_
  refine wp_scope_fr (N := onesOn A univ)
    (by live_tac; exact ⟨by omega, by omega, σ₄l 6 (by omega) (by omega)⟩)
    (by simpa using σ₄a 6 (by omega) (by omega)) (by simpa [hσ₄] using hh)
    (by rw [HState.used_alloc _ (by live_tac; exact ⟨by omega, σ₄l 5 (by omega) (by omega)⟩),
      HState.used_alloc _ (σ₄l 4 (by omega) (by omega))]; omega) ?_
  refine wp_scope_fr (N := onesOn A univ)
    (by live_tac; exact ⟨by omega, by omega, by omega, σ₄l 7 (by omega) (by omega)⟩)
    (by simpa using σ₄a 7 (by omega) (by omega)) (by simpa [hσ₄] using hh)
    (by rw [HState.used_alloc _
        (by live_tac; exact ⟨by omega, by omega, σ₄l 6 (by omega) (by omega)⟩),
      HState.used_alloc _ (by live_tac; exact ⟨by omega, σ₄l 5 (by omega) (by omega)⟩),
      HState.used_alloc _ (σ₄l 4 (by omega) (by omega))]; omega) ?_
  refine wp_scope_fr (N := onesOn A univ)
    (by live_tac; exact ⟨by omega, by omega, by omega, by omega, σ₄l 8 (by omega) (by omega)⟩)
    (by simpa using σ₄a 8 (by omega) (by omega)) (by simpa [hσ₄] using hh)
    (by rw [HState.used_alloc _
        (by live_tac; exact ⟨by omega, by omega, by omega, σ₄l 7 (by omega) (by omega)⟩),
      HState.used_alloc _ (by live_tac; exact ⟨by omega, by omega, σ₄l 6 (by omega) (by omega)⟩),
      HState.used_alloc _ (by live_tac; exact ⟨by omega, σ₄l 5 (by omega) (by omega)⟩),
      HState.used_alloc _ (σ₄l 4 (by omega) (by omega))]; omega) ?_
  set ρ := ((((σ₄.alloc (e + 4) (onesOn A univ)).alloc (e + 5) (onesOn A univ)).alloc (e + 6)
    (onesOn A univ)).alloc (e + 7) (onesOn A univ)).alloc (e + 8) (onesOn A univ) with hρ
  have ρa : ∀ B, (B < e ∨ e + 9 ≤ B) → ρ.arr B = σ.arr B := by
    intro B hB
    rw [hρ, hσ₄]
    simp only [HState.alloc_arr]
    split_ifs <;> first | omega | rfl
  have ρu : ρ.used = σ.used + 4 * u + 5 * onesOn A univ := by
    rw [hρ, HState.used_alloc _
        (by live_tac; exact ⟨by omega, by omega, by omega, by omega, σ₄l 8 (by omega) (by omega)⟩),
      HState.used_alloc _
        (by live_tac; exact ⟨by omega, by omega, by omega, σ₄l 7 (by omega) (by omega)⟩),
      HState.used_alloc _ (by live_tac; exact ⟨by omega, by omega, σ₄l 6 (by omega) (by omega)⟩),
      HState.used_alloc _ (by live_tac; exact ⟨by omega, σ₄l 5 (by omega) (by omega)⟩),
      HState.used_alloc _ (σ₄l 4 (by omega) (by omega)), σ₄u]
    omega
  have ρd : Dead (e + 16) 64 ρ := by
    intro i hi
    refine ⟨?_, ?_⟩
    · rw [hρ]
      simp only [HState.alloc_live, List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, by omega, by omega,
        σ₄l (16 + i) (by omega) (by omega) |> fun h => by simpa [Nat.add_assoc] using h⟩
    · rw [ρa (e + 16 + i) (by omega)]
      simpa [Nat.add_assoc] using da (16 + i) (by omega)
  have ρv : ρ.var = σ.var := by rw [hρ, hσ₄]; simp only [HState.alloc_var]
  have ρl : ∀ i, i < 9 → (ρ.arr (e + i)).length = if i < 4 then u else onesOn A univ := by
    intro i hi
    rw [hρ, hσ₄]
    simp only [HState.alloc_arr]
    interval_cases i <;> simp
  refine cutRounds_wp hR (ρ := ρ) (by rw [ρv]; exact hu) (by rw [ρv]; exact hh)
    (by rw [ρv]; exact ht) htw (hrows.of_eq (ρa OFF (by omega)) (ρa ADJ (by omega)))
    (hcol.of_eq (ρa COL (by omega))) hlt (by rw [ρa COL2 (by omega)]; exact hcol2)
    (by simpa using (ρl 0 (by omega)).ge) (by simpa using (ρl 1 (by omega)).ge)
    (by simpa using (ρl 2 (by omega)).ge) (by simpa using (ρl 3 (by omega)).ge) hnd hout ρd
    (by omega) ?_
  intro c₀ τ hc₀ q₂ q₃ q₄ F
  have τv : ∀ x, ¬ win v 3 200 x → τ.var x = σ.var x := fun x hx => by
    rw [F.var x hx, ρv]
  refine (cutChanges_wp hR (ρ := τ) (t := t) (by rw [τv v (by simp only [win]; omega), hu])
    (by rw [τv _ (by simp only [win]; omega), hh])
    ((hrows.of_eq (ρa OFF (by omega)) (ρa ADJ (by omega))).of_eq
      (F.arr OFF (by
        simp only [not_or, not_and, not_lt]
        exact ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd,
          by rintro rfl; simp at hnd, fun h => by omega⟩))
      (F.arr ADJ (by
        simp only [not_or, not_and, not_lt]
        exact ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd,
          by rintro rfl; simp at hnd, fun h => by omega⟩)))
    q₂ q₃ q₄ hlt (by rw [F.len, ρa OFF2 (by omega)]; exact hoff2)
    (by rw [F.len, ρa ADJ2 (by omega)]; exact hadj2)
    (by rw [F.len]; simpa using (ρl 4 (by omega)).ge)
    (by rw [F.len]; simpa using (ρl 5 (by omega)).ge)
    (by rw [F.len]; simpa using (ρl 6 (by omega)).ge)
    (by rw [F.len]; simpa using (ρl 7 (by omega)).ge)
    (by rw [F.len]; simpa using (ρl 8 (by omega)).ge) hnd hout (ρd.of_fr F)
    (by rw [F.used]; omega)).mono ?_
  rintro k τ' ⟨hk, hq, hv, hc, f⟩
  refine ⟨⟨?_, hq.of_eq (hfree τ' OFF2 o3) (hfree τ' ADJ2 o4), by simpa using hv,
    hc.of_eq (hfree τ' COL2 o5)⟩, F.trans f⟩
  have hS : t ≤ t * (u + onesOn A univ + 1) := Nat.le_mul_of_pos_right t (by omega)
  have e1 : cutCost t u (onesOn A univ) =
      3200 * (t * (u + onesOn A univ + 1)) + 2200 * (u + onesOn A univ + 1) := by
    unfold cutCost; ring
  rw [e1]
  omega

end GraphLinear.BlocksMachine
