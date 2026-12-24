import GraphLinear.BlocksMachine.RoundLists

/-!
# One counting round on rows on the machine

refinement def::blocks and lem::monotone on the machine: `roundStage` meets its contract
`RoundSpec` (`roundStage_spec`). Inside five scopes (the exact offsets `e`, `u + 1` cells; the
exact entries `e + 1`, their colours `e + 2` and the sorted colour lists `e + 3`, `h` cells each;
the shortlex ranks `e + 4`, `u` cells) it copies the offsets and the entries of the rows, writes
the colours of the entries, sorts the colour list of every row, ranks the sorted lists in
shortlex order and takes the dense ranks of the pairs (old colour, shortlex rank), which are the
new colours `round M univ c` (`round_eq_rankBy`). Count: `2` for the set-up, `2 u + 3 h + 6` for
the scopes, `5 u + 9`, `5 h + 4` for the copies, `6 h + 4` for the colours,
`55 h + 26 u + 42` for the sorting, at most `161 (2 u + h + 1)` for the shortlex ranks and
`77 u + 42` for the dense ranks and their copy: `432 u + 230 h + 270 ≤ 600 (u + h + 1)`
operations. Peak: `2 u + 3 h + 1` cells of the scopes and `16 (2 u + h + 1)` of the shortlex
ranking, within `64 (u + h + 1)`.
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Machine Structured Routines RoundSteps

namespace RoundRun

variable {w u : ℕ}

/-- The body of `roundStage` inside its five scopes. -/
def roundBody (v e OFF ADJ CI CO : ℕ) : Stmt :=
  .seq (copyN (v + 40) (v + 42) (v + 41) (v + 43) (v + 44) OFF e) <|
  .seq (copyN (v + 40) (v + 42) (v + 41) (v + 43) (v + 1) ADJ (e + 1)) <|
  .seq (colPass v (e + 1) CI (e + 2)) <|
  .seq (sortWithinBody (v + 50) v (v + 1) v e (e + 2) (e + 8) (e + 3)) <|
  .seq (listRankBody (v + 70) v (v + 1) v e (e + 3) (e + 16) (e + 4)) <|
  denseRank2Prog (v + 100) v v v CI (e + 4) (e + 36) (e + 37) (e + 38) (e + 39) (e + 40) (e + 41)
    (copyN (v + 40) (v + 42) (v + 41) (v + 43) v (e + 36) CO)

/-- The copies and the colours of the entries. -/
theorem prep_wp {v e OFF ADJ CI : ℕ} {M : Mat u} {c : Fin u → ℕ} {ρ : HState} {s : Stmt}
    {Q : ℕ → HState → Prop} (hh : ρ.var (v + 1) = onesOn M univ)
    (h44 : ρ.var (v + 44) = u + 1) (hrows : RowsAt M OFF ADJ ρ) (hcol : ColAt c CI ρ)
    (oO : OFF < e ∨ e + 64 ≤ OFF) (oA : ADJ < e ∨ e + 64 ≤ ADJ) (oC : CI < e ∨ e + 64 ≤ CI)
    (l0 : (ρ.arr e).length = u + 1) (l1 : (ρ.arr (e + 1)).length = onesOn M univ)
    (l2 : (ρ.arr (e + 2)).length = onesOn M univ) (hw : u + onesOn M univ + 2 < 2 ^ w)
    (hs : ∀ τ k₀, k₀ ≤ 5 * u + 11 * onesOn M univ + 17 →
      τ.arr e = tab (u + 1) (offs (rowsOf M)) → τ.arr (e + 2) = (colRows M c).flatten →
      Fr (win v 40 200) (fun B => e ≤ B ∧ B < e + 3) ρ τ →
      WP w s (fun k τ' => Q (k₀ + k) τ') τ) :
    WP w (.seq (copyN (v + 40) (v + 42) (v + 41) (v + 43) (v + 44) OFF e) <|
      .seq (copyN (v + 40) (v + 42) (v + 41) (v + 43) (v + 1) ADJ (e + 1)) <|
      .seq (colPass v (e + 1) CI (e + 2)) s) Q ρ := by
  have wv1 : ¬ win v 40 200 (v + 1) := by simp only [win]; omega
  rw [wp_seq]
  refine (copyN_wp (n := u + 1) (l := tab (u + 1) (offs (rowsOf M))) h44 (by omega)
    (length_tab _ _) hrows.off (by omega) (by omega) (by omega)).mono ?_
  rintro k₁ τ₁ ⟨hk₁, hp₁, f₁⟩
  have e₁ : τ₁.arr e = tab (u + 1) (offs (rowsOf M)) :=
    (hp₁.eq_of_length (by rw [length_tab, f₁.len, l0])).symm
  rw [wp_seq]
  refine (copyN_wp (n := onesOn M univ) (l := (rowsOf M).flatten)
    (by rw [f₁.var _ wv1, hh]) (by omega) (length_flatten_rowsOf M)
    (by rw [f₁.arr ADJ (by omega)]; exact hrows.adj) (by rw [f₁.len, l1]) (by omega)
    (by omega)).mono ?_
  rintro k₂ τ₂ ⟨hk₂, hp₂, f₂⟩
  have e₂ : τ₂.arr (e + 1) = (rowsOf M).flatten :=
    (hp₂.eq_of_length (by rw [length_flatten_rowsOf, f₂.len, f₁.len, l1])).symm
  rw [wp_seq]
  refine (colPass_wp (L := (rowsOf M).flatten) (f := natCol c)
    (by rw [f₂.var _ wv1, f₁.var _ wv1, hh]) (length_flatten_rowsOf M) (by rw [e₂])
    (fun y hy => ?_) (by rw [f₂.len, f₁.len, l2]) (by omega) (by omega) (by omega)).mono ?_
  · obtain ⟨l, hl, hyl⟩ := List.mem_flatten.1 hy
    rw [f₂.arr CI (by omega), f₁.arr CI (by omega)]
    exact colAt_get hcol (lt_of_mem_rowsOf l hl y hyl)
  rintro k₃ τ₃ ⟨hk₃, hp₃, f₃⟩
  rw [← flatten_colRows] at hp₃
  have e₃ : τ₃.arr (e + 2) = (colRows M c).flatten :=
    (hp₃.eq_of_length (by rw [length_flatten_colRows, f₃.len, f₂.len, f₁.len, l2])).symm
  have F : Fr (win v 40 200) (fun B => e ≤ B ∧ B < e + 3) ρ τ₃ :=
    ((f₁.mono (fun x hx => hx) fun B hB => by omega).trans
      (f₂.mono (fun x hx => hx) fun B hB => by omega)).trans
      (f₃.mono (fun x hx => hx) fun B hB => by omega)
  refine (hs τ₃ (k₁ + k₂ + k₃) (by omega) (by rw [f₃.arr e (by omega), f₂.arr e (by omega), e₁])
    e₃ F).mono fun k τ' h => ?_
  rwa [show k₁ + (k₂ + (k₃ + k)) = k₁ + k₂ + k₃ + k by omega]

/-- **The body of a round** on the allocated scratch arrays: the colours `round M univ c` into
`CO`, in at most `430 u + 227 h + 262` operations. -/
theorem body_wp {v e OFF ADJ CI CO : ℕ} {M : Mat u} {c : Fin u → ℕ} {ρ : HState}
    (hu : ρ.var v = u) (hh : ρ.var (v + 1) = onesOn M univ) (h44 : ρ.var (v + 44) = u + 1)
    (hrows : RowsAt M OFF ADJ ρ) (hcol : ColAt c CI ρ) (hc : ∀ x, c x < u)
    (hCO : u ≤ (ρ.arr CO).length) (hout : ∀ B ∈ [OFF, ADJ, CI, CO], B < e ∨ e + 64 ≤ B)
    (l0 : (ρ.arr e).length = u + 1) (l1 : (ρ.arr (e + 1)).length = onesOn M univ)
    (l2 : (ρ.arr (e + 2)).length = onesOn M univ) (l3 : (ρ.arr (e + 3)).length = onesOn M univ)
    (l4 : (ρ.arr (e + 4)).length = u) (hd : Dead (e + 5) 59 ρ)
    (hcap : ρ.used + 16 * (2 * u + onesOn M univ + 1) < 2 ^ w) :
    WP w (roundBody v e OFF ADJ CI CO) (fun k τ =>
      k ≤ 430 * u + 227 * onesOn M univ + 262 ∧ ColAt (round M univ c) CO τ ∧
      Fr (win v 40 200) (fun B => B = CO ∨ e ≤ B ∧ B < e + 64) ρ τ) ρ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
  obtain ⟨oO, oA, oC, oCO⟩ := hout
  have wv : ¬ win v 40 200 v := by simp only [win]; omega
  have wv1 : ¬ win v 40 200 (v + 1) := by simp only [win]; omega
  unfold roundBody
  refine prep_wp hh h44 hrows hcol oO oA oC l0 l1 l2 (by omega) fun τ₃ k₀ hk₀ e₀ e₂ F₃ => ?_
  -- the sorted colour lists into `e + 3`
  rw [wp_seq]
  refine (RoundRun.sort_wp hc (by rw [F₃.var v wv, hu]) (by rw [F₃.var _ wv1, hh]) e₀ e₂
    (by rw [F₃.len, l3]) ((hd.of_fr F₃).mono (by omega) (by omega))
    (by rw [F₃.used]; omega)).mono ?_
  rintro k₄ τ₄ ⟨hk₄, e₃, f₄⟩
  have F₄ : Fr (win v 40 200) (fun B => e ≤ B ∧ B < e + 64) ρ τ₄ :=
    (F₃.mono (fun x hx => hx) fun B hB => by omega).trans
      (f₄.mono (fun x hx => hx) fun B hB => by omega)
  -- the shortlex ranks into `e + 4`
  rw [wp_seq]
  refine (RoundRun.lists_wp hc (by rw [F₄.var v wv, hu]) (by rw [F₄.var _ wv1, hh])
    (by rw [f₄.arr e (by omega), e₀]) e₃ (by rw [F₄.len, l4])
    ((hd.of_fr F₄).mono (by omega) (by omega)) (by rw [F₄.used]; omega)).mono ?_
  rintro k₅ τ₅ ⟨hk₅, e₄, f₅⟩
  have F₅ : Fr (win v 40 200) (fun B => e ≤ B ∧ B < e + 64) ρ τ₅ :=
    F₄.trans (f₅.mono (fun x hx => hx) fun B hB => by omega)
  -- the dense ranks of the pairs into `CO`
  refine (RoundRun.rank_wp hc (by rw [F₅.var v wv, hu]) (hcol.of_eq (F₅.arr CI (by omega))) e₄
    (by rw [F₅.len]; exact hCO) oC oCO ((hd.of_fr F₅).mono (by omega) (by omega))
    (by rw [F₅.used]; omega)).mono ?_
  rintro k₆ τ₆ ⟨hk₆, hq, f₆⟩
  refine ⟨by omega, hq, ?_⟩
  exact (F₅.mono (fun x hx => hx) fun B hB => Or.inr hB).trans
    (f₆.mono (fun x hx => hx) fun B hB => by omega)

/-- The five scopes of a round around its body. -/
theorem scopes_wp {v e OFF ADJ CI CO : ℕ} {M : Mat u} {c : Fin u → ℕ} {σ : HState}
    (hu : σ.var v = u) (hh : σ.var (v + 1) = onesOn M univ) (h44 : σ.var (v + 44) = u + 1)
    (hrows : RowsAt M OFF ADJ σ) (hcol : ColAt c CI σ) (hc : ∀ x, c x < u)
    (hCO : u ≤ (σ.arr CO).length) (hout : ∀ B ∈ [OFF, ADJ, CI, CO], B < e ∨ e + 64 ≤ B)
    (hd : Dead e 64 σ) (hcap : σ.used + 64 * (u + onesOn M univ + 1) < 2 ^ w) :
    WP w (.scope e (v + 44) <| .scope (e + 1) (v + 1) <| .scope (e + 2) (v + 1) <|
      .scope (e + 3) (v + 1) <| .scope (e + 4) v <| roundBody v e OFF ADJ CI CO) (fun k τ =>
      k ≤ 432 * u + 230 * onesOn M univ + 268 ∧ ColAt (round M univ c) CO τ ∧
      Fr (win v 40 200) (fun B => B = CO ∨ e ≤ B ∧ B < e + 64) σ τ) σ := by
  set H := onesOn M univ with hH
  have hout' := hout
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout'
  obtain ⟨oO, oA, oC, oCO⟩ := hout'
  have dl : ∀ i, i < 64 → e + i ∉ σ.live := fun i hi => (hd i hi).1
  have da : ∀ i, i < 64 → σ.arr (e + i) = [] := fun i hi => (hd i hi).2
  have l0 := dl 0 (by omega)
  have z0 := da 0 (by omega)
  have z1 := da 1 (by omega)
  have z2 := da 2 (by omega)
  have z3 := da 3 (by omega)
  have z4 := da 4 (by omega)
  have l1 := dl 1 (by omega)
  have l2 := dl 2 (by omega)
  have l3 := dl 3 (by omega)
  have l4 := dl 4 (by omega)
  simp only [Nat.add_zero] at l0 z0
  suffices K : WP w (.scope e (v + 44) <| .scope (e + 1) (v + 1) <| .scope (e + 2) (v + 1) <|
      .scope (e + 3) (v + 1) <| .scope (e + 4) v <| roundBody v e OFF ADJ CI CO) (fun k τ =>
      (k ≤ 432 * u + 230 * H + 268 ∧ ColAt (round M univ c) CO τ) ∧
      Fr (win v 40 200) (fun B => B = CO ∨ e ≤ B ∧ B < e + 64) σ τ) σ from
    K.mono fun k τ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩
  refine wp_scope_fr (N := u + 1) l0 z0 h44 (by omega) ?_
  refine wp_scope_fr (N := H) (by simp [l1]) (by simpa using z1) (by simpa using hh)
    (by rw [HState.used_alloc _ l0]; omega) ?_
  refine wp_scope_fr (N := H) (by simp [l2]) (by simpa using z2) (by simpa using hh)
    (by rw [HState.used_alloc _ (by simp [l1]), HState.used_alloc _ l0]; omega) ?_
  refine wp_scope_fr (N := H) (by simp [l3]) (by simpa using z3) (by simpa using hh)
    (by rw [HState.used_alloc _ (by simp [l2]), HState.used_alloc _ (by simp [l1]),
      HState.used_alloc _ l0]; omega) ?_
  refine wp_scope_fr (N := u) (by simp [l4]) (by simpa using z4) (by simpa using hu)
    (by rw [HState.used_alloc _ (by simp [l3]), HState.used_alloc _ (by simp [l2]),
      HState.used_alloc _ (by simp [l1]), HState.used_alloc _ l0]; omega) ?_
  set ρ := ((((σ.alloc e (u + 1)).alloc (e + 1) H).alloc (e + 2) H).alloc (e + 3) H).alloc
    (e + 4) u with hρ
  have ρa : ∀ B, (B < e ∨ e + 5 ≤ B) → ρ.arr B = σ.arr B := by
    intro B hB
    simp only [hρ, HState.alloc_arr]
    split_ifs <;> first | omega | rfl
  have ρu : ρ.used = σ.used + 2 * u + 3 * H + 1 := by
    rw [hρ, HState.used_alloc _ (by simp [l4]), HState.used_alloc _ (by simp [l3]),
      HState.used_alloc _ (by simp [l2]), HState.used_alloc _ (by simp [l1]),
      HState.used_alloc _ l0]
    omega
  have ρd : Dead (e + 5) 59 ρ := by
    intro i hi
    refine ⟨?_, ?_⟩
    · simp only [hρ, HState.alloc_live, List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, by omega, by omega,
        by simpa [Nat.add_assoc] using dl (5 + i) (by omega)⟩
    · rw [ρa (e + 5 + i) (by omega)]
      simpa [Nat.add_assoc] using da (5 + i) (by omega)
  have hfree : ∀ (τ : HState), (((((τ.free (e + 4)).free (e + 3)).free (e + 2)).free
      (e + 1)).free e).arr CO = τ.arr CO := by
    intro τ
    simp only [HState.free_arr]
    split_ifs <;> first | omega | rfl
  refine (body_wp (ρ := ρ) (by simpa [hρ] using hu) (by simpa [hρ] using hh)
    (by simpa [hρ] using h44) (hrows.of_eq (ρa OFF (by omega)) (ρa ADJ (by omega)))
    (hcol.of_eq (ρa CI (by omega))) hc (by rw [ρa CO (by omega)]; exact hCO) hout
    (by simp [hρ]) (by simp [hρ, hH]) (by simp [hρ, hH]) (by simp [hρ, hH]) (by simp [hρ]) ρd
    (by omega)).mono ?_
  rintro k τ ⟨hk, hq, f⟩
  refine ⟨⟨by omega, ?_⟩, f⟩
  unfold ColAt
  rw [hfree]
  exact hq

end RoundRun

open RoundRun in
/-- **One round on rows** meets its contract: at most `432 u + 230 h + 270 ≤ 600 (u + h + 1)`
operations, peak `2 u + 3 h + 1 + 16 (2 u + h + 1) ≤ 64 (u + h + 1)` cells. -/
theorem roundStage_spec : RoundSpec roundStage := by
  intro w v e OFF ADJ CI CO u M c σ hu hh hrows hcol hc hCO hne1 hne2 hne3 hout hdead hcap
  have hout' := hout
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout'
  obtain ⟨oO, oA, oC, oCO⟩ := hout'
  have hval : AluOp.eval .add ((σ.setVar (v + 41) 1).var v) ((σ.setVar (v + 41) 1).var (v + 41)) =
      u + 1 := by
    simp [AluOp.eval, hu]
  unfold roundStage
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu, hval]
  refine ⟨by omega, ?_⟩
  set σ₂ := (σ.setVar (v + 41) 1).setVar (v + 44) (u + 1) with hσ₂
  have F : Fr (win v 40 200) (fun B => B = CO ∨ e ≤ B ∧ B < e + 64) σ σ₂ :=
    (Fr.setVar _ (by simp only [win]; omega) _).trans (Fr.setVar _ (by simp only [win]; omega) _)
  refine (scopes_wp (σ := σ₂) (by rw [F.var v (by simp only [win]; omega), hu])
    (by rw [F.var _ (by simp only [win]; omega), hh]) (by simp [hσ₂])
    (hrows.of_eq (F.arr OFF (by omega)) (F.arr ADJ (by omega))) (hcol.of_eq (F.arr CI (by omega)))
    hc (by rw [F.len]; exact hCO) hout (hdead.of_fr F) (by rw [F.used]; exact hcap)).mono ?_
  rintro k τ ⟨hk, hq, f⟩
  exact ⟨by omega, hq, F.trans f⟩

end GraphLinear.BlocksMachine
