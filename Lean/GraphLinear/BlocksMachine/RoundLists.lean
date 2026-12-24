import GraphLinear.BlocksMachine.RoundData
import GraphLinear.BlocksMachine.RoundKeys
import GraphLinear.BlocksMachine.RoundSteps
import GraphLinear.Structured.Scopes

/-!
# The sorting and the ranking steps of a counting round on rows

The three last steps of `roundStage`, each with its exact or bounded cost and its frame `Fr`:
`sort_wp` sorts the colour lists of the rows (`sortWithinBody`, `55 h + 26 u + 42`
operations), `lists_wp` ranks the sorted lists in shortlex order (`listRankBody`, at most
`161 (2 u + h + 1)`), and `rank_wp` takes the dense ranks of the pairs (old colour, shortlex
rank) and copies them, the new colours `round M univ c`, into `CO` (`denseRank2Prog` and a copy,
at most `77 u + 42`).
-/

namespace GraphLinear.BlocksMachine.RoundRun

open Finset Blocks Structured Routines RoundSteps RoundKeys

variable {w u : ℕ}

/-- **The sorted colour lists**: `sortWithinBody` writes `(colLists M c).flatten` into `e + 3`,
in `55 h + 26 u + 42` operations, with the variables `v + 50, …, v + 61` and the scratch arrays
`e + 8, …, e + 15`. -/
theorem sort_wp {v e : ℕ} {M : Mat u} {c : Fin u → ℕ} {ρ : HState} (hc : ∀ x, c x < u)
    (hu : ρ.var v = u) (hh : ρ.var (v + 1) = onesOn M univ)
    (h0 : ρ.arr e = tab (u + 1) (offs (rowsOf M))) (h2 : ρ.arr (e + 2) = (colRows M c).flatten)
    (l3 : (ρ.arr (e + 3)).length = onesOn M univ) (hd : Dead (e + 8) 8 ρ)
    (hcap : ρ.used + 8 * (2 * u + onesOn M univ + 1) < 2 ^ w) :
    WP w (sortWithinBody (v + 50) v (v + 1) v e (e + 2) (e + 8) (e + 3)) (fun k τ =>
      k = 55 * onesOn M univ + 26 * u + 42 ∧ τ.arr (e + 3) = (colLists M c).flatten ∧
      Fr (win v 40 200) (fun B => B = e + 3 ∨ e + 8 ≤ B ∧ B ≤ e + 15) ρ τ) ρ := by
  have hfl := length_flatten_colRows M c
  refine (WP.dead_nil (sortWithinBody_wp (M := u) (ls := colRows M c) (lt_colRows hc)
    (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun B h₁ h₂ => (dead_at hd h₁ (by omega)).1) (by rw [length_colRows, hfl]; omega)
    (by rw [hu, length_colRows]) (by rw [hh, hfl]) hu
    (by rw [h0, length_colRows, offs_congr (map_length_colRows M c)]) h2
    (by rw [l3, hfl]))).mono fun k τ ⟨⟨hk, hO, K, hL, _⟩, hD⟩ => ?_
  rw [← colLists_eq] at hO
  refine ⟨by rw [hk, hfl, length_colRows]; ring, hO, fr_of_keeps K hL (fun C hC => ?_)
    (fun x hx => by simp only [win]; omega) fun C hC => hC⟩
  rcases hC with rfl | ⟨h₁, h₂⟩
  · rw [hO, l3, length_flatten_colLists]
  · have hC := dead_at hd h₁ (by omega)
    rw [hD C hC.1 hC.2, hC.2]

/-- **The shortlex ranks** of the sorted colour lists: `listRankBody` writes
`tab u (lsRank (colLists M c))` into `e + 4`, in at most `161 (2 u + h + 1)` operations, with the
variables `v + 70, …, v + 89` and the scratch arrays `e + 16, …, e + 35`. -/
theorem lists_wp {v e : ℕ} {M : Mat u} {c : Fin u → ℕ} {ρ : HState} (hc : ∀ x, c x < u)
    (hu : ρ.var v = u) (hh : ρ.var (v + 1) = onesOn M univ)
    (h0 : ρ.arr e = tab (u + 1) (offs (rowsOf M))) (h3 : ρ.arr (e + 3) = (colLists M c).flatten)
    (l4 : (ρ.arr (e + 4)).length = u) (hd : Dead (e + 16) 20 ρ)
    (hcap : ρ.used + 16 * (2 * u + onesOn M univ + 1) < 2 ^ w) :
    WP w (listRankBody (v + 70) v (v + 1) v e (e + 3) (e + 16) (e + 4)) (fun k τ =>
      k ≤ 161 * (2 * u + onesOn M univ + 1) ∧ τ.arr (e + 4) = tab u (lsRank (colLists M c)) ∧
      Fr (win v 40 200) (fun B => B = e + 4 ∨ e + 16 ≤ B ∧ B ≤ e + 35) ρ τ) ρ := by
  have hfl := length_flatten_colLists M c
  refine (WP.dead_nil (listRankBody_wp (M := u) (ls := colLists M c) (lt_colLists hc)
    (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun B h₁ h₂ => (dead_at hd h₁ (by omega)).1) (by rw [length_colLists, hfl]; omega)
    (by rw [hu, length_colLists]) (by rw [hh, hfl]) hu
    (by rw [h0, length_colLists, offs_congr (map_length_colLists M c)]) h3
    (by rw [l4, length_colLists]))).mono fun k τ ⟨⟨hk, hR, K, hL, _⟩, hD⟩ => ?_
  rw [length_colLists] at hR
  refine ⟨by rw [length_colLists, hfl] at hk; omega, hR, fr_of_keeps K hL (fun C hC => ?_)
    (fun x hx => by simp only [win]; omega) fun C hC => hC⟩
  rcases hC with rfl | ⟨h₁, h₂⟩
  · rw [hR, l4, length_tab]
  · have hC := dead_at hd h₁ (by omega)
    rw [hD C hC.1 hC.2, hC.2]

/-- The ranking step before the release of its arrays. -/
theorem rank_wp_keeps {v e CI CO : ℕ} {M : Mat u} {c : Fin u → ℕ} {ρ : HState}
    (hc : ∀ x, c x < u) (hu : ρ.var v = u) (hcol : ColAt c CI ρ)
    (h4 : ρ.arr (e + 4) = tab u (lsRank (colLists M c))) (hCO : u ≤ (ρ.arr CO).length)
    (hCI : CI < e ∨ e + 64 ≤ CI) (hCOe : CO < e ∨ e + 64 ≤ CO) (hd : Dead (e + 36) 6 ρ)
    (hcap : ρ.used + 6 * u + 1 < 2 ^ w) :
    WP w (denseRank2Prog (v + 100) v v v CI (e + 4) (e + 36) (e + 37) (e + 38) (e + 39) (e + 40)
      (e + 41) (copyN (v + 40) (v + 42) (v + 41) (v + 43) v (e + 36) CO)) (fun k τ =>
      k ≤ 77 * u + 42 ∧ ColAt (round M univ c) CO τ ∧
      Keeps (win v 40 200) (fun B => B = CO ∨ e + 36 ≤ B ∧ B ≤ e + 41) ρ τ ∧
      τ.live = ρ.live ∧ (τ.arr CO).length = (ρ.arr CO).length) ρ := by
  set k₁ : ℕ → ℕ := fun i => (ρ.arr CI)[i]?.getD 0 with hk₁
  have hk : ∀ x, x < u → k₁ x = natCol c x := fun x hx => (colAt_get hcol hx).2
  have hm : u ≤ (ρ.arr CI).length := by
    obtain ⟨r, hr⟩ := hcol
    rw [← hr, List.length_append, List.length_ofFn]
    omega
  refine denseRank2Prog_wp_len (m₁ := (ρ.arr CI).length) (m₂ := u) (N := u) (K₁ := u) (K₂ := u)
    (k₁ := k₁) (k₂ := lsRank (colLists M c)) (fun i hi => ⟨by omega, hi, ?_, ?_⟩) (by omega)
    (by omega) (by omega) (by omega) (by simp)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp) (by omega)
    (fun A hA => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      exact (dead_at hd (B := A) (by omega) (by omega)).1) hu hu hu (eq_tab rfl) h4
    fun τ hτ => ?_
  · rw [hk i hi]
    simpa [natCol, hi] using hc ⟨i, hi⟩
  · have h := lsRank_lt_length (ls := colLists M c) (i := i) (by rw [length_colLists]; exact hi)
    rwa [length_colLists] at h
  have hτv : τ.var v = u := by rw [hτ.keeps.var v (by unfold ScanVars; omega), hu]
  have hτCO : τ.arr CO = ρ.arr CO := hτ.keeps.arr CO (by omega)
  refine (copyN_wp (n := u) (l := tab u fun i =>
      rankBy (fun x => toLex (k₁ x, lsRank (colLists M c) x)) (List.range u) i) hτv
    (by omega) (length_tab _ _) (by rw [hτ.rk])
    (by rw [hτCO]; exact hCO) (by omega) (by omega)).mono fun k τ' ⟨hk', hp, f⟩ => ?_
  have hne : CO ≠ e + 36 := by omega
  refine ⟨by omega, ?_, ?_, by simp [f.live, hτ.live], ?_⟩
  · unfold ColAt
    simp only [HState.free_arr, hne, ↓reduceIte]
    rw [ofFn_round_eq M c hk]
    exact hp
  · refine ((hτ.keeps.mono (fun x hx => by unfold ScanVars at hx; simp only [win]; omega)
      fun B hB => Or.inr (by omega)).trans
      ((fr_toKeeps f).mono (fun x hx => hx) fun B hB => Or.inl hB)).free (Or.inr ⟨le_rfl, by omega⟩)
  · simp only [HState.free_arr, hne, ↓reduceIte]
    rw [f.len, hτCO]

/-- **The new colours**: the dense ranks of the pairs (old colour, shortlex rank), copied into
`CO`, are the colours `round M univ c` (`round_eq_rankBy`), in at most `77 u + 42` operations,
with the variables `v + 40, …, v + 111` and the scratch arrays `e + 36, …, e + 41`. -/
theorem rank_wp {v e CI CO : ℕ} {M : Mat u} {c : Fin u → ℕ} {ρ : HState}
    (hc : ∀ x, c x < u) (hu : ρ.var v = u) (hcol : ColAt c CI ρ)
    (h4 : ρ.arr (e + 4) = tab u (lsRank (colLists M c))) (hCO : u ≤ (ρ.arr CO).length)
    (hCI : CI < e ∨ e + 64 ≤ CI) (hCOe : CO < e ∨ e + 64 ≤ CO) (hd : Dead (e + 36) 6 ρ)
    (hcap : ρ.used + 6 * u + 1 < 2 ^ w) :
    WP w (denseRank2Prog (v + 100) v v v CI (e + 4) (e + 36) (e + 37) (e + 38) (e + 39) (e + 40)
      (e + 41) (copyN (v + 40) (v + 42) (v + 41) (v + 43) v (e + 36) CO)) (fun k τ =>
      k ≤ 77 * u + 42 ∧ ColAt (round M univ c) CO τ ∧
      Fr (win v 40 200) (fun B => B = CO ∨ e + 36 ≤ B ∧ B ≤ e + 41) ρ τ) ρ :=
  (WP.dead_nil (rank_wp_keeps hc hu hcol h4 hCO hCI hCOe hd hcap)).mono
    fun k τ ⟨⟨hk, hq, K, hL, hlen⟩, hD⟩ => ⟨hk, hq, fr_of_keeps K hL (fun C hC => by
      rcases hC with rfl | ⟨h₁, h₂⟩
      · exact hlen
      · have hC := dead_at hd h₁ (by omega)
        rw [hD C hC.1 hC.2, hC.2]) (fun x hx => hx) fun C hC => hC⟩

end GraphLinear.BlocksMachine.RoundRun
