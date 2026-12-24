import GraphLinear.KernelMachine.CycWords

/-!
# Choosing the canonical reading from the ranks of the candidate words

The machine ranks the family `wfam rk cs` of the `2 |cs|` candidate words (two per reading) and
reads off, for every reading `i`, the flag `pickOf` (the rotated word of the reading is at most
the rotated word of its reversal) and the key `keyOf` (the smaller of the two ranks). The flag
selects the reading `chooseRd` (`chooseRd_eq`), and sorting the readings by the keys gives the
order `cycOrder` of the chosen words (`sortIdx_keyOf`), since the keys compare as the shortlex
ranks of the chosen words.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Routines

/-- The flag of the reading `i`: the rank of its rotated word is at most the rank of the rotated
word of its reversal. -/
noncomputable def pickOf (rk : ℕ → ℕ) (cs : List (List ℕ)) (i : ℕ) : Bool :=
  decide (lsRank (wfam rk cs) (2 * i) ≤ lsRank (wfam rk cs) (2 * i + 1))

/-- The key of the reading `i`: the smaller of the ranks of its two candidate words. -/
noncomputable def keyOf (rk : ℕ → ℕ) (cs : List (List ℕ)) (i : ℕ) : ℕ :=
  min (lsRank (wfam rk cs) (2 * i)) (lsRank (wfam rk cs) (2 * i + 1))

/-- The chosen words of the readings. -/
noncomputable def chosenWords (rk : ℕ → ℕ) (cs : List (List ℕ)) : List (List ℕ) :=
  (cs.map (chooseRd rk)).map (List.map rk)

namespace CycPick

variable {rk : ℕ → ℕ} {cs : List (List ℕ)}

theorem length_wfam : (wfam rk cs).length = 2 * cs.length := by
  rw [← List.length_map (f := List.length), CycWords.wfam_lengths]
  simp [List.length_flatMap]
  ring

theorem getD_wfam : ∀ (cs : List (List ℕ)) (i : ℕ), i < cs.length →
    (wfam rk cs).getD (2 * i) [] = (rotR rk (cs.getD i [])).map rk ∧
      (wfam rk cs).getD (2 * i + 1) [] = (rotR rk (cs.getD i []).reverse).map rk
  | [], i, h => by simp at h
  | c :: cs, 0, _ => by simp [wfam, wpair]
  | c :: cs, i + 1, h => by
    have ih := getD_wfam cs i (by simp at h; omega)
    simp only [wfam, List.flatMap_cons, wpair] at ih ⊢
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_succ]
    exact ih

theorem rotR_map (c : List ℕ) : (rotR rk c).map rk = (c.map rk).rotate (lrot (c.map rk)) := by
  rw [rotR, List.map_rotate]

/-- The chosen reading is the rotation selected by the comparison of the candidate words. -/
theorem chooseRd_eq (c : List ℕ) : chooseRd rk c =
    if (rotR rk c).map rk ≤ (rotR rk c.reverse).map rk then rotR rk c else rotR rk c.reverse := by
  rw [chooseRd, rotR_map, rotR_map, List.map_reverse, rotR, rotR, List.map_reverse]

theorem shortlexKey_le_iff {u v : List ℕ} (h : u.length = v.length) :
    Lists.shortlexKey u ≤ Lists.shortlexKey v ↔ u ≤ v := by
  rw [← not_lt, Lists.shortlexKey_lt_iff, ← not_lt]
  constructor
  · intro hn hvu
    exact hn (Or.inr ⟨h.symm, hvu⟩)
  · rintro hn (hl | ⟨-, hvu⟩)
    · omega
    · exact hn hvu

theorem mem_range_wfam {j : ℕ} (hj : j < 2 * cs.length) :
    j ∈ List.range (wfam rk cs).length := by
  rw [List.mem_range, length_wfam]; exact hj

/-- The flag compares the candidate words. -/
theorem pickOf_iff {i : ℕ} (hi : i < cs.length) :
    pickOf rk cs i = true ↔
      (rotR rk (cs.getD i [])).map rk ≤ (rotR rk (cs.getD i []).reverse).map rk := by
  obtain ⟨h0, h1⟩ := getD_wfam (rk := rk) cs i hi
  rw [pickOf, decide_eq_true_iff, ← not_lt, lsRank, lsRank,
    rankBy_lt_iff (mem_range_wfam (by omega)), not_lt, h0, h1,
    shortlexKey_le_iff (by simp [rotR])]

/-- The flag selects the chosen reading. -/
theorem chooseRd_eq_pick {i : ℕ} (hi : i < cs.length) :
    chooseRd rk (cs.getD i []) = if pickOf rk cs i then rotR rk (cs.getD i [])
      else rotR rk (cs.getD i []).reverse := by
  rw [CycPick.chooseRd_eq]
  by_cases h : pickOf rk cs i = true
  · rw [ite_eq_left ((pickOf_iff hi).1 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((pickOf_iff hi).2 h')), ite_eq_right h]

/-- The index of the chosen candidate word of the reading `i`. -/
theorem keyOf_eq {i : ℕ} (hi : i < cs.length) :
    keyOf rk cs i = lsRank (wfam rk cs) (if pickOf rk cs i then 2 * i else 2 * i + 1) ∧
      (wfam rk cs).getD (if pickOf rk cs i then 2 * i else 2 * i + 1) [] =
        (chosenWords rk cs).getD i [] := by
  obtain ⟨h0, h1⟩ := getD_wfam (rk := rk) cs i hi
  have hc : (chosenWords rk cs).getD i [] = (chooseRd rk (cs.getD i [])).map rk := by
    simp only [chosenWords, List.map_map]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi]
    rfl
  rw [hc, chooseRd_eq_pick hi]
  by_cases h : pickOf rk cs i = true
  · have h' := h
    rw [pickOf, decide_eq_true_iff] at h'
    simp only [h, ↓reduceIte, keyOf, h0]
    exact ⟨min_eq_left h', trivial⟩
  · have h' := h
    rw [pickOf, decide_eq_true_iff] at h'
    simp only [h, Bool.false_eq_true, ↓reduceIte, keyOf, h1]
    exact ⟨min_eq_right (by omega), trivial⟩

theorem keyOf_lt_iff {i j : ℕ} (hi : i < cs.length) (hj : j < cs.length) :
    keyOf rk cs i < keyOf rk cs j ↔
      lsRank (chosenWords rk cs) i < lsRank (chosenWords rk cs) j := by
  obtain ⟨ki, gi⟩ := keyOf_eq (rk := rk) hi
  obtain ⟨kj, gj⟩ := keyOf_eq (rk := rk) hj
  have hl : (chosenWords rk cs).length = cs.length := by simp [chosenWords]
  rw [ki, kj, lsRank, lsRank, rankBy_lt_iff (mem_range_wfam (by split_ifs <;> omega)), gi, gj,
    lsRank, lsRank, rankBy_lt_iff (by rw [List.mem_range, hl]; exact hi)]

theorem keyOf_eq_iff {i j : ℕ} (hi : i < cs.length) (hj : j < cs.length) :
    keyOf rk cs i = keyOf rk cs j ↔
      lsRank (chosenWords rk cs) i = lsRank (chosenWords rk cs) j := by
  constructor
  · intro h
    refine le_antisymm (not_lt.1 fun h' => ?_) (not_lt.1 fun h' => ?_)
    · exact absurd h (ne_of_gt ((keyOf_lt_iff hj hi).2 h'))
    · exact absurd h (ne_of_lt ((keyOf_lt_iff hi hj).2 h'))
  · intro h
    refine le_antisymm (not_lt.1 fun h' => ?_) (not_lt.1 fun h' => ?_)
    · exact absurd h (ne_of_gt ((keyOf_lt_iff hj hi).1 h'))
    · exact absurd h (ne_of_lt ((keyOf_lt_iff hi hj).1 h'))

theorem keyOf_lt {i : ℕ} (hi : i < cs.length) : keyOf rk cs i < 2 * cs.length := by
  rw [(keyOf_eq (rk := rk) hi).1, lsRank]
  have := rankBy_lt_length (key := fun j => Lists.shortlexKey ((wfam rk cs).getD j []))
    (mem_range_wfam (rk := rk) (cs := cs) (j := if pickOf rk cs i then 2 * i else 2 * i + 1)
      (by split_ifs <;> omega))
  simpa [length_wfam] using this

/-- **The keys order the readings as their chosen words.** -/
theorem sortIdx_keyOf :
    sortIdx (keyOf rk cs) (2 * cs.length) cs.length = cycOrder (chosenWords rk cs) := by
  have hl : (chosenWords rk cs).length = cs.length := by simp [chosenWords]
  rw [cycOrder, hl]
  have hkey : ∀ i < cs.length, lsRank (chosenWords rk cs) i < cs.length := fun i hi => by
    have := rankBy_lt_length (key := fun j => Lists.shortlexKey ((chosenWords rk cs).getD j []))
      (l := List.range (chosenWords rk cs).length) (List.mem_range.2 (hl ▸ hi))
    simpa [lsRank, hl] using this
  refine (eq_sortIdx_iff hkey).2 ⟨sortIdx_perm fun i hi => keyOf_lt hi, ?_⟩
  have hp := sortIdx_perm (key := keyOf rk cs) (K := 2 * cs.length) (N := cs.length)
    fun i hi => keyOf_lt hi
  refine (pairwise_sortIdx (key := keyOf rk cs) (K := 2 * cs.length) (N := cs.length)).imp_of_mem
    fun {x y} hx hy h => ?_
  have hx' := List.mem_range.1 (hp.mem_iff.1 hx)
  have hy' := List.mem_range.1 (hp.mem_iff.1 hy)
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl ((keyOf_lt_iff hx' hy').1 h)
  · exact Or.inr ⟨(keyOf_eq_iff hx' hy').1 h, h'⟩

end CycPick

end GraphLinear.KernelMachine
