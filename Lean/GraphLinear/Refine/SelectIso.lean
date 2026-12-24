import GraphLinear.Refine.Select

/-!
# Invariance of the selection phase

refinement lem::cost, first sentence. If `φ : G ≃g H` carries the colouring `c` of `G` to the
colouring `c'` of `H` (`c' (φ v) = c v`), it carries the round by a set `A` to the round by the
image of `A`, preserves the size test, the eligible cells and the cell sizes in colour order,
maps the selected set onto the selected set, and carries the whole loop: the same scales, the
outcome and the colourings carried by `φ`, the selected sets mapped by `φ`. Hence the outcome,
the restricted rounds and the record (flag and cell sizes) of the selection phase are
isomorphism invariants.
-/

namespace GraphLinear.Refine

open Finset

variable {n : ℕ} {G H : Graph n}

/-! ### Cells under a bijection of the vertices -/

section Cells

variable {e : Fin n ≃ Fin n} {c c' : Fin n → ℕ}

theorem cell_map_of_equiv (hc : ∀ v, c' (e v) = c v) (k : ℕ) :
    cell c' k = (cell c k).map e.toEmbedding := by
  ext w
  simp only [mem_cell, mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro h
    exact ⟨e.symm w, by rw [← hc, Equiv.apply_symm_apply, h], by simp⟩
  · rintro ⟨v, hv, rfl⟩
    rw [hc, hv]

theorem image_eq_of_equiv (hc : ∀ v, c' (e v) = c v) : univ.image c' = univ.image c := by
  ext k
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨e.symm w, by rw [← hc, Equiv.apply_symm_apply]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨e v, hc v⟩

theorem colours_eq_of_equiv (hc : ∀ v, c' (e v) = c v) : colours c' = colours c := by
  rw [colours, colours, image_eq_of_equiv hc]

theorem card_cell_of_equiv (hc : ∀ v, c' (e v) = c v) (k : ℕ) : #(cell c' k) = #(cell c k) := by
  rw [cell_map_of_equiv hc, card_map]

theorem bigCellMass_eq_of_equiv (hc : ∀ v, c' (e v) = c v) (z : ℕ) :
    bigCellMass c' z = bigCellMass c z := by
  rw [bigCellMass_eq_sum, bigCellMass_eq_sum, image_eq_of_equiv hc]
  simp only [card_cell_of_equiv hc]

theorem cellSizeList_eq_of_equiv (hc : ∀ v, c' (e v) = c v) : cellSizeList c' = cellSizeList c := by
  rw [cellSizeList, cellSizeList, colours_eq_of_equiv hc]
  simp only [card_cell_of_equiv hc]

end Cells

/-! ### Rounds, tests and selected sets -/

/-- The size test is invariant. -/
theorem sizeTest_iso (φ : G ≃g H) {c c' : Fin n → ℕ} (hc : ∀ v, c' (φ v) = c v) (z : ℕ) :
    SizeTest c' z ↔ SizeTest c z := by
  rw [SizeTest, SizeTest, bigCellMass_eq_of_equiv (e := φ.toEquiv) hc]

/-- The cell sizes in colour order are invariant. -/
theorem cellSizeList_iso (φ : G ≃g H) {c c' : Fin n → ℕ} (hc : ∀ v, c' (φ v) = c v) :
    cellSizeList c' = cellSizeList c :=
  cellSizeList_eq_of_equiv (e := φ.toEquiv) hc

/-- An isomorphism that carries the colours and the set carries the neighbour colours in the
set. -/
theorem nbrColoursIn_iso {α : Type*} (φ : G ≃g H) {c c' : Fin n → α} (hc : ∀ v, c' (φ v) = c v)
    {A A' : Finset (Fin n)} (hA : ∀ v, φ v ∈ A' ↔ v ∈ A) (v : Fin n) :
    nbrColoursIn H c' A' (φ v) = nbrColoursIn G c A v := by
  have h : (nbrs H (φ v)).filter (· ∈ A') =
      ((nbrs G v).filter (· ∈ A)).map φ.toEquiv.toEmbedding := by
    rw [nbrs_iso, filter_map]
    congr 1
    exact filter_congr fun u _ => hA u
  rw [nbrColoursIn, nbrColoursIn, h, map_val, Multiset.map_map]
  congr 1
  funext u
  exact hc u

/-- A round by a set commutes with isomorphisms that carry the colours and the set. -/
theorem refineBy_iso {α : Type*} [LinearOrder α] (φ : G ≃g H) {c c' : Fin n → α}
    (hc : ∀ v, c' (φ v) = c v) {A A' : Finset (Fin n)} (hA : ∀ v, φ v ∈ A' ↔ v ∈ A)
    (v : Fin n) : refineBy H c' A' (φ v) = refineBy G c A v := by
  have h := Rank.denseRank_comp_equiv (signatureIn H c' A') φ.toEquiv v
  simp only [RelIso.coe_fn_toEquiv] at h
  rw [refineBy, ← h, refineBy]
  congr 1
  funext u
  rw [signatureIn, signatureIn, nbrColoursIn_iso φ hc hA, hc]

/-- Eligibility of a colour is invariant. -/
theorem eligible_iso (φ : G ≃g H) {c c' : Fin n → ℕ} (hc : ∀ v, c' (φ v) = c v) (z k : ℕ) :
    Eligible H c' z k ↔ Eligible G c z k := by
  have hcell := cell_map_of_equiv (e := φ.toEquiv) hc k
  rw [Eligible, Eligible, card_cell_of_equiv (e := φ.toEquiv) hc, Input.edgeCount_iso φ.symm]
  refine and_congr Iff.rfl ⟨fun h v hv => ?_, fun h w hw => ?_⟩
  · rw [← deg_iso φ v]
    exact h (φ v) (by rw [hcell]; exact mem_map_of_mem _ hv)
  · rw [hcell] at hw
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hw
    rw [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, deg_iso φ v]
    exact h v hv

/-- The accumulation commutes with an injective relabelling of the vertices. -/
theorem accumulate_map (e : Fin n ↪ Fin n) (ℓ' : ℕ) :
    ∀ (Cs : List (Finset (Fin n))) (acc : Finset (Fin n)),
      accumulate n ℓ' (Cs.map (·.map e)) (acc.map e) = (accumulate n ℓ' Cs acc).map (·.map e)
  | [], _ => rfl
  | C :: Cs, acc => by
    simp only [List.map_cons, accumulate, ← map_union, card_map]
    split_ifs
    · rfl
    · exact accumulate_map e ℓ' Cs (acc ∪ C)

/-- The selected set is carried along by isomorphisms. -/
theorem selectCells_iso (φ : G ≃g H) {c c' : Fin n → ℕ} (hc : ∀ v, c' (φ v) = c v) (z : ℕ) :
    selectCells H c' z = (selectCells G c z).map (fun A => A.map φ.toEquiv.toEmbedding) := by
  classical
  have hlist : ((colours c').filter (fun k => decide (Eligible H c' z k))).map (cell c') =
      (((colours c).filter (fun k => decide (Eligible G c z k))).map (cell c)).map
        (·.map φ.toEquiv.toEmbedding) := by
    rw [colours_eq_of_equiv (e := φ.toEquiv) hc, List.map_map,
      List.filter_congr fun k _ => decide_eq_decide.2 (eligible_iso φ hc z k)]
    exact List.map_congr_left fun k _ => cell_map_of_equiv hc k
  unfold selectCells
  rw [hlist, ← accumulate_map, map_empty]

/-- The whole loop is carried along by isomorphisms: the same scales, the outcomes and the
colourings carried by `φ`, the selected sets mapped by `φ`. -/
theorem selectFrom_iso (φ : G ≃g H) {c c' : Fin n → ℕ} (hc : ∀ v, c' (φ v) = c v) (z : ℕ) :
    selectFrom H c' z =
      ((selectFrom G c z).1.map (fun d v => d (φ.symm v)),
        (selectFrom G c z).2.map
          (fun s => (s.1, fun v => s.2.1 (φ.symm v), s.2.2.map φ.toEquiv.toEmbedding))) := by
  have hc' : c' = fun v => c (φ.symm v) := funext fun v => by
    rw [← hc, RelIso.apply_symm_apply]
  have hT := sizeTest_iso φ hc z
  by_cases hTz : SizeTest c z
  · by_cases hnz : n ≤ z
    · rw [selectFrom_of_le hTz hnz, selectFrom_of_le (hT.2 hTz) hnz, hc']
      rfl
    · by_cases hz1 : z ≤ 1
      · rw [selectFrom_of_le_one hTz hnz hz1, selectFrom_of_le_one (hT.2 hTz) hnz hz1]
        rfl
      · cases hA : selectCells G c z with
        | none =>
          have hA' : selectCells H c' z = none := by rw [selectCells_iso φ hc, hA]; rfl
          rw [selectFrom_of_selectCells_none hTz hnz hz1 hA,
            selectFrom_of_selectCells_none (hT.2 hTz) hnz hz1 hA']
          rfl
        | some A =>
          have hA' : selectCells H c' z = some (A.map φ.toEquiv.toEmbedding) := by
            rw [selectCells_iso φ hc, hA]
            rfl
          have hc2 : ∀ v, refineBy H c' (A.map φ.toEquiv.toEmbedding) (φ v) = refineBy G c A v :=
            refineBy_iso φ hc fun v => Finset.mem_map' φ.toEquiv.toEmbedding
          rw [selectFrom_of_selectCells_some hTz hnz hz1 hA,
            selectFrom_of_selectCells_some (hT.2 hTz) hnz hz1 hA',
            selectFrom_iso φ hc2 (min n (z ^ 2)), List.map_cons, hc']
  · rw [selectFrom_of_not_sizeTest hTz, selectFrom_of_not_sizeTest (fun h => hTz (hT.1 h))]
    rfl
termination_by n - z
decreasing_by
  have h2 : z * 2 ≤ z ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left z (by omega)
  omega

/-! ### The selection phase -/

/-- lem::cost: the selection phase is invariant: the outcome on `H` is the outcome on `G`
carried by the isomorphism. -/
theorem selection_iso (φ : G ≃g H) :
    selection H = (selection G).map (fun c v => c (φ.symm v)) := by
  have h := selectFrom_iso φ (fun v => rounds_iso φ 2 v) (startScale n)
  simp only [selection, selectRun, h]

/-- lem::cost: the restricted rounds on `H` are those on `G` carried by the isomorphism, at the
same scales (the scales depend on `n` only). -/
theorem selectionSteps_iso (φ : G ≃g H) :
    selectionSteps H = (selectionSteps G).map
      (fun s => (s.1, fun v => s.2.1 (φ.symm v), s.2.2.map φ.toEquiv.toEmbedding)) := by
  have h := selectFrom_iso φ (fun v => rounds_iso φ 2 v) (startScale n)
  simp only [selectionSteps, selectRun, h]

/-- The record of the selection phase (flag and cell sizes in colour order) is an isomorphism
invariant. -/
theorem selectionRecord_iso (φ : G ≃g H) : selectionRecord H = selectionRecord G := by
  unfold selectionRecord
  rw [selection_iso φ]
  cases selection G with
  | none => rfl
  | some c =>
    simp only [Option.map_some]
    rw [cellSizeList_iso φ (c := c) (c' := fun v => c (φ.symm v)) (fun v => by simp)]

end GraphLinear.Refine
