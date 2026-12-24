import GraphLinear.PhasesMachine.PieceSel

/-!
# The rows of a compressed matrix on the word RAM: the functional side and one row

The restriction of a compact matrix `M` to a selected set `K` (records lem::pieces, the local
instance; components def::phases step 3, the survivors) is computed from the rows: the rows of
the points of `K` in increasing order, each with the entries outside `K` dropped and the others
renumbered by their rank in `K` (`BlocksMachine.rowsOf_compress`). `cRow K L` is one such row
and `newRows M K k` the rows of the points of `K` below `k`; `newRows M K u` is
`rowsOf (compressMat M K _)` (`newRows_eq`). The loop `crowInner` processes one row through
the table `REN = renN K` (`crowInner_wp`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Machine
open scoped Classical

variable {u : ℕ}

/-- One row restricted to `K`: the entries of `K`, renumbered by their rank in `K`. -/
noncomputable def cRow (K : Finset (Fin u)) (L : List ℕ) : List ℕ :=
  (L.filter fun y => decide (y ∈ K.image Fin.val)).map (rankIn K)

/-- The row `x` of a compact matrix, empty for `x ≥ u`. -/
def rowN (M : Mat u) (x : ℕ) : List ℕ := if h : x < u then rowL M ⟨x, h⟩ else []

/-- The restricted rows of the points of `K` below `k`. -/
noncomputable def newRows (M : Mat u) (K : Finset (Fin u)) (k : ℕ) : List (List ℕ) :=
  ((List.range k).filter fun x => decide (x ∈ K.image Fin.val)).map fun x => cRow K (rowN M x)

namespace PieceRows

theorem cRow_take_succ (K : Finset (Fin u)) {L : List ℕ} {j : ℕ} (hj : j < L.length) :
    cRow K (L.take (j + 1)) = cRow K (L.take j) ++
      if L[j] ∈ K.image Fin.val then [rankIn K L[j]] else [] := by
  rw [cRow, cRow, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.filter_append, List.map_append]
  congr 1
  by_cases h : L[j] ∈ K.image Fin.val <;>
    simp only [List.filter_cons, List.filter_nil, h, decide_true, decide_false, ↓reduceIte,
      List.map_cons, List.map_nil, Bool.false_eq_true]

theorem length_cRow_le (K : Finset (Fin u)) (L : List ℕ) : (cRow K L).length ≤ L.length := by
  rw [cRow, List.length_map]
  exact List.length_filter_le _ _

theorem newRows_succ (M : Mat u) (K : Finset (Fin u)) (k : ℕ) :
    newRows M K (k + 1) = newRows M K k ++
      if k ∈ K.image Fin.val then [cRow K (rowN M k)] else [] := by
  rw [newRows, newRows, List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : k ∈ K.image Fin.val <;>
    simp only [List.filter_cons, List.filter_nil, h, decide_true, decide_false, ↓reduceIte,
      List.map_cons, List.map_nil, Bool.false_eq_true]

theorem length_newRows (M : Mat u) (K : Finset (Fin u)) (k : ℕ) :
    (newRows M K k).length = rankIn K k := by
  rw [newRows, List.length_map, PieceSel.length_filter_range]

/-- The restricted rows of all points are the rows of the compressed matrix. -/
theorem newRows_eq (M : Mat u) (K : Finset (Fin u)) {r : ℕ} (hK : #K = r) :
    newRows M K u = rowsOf (compressMat M K hK) := by
  rw [rowsOf_compress, newRows, ← List.map_coe_finRange_eq_range, List.filter_map,
    List.map_map]
  have e : ((List.finRange u).filter ((fun x => decide (x ∈ K.image Fin.val)) ∘ Fin.val)) =
      (List.finRange u).filter (· ∈ K) := by
    refine List.filter_congr fun x _ => ?_
    simp [Fin.val_injective.eq_iff]
  rw [e]
  refine List.map_congr_left fun x _ => ?_
  simp [cRow, rowN, x.2]

/-- The offsets of the first lists do not see the lists appended after them. -/
theorem offs_append (l m : List (List ℕ)) {i : ℕ} (hi : i ≤ l.length) :
    offs (l ++ m) i = offs l i := by
  rw [offs, offs, List.map_append, List.take_append_of_le_length (by simpa using hi)]

theorem getD_rowsOf (M : Mat u) (x : ℕ) : (rowsOf M).getD x [] = rowN M x := by
  by_cases h : x < u
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp [rowsOf, rowN, h]
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    simp [rowN, h]

theorem len_rowsOf (M : Mat u) (x : ℕ) : len (rowsOf M) x = (rowN M x).length := by
  rw [len, getD_rowsOf]

theorem lt_of_mem_rowN {M : Mat u} {x y : ℕ} (h : y ∈ rowN M x) : y < u := by
  unfold rowN at h
  split_ifs at h with hx
  · exact lt_of_mem_rowL h
  · simp at h

/-- The rows have `onesOn M univ` entries in all. -/
theorem sum_length_rowN (M : Mat u) :
    ∑ k ∈ Finset.range u, (rowN M k).length = onesOn M univ := by
  rw [← length_flatten_rowsOf, List.length_flatten, rowsOf, List.map_ofFn, List.sum_ofFn,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun x _ => by simp [rowN, x.2]

/-- What the machine reads from a rows form: the offsets of the rows `x` and `x + 1` and the
entries of the row `x`. -/
theorem rows_read {M : Mat u} {OFF ADJ : ℕ} {σ : HState} (h : RowsAt M OFF ADJ σ) {x : ℕ}
    (hx : x < u) :
    x + 1 < (σ.arr OFF).length ∧ (σ.arr OFF)[x]?.getD 0 = offs (rowsOf M) x ∧
      (σ.arr OFF)[x + 1]?.getD 0 = offs (rowsOf M) x + (rowN M x).length ∧
      ∀ j < (rowN M x).length, offs (rowsOf M) x + j < (σ.arr ADJ).length ∧
        (σ.arr ADJ)[offs (rowsOf M) x + j]?.getD 0 = (rowN M x)[j]?.getD 0 := by
  obtain ⟨l1, g1⟩ := PieceSel.getD_tab h.off (i := x + 1) (by omega)
  obtain ⟨-, g0⟩ := PieceSel.getD_tab h.off (i := x) (by omega)
  refine ⟨l1, g0, by rw [g1, offs_succ (ls := rowsOf M) (by simpa using hx), len_rowsOf],
    fun j hj => ?_⟩
  have hj' : j < len (rowsOf M) x := by rw [len_rowsOf]; exact hj
  have e := getElem?_flatten (ls := rowsOf M) (by simpa using hx) hj'
  obtain ⟨r, hr⟩ := h.adj
  have hlt : offs (rowsOf M) x + j < (rowsOf M).flatten.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at e
    exact absurd e (by simp)
  refine ⟨by rw [← hr, List.length_append]; omega, ?_⟩
  rw [← hr, List.getElem?_append_left hlt, e, getD_rowsOf, List.getD_eq_getElem?_getD]
  rfl

/-- The table entry of a point of a row: zero outside `K`, the rank plus one in `K`. -/
theorem getD_ren (K : Finset (Fin u)) {y : ℕ} (hy : y < u) :
    (tab u (renN K))[y]?.getD 0 = renN K y := Structured.getD_tab _ hy

end PieceRows

/-- One row (start `s` in `v + 1263`, length in `v + 1266`): for every entry `y` with
`REN[y] ≠ 0`, `NADJ[hv] := REN[y] - 1` and `hv := hv + 1` (`hv` in `v + 1203`). -/
def crowInner (v ADJ REN NADJ : ℕ) : Stmt :=
  forLoop (v + 1267) (v + 1266) (v + 1268) (v + 204) <|
    .seq (.alu .add (v + 1269) (v + 1263) (v + 1267)) <|
    .seq (.load (v + 1270) ADJ (v + 1269)) <|
    .seq (.load (v + 1271) REN (v + 1270)) <|
    .ite (v + 1271) (.seq (.alu .sub (v + 1272) (v + 1271) (v + 204)) <|
        .seq (.store NADJ (v + 1203) (v + 1272)) (.alu .add (v + 1203) (v + 1203) (v + 204)))
      .skip

open PieceRows in
/-- **One row restricted.** The entries `L` of a row at the position `s` of `ADJ` are appended,
restricted to `K` and renumbered (`cRow K L`), to the list `W` already written in `NADJ`; the
write position never passes the read position. At most `10 |L| + 3` operations. -/
theorem crowInner_wp {w v ADJ REN NADJ u s : ℕ} {K : Finset (Fin u)} {L W : List ℕ}
    {ρ : HState} (hdeg : ρ.var (v + 1266) = L.length) (hs : ρ.var (v + 1263) = s)
    (h1 : ρ.var (v + 204) = 1) (hhv : ρ.var (v + 1203) = W.length) (hW : W <+: ρ.arr NADJ)
    (hWs : W.length ≤ s)
    (hadj : ∀ j < L.length, s + j < (ρ.arr ADJ).length ∧
      (ρ.arr ADJ)[s + j]?.getD 0 = L[j]?.getD 0)
    (hL : ∀ y ∈ L, y < u) (hren : ρ.arr REN = tab u (renN K))
    (hlen : s + L.length ≤ (ρ.arr NADJ).length) (hw : s + L.length + 1 < 2 ^ w)
    (hwu : u < 2 ^ w) (hNA : NADJ ≠ ADJ) (hNR : NADJ ≠ REN) :
    WP w (crowInner v ADJ REN NADJ) (fun k τ => k ≤ 10 * L.length + 3 ∧
      τ.var (v + 1203) = (W ++ cRow K L).length ∧ W ++ cRow K L <+: τ.arr NADJ ∧
      (W ++ cRow K L).length ≤ s + L.length ∧
      Fr (fun x => x = v + 1203 ∨ v + 1267 ≤ x ∧ x < v + 1273) (· = NADJ) ρ τ) ρ := by
  have hRl : (ρ.arr REN).length = u := by rw [hren]; simp
  refine forLoop_wp_const L.length (fun j τ =>
      τ.var (v + 1203) = (W ++ cRow K (L.take j)).length ∧
      W ++ cRow K (L.take j) <+: τ.arr NADJ ∧ (W ++ cRow K (L.take j)).length ≤ s + j ∧
      Fr (fun x => x = v + 1203 ∨ v + 1267 ≤ x ∧ x < v + 1273) (· = NADJ) ρ τ) 7
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) hdeg h1 (by omega)
    ?_ ?_ ?_ ?_ ?_
  · rintro j τ x ⟨a, b, c, f⟩
    exact ⟨by simpa using a, b, c, f.trans (Fr.setVar _ (Or.inr ⟨by omega, by omega⟩) _)⟩
  · rintro j τ x ⟨a, b, c, f⟩
    exact ⟨by simpa using a, b, c, f.trans (Fr.setVar _ (Or.inr ⟨by omega, by omega⟩) _)⟩
  · exact ⟨by simp [hhv, cRow], by simpa [cRow] using hW, by simp [cRow]; omega, Fr.refl ρ⟩
  · rintro j τ hj ⟨hv', hW', hb, hf⟩ hi hlim hone
    have aA : τ.arr ADJ = ρ.arr ADJ := hf.arr _ (Ne.symm hNA)
    have aR : τ.arr REN = ρ.arr REN := hf.arr _ (Ne.symm hNR)
    have l2 : (τ.arr NADJ).length = (ρ.arr NADJ).length := hf.len _
    have ts : τ.var (v + 1263) = s := by rw [hf.var _ (by omega)]; exact hs
    obtain ⟨la, ga⟩ := hadj j hj
    have hy : L[j] < u := hL _ (List.getElem_mem hj)
    have gL : L[j]?.getD 0 = L[j] := by simp [hj]
    have gR : (ρ.arr REN)[L[j]]?.getD 0 = renN K L[j] := by
      rw [hren]; exact getD_ren K hy
    rw [gL] at ga
    wp_simp [hi, ts, aA, aR, ga, gR, hone, hv']
    rw [cRow_take_succ K hj]
    by_cases hm : L[j] ∈ K.image Fin.val
    · have hr : renN K L[j] = rankIn K L[j] + 1 := by simp [renN, hm]
      simp only [hr, hm, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel]
      have hb' : W.length + (cRow K (L.take j)).length ≤ s + j := by simpa using hb
      have hrk := PieceSel.rankIn_lt_card K hm
      have hKu : #K ≤ u := (card_le_univ K).trans (by simp)
      refine ⟨by omega, la, by omega, by omega, by omega, by omega, le_rfl, by simp; omega, ?_,
        by simp; omega, ?_⟩
      · rw [← List.append_assoc]
        exact SymPass.prefix_set hW' (by simp) (by omega)
      · refine PieceSel.fr_step hf (fun x hx => ?_) (fun A hA => ?_) (fun A => ?_) (by simp)
          (by simp) (by simp) (by simp) (by simp)
        · simp only [HState.setVar_apply, HState.setArr_var]
          split_ifs <;> first | rfl | omega
        · simp only [HState.setVar_arr, HState.setArr_arr]
          split_ifs
          rfl
        · simp only [HState.setVar_arr, HState.setArr_arr]
          split_ifs with h <;> simp [h]
    · have hr : renN K L[j] = 0 := by simp [renN, hm]
      simp only [hr, hm, ↓reduceIte, List.append_nil]
      have hb' : W.length + (cRow K (L.take j)).length ≤ s + j := by simpa using hb
      refine ⟨by omega, la, by omega, by omega, trivial, hW', by omega, ?_⟩
      refine PieceSel.fr_step hf (fun x hx => ?_) (fun A hA => rfl) (fun A => rfl) (by simp)
        (by simp) (by simp) (by simp) (by simp)
      simp only [HState.setVar_apply]
      split_ifs <;> first | rfl | omega
  · rintro c τ hc ⟨hv', hW', hb, hf⟩ - - - -
    rw [List.take_of_length_le le_rfl] at hv' hW' hb
    exact ⟨by omega, hv', hW', hb, hf⟩

end GraphLinear.PhasesMachine
