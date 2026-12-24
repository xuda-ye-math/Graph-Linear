import GraphLinear.NamingMachine.SideBridge
import GraphLinear.NamingMachine.SideMarks

/-!
# Reading the sorted vertices of a ranking

anchors def::sides. After the index sort of a list `l` of vertices by a key below `N`, the vertex
at the sorted position `p` is read as `L[OUT[p]]` from the list kept in an array; it is the entry
`p` of the concatenated classes `cellVals (keyCellsL key N l)` (`read_sorted`). A segment of the
sorted vertices is a segment of this concatenation (`range_map_take`, `range_map_drop`), and the
marks of a prefix are the marks of the shortest prefix of the classes (`segMarks_reach`).
-/

namespace GraphLinear.NamingMachine.SideRead

open Finset Structured Routines GraphLinear.Refine SideLists SideClass SideMarks SideBridge

variable {n : ℕ} {key : Fin n → ℕ} {l : List (Fin n)} {N : ℕ}

/-- The keys on the positions of the list. -/
def keyI (key : Fin n → ℕ) (l : List (Fin n)) (i : ℕ) : ℕ := (l.map key).getD i 0

theorem keyI_lt (hK : ∀ x ∈ l, key x < N) : ∀ i < l.length, keyI key l i < N := by
  intro i hi
  rw [keyI, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  exact hK _ (List.getElem_mem hi)

theorem length_cellVals (hK : ∀ x ∈ l, key x < N) :
    (cellVals (keyCellsL key N l)).length = l.length := by
  rw [cellVals_keyCellsL, List.length_map]
  exact length_sortIdx (key := keyI key l) (keyI_lt hK)

/-- **Reading the sorted vertices.** -/
theorem read_sorted (hK : ∀ x ∈ l, key x < N) (hlN : l.length ≤ N) {p : ℕ}
    (hp : p < l.length) :
    (sortIdx (keyI key l) N l.length)[p]? =
        some ((sortIdx (keyI key l) N l.length).getD p 0) ∧
      (tab N fun j => (l.map Fin.val).getD j 0)[(sortIdx (keyI key l) N l.length).getD p 0]? =
        some ((cellVals (keyCellsL key N l)).getD p 0) ∧
      (cellVals (keyCellsL key N l)).getD p 0 < n := by
  have hlen := length_sortIdx (keyI_lt hK)
  set O := sortIdx (keyI key l) N l.length with hO
  have hpO : p < O.length := by omega
  have hmem : O[p] ∈ List.range l.length :=
    (sortIdx_perm (keyI_lt hK)).subset (List.getElem_mem hpO)
  have hlt : O[p] < l.length := List.mem_range.1 hmem
  have hg : O.getD p 0 = O[p] := List.getD_eq_getElem _ _ hpO
  have hc : (cellVals (keyCellsL key N l)).getD p 0 = (l.map Fin.val).getD O[p] 0 := by
    rw [cellVals_keyCellsL, List.getD_eq_getElem?_getD, List.getElem?_map]
    show (O[p]?.map _).getD 0 = _
    rw [List.getElem?_eq_getElem hpO]
    rfl
  refine ⟨by rw [hg, List.getElem?_eq_getElem hpO], ?_, ?_⟩
  · rw [hg, getElem?_tab _ (by omega), hc]
  · rw [hc, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
    exact (l[O[p]]).isLt

/-- A prefix of a list read position by position. -/
theorem range_map_take (L : List ℕ) {P : ℕ} (hP : P ≤ L.length) :
    (List.range P).map (fun p => L.getD p 0) = L.take P := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  rw [List.getD_eq_getElem _ _ (by simp at h₁; omega)]

/-- A suffix of a list read position by position. -/
theorem range_map_drop (L : List ℕ) {P W : ℕ} (hP : P + W = L.length) :
    (List.range W).map (fun j => L.getD (P + j) 0) = L.drop P := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
  rw [List.getD_eq_getElem _ _ (by simp at h₁; omega)]

/-- The marks of a list of values that are the values of a list of vertices. -/
theorem segMarks_eq_marksOf {P : ℕ} {sv : ℕ → ℕ} {m : List (Fin n)}
    (h : (List.range P).map sv = m.map Fin.val) : segMarks n P sv = marksOf n m := by
  rw [segMarks, marksOf, h]

/-- The marks of the first vertices are the marks of the shortest prefix of the classes. -/
theorem segMarks_reach (hK : ∀ x ∈ l, key x < N) :
    segMarks n (headK (below key l) N N) (fun p => (cellVals (keyCellsL key N l)).getD p 0) =
      marksOf n (reachL N 32 (keyCellsL key N l) 0).flatten := by
  refine segMarks_eq_marksOf ?_
  rw [range_map_take _ ?_, cellVals, flatten_reachL_eq_take, List.map_take]
  rw [length_cellVals hK, headK_eq]
  calc ((reachL N 32 (keyCellsL key N l) 0).flatten).length
      ≤ (keyCellsL key N l).flatten.length := by
        obtain ⟨t, ht⟩ := reachL_prefix N 32 (keyCellsL key N l) 0
        have e : (keyCellsL key N l).flatten =
            (reachL N 32 (keyCellsL key N l) 0).flatten ++ t.flatten := by
          rw [← List.flatten_append, ht]
        rw [e, List.length_append]; omega
    _ = l.length := by
        have := length_cellVals (N := N) hK
        rwa [cellVals, List.length_map] at this

end GraphLinear.NamingMachine.SideRead
