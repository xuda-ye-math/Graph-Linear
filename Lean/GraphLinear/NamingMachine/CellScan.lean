import GraphLinear.NamingMachine.Invariants
import GraphLinear.Structured.ForLoop

/-!
# Scanning the current cells on the word RAM

The current cells of the naming are stored as their concatenation `QV` (`d + 25`) and their
offsets `QO` (`d + 26`) (`StAtL`). A scan of the cells reads the size of the cell `j` as the
difference `QO[j + 1] - QO[j]` (`cellSize`, `cellSize_wp`, with `cellOffs_succ`) and the first
vertex of a nonempty cell at its offset in `QV` (`CellScan.qv_get`). The scans count with the
variable `v + 48`, hold the constant `1` in `v + 57` and use `v + 50, …, v + 53`.

The list facts of the scans: the eligible cells and the names of the first `k + 1` cells
(`eligibleL_take_succ`, `namesL_take_succ`), the cut from the cell `k` on (`cutL_drop`), and the
bound `n` on the number of vertices of the cells (`CellScan.length_flatten_le`).
-/

namespace GraphLinear.NamingMachine

open Structured Routines

variable {n : ℕ} {w : ℕ}

/-- The size of the cell whose index is in `v + 48`, into `v + 53`: `QO[i + 1] - QO[i]`, with
the offset `QO[i]` left in `v + 50`. -/
def cellSize (v d : ℕ) : Stmt :=
  .seq (.load (v + 50) (d + 26) (v + 48)) <| .seq (.alu .add (v + 51) (v + 48) (v + 57)) <|
    .seq (.load (v + 52) (d + 26) (v + 51)) (.alu .sub (v + 53) (v + 52) (v + 50))

namespace CellScan

/-- The entries below `k` of a list whose first `k` entries are a table. -/
theorem getD_of_take_eq {l : List ℕ} {k j : ℕ} {f : ℕ → ℕ} (h : l.take k = tab k f)
    (hj : j < k) : j < l.length ∧ l[j]?.getD 0 = f j := by
  have hl : (l.take k).length = k := by rw [h, length_tab]
  rw [List.length_take] at hl
  refine ⟨by omega, ?_⟩
  rw [← List.getElem?_take_of_lt hj, h, getD_tab f hj]

/-- The vertices of distinct cells are at most `n`. -/
theorem length_flatten_le {ls : CellsL n} (h : WF ls) : ls.flatten.length ≤ n := by
  simpa using List.Nodup.length_le_card h

/-- The eligible cells among the first `k` cells have at most as many vertices as all cells. -/
theorem length_eligibleL_le (N r k : ℕ) (ls : CellsL n) :
    (eligibleL N r (ls.take k)).flatten.length ≤ ls.flatten.length :=
  (((List.filter_sublist).trans (List.take_sublist _ _)).flatten).length_le

/-- A cell has at most as many vertices as all cells. -/
theorem length_le_flatten {ls : CellsL n} {k : ℕ} (hk : k < ls.length) :
    ls[k].length ≤ ls.flatten.length := by
  have h := (List.singleton_sublist.2 (List.getElem_mem hk)).flatten
  simpa using h.length_le

/-- The names of the first `k` cells are a prefix of the names. -/
theorem namesL_take_prefix (ls : CellsL n) (k : ℕ) : namesL (ls.take k) <+: namesL ls := by
  conv_rhs => rw [← List.take_append_drop k ls]
  rw [namesL, namesL, List.flatMap_append]
  exact List.prefix_append _ _

/-- The first vertex of a nonempty cell is the entry of `QV` at the offset of the cell. -/
theorem qv_get {ls : CellsL n} {l : List ℕ} (h : l.take ls.flatten.length = cellVals ls)
    {j : ℕ} (hj : j < ls.length) (hne : 0 < ls[j].length) :
    cellOffs ls j < l.length ∧ l[cellOffs ls j]?.getD 0 = (ls[j][0]).val := by
  have hj' : j < (ls.map fun l => l.map Fin.val).length := by simpa using hj
  have hk : 0 < len (ls.map fun l => l.map Fin.val) j := by
    simpa [len, List.getD_eq_getElem?_getD, hj] using hne
  have H := getElem?_flatten hj' hk
  rw [Nat.add_zero] at H
  have hv : cellVals ls = (ls.map fun l => l.map Fin.val).flatten := by
    rw [cellVals, List.map_flatten]
  have hlt : cellOffs ls j < ls.flatten.length := by
    have := (List.getElem?_eq_some_iff.1 H).1
    simpa [cellOffs, Function.comp_def] using this
  have hl : (l.take ls.flatten.length).length = ls.flatten.length := by
    rw [h, cellVals, List.length_map]
  rw [List.length_take] at hl
  refine ⟨by omega, ?_⟩
  rw [← List.getElem?_take_of_lt hlt, h, hv,
    show cellOffs ls j = offs (ls.map fun l => l.map Fin.val) j from rfl, H]
  simp [List.getD_eq_getElem?_getD, hj, hne]

end CellScan

open CellScan

/-- The offset of the cell `j + 1` is the offset of the cell `j` plus its size. -/
theorem cellOffs_succ {ls : CellsL n} {j : ℕ} (hj : j < ls.length) :
    cellOffs ls (j + 1) = cellOffs ls j + ls[j].length := by
  unfold cellOffs
  rw [offs_succ (by simpa using hj)]
  simp [len, List.getD_eq_getElem?_getD, hj]

/-- The eligible cells among the first `k + 1` cells. -/
theorem eligibleL_take_succ (N r : ℕ) {ls : CellsL n} {k : ℕ} (hk : k < ls.length) :
    eligibleL N r (ls.take (k + 1)) =
      eligibleL N r (ls.take k) ++ (if 2 ^ r * ls[k].length ≤ N then [ls[k]] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  unfold eligibleL
  rw [List.filter_append]
  congr 1
  by_cases h : 2 ^ r * ls[k].length ≤ N <;> simp [h]

/-- The names of the first `k + 1` cells. -/
theorem namesL_take_succ {ls : CellsL n} {k : ℕ} (hk : k < ls.length) :
    namesL (ls.take (k + 1)) =
      namesL (ls.take k) ++ (if ls[k].length = 1 then ls[k] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, namesL, namesL,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The cut from the cell `k` on. -/
theorem cutL_drop (N m r : ℕ) {ls : CellsL n} {k : ℕ} (hk : k < ls.length) (acc : ℕ) :
    cutL N m r (ls.drop k) acc =
      if 2 ^ r * ls[k].length ≤ N then
        (if N ≤ m * acc then 0 else cutL N m r (ls.drop (k + 1)) (acc + ls[k].length) + 1)
      else cutL N m r (ls.drop (k + 1)) acc + 1 := by
  rw [List.drop_eq_getElem_cons hk]
  rfl

/-- **The size of a cell.** With the offsets of the cells `ls` at the start of `QO`, the index
`k < |ls|` in `v + 48` and `1` in `v + 57`, `cellSize` leaves the size of the cell `k` in
`v + 53`, in `4` operations. -/
theorem cellSize_wp {v d k : ℕ} {ls : CellsL n} {Q : ℕ → HState → Prop} {ρ : HState}
    (hqo : (ρ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls))
    (hk : k < ls.length) (hi : ρ.var (v + 48) = k) (h1 : ρ.var (v + 57) = 1)
    (hw : ls.length + 1 < 2 ^ w) (hwf : ls.flatten.length < 2 ^ w)
    (hQ : Q 4 ((((ρ.setVar (v + 50) (cellOffs ls k)).setVar (v + 51) (k + 1)).setVar (v + 52)
      (cellOffs ls (k + 1))).setVar (v + 53) ls[k].length)) :
    WP w (cellSize v d) Q ρ := by
  obtain ⟨hl0, hg0⟩ := getD_of_take_eq hqo (show k < ls.length + 1 by omega)
  obtain ⟨hl1, hg1⟩ := getD_of_take_eq hqo (show k + 1 < ls.length + 1 by omega)
  have hs : cellOffs ls (k + 1) - cellOffs ls k = ls[k].length := by
    rw [cellOffs_succ hk]; omega
  have := length_le_flatten hk
  wp_simp [cellSize, hi, h1, hg0, hg1, hs]
  exact ⟨hl0, by omega, hl1, by omega, hQ⟩

end GraphLinear.NamingMachine
