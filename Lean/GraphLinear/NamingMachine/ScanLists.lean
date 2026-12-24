import GraphLinear.NamingMachine.RetireCells

/-!
# The scan of the rows of a batch, step by step

Algorithm batches, `Send(S)`: the incidences `incidL` of a batch are emitted cell by cell
(`incidL_append`: a new cell `C` with index `i` adds `cellE C i`), sender by sender
(`cellE_take_succ`) and entry by entry (`rowE_succ`); the receivers are the first occurrences of
the emitted receivers (`firstOcc_append_singleton`: one more incidence adds its receiver unless
it was reached before). The number of incidences is at most the number of row entries scanned
(`length_incidL_le`, `length_cellE_le`, `length_rowE_le`). The batch of the first `j` current
cells grows cell by cell (`batchVals_succ`) and its vertices are `pre N r ls j`
(`flatten_batchVals`), a prefix of the vertices of every later batch (`pre_prefix`).
-/

namespace GraphLinear.NamingMachine.ScanLists

open Finset Structured Routines GraphLinear.Refine RetireCells
open scoped Classical

variable {n : ℕ}

/-! ### First occurrences -/

theorem firstOcc_nil : firstOcc [] = [] := by rw [firstOcc]

theorem firstOcc_cons (y : ℕ) (l : List ℕ) :
    firstOcc (y :: l) = y :: firstOcc (l.filter (· ≠ y)) := by
  rw [firstOcc]

theorem mem_firstOcc : ∀ (l : List ℕ) (y : ℕ), y ∈ firstOcc l ↔ y ∈ l
  | [], y => by simp [firstOcc_nil]
  | z :: l, y => by
    rw [firstOcc_cons, List.mem_cons, mem_firstOcc (l.filter (· ≠ z)) y, List.mem_filter,
      List.mem_cons]
    by_cases h : y = z <;> simp [h]
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- **One more incidence**: its receiver is new unless it was reached before. -/
theorem firstOcc_append_singleton : ∀ (l : List ℕ) (y : ℕ),
    firstOcc (l ++ [y]) = if y ∈ l then firstOcc l else firstOcc l ++ [y]
  | [], y => by simp [firstOcc_cons, firstOcc_nil]
  | z :: l, y => by
    rw [List.cons_append, firstOcc_cons, firstOcc_cons, List.filter_append]
    by_cases h : y = z
    · subst h
      simp
    · have e : [y].filter (· ≠ z) = [y] := by simp [h]
      rw [e, firstOcc_append_singleton (l.filter (· ≠ z)) y]
      have hm : y ∈ l.filter (· ≠ z) ↔ y ∈ z :: l := by simp [h]
      by_cases hy : y ∈ z :: l
      · simp only [hm.2 hy, hy, ↓reduceIte]
      · have hn : y ∉ l.filter (· ≠ z) := fun h' => hy (hm.1 h')
        simp only [hn, hy, ↓reduceIte, List.cons_append]
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem length_firstOcc_le (l : List ℕ) : (firstOcc l).length ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [firstOcc_nil]
  | append_singleton l y ih =>
    rw [firstOcc_append_singleton]
    split_ifs <;> simp <;> omega

/-! ### The incidences, cell by cell -/

/-- The incidences of the senders `C` of the cell with index `i`. -/
def cellE (R : ℕ → List ℕ) (inU : ℕ → Bool) (C : List ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  C.flatMap fun x => ((R x).filter inU).map fun y => (y, i)

/-- The incidences of the first `r` entries of the row of the sender `x` of the cell `i`. -/
def rowE (R : ℕ → List ℕ) (inU : ℕ → Bool) (x i r : ℕ) : List (ℕ × ℕ) :=
  (((R x).take r).filter inU).map fun y => (y, i)

variable {R : ℕ → List ℕ} {inU : ℕ → Bool}

theorem incidL_nil : incidL R inU [] = [] := rfl

theorem incidL_append (Sl : List (List ℕ)) (C : List ℕ) :
    incidL R inU (Sl ++ [C]) = incidL R inU Sl ++ cellE R inU C Sl.length := by
  unfold incidL cellE
  rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
    List.flatMap_singleton]
  congr 1
  · refine List.flatMap_congr fun i hi => ?_
    have hi' := List.mem_range.1 hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
  · simp [List.getD_eq_getElem?_getD]

theorem cellE_take_succ (C : List ℕ) (i : ℕ) {k : ℕ} (hk : k < C.length) :
    cellE R inU (C.take (k + 1)) i =
      cellE R inU (C.take k) i ++ rowE R inU (C.getD k 0) i (R (C.getD k 0)).length := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, cellE, cellE,
    List.flatMap_append, List.flatMap_singleton, rowE, List.take_of_length_le le_rfl,
    List.getD_eq_getElem _ _ hk]

theorem rowE_zero (x i : ℕ) : rowE R inU x i 0 = [] := by simp [rowE]

theorem rowE_succ (x i : ℕ) {r : ℕ} (hr : r < (R x).length) :
    rowE R inU x i (r + 1) = rowE R inU x i r ++
      (if inU ((R x).getD r 0) then [((R x).getD r 0, i)] else []) := by
  rw [rowE, rowE, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.filter_append, List.map_append, List.getD_eq_getElem _ _ hr]
  split_ifs with h <;> simp [h]

theorem length_rowE_le (x i r : ℕ) : (rowE R inU x i r).length ≤ r := by
  rw [rowE, List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_take_le _ _)

theorem length_cellE_le (C : List ℕ) (i : ℕ) :
    (cellE R inU C i).length ≤ (C.map fun x => (R x).length).sum := by
  induction C with
  | nil => simp [cellE]
  | cons x C ih =>
    simp only [cellE, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      List.length_map] at ih ⊢
    have := List.length_filter_le inU (R x)
    omega

theorem length_incidL_le (Sl : List (List ℕ)) :
    (incidL R inU Sl).length ≤ (Sl.flatten.map fun x => (R x).length).sum := by
  induction Sl using List.reverseRecOn with
  | nil => simp [incidL_nil]
  | append_singleton Sl C ih =>
    rw [incidL_append, List.length_append, List.flatten_append, List.flatten_singleton,
      List.map_append, List.sum_append]
    have := length_cellE_le (R := R) (inU := inU) C Sl.length
    omega

/-! ### The batch of a prefix, cell by cell -/

theorem batchVals_succ (N r : ℕ) {ls : CellsL n} {j : ℕ} (hj : j < ls.length) :
    batchVals N r ls (j + 1) = batchVals N r ls j ++
      (if 2 ^ r * (ls.getD j []).length ≤ N then [(ls.getD j []).map Fin.val] else []) := by
  rw [batchVals, batchVals, eligibleL_take_succ N r hj, List.map_append]
  split_ifs <;> simp

theorem flatten_batchVals (N r : ℕ) (ls : CellsL n) (j : ℕ) :
    (batchVals N r ls j).flatten = (pre N r ls j).map Fin.val := by
  rw [batchVals, pre, List.map_flatten]

theorem pre_prefix (N r : ℕ) (ls : CellsL n) {j j' : ℕ} (h : j ≤ j') :
    List.IsPrefix (pre N r ls j) (pre N r ls j') :=
  ((List.take_prefix_take_left h).filter _).flatten

end GraphLinear.NamingMachine.ScanLists
