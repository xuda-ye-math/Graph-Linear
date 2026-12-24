import GraphLinear.NamingMachine.PassBasics

/-!
# The batch of a prefix, cell by cell

Algorithm batches, `Send(S)`: the batch `S` of a prefix consists of the eligible cells among the
first `jcut` current cells. Scanning the current cells in order, the vertices of the eligible
cells among the first `j` cells are `pre N r ls j` (`pre_succ`: one more cell adds its vertices
when it is eligible); their number is the sum of the lengths `elen` of the eligible cells
(`length_pre`). On the machine the cells are read from the arrays `QV`, `QO` (`qo_get`,
`qv_get`).
-/

namespace GraphLinear.NamingMachine.RetireCells

open Finset Input Structured Routines GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- The vertices of the eligible cells among the first `j` cells. -/
def pre (N r : ℕ) (ls : CellsL n) (j : ℕ) : List (Fin n) := (eligibleL N r (ls.take j)).flatten

/-- The length of the cell `j` if it is eligible, `0` otherwise. -/
def elen (N r : ℕ) (ls : CellsL n) (j : ℕ) : ℕ :=
  if 2 ^ r * (ls.getD j []).length ≤ N then (ls.getD j []).length else 0

theorem eligibleL_take_succ (N r : ℕ) {ls : CellsL n} {j : ℕ} (hj : j < ls.length) :
    eligibleL N r (ls.take (j + 1)) = eligibleL N r (ls.take j) ++
      (if 2 ^ r * (ls.getD j []).length ≤ N then [ls.getD j []] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, eligibleL, eligibleL, List.filter_append,
    List.getD_eq_getElem _ _ hj]
  split_ifs with h <;> simp [h]

theorem pre_succ (N r : ℕ) {ls : CellsL n} {j : ℕ} (hj : j < ls.length) :
    pre N r ls (j + 1) = pre N r ls j ++
      (if 2 ^ r * (ls.getD j []).length ≤ N then ls.getD j [] else []) := by
  rw [pre, pre, eligibleL_take_succ N r hj, List.flatten_append]
  split_ifs <;> simp

theorem pre_zero (N r : ℕ) (ls : CellsL n) : pre N r ls 0 = [] := by simp [pre, eligibleL]

theorem length_pre (N r : ℕ) {ls : CellsL n} : ∀ {j : ℕ}, j ≤ ls.length →
    ∑ i ∈ range j, elen N r ls i = (pre N r ls j).length
  | 0, _ => by simp [pre_zero]
  | j + 1, hj => by
    rw [sum_range_succ, length_pre N r (by omega), pre_succ N r (by omega), elen]
    split_ifs <;> simp

theorem eligibleL_sublist (N r : ℕ) (ls : CellsL n) (j : ℕ) :
    List.Sublist (eligibleL N r (ls.take j)) ls :=
  (List.filter_sublist).trans (List.take_sublist _ _)

theorem pre_sublist (N r : ℕ) (ls : CellsL n) (j : ℕ) : List.Sublist (pre N r ls j) ls.flatten :=
  (eligibleL_sublist N r ls j).flatten

theorem nodup_pre {ls : CellsL n} (h : WF ls) (N r j : ℕ) : (pre N r ls j).Nodup :=
  (pre_sublist N r ls j).nodup h

theorem wf_eligibleL {ls : CellsL n} (h : WF ls) (N r j : ℕ) : WF (eligibleL N r (ls.take j)) :=
  nodup_pre h N r j

/-- The degree sum of distinct vertices is at most `n²`. -/
theorem sum_deg_le (X : Graph n) {L : List (Fin n)} (h : L.Nodup) :
    (L.map (deg X)).sum ≤ n * n := by
  have hL : L.length ≤ n := by simpa using h.length_le_card
  have : ∀ L : List (Fin n), (L.map (deg X)).sum ≤ L.length * n := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      have := (card_le_univ (nbrs X x)).trans_eq (Fintype.card_fin n)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [deg]
      nlinarith
  exact (this L).trans (Nat.mul_le_mul_right n hL)

/-- The vertices of the batch, the degree sum and the size of the batch. -/
theorem verts_eq {N r j : ℕ} {ls : CellsL n} :
    Naming.verts (toCells (eligibleL N r (ls.take j))) = (pre N r ls j).toFinset :=
  PassBasics.verts_toCells _

theorem size_eq {N r j : ℕ} {ls : CellsL n} (h : WF ls) :
    Naming.size (toCells (eligibleL N r (ls.take j))) = (pre N r ls j).length :=
  size_toCells (wf_eligibleL h N r j)

theorem sum_verts_eq (X : Graph n) {N r j : ℕ} {ls : CellsL n} (h : WF ls) :
    ∑ x ∈ Naming.verts (toCells (eligibleL N r (ls.take j))), deg X x =
      ((pre N r ls j).map (deg X)).sum := by
  rw [verts_eq, List.sum_toFinset _ (nodup_pre h N r j)]

/-! ### Reading the cells -/

theorem cellOffs_succ {ls : CellsL n} {j : ℕ} (hj : j < ls.length) :
    cellOffs ls (j + 1) = cellOffs ls j + (ls.getD j []).length := by
  rw [cellOffs, cellOffs, offs_succ (by simpa using hj), len]
  simp [List.getElem?_eq_getElem hj]

theorem qo_get {ls : CellsL n} {Q : List ℕ}
    (hQ : Q.take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls)) {j : ℕ}
    (hj : j ≤ ls.length) : j < Q.length ∧ Q[j]?.getD 0 = cellOffs ls j := by
  have h1 : (Q.take (ls.length + 1))[j]? = some (cellOffs ls j) := by
    rw [hQ]; exact getElem?_tab _ (by omega)
  rw [List.getElem?_take] at h1
  simp only [show j < ls.length + 1 by omega, ↓reduceIte] at h1
  exact ⟨(List.getElem?_eq_some_iff.1 h1).1, by rw [h1]; rfl⟩

theorem cellVals_eq (ls : CellsL n) : cellVals ls = (ls.map fun l => l.map Fin.val).flatten := by
  rw [cellVals, List.map_flatten]

theorem length_flatten_le {ls : CellsL n} {Q : List ℕ}
    (hQ : Q.take ls.flatten.length = cellVals ls) : ls.flatten.length ≤ Q.length := by
  have := congrArg List.length hQ
  simp only [List.length_take, cellVals, List.length_map] at this
  omega

theorem qv_get {ls : CellsL n} {Q : List ℕ} (hQ : Q.take ls.flatten.length = cellVals ls)
    {j k : ℕ} (hj : j < ls.length) (hk : k < (ls.getD j []).length) {x : Fin n}
    (hx : (ls.getD j [])[k]? = some x) :
    cellOffs ls j + k < Q.length ∧ Q[cellOffs ls j + k]?.getD 0 = x.val := by
  have hj' : j < (ls.map fun l => l.map Fin.val).length := by simpa using hj
  have hk' : k < len (ls.map fun l => l.map Fin.val) j := by
    rw [len, List.getD_eq_getElem _ _ hj', List.getElem_map, List.length_map,
      ← List.getD_eq_getElem _ _ hj]
    exact hk
  have e : ((ls.map fun l => l.map Fin.val).getD j []).getD k 0 = x.val := by
    rw [List.getD_eq_getElem _ _ hj', List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_map, ← List.getD_eq_getElem _ _ hj, hx]
    rfl
  have h := getElem?_flatten hj' hk'
  rw [← cellVals_eq, ← hQ, ← cellOffs, List.getElem?_take, e] at h
  split_ifs at h with hlt
  exact ⟨(List.getElem?_eq_some_iff.1 h).1, by rw [h]; rfl⟩

end GraphLinear.NamingMachine.RetireCells
