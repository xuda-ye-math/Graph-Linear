import GraphLinear.Dense.Links
import GraphLinear.Dense.PropStepCount
import GraphLinear.Dense.PropStepPairs

/-!
# One propagation step on the word RAM: what the stages compute

For an enumeration `l` of the active set of the state `k` (`Enum`), the lists and tables that
the stages of a step compute are the objects of the next state (propagation def::steps):

* `wPre_eq`, `kPre_eq`, `cPre_eq`: the split of the sorted indices gives the batch in colour
  order and an enumeration `keptList l key` of the kept vertices with their colours;
* `codePre_eq`: the codes after the split are the codes `stCode` of the kept list;
* `take_namePre`: the names after the split are the names of the next state;
* `fam_eq`: the family of the pairs of the scan is the family of the positions of the
  neighbours of the kept vertices in the batch;
* `rankBy_eq_colAt`: the ranks of the pairs (old colour, shortlex rank) are the colours of the
  next state;
* `stepWork_eq`: the counted work of the step.
-/

namespace GraphLinear.Dense.PropStep

open Finset Propagation Routines Structured Structured.Incidence
open scoped Classical

variable {n : ℕ} {X : Graph n} {c : Fin n → ℕ} {k : ℕ} {l : List (Fin n)} {vtx key : ℕ → ℕ}

theorem take_sortIdx_self {s : ℕ} (hk : ∀ i < s, key i < s) :
    (sortIdx key s s).take s = sortIdx key s s :=
  List.take_of_length_le (le_of_eq (length_sortIdx hk))

/-- The vertices of the singleton cells are the batch in colour order. -/
theorem wPre_eq (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) :
    wPre (sortIdx key l.length l.length) (cnt key l.length) key vtx l.length =
      (stateAt X c k).batch.map Fin.val := by
  rw [wPre, take_sortIdx_self fun i hi => h.key_lt hc hi, ← map_wIdx_eq_batch h hc]
  rfl

/-- The vertices of the other cells are the kept list. -/
theorem kPre_eq (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) :
    kPre (sortIdx key l.length l.length) (cnt key l.length) key vtx l.length =
      (keptList l key).map Fin.val := by
  rw [kPre, take_sortIdx_self fun i hi => h.key_lt hc hi, ← map_kIdx_vtx h hc]
  rfl

/-- The colours listed with the kept list are their colours. -/
theorem cPre_eq (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) :
    cPre (sortIdx key l.length l.length) (cnt key l.length) key l.length =
      (keptList l key).map (colAt X c k) := by
  rw [cPre, take_sortIdx_self fun i hi => h.key_lt hc hi, ← map_kIdx_key h hc]
  rfl

/-- The codes after the split are the codes of the kept list. -/
theorem codePre_eq (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) (y : ℕ) :
    codePre (sortIdx key l.length l.length) (cnt key l.length) key vtx
      (stCode (l.map Fin.val)) l.length y = stCode ((keptList l key).map Fin.val) y := by
  rw [codePre, take_sortIdx_self fun i hi => h.key_lt hc hi, kPre_eq h hc]
  by_cases hy : y ∈ (sortIdx key l.length l.length).map vtx
  · simp only [hy, ↓reduceIte]
  · simp only [hy, ↓reduceIte]
    rw [stCode_of_not_mem ((mem_map_sortIdx h hc).not.1 hy)]
    refine (stCode_of_not_mem fun hK => ?_).symm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hK
    have hxk := (List.mem_toFinset.2 hx)
    rw [toFinset_keptList h hc] at hxk
    exact (mem_map_sortIdx h hc).not.1 hy
      (List.mem_map_of_mem (h.mem.2 ((filter_subset _ _) hxk)))

/-- The numbers of the vertices of the two kinds add up to the number of active vertices. -/
theorem length_batch_add (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) :
    (stateAt X c k).batch.length + (keptList l key).length = l.length := by
  have := length_wPre_add (sortIdx key l.length l.length) (cnt key l.length) key vtx l.length
  rw [wPre_eq h hc, kPre_eq h hc, List.length_map, List.length_map,
    length_sortIdx fun i hi => h.key_lt hc hi, Nat.min_self] at this
  exact this

/-- The names of the next state fit into `n` cells. -/
theorem length_names_succ_le (X : Graph n) (c : Fin n → ℕ) (k : ℕ) :
    (stateAt X c k).names.length + (stateAt X c k).batch.length ≤ n := by
  have h := (stateAt_names X c (k + 1)).1
  rw [stateAt_succ] at h
  have := h.length_le_card
  simpa [step] using this

/-- The names after the split are the names of the next state. -/
theorem take_namePre (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) {old : ℕ → ℕ}
    (hold : ∀ j < (stateAt X c k).names.length,
      old j = ((stateAt X c k).names.map Fin.val).getD j 0) :
    (tab n (namePre (sortIdx key l.length l.length) (cnt key l.length) key vtx
      (stateAt X c k).names.length old l.length)).take
        ((stateAt X c k).names.length + (stateAt X c k).batch.length) =
      ((stateAt X c k).names ++ (stateAt X c k).batch).map Fin.val := by
  set nn := (stateAt X c k).names.length
  have hle := length_names_succ_le X c k
  refine List.ext_getElem (by simp; omega) fun j h₁ h₂ => ?_
  simp only [List.length_take, length_tab] at h₁
  rw [List.getElem_take]
  simp only [tab, List.getElem_map, List.getElem_range]
  rw [namePre, wPre_eq h hc, List.length_map]
  by_cases hj : j < nn
  · simp only [show ¬ (nn ≤ j ∧ j < nn + (stateAt X c k).batch.length) by omega, ↓reduceIte]
    rw [hold j hj, List.getD_eq_getElem _ _ (by simpa using hj)]
    simp [List.getElem_append_left (show j < (stateAt X c k).names.length from hj)]
  · simp only [show nn ≤ j ∧ j < nn + (stateAt X c k).batch.length by omega]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp [List.getElem_append_right (show (stateAt X c k).names.length ≤ j by omega), nn]

/-! ### The family and the ranks -/

/-- The family of the pairs of the scan of the batch rows is the family of the positions of the
neighbours of the kept vertices in the batch. -/
theorem fam_eq {es : List (Fin n × Fin n)} (hes : Input.IsEdgeList X es) (W K : List (Fin n))
    (hK : K.Nodup) :
    fam (pairsUpTo (stCode (K.map Fin.val)) (row (half (vals es))) (W.map Fin.val)
      (W.map Fin.val).length) (K.map Fin.val).length = K.map (positionsIn X W) := by
  have hR : ∀ y, (row (half (vals es)) y).Nodup := fun y => by
    have hl : ∀ e ∈ es, e.1 ≠ e.2 := fun e he =>
      X.ne_of_adj ((hes.2 _).1 (List.mem_map.2 ⟨e, he, rfl⟩))
    exact nodup_row_half hes.1 hl y
  rw [fam_pairs (hK.map Fin.val_injective) hR, List.map_map]
  exact List.map_congr_left fun x _ => filter_row_eq_positionsIn hes W x

/-- **The new colours.** The rank of the pair (old colour, shortlex rank of the positions in the
batch) of the kept vertex at the position `i` of the kept list is its colour in the next
state. -/
theorem rankBy_eq_colAt (h : Enum X c k l vtx key) (hc : ∀ x, c x < n)
    {kc : ℕ → ℕ} (hkc : ∀ q (hq : q < (keptList l key).length),
      kc q = colAt X c k (keptList l key)[q])
    {i : ℕ} (hi : i < (keptList l key).length) :
    rankBy (fun x => toLex (kc x, lsRank ((keptList l key).map
      (positionsIn X (stateAt X c k).batch)) x)) (List.range (keptList l key).length) i =
      colAt X c (k + 1) (keptList l key)[i] := by
  set K := keptList l key
  have e := stepCol_eq X (stateAt X c k) K (toFinset_keptList h hc) i hi
  rw [sigTab, List.length_map] at e
  rw [colAt, stateAt_succ, ← e]
  refine rankBy_eq_of_lt_iff (fun x hx y hy => ?_) (List.mem_range.2 hi)
  have hx' := List.mem_range.1 hx
  have hy' := List.mem_range.1 hy
  have hk : ∀ q < K.length, kc q = ((K[q]?).map (stateAt X c k).col).getD 0 := fun q hq => by
    rw [hkc q hq, List.getElem?_eq_getElem hq]
    rfl
  rw [hk x hx', hk y hy']

/-! ### The counted work -/

/-- The counted work of the step `k` is one plus the number of active vertices plus the degree
sum of the batch. -/
theorem stepWork_eq (h : Enum X c k l vtx key) {es : List (Fin n × Fin n)}
    (hes : Input.IsEdgeList X es) :
    stepWork X c k = 1 + l.length +
      (((stateAt X c k).batch.map Fin.val).map (deg (half (vals es)))).sum := by
  rw [stepWork, sum_deg_batch hes, h.card]

end GraphLinear.Dense.PropStep
