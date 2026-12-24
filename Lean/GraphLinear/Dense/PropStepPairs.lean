import GraphLinear.Dense.PropStepFun

/-!
# One propagation step on lists: the positions of the neighbours in the batch

The scan of the rows of the batch `W` emits, for every entry `y` of the row of the vertex at
the position `j` of `W` whose code `stCode K y` is not `0`, the pair (position of `y` in the
kept list `K`, `j`) (`pairsOf`, `pairs`). Sorting the pairs stably by the first component and
keeping the second components gives the family `fam` of the positions of the neighbours in the
batch, one increasing list per kept vertex:

* `fam_pairs`: the family lists, for every kept vertex, the positions in `W` of the rows that
  contain it; with the rows of an edge list these are the positions `positionsIn`
  (`filter_row_eq_positionsIn`);
* `map_csort_pairs`, `off_keyed_pairs`: the sort of the indices of the pairs by the first
  component, read through the second components, is the concatenation of the family, and its
  block ends are the offsets of the family.
-/

namespace GraphLinear.Dense.PropStep

open Propagation Routines Structured.Incidence

variable {n : ℕ}

/-- The pairs (code minus one, `j`) of the entries of the row `r` with a nonzero code. -/
def pairsOf (code : ℕ → ℕ) (j : ℕ) (r : List ℕ) : List (ℕ × ℕ) :=
  r.filterMap fun y => if code y = 0 then none else some (code y - 1, j)

/-- The pairs of the rows of the first `j` vertices of the list `W`. -/
def pairsUpTo (code : ℕ → ℕ) (R : ℕ → List ℕ) (W : List ℕ) (j : ℕ) : List (ℕ × ℕ) :=
  (List.range j).flatMap fun i => pairsOf code i (R (W.getD i 0))

/-- The family of the second components of the pairs, grouped by the first component `q < N`
in the order of the list. -/
def fam (P : List (ℕ × ℕ)) (N : ℕ) : List (List ℕ) :=
  (List.range N).map fun q => (P.filter fun p => p.1 = q).map Prod.snd

@[simp] theorem length_fam (P : List (ℕ × ℕ)) (N : ℕ) : (fam P N).length = N := by
  simp [fam]

theorem pairsOf_nil (code : ℕ → ℕ) (j : ℕ) : pairsOf code j [] = [] := rfl

theorem pairsOf_append (code : ℕ → ℕ) (j : ℕ) (r r' : List ℕ) :
    pairsOf code j (r ++ r') = pairsOf code j r ++ pairsOf code j r' :=
  List.filterMap_append

theorem pairsOf_singleton (code : ℕ → ℕ) (j y : ℕ) :
    pairsOf code j [y] = if code y = 0 then [] else [(code y - 1, j)] := by
  unfold pairsOf
  split_ifs with h <;> simp [h]

theorem length_pairsOf_le (code : ℕ → ℕ) (j : ℕ) (r : List ℕ) :
    (pairsOf code j r).length ≤ r.length :=
  List.length_filterMap_le _ _

theorem pairsUpTo_zero (code : ℕ → ℕ) (R : ℕ → List ℕ) (W : List ℕ) :
    pairsUpTo code R W 0 = [] := rfl

theorem pairsUpTo_succ (code : ℕ → ℕ) (R : ℕ → List ℕ) (W : List ℕ) (j : ℕ) :
    pairsUpTo code R W (j + 1) = pairsUpTo code R W j ++ pairsOf code j (R (W.getD j 0)) := by
  simp [pairsUpTo, List.range_succ, List.flatMap_append]

/-- The pairs of a row have the second component `j` and a first component below the bound of
the codes. -/
theorem mem_pairsOf {code : ℕ → ℕ} {j N : ℕ} {r : List ℕ} (hN : ∀ y, code y ≤ N)
    {p : ℕ × ℕ} (hp : p ∈ pairsOf code j r) : p.1 < N ∧ p.2 = j := by
  simp only [pairsOf, List.mem_filterMap] at hp
  obtain ⟨y, -, hy⟩ := hp
  split_ifs at hy with h
  cases hy
  have := hN y
  exact ⟨by omega, rfl⟩

theorem mem_pairsUpTo {code : ℕ → ℕ} {R : ℕ → List ℕ} {W : List ℕ} {j N : ℕ}
    (hN : ∀ y, code y ≤ N) {p : ℕ × ℕ} (hp : p ∈ pairsUpTo code R W j) : p.1 < N ∧ p.2 < j := by
  simp only [pairsUpTo, List.mem_flatMap, List.mem_range] at hp
  obtain ⟨i, hi, hp⟩ := hp
  obtain ⟨h1, h2⟩ := mem_pairsOf hN hp
  exact ⟨h1, by omega⟩

/-- The number of pairs is at most the total length of the rows. -/
theorem length_pairsUpTo_le (code : ℕ → ℕ) (R : ℕ → List ℕ) (W : List ℕ) (j : ℕ) :
    (pairsUpTo code R W j).length ≤
      ((List.range j).map fun i => (R (W.getD i 0)).length).sum := by
  induction j with
  | zero => simp [pairsUpTo_zero]
  | succ j ih =>
    rw [pairsUpTo_succ, List.length_append, List.range_succ, List.map_append, List.sum_append]
    have := length_pairsOf_le code j (R (W.getD j 0))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem sum_range_getD (f : ℕ → ℕ) (W : List ℕ) :
    ((List.range W.length).map fun i => f (W.getD i 0)).sum = (W.map f).sum := by
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h₂)]

/-! ### The family of the positions -/

/-- The pairs of a duplicate-free row with the first component `q` are one pair when the row
contains the `q`-th kept vertex and none otherwise. -/
theorem filter_pairsOf {K : List ℕ} (hK : K.Nodup) {q : ℕ} (hq : q < K.length) (j : ℕ)
    {r : List ℕ} (hr : r.Nodup) :
    ((pairsOf (stCode K) j r).filter fun p => p.1 = q).map Prod.snd =
      if K[q] ∈ r then [j] else [] := by
  induction r with
  | nil => simp [pairsOf_nil]
  | cons y r ih =>
    rw [List.nodup_cons] at hr
    rw [show y :: r = [y] ++ r from rfl, pairsOf_append, List.filter_append, List.map_append,
      ih hr.2, pairsOf_singleton]
    have hiff : (stCode K y ≠ 0 ∧ stCode K y - 1 = q) ↔ y = K[q] := by
      rw [← stCode_eq_succ hK hq]
      omega
    by_cases hy : y = K[q]
    · subst hy
      have h0 : stCode K K[q] ≠ 0 ∧ stCode K K[q] - 1 = q := hiff.2 rfl
      simp [h0.1, h0.2, hr.1]
    · have hy' : ¬ (stCode K y ≠ 0 ∧ stCode K y - 1 = q) := fun e => hy (hiff.1 e)
      have hm : ¬ K[q] = y := fun e => hy e.symm
      by_cases h0 : stCode K y = 0
      · simp [h0, hm]
      · have h1 : stCode K y - 1 ≠ q := fun e => hy' ⟨h0, e⟩
        simp [h0, h1, hm]

/-- **The family of the pairs.** For a duplicate-free kept list `K` and duplicate-free rows,
the family of the pairs of the rows of `W` lists, for every kept vertex, the positions in `W` of
the rows that contain it, in increasing order. -/
theorem fam_pairs {K : List ℕ} (hK : K.Nodup) {R : ℕ → List ℕ} (hR : ∀ y, (R y).Nodup)
    (W : List ℕ) :
    fam (pairsUpTo (stCode K) R W W.length) K.length =
      K.map fun x => (List.range W.length).filter fun j => x ∈ R (W.getD j 0) := by
  refine List.ext_getElem (by simp) fun q h₁ h₂ => ?_
  have hq : q < K.length := by simpa using h₁
  simp only [fam, pairsUpTo, List.getElem_map, List.getElem_range, List.filter_flatMap,
    List.map_flatMap]
  rw [List.flatMap_congr (g := fun j => if K[q] ∈ R (W.getD j 0) then [j] else [])
    fun j _ => filter_pairsOf hK hq j (hR _)]
  rw [List.flatMap_def, flatten_map_ite_singleton]

/-- With the rows of an edge list, the positions of the rows that contain a vertex are its
positions `positionsIn`. -/
theorem filter_row_eq_positionsIn {X : Graph n} {es : List (Fin n × Fin n)}
    (hes : Input.IsEdgeList X es) (W : List (Fin n)) (x : Fin n) :
    ((List.range (W.map Fin.val).length).filter fun j =>
      x.val ∈ row (half (vals es)) ((W.map Fin.val).getD j 0)) = positionsIn X W x := by
  rw [positionsIn, List.length_map]
  refine List.filter_congr fun j hj => ?_
  have hj' : j < W.length := List.mem_range.1 hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map,
    List.getElem?_eq_getElem hj', Option.any_some]
  simp only [mem_row_half_iff_adj hes, Fin.eta, decide_eq_decide]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨x.2, h.symm⟩⟩

/-! ### Sorting the pairs -/

theorem map_getD_range {α : Type*} (P : List α) (d : α) :
    (List.range P.length).map (fun i => P.getD i d) = P := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h₂

/-- The indices of the pairs with the first component `q`, read through the second components,
are the list `q` of the family. -/
theorem map_filter_range_pairs (P : List (ℕ × ℕ)) (q : ℕ) :
    ((List.range P.length).filter (fun i => (P.map Prod.fst).getD i 0 = q)).map
      (fun i => (P.map Prod.snd).getD i 0) = (P.filter fun p => p.1 = q).map Prod.snd := by
  have hf : ∀ i ∈ List.range P.length, (P.map Prod.fst).getD i 0 = (P.getD i (0, 0)).1 ∧
      (P.map Prod.snd).getD i 0 = (P.getD i (0, 0)).2 := by
    intro i hi
    have hi' : i < P.length := List.mem_range.1 hi
    simp [List.getElem?_eq_getElem hi']
  rw [List.filter_congr (q := fun i => decide ((P.getD i (0, 0)).1 = q))
      fun i hi => by rw [(hf i hi).1],
    List.map_congr_left (g := fun i => (P.getD i (0, 0)).2) fun i hi => by
      rw [(hf i (List.mem_of_mem_filter hi)).2]]
  conv_rhs => rw [← map_getD_range P (0, 0)]
  rw [List.filter_map, List.map_map]
  rfl

/-- **The sorted pairs.** The indices of the pairs sorted by the first component, read through
the second components, are the concatenation of the family. -/
theorem map_csort_pairs (P : List (ℕ × ℕ)) (N : ℕ) :
    (csort (fun i => (P.map Prod.fst).getD i 0) N (List.range P.length)).map
      (fun i => (P.map Prod.snd).getD i 0) = (fam P N).flatten := by
  rw [csort, List.map_flatMap, fam, ← List.flatMap_def]
  exact List.flatMap_congr fun q _ => map_filter_range_pairs P q

/-- **The block ends.** The offsets of the sort of the pairs by the first component are the
offsets of the family. -/
theorem off_keyed_pairs (P : List (ℕ × ℕ)) {N q : ℕ} (hq : q ≤ N) :
    off (keyed (fun i => (P.map Prod.fst).getD i 0) (List.range P.length)) q =
      offs (fam P N) q := by
  induction q with
  | zero => simp [off, offs]
  | succ q ih =>
    rw [off_succ, ih (by omega), offs_succ (by simp; omega), deg, row_keyed]
    congr 1
    rw [len, List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [fam, List.getElem_map, List.getElem_range]
    rw [← map_filter_range_pairs P q, List.length_map]

end GraphLinear.Dense.PropStep
