import GraphLinear.Input.Facts

/-!
# The edges of a row presentation

In the two row grammars every edge `{u, v}` occurs twice, as the entry `v` in the row of `u` and
as the entry `u` in the row of `v`. Keeping the entries that exceed the vertex of their row, that
is reading each edge at its smaller endpoint, gives an edge list of the graph
(`isEdgeList_keptEdges`).

The parsers process the rows as lists of numbers: `rowAt l v` is the row of `v`, `keep v r` the
pairs `(v, u)` for the entries `u > v` of a row `r`, and `keptUpTo l i` the pairs kept from the
first `i` rows. After all rows these are the edges `keptEdges l` as pairs of numbers
(`map_val_keptEdges`).
-/

namespace GraphLinear.Input

variable {n : ℕ}

/-! ### Kept entries of one row -/

/-- The pairs `(v, u)` for the entries `u > v` of a row `r` of the vertex `v`. -/
def keep (v : ℕ) (r : List ℕ) : List (ℕ × ℕ) := (r.filter fun u => v < u).map fun u => (v, u)

@[simp] theorem keep_nil (v : ℕ) : keep v [] = [] := rfl

theorem keep_append (v : ℕ) (r r' : List ℕ) : keep v (r ++ r') = keep v r ++ keep v r' := by
  simp [keep, List.filter_append]

theorem keep_singleton (v u : ℕ) : keep v [u] = if v < u then [(v, u)] else [] := by
  by_cases h : v < u <;> simp [keep, h]

theorem length_keep_le (v : ℕ) (r : List ℕ) : (keep v r).length ≤ r.length := by
  simpa [keep] using List.length_filter_le _ r

/-- Reading one more entry `u` of the row of `v`. -/
theorem keep_take_succ (v : ℕ) {r : List ℕ} {j : ℕ} (hj : j < r.length) :
    keep v (r.take (j + 1)) = keep v (r.take j) ++ if v < r[j] then [(v, r[j])] else [] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, keep_append,
    keep_singleton]

/-! ### Rows as lists of numbers -/

/-- The row of the vertex `v` as a list of numbers, empty for `v ≥ n`. -/
def rowAt (l : Fin n → List (Fin n)) (v : ℕ) : List ℕ :=
  if h : v < n then (l ⟨v, h⟩).map Fin.val else []

theorem rowAt_lt (l : Fin n → List (Fin n)) (v : ℕ) : ∀ u ∈ rowAt l v, u < n := by
  intro u hu
  unfold rowAt at hu
  split_ifs at hu
  · obtain ⟨u', -, rfl⟩ := List.mem_map.1 hu
    exact u'.2
  · simp at hu

theorem rowAt_fin (l : Fin n → List (Fin n)) (v : Fin n) : rowAt l v = (l v).map Fin.val := by
  simp [rowAt]

/-- Every row has fewer than `n` entries. -/
theorem length_rowAt_lt {G : Graph n} {l : Fin n → List (Fin n)} (h : IsNeighbourRows G l)
    {v : ℕ} (hv : v < n) : (rowAt l v).length < n := by
  simp only [rowAt, hv, ↓reduceDIte, List.length_map]
  exact h.length_lt _

theorem length_rowWords (l : Fin n → List (Fin n)) : (rowWords l).length = n := by
  simp [rowWords]

/-- The rows from the `i`-th on, for `i < n`. -/
theorem rowWords_drop (l : Fin n → List (Fin n)) {i : ℕ} (hi : i < n) :
    (rowWords l).drop i = rowAt l i :: (rowWords l).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [length_rowWords]; exact hi)]
  simp [rowWords, rowAt, hi]

theorem rowWords_drop_n (l : Fin n → List (Fin n)) : (rowWords l).drop n = [] := by
  simp [rowWords]

/-- The number of entries of the first `i` rows. -/
def entriesUpTo (l : Fin n → List (Fin n)) (i : ℕ) : ℕ :=
  ∑ v ∈ Finset.range i, (rowAt l v).length

theorem entriesUpTo_succ (l : Fin n → List (Fin n)) (i : ℕ) :
    entriesUpTo l (i + 1) = entriesUpTo l i + (rowAt l i).length :=
  Finset.sum_range_succ _ _

theorem entriesUpTo_mono (l : Fin n → List (Fin n)) {i j : ℕ} (h : i ≤ j) :
    entriesUpTo l i ≤ entriesUpTo l j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- **Handshake.** All rows together have `2 |E(G)|` entries. -/
theorem entriesUpTo_n {G : Graph n} {l : Fin n → List (Fin n)} (h : IsNeighbourRows G l) :
    entriesUpTo l n = 2 * edgeCount G := by
  rw [← h.sum_length, entriesUpTo, Finset.sum_range]
  exact Finset.sum_congr rfl fun v _ => by rw [rowAt_fin, List.length_map]

theorem entriesUpTo_le {G : Graph n} {l : Fin n → List (Fin n)} (h : IsNeighbourRows G l)
    {i : ℕ} (hi : i ≤ n) : entriesUpTo l i ≤ 2 * edgeCount G :=
  (entriesUpTo_mono l hi).trans (entriesUpTo_n h).le

/-! ### Kept pairs of the first rows -/

/-- The pairs kept from the first `i` rows. -/
def keptUpTo (l : Fin n → List (Fin n)) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range i).flatMap fun v => keep v (rowAt l v)

@[simp] theorem keptUpTo_zero (l : Fin n → List (Fin n)) : keptUpTo l 0 = [] := rfl

theorem keptUpTo_succ (l : Fin n → List (Fin n)) (i : ℕ) :
    keptUpTo l (i + 1) = keptUpTo l i ++ keep i (rowAt l i) := by
  simp [keptUpTo, List.range_succ, List.flatMap_append]

theorem keptUpTo_prefix (l : Fin n → List (Fin n)) {i j : ℕ} (h : i ≤ j) :
    keptUpTo l i <+: keptUpTo l j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => rw [keptUpTo_succ]; exact ih.trans (List.prefix_append _ _)

theorem length_keptUpTo_le (l : Fin n → List (Fin n)) (i : ℕ) :
    (keptUpTo l i).length ≤ entriesUpTo l i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [keptUpTo_succ, entriesUpTo_succ, List.length_append]
    have := length_keep_le i (rowAt l i)
    omega

theorem mem_keptUpTo_lt (l : Fin n → List (Fin n)) (i : ℕ) :
    ∀ p ∈ keptUpTo l i, p.1 < n ∧ p.2 < n := by
  intro p hp
  simp only [keptUpTo, keep, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at hp
  obtain ⟨v, -, u, ⟨hu, hvu⟩, rfl⟩ := hp
  have := rowAt_lt l v u hu
  exact ⟨by omega, this⟩

/-! ### The kept edges -/

/-- The edges of a row presentation read at their smaller endpoint. -/
def keptEdges (l : Fin n → List (Fin n)) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun v => ((l v).filter fun u => v < u).map fun u => (v, u)

theorem mem_keptEdges {l : Fin n → List (Fin n)} {p : Fin n × Fin n} :
    p ∈ keptEdges l ↔ p.2 ∈ l p.1 ∧ p.1 < p.2 := by
  simp only [keptEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨v, u, ⟨hu, hvu⟩, rfl⟩
    exact ⟨hu, hvu⟩
  · rintro ⟨hu, hvu⟩
    exact ⟨p.1, p.2, ⟨hu, hvu⟩, rfl⟩

theorem nodup_keptEdges {G : Graph n} {l : Fin n → List (Fin n)} (h : IsNeighbourRows G l) :
    (keptEdges l).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun v _ => ?_, ?_⟩
  · exact ((h v).1.filter _).map fun u u' e => (Prod.ext_iff.1 e).2
  · refine (List.nodup_finRange n).imp fun {v v'} hvv' => ?_
    intro p hp hp'
    simp only [List.mem_map] at hp hp'
    obtain ⟨u, -, rfl⟩ := hp
    obtain ⟨u', -, e⟩ := hp'
    exact hvv' (Prod.ext_iff.1 e).1.symm

/-- **The kept edges form an edge list.** In a row presentation of `G`, the entries that exceed
the vertex of their row list every edge of `G` exactly once. -/
theorem isEdgeList_keptEdges {G : Graph n} {l : Fin n → List (Fin n)}
    (h : IsNeighbourRows G l) : IsEdgeList G (keptEdges l) := by
  refine ⟨(nodup_keptEdges h).map_on fun p hp q hq e => ?_, fun e => ?_⟩
  · rw [mem_keptEdges] at hp hq
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · rw [h1, h2] at hp
      exact absurd (hp.2.trans hq.2) (lt_irrefl _)
  · induction e using Sym2.ind with
    | _ a b =>
      simp only [List.mem_map, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨p, hp, e⟩
        rw [mem_keptEdges] at hp
        have hadj := ((h p.1).2 p.2).1 hp.1
        rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
      · intro hab
        rcases lt_trichotomy a b with hlt | rfl | hlt
        · exact ⟨(a, b), mem_keptEdges.2 ⟨((h a).2 b).2 hab, hlt⟩, rfl⟩
        · exact absurd hab G.irrefl
        · exact ⟨(b, a), mem_keptEdges.2 ⟨((h b).2 a).2 hab.symm, hlt⟩, Sym2.eq_swap⟩

/-- After all rows, the kept pairs are the kept edges as pairs of numbers. -/
theorem map_val_keptEdges (l : Fin n → List (Fin n)) :
    (keptEdges l).map (fun e => ((e.1 : ℕ), (e.2 : ℕ))) = keptUpTo l n := by
  rw [keptEdges, List.map_flatMap, keptUpTo, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun v _ => ?_
  rw [rowAt_fin, keep, List.filter_map, List.map_map, List.map_map]
  rfl

theorem length_keptUpTo_n {G : Graph n} {l : Fin n → List (Fin n)} (h : IsNeighbourRows G l) :
    (keptUpTo l n).length = edgeCount G := by
  rw [← map_val_keptEdges, List.length_map, (isEdgeList_keptEdges h).length_eq]

/-- The pairs kept up to the first `j` entries of the row `i` are at most the edges. -/
theorem length_kept_le {G : Graph n} {l : Fin n → List (Fin n)} (h : IsNeighbourRows G l)
    {i j : ℕ} (hi : i < n) :
    (keptUpTo l i ++ keep i ((rowAt l i).take j)).length ≤ edgeCount G := by
  rw [← length_keptUpTo_n h]
  have h1 := (keptUpTo_prefix l (Nat.succ_le_of_lt hi)).length_le
  rw [keptUpTo_succ, List.length_append] at h1
  have h2 : (keep i ((rowAt l i).take j)).length ≤ (keep i (rowAt l i)).length := by
    conv_rhs => rw [← List.take_append_drop j (rowAt l i)]
    rw [keep_append, List.length_append]
    omega
  rw [List.length_append]
  omega

end GraphLinear.Input
