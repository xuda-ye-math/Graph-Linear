import GraphLinear.Structured.IncidenceSpec

/-!
# The incidence lists of a graph

For an edge list of a simple graph `G` on `[n]` (`Input.IsEdgeList`), the row of every vertex
`v` in the incidences `half es` lists each neighbour of `v` exactly once
(`nodup_row_half`, `mem_row_half_iff_adj`), so the rows form a row presentation of `G` in the
sense of `Input.IsNeighbourRows` (`isNeighbourRows_rowsOf`). The words
`n, deg 0, row 0, deg 1, row 1, …` present `G` in the grammar `Format.rows`
(`presents_rows`).
-/

namespace GraphLinear.Structured.Incidence

open Input

/-- An incidence `(v, u)` occurs iff some edge joins `v` and `u` in either orientation. -/
theorem mem_half {es : List (ℕ × ℕ)} {v u : ℕ} :
    (v, u) ∈ half es ↔ ∃ e ∈ es, (e.1 = v ∧ e.2 = u) ∨ (e.2 = v ∧ e.1 = u) := by
  simp only [half, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff]
  constructor
  · rintro ⟨e, he, h | h⟩
    · exact ⟨e, he, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
    · exact ⟨e, he, Or.inr ⟨h.1.symm, h.2.symm⟩⟩
  · rintro ⟨e, he, h | h⟩
    · exact ⟨e, he, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
    · exact ⟨e, he, Or.inr ⟨h.1.symm, h.2.symm⟩⟩

theorem mem_row {hs : List (ℕ × ℕ)} {v u : ℕ} : u ∈ row hs v ↔ (v, u) ∈ hs := by
  simp only [row, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩; exact hp
  · intro h; exact ⟨_, ⟨h, rfl⟩, rfl⟩

/-- The row of `v` in the incidences of one more edge. -/
theorem row_half_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) (v : ℕ) :
    row (half (e :: es)) v =
      ((if e.1 = v then [e.2] else []) ++ if e.2 = v then [e.1] else []) ++ row (half es) v := by
  rw [show e :: es = [e] ++ es from rfl, half_append, row_append]
  congr 1
  rw [show half [e] = [(e.1, e.2)] ++ [(e.2, e.1)] from rfl, row_append, row_singleton,
    row_singleton]

/-- The edges of `es` as pairs of numbers. -/
def vals {n : ℕ} (es : List (Fin n × Fin n)) : List (ℕ × ℕ) :=
  es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))

/-- Without loops and repeated edges, every row lists distinct entries. -/
theorem nodup_row_half {n : ℕ} {es : List (Fin n × Fin n)}
    (hnd : (es.map fun e => s(e.1, e.2)).Nodup) (hl : ∀ e ∈ es, e.1 ≠ e.2) (v : ℕ) :
    (row (half (vals es)) v).Nodup := by
  induction es with
  | nil => simp [vals]
  | cons e es ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have he := hl e (by simp)
    have hne : (e.1 : ℕ) ≠ e.2 := fun h => he (Fin.ext h)
    rw [show vals (e :: es) = ((e.1 : ℕ), (e.2 : ℕ)) :: vals es from rfl, row_half_cons,
      List.nodup_append]
    refine ⟨?_, ih hnd.2 fun e' h => hl e' (by simp [h]), ?_⟩
    · split_ifs with h1 h2 <;> simp_all
    · intro u hu u' hu' huu'
      subst huu'
      rw [mem_row, mem_half] at hu'
      obtain ⟨e', he', hvu⟩ := hu'
      simp only [vals, List.mem_map] at he'
      obtain ⟨f, hf, rfl⟩ := he'
      apply hnd.1
      refine List.mem_map.2 ⟨f, hf, ?_⟩
      have hu' : ((e.1 : ℕ) = v ∧ u = e.2) ∨ ((e.2 : ℕ) = v ∧ u = e.1) := by
        simp only [List.mem_append] at hu
        split_ifs at hu <;> simp at hu <;> omega
      simp only at hvu
      rw [Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
      omega

/-- For an edge list of `G`, the row of `v` holds exactly the neighbours of `v`. -/
theorem mem_row_half_iff_adj {n : ℕ} {G : Graph n} {es : List (Fin n × Fin n)}
    (h : IsEdgeList G es) (v : Fin n) (u : ℕ) :
    u ∈ row (half (vals es)) v ↔ ∃ hu : u < n, G.Adj v ⟨u, hu⟩ := by
  rw [mem_row, mem_half]
  constructor
  · rintro ⟨e', he', hvu⟩
    simp only [vals, List.mem_map] at he'
    obtain ⟨f, hf, rfl⟩ := he'
    have hmem : G.Adj f.1 f.2 := (h.2 _).1 (List.mem_map.2 ⟨f, hf, rfl⟩)
    rcases hvu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h2
      obtain rfl : f.1 = v := Fin.ext h1
      exact ⟨f.2.2, hmem⟩
    · subst h2
      obtain rfl : f.2 = v := Fin.ext h1
      exact ⟨f.1.2, hmem.symm⟩
  · rintro ⟨hu, hadj⟩
    obtain ⟨f, hf, hfe⟩ := List.mem_map.1 ((h.2 s(v, ⟨u, hu⟩)).2 hadj)
    refine ⟨((f.1 : ℕ), (f.2 : ℕ)), List.mem_map.2 ⟨f, hf, rfl⟩, ?_⟩
    rw [Sym2.eq_iff] at hfe
    rcases hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h2], by rw [h1]⟩

/-- The rows of the incidences of `es` as lists of vertices. -/
def rowsOf {n : ℕ} (es : List (Fin n × Fin n)) (v : Fin n) : List (Fin n) :=
  (row (half (vals es)) v).filterMap fun u => if hu : u < n then some ⟨u, hu⟩ else none

theorem map_val_filterMap {n : ℕ} {L : List ℕ} (hL : ∀ u ∈ L, u < n) :
    (L.filterMap fun u => if hu : u < n then some (⟨u, hu⟩ : Fin n) else none).map Fin.val =
      L := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    have hu := hL u (by simp)
    simp only [List.filterMap_cons, hu, ↓reduceDIte, List.map_cons]
    rw [ih fun u' h => hL u' (by simp [h])]

theorem map_val_rowsOf {n : ℕ} (es : List (Fin n × Fin n)) (v : Fin n) :
    (rowsOf es v).map Fin.val = row (half (vals es)) v := by
  refine map_val_filterMap fun u hu => ?_
  rw [mem_row, mem_half] at hu
  obtain ⟨e, he, h⟩ := hu
  simp only [vals, List.mem_map] at he
  obtain ⟨f, -, rfl⟩ := he
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [f.2.2, f.1.2]

/-- The rows of an edge list of `G` list the neighbours of every vertex exactly once. -/
theorem isNeighbourRows_rowsOf {n : ℕ} {G : Graph n} {es : List (Fin n × Fin n)}
    (h : IsEdgeList G es) : IsNeighbourRows G (rowsOf es) := by
  have hl : ∀ e ∈ es, e.1 ≠ e.2 := fun e he =>
    G.ne_of_adj ((h.2 _).1 (List.mem_map.2 ⟨e, he, rfl⟩))
  intro v
  refine ⟨List.Nodup.filterMap (fun a a' b hb hb' => ?_) (nodup_row_half h.1 hl v), fun u => ?_⟩
  · split_ifs at hb hb' <;> simp_all [Fin.ext_iff]
  · rw [← List.mem_map_of_injective Fin.val_injective, map_val_rowsOf,
      mem_row_half_iff_adj h]
    simp

/-- The words `n, deg 0, row 0, …, deg (n - 1), row (n - 1)` of the incidences of an edge
list of `G` present `G` in the grammar of rows with lengths. -/
theorem presents_rows {n : ℕ} {G : Graph n} {es : List (Fin n × Fin n)}
    (h : IsEdgeList G es) :
    Presents .rows n G (n :: (List.range n).flatMap fun v =>
      deg (half (vals es)) v :: row (half (vals es)) v) := by
  refine ⟨rowsOf es, isNeighbourRows_rowsOf h, ?_⟩
  have hl : ∀ i, (rowsOf es i).length = deg (half (vals es)) i := fun i => by
    rw [← List.length_map Fin.val, map_val_rowsOf, deg]
  simp only [hl, map_val_rowsOf, List.ofFn_eq_map]
  congr 1
  rw [List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp) fun i _ _ => by simp

end GraphLinear.Structured.Incidence
