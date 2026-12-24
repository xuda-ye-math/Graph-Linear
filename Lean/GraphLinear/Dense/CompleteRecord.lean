import GraphLinear.Dense.CompleteData
import GraphLinear.Routines.TapeSpec

/-!
# The records of the listed components

The record of a labelled local instance (`Residual.localRecord`) in the form the completion
writes it: from the order `k`, the vertex colours `vc` and the table `adj` of the pair colours,
on the natural numbers, `recOf k vc adj` is `k`, the number of edges, the colours of
`0, …, k - 1` and the sorted pairs `[a, b]`, `a < b`, of the table (`recEdges`), row by row
(`localRecord_eq_recOf`).

For the list `T` of a component, `pieceOf T` is the piece with the enumeration of the list and
the labelling `Relations.localCanon C` of its local instance; its record is `recOf` of the
colours and the table read through the inverse labelling (`record_pieceOf`). The records of all
lists have at most `m` edges in all (`sum_recEdges_le`): every edge of a record is an edge of the
graph inside its component.
-/

namespace GraphLinear.Dense.Complete

open Finset Input Residual Routines Routines.Tape
open scoped Classical

variable {n : ℕ}

/-! ### Records on the natural numbers -/

/-- The row `a` of the edges of a record: the pairs `[a, b]`, `a < b < k`, of the table. -/
def recRow (k : ℕ) (adj : ℕ → ℕ → ℕ) (a : ℕ) : List (List ℕ) :=
  (List.range k).filterMap fun b => if a < b ∧ adj a b = 1 then some [a, b] else none

/-- The edges of a record: the sorted pairs of the table, row by row. -/
def recEdges (k : ℕ) (adj : ℕ → ℕ → ℕ) : List (List ℕ) :=
  (List.range k).flatMap (recRow k adj)

/-- A record from the order, the colours and the table of the pair colours. -/
def recOf (k : ℕ) (vc : ℕ → ℕ) (adj : ℕ → ℕ → ℕ) : List ℕ :=
  k :: (recEdges k adj).length :: ((List.range k).map vc ++ (recEdges k adj).flatten)

theorem length_recOf (k : ℕ) (vc : ℕ → ℕ) (adj : ℕ → ℕ → ℕ) :
    (recOf k vc adj).length = 2 + k + 2 * (recEdges k adj).length := by
  have h : ∀ l ∈ recEdges k adj, l.length = 2 := by
    intro l hl
    simp only [recEdges, recRow, List.mem_flatMap, List.mem_filterMap, List.mem_range,
      Option.ite_none_right_eq_some, Option.some.injEq] at hl
    obtain ⟨a, -, b, -, -, rfl⟩ := hl
    rfl
  rw [recOf, List.length_cons, List.length_cons, List.length_append, List.length_map,
    List.length_range, List.length_flatten, List.map_congr_left h, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

theorem recRow_congr {k : ℕ} {adj adj' : ℕ → ℕ → ℕ} {a : ℕ}
    (h : ∀ b < k, adj a b = adj' a b) : recRow k adj a = recRow k adj' a := by
  refine List.filterMap_congr fun b hb => ?_
  rw [h b (List.mem_range.1 hb)]

theorem recEdges_congr {k : ℕ} {adj adj' : ℕ → ℕ → ℕ}
    (h : ∀ a < k, ∀ b < k, adj a b = adj' a b) : recEdges k adj = recEdges k adj' :=
  List.flatMap_congr fun a ha => recRow_congr (h a (List.mem_range.1 ha))

theorem recOf_congr {k : ℕ} {vc vc' : ℕ → ℕ} {adj adj' : ℕ → ℕ → ℕ}
    (hvc : ∀ a < k, vc a = vc' a) (h : ∀ a < k, ∀ b < k, adj a b = adj' a b) :
    recOf k vc adj = recOf k vc' adj' := by
  rw [recOf, recOf, recEdges_congr h, List.map_congr_left fun a ha => hvc a (List.mem_range.1 ha)]

theorem mem_recEdges {k : ℕ} {adj : ℕ → ℕ → ℕ} {l : List ℕ} :
    l ∈ recEdges k adj ↔ ∃ a b, a < b ∧ b < k ∧ adj a b = 1 ∧ l = [a, b] := by
  simp only [recEdges, recRow, List.mem_flatMap, List.mem_filterMap, List.mem_range,
    Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨a, -, b, hb, ⟨hab, h⟩, rfl⟩
    exact ⟨a, b, hab, hb, h, rfl⟩
  · rintro ⟨a, b, hab, hb, h, rfl⟩
    exact ⟨a, by omega, b, hb, ⟨hab, h⟩, rfl⟩

theorem nodup_recEdges (k : ℕ) (adj : ℕ → ℕ → ℕ) : (recEdges k adj).Nodup := by
  rw [recEdges, List.nodup_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · refine (List.nodup_range).filterMap fun b b' l hb hb' => ?_
    simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hb hb'
    rw [← hb.2] at hb'
    simpa using hb'.2.symm
  · refine List.nodup_range.imp fun {a a'} hne => ?_
    intro l hl hl'
    simp only [recRow, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq] at hl hl'
    obtain ⟨b, -, -, rfl⟩ := hl
    obtain ⟨b', -, -, he⟩ := hl'
    simp only [List.cons.injEq] at he
    exact hne he.1.symm

/-- The record of a labelled local instance, on the natural numbers. -/
theorem localRecord_eq_recOf {k : ℕ} (Y : Coloured k) :
    localRecord Y = recOf k (Relations.vcN Y) (Relations.pcN Y) := by
  have hE : localEdges Y = recEdges k (Relations.pcN Y) := by
    rw [localEdges, recEdges, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    refine List.flatMap_congr fun a _ => ?_
    rw [recRow, ← List.map_coe_finRange_eq_range, List.filterMap_map]
    refine List.filterMap_congr fun b _ => ?_
    have hp : Relations.pcN Y a b = Y.pc a b := by simp [Relations.pcN]
    simp only [Function.comp_apply, hp, Fin.lt_def]
  have hV : List.ofFn Y.vc = (List.range k).map (Relations.vcN Y) := by
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    exact List.map_congr_left fun a _ => by simp [Relations.vcN]
  rw [localRecord_eq, recOf, hE, hV]

/-! ### The pieces of the listed components -/

/-- The enumeration of the vertices of a list. -/
def enumOf (T : List (Fin n)) (i : Fin T.length) : Fin n := T[i]

/-- The local instance of a list of vertices. -/
noncomputable def instOf (X : Graph n) (I : Input n) (T : List (Fin n)) : Coloured T.length :=
  localInstance X I (enumOf T)

/-- The local labelling of a list of vertices. -/
noncomputable def labOf (X : Graph n) (I : Input n) (C : Relations.GraphCanonizer)
    (T : List (Fin n)) : Equiv.Perm (Fin T.length) :=
  Relations.localCanon C (instOf X I T)

/-- The piece of a list of vertices. -/
noncomputable def pieceOf (X : Graph n) (I : Input n) (C : Relations.GraphCanonizer)
    (T : List (Fin n)) : Piece n :=
  ⟨T.length, enumOf T, labOf X I C T⟩

/-- The inverse of the local labelling on the natural numbers. -/
noncomputable def invOf (X : Graph n) (I : Input n) (C : Relations.GraphCanonizer)
    (T : List (Fin n)) : ℕ → ℕ :=
  permTab (labOf X I C T)⁻¹

/-- The colours of the record of a list, read through the inverse labelling. -/
noncomputable def recVc (X : Graph n) (I : Input n) (C : Relations.GraphCanonizer)
    (T : List (Fin n)) (a : ℕ) : ℕ :=
  Relations.vcN (instOf X I T) (invOf X I C T a)

/-- The table of the record of a list, read through the inverse labelling. -/
noncomputable def recAdj (X : Graph n) (I : Input n) (C : Relations.GraphCanonizer)
    (T : List (Fin n)) (a b : ℕ) : ℕ :=
  Relations.pcN (instOf X I T) (invOf X I C T a) (invOf X I C T b)

/-- The record that the completion writes for a list. -/
noncomputable def recList (X : Graph n) (I : Input n) (C : Relations.GraphCanonizer)
    (T : List (Fin n)) : List ℕ :=
  recOf T.length (recVc X I C T) (recAdj X I C T)

theorem pcN_instOf (X : Graph n) (I : Input n) (T : List (Fin n)) {i j : ℕ}
    (hi : i < T.length) (hj : j < T.length) :
    Relations.pcN (instOf X I T) i j = if X.Adj T[i] T[j] then 1 else 0 := by
  simp only [Relations.pcN, hi, hj, and_self, dite_true, instOf, localInstance, enumOf]
  rfl

theorem vcN_instOf (X : Graph n) (I : Input n) (T : List (Fin n)) {i : ℕ}
    (hi : i < T.length) : Relations.vcN (instOf X I T) i = sigRank X I T[i] := by
  simp [Relations.vcN, hi, instOf, localInstance, enumOf]

theorem invOf_lt (X : Graph n) (I : Input n) (C : Relations.GraphCanonizer) (T : List (Fin n))
    {a : ℕ} (ha : a < T.length) : invOf X I C T a < T.length :=
  permTab_lt _ ha

/-- The record of the piece of a list is the record that the completion writes. -/
theorem record_pieceOf (X : Graph n) (I : Input n) (C : Relations.GraphCanonizer)
    (T : List (Fin n)) : (pieceOf X I C T).record X I = recList X I C T := by
  rw [Piece.record, localRecord_eq_recOf, recList]
  refine recOf_congr (fun a ha => ?_) fun a ha b hb => ?_
  · have ha' : a < T.length := ha
    simp [Relations.vcN, ha', recVc, invOf, permTab, pieceOf, instOf]
    rfl
  · have ha' : a < T.length := ha
    have hb' : b < T.length := hb
    simp [Relations.pcN, ha', hb', recAdj, invOf, permTab, pieceOf, instOf]
    rfl

theorem length_recList (X : Graph n) (I : Input n) (C : Relations.GraphCanonizer)
    (T : List (Fin n)) : (recList X I C T).length =
      2 + T.length + 2 * (recEdges T.length (recAdj X I C T)).length :=
  length_recOf _ _ _

/-! ### The number of edges of the records -/

/-- The edges of the graph with both ends in the list `T`. -/
noncomputable def edgesIn (es : List (Fin n × Fin n)) (T : List (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  ((es.map fun e => s(e.1, e.2)).toFinset).filter fun e => ∀ y ∈ e, y ∈ T

/-- The edges of the record of a list are edges of the graph inside the list. -/
theorem length_recEdges_le {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (I : Input n) (C : Relations.GraphCanonizer) {T : List (Fin n)} (hT : T.Nodup) :
    (recEdges T.length (recAdj X I C T)).length ≤ #(edgesIn es T) := by
  by_cases hnil : T = []
  · subst hnil
    simp [recEdges]
  have hne : T ≠ [] := hnil
  obtain ⟨x0, -⟩ := List.exists_mem_of_ne_nil _ hne
  set g : ℕ → Fin n := fun a => if h : invOf X I C T a < T.length then T[invOf X I C T a] else x0
  have hga : ∀ a (ha : a < T.length), g a = T[invOf X I C T a]'(invOf_lt X I C T ha) :=
    fun a ha => by simp only [g, invOf_lt X I C T ha, dite_true]
  have hg : ∀ a < T.length, ∀ a' < T.length, g a = g a' → a = a' := by
    intro a ha a' ha' he
    rw [hga a ha, hga a' ha'] at he
    have := (List.Nodup.getElem_inj_iff hT).1 he
    have hp : (labOf X I C T)⁻¹ ⟨a, ha⟩ = (labOf X I C T)⁻¹ ⟨a', ha'⟩ := by
      ext
      simpa [invOf, permTab, ha, ha'] using this
    simpa using hp
  set f : List ℕ → Sym2 (Fin n) := fun l => s(g (l.getD 0 0), g (l.getD 1 0))
  rw [← List.toFinset_card_of_nodup (nodup_recEdges _ _)]
  refine card_le_card_of_injOn f (fun l hl => ?_) fun l hl l' hl' he => ?_
  · obtain ⟨a, b, hab, hb, h1, rfl⟩ := mem_recEdges.1 (List.mem_toFinset.1 hl)
    have ha' := invOf_lt X I C T (show a < T.length by omega)
    have hb' := invOf_lt X I C T hb
    have hadj : X.Adj T[invOf X I C T a] T[invOf X I C T b] := by
      by_contra hn
      simp [recAdj, pcN_instOf X I T ha' hb', hn] at h1
    have hf : f [a, b] = s(T[invOf X I C T a], T[invOf X I C T b]) := by
      simp only [f, List.getD_cons_zero, List.getD_cons_succ, hga a (by omega), hga b hb]
    rw [mem_coe, edgesIn, mem_filter, hf, List.mem_toFinset]
    refine ⟨?_, fun y hy => ?_⟩
    · exact (hes.2 _).2 hadj
    · rcases Sym2.mem_iff.1 hy with rfl | rfl <;> exact List.getElem_mem _
  · obtain ⟨a, b, hab, hb, -, rfl⟩ := mem_recEdges.1 (List.mem_toFinset.1 hl)
    obtain ⟨a', b', hab', hb', -, rfl⟩ := mem_recEdges.1 (List.mem_toFinset.1 hl')
    simp only [f, List.getD_cons_zero, List.getD_cons_succ, Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hg a (by omega) a' (by omega) h1, hg b hb b' hb' h2]
    · have e1 := hg a (by omega) b' hb' h1
      have e2 := hg b hb a' (by omega) h2
      omega

/-- The edges inside the lists of a listing are at most the edges of the graph. -/
theorem sum_card_edgesIn_le {X : Graph n} {I : Input n} {Ts : List (List (Fin n))}
    (h : Listing X I Ts) {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) :
    ∑ j ∈ range Ts.length, #(edgesIn es (Ts.getD j [])) ≤ es.length := by
  rw [← card_biUnion]
  · calc _ ≤ #((es.map fun e => s(e.1, e.2)).toFinset) :=
          card_le_card (biUnion_subset.2 fun j _ => filter_subset _ _)
      _ = es.length := by rw [List.toFinset_card_of_nodup hes.1, List.length_map]
  · intro i hi j hj hij
    refine disjoint_left.2 fun e he he' => hij ?_
    simp only [edgesIn, mem_filter] at he he'
    induction e using Sym2.ind with
    | h x y =>
      exact h.eq_of_mem (mem_range.1 (mem_coe.1 hi)) (mem_range.1 (mem_coe.1 hj))
        (he.2 x (Sym2.mem_mk_left x y)) (he'.2 x (Sym2.mem_mk_left x y))

/-- The records of the lists of a listing have at most `m` edges in all. -/
theorem sum_recEdges_le {X : Graph n} {I : Input n} {Ts : List (List (Fin n))}
    (h : Listing X I Ts) {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (C : Relations.GraphCanonizer) :
    ∑ j ∈ range Ts.length,
      (recEdges (Ts.getD j []).length (recAdj X I C (Ts.getD j []))).length ≤ es.length :=
  (sum_le_sum fun j _ => length_recEdges_le hes I C (h.nodup_getD j)).trans
    (sum_card_edgesIn_le h hes)

/-- A sum over the indices of a list. -/
theorem sum_range_getD {α : Type*} (Ts : List α) (f : α → ℕ) (d : α) :
    ∑ j ∈ range Ts.length, f (Ts.getD j d) = (Ts.map f).sum := by
  induction Ts with
  | nil => simp
  | cons T Ts ih =>
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    ring

/-- The records of the lists of a listing have at most `3 n + 2 m` entries in all. -/
theorem sum_length_recList_le {X : Graph n} {I : Input n} {Ts : List (List (Fin n))}
    (h : Listing X I Ts) {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (C : Relations.GraphCanonizer) :
    ∑ j ∈ range Ts.length, (recList X I C (Ts.getD j [])).length ≤ 3 * n + 2 * es.length := by
  have h1 := sum_recEdges_le h hes C
  have h2 : ∑ j ∈ range Ts.length, (Ts.getD j []).length = Ts.flatten.length := by
    rw [List.length_flatten, sum_range_getD]
  have h3 := h.flatten_le
  have h4 := h.length_le
  simp only [length_recList, sum_add_distrib, sum_const, card_range, smul_eq_mul,
    ← mul_sum] at *
  omega

end GraphLinear.Dense.Complete
