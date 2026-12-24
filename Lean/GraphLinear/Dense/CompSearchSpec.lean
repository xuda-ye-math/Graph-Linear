import GraphLinear.Dense.CompLists
import GraphLinear.Residual.Record

/-!
# The components of the remaining vertices found by a search

The functional layer of the search for the components of the graph induced on the remaining
vertices (records prop::residual, step 1). The vertices are scanned in increasing order; a
remaining vertex that is not yet reached starts a new component, which a breadth-first search
completes.

* `Found X I x Ts`: after the vertices below `x`, the list `Ts` enumerates the components of
  the remaining vertices below `x`, each as a list of distinct vertices, and its concatenation
  holds exactly the vertices reachable from a remaining vertex below `x`. It starts empty
  (`Found.zero`), is kept by a vertex that is named or already reached (`Found.skip`) and grows
  by the component of a new vertex (`Found.add`); the reached vertices are closed under
  reachability (`Found.closed`).
* `found_final`: at the end, `Ts` enumerates exactly the components (the form of `Comps`), and
  the order histogram is the multiset of the lengths (`histogram_eq`).
* `eq_compOf_of_closed`: a list of vertices reachable from `s`, containing `s` and closed under
  the edges of the remaining graph, is the component of `s`.
* `mem_row_mark_iff`: an entry of the row of a remaining vertex with a nonzero mark is a
  neighbour in the remaining graph.
-/

namespace GraphLinear.Dense.Comp

open Finset Input Structured
open scoped Classical

variable {n : ℕ} {X : Graph n} {I : Residual.Input n}

/-- An entry of the row of a remaining vertex has a nonzero mark exactly when it is a neighbour
in the graph induced on the remaining vertices. -/
theorem mem_row_mark_iff {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) {y : Fin n}
    (hy : y ∈ Residual.rest I) (z : ℕ) :
    (z ∈ rowsN es y ∧ markFn I z ≠ 0) ↔
      ∃ hz : z < n, (Residual.restGraph X I).Adj y ⟨z, hz⟩ := by
  rw [Incidence.mem_row_half_iff_adj hes]
  constructor
  · rintro ⟨⟨hz, hadj⟩, hm⟩
    refine ⟨hz, (Residual.restGraph_adj X I _ _).2 ⟨hadj, (Residual.mem_rest_iff I y).1 hy, ?_⟩⟩
    rw [markFn_val ⟨z, hz⟩] at hm
    split_ifs at hm with h
    · exact (Residual.mem_rest_iff I _).1 h
    · exact absurd rfl hm
  · rintro ⟨hz, hadj⟩
    obtain ⟨h1, -, h3⟩ := (Residual.restGraph_adj X I _ _).1 hadj
    refine ⟨⟨hz, h1⟩, ?_⟩
    have h3' : (⟨z, hz⟩ : Fin n) ∈ Residual.rest I := (Residual.mem_rest_iff I _).2 h3
    simp [markFn_val ⟨z, hz⟩, h3']

/-- A list of vertices reachable from `s`, containing `s` and closed under the edges of the
remaining graph, is the component of `s`. -/
theorem eq_compOf_of_closed {s : Fin n} {L : List (Fin n)} (hs : s ∈ L)
    (hreach : ∀ y ∈ L, (Residual.restGraph X I).Reachable s y)
    (hcl : ∀ y ∈ L, ∀ z, (Residual.restGraph X I).Adj y z → z ∈ L) :
    L.toFinset = Residual.compOf X I s := by
  have H : ∀ u w (q : (Residual.restGraph X I).Walk u w), u ∈ L → w ∈ L := by
    intro u w q
    induction q with
    | nil => exact id
    | cons hadj _ ih => exact fun hu => ih (hcl _ hu _ hadj)
  ext y
  rw [List.mem_toFinset, Residual.mem_compOf_iff]
  exact ⟨hreach y, fun ⟨p⟩ => H s y p hs⟩

/-- After the vertices below `x`: the components found so far. -/
structure Found (X : Graph n) (I : Residual.Input n) (x : ℕ) (Ts : List (List (Fin n))) :
    Prop where
  comp : ∀ T ∈ Ts, ∃ s ∈ Residual.rest I, T.toFinset = Residual.compOf X I s
  nodup : Ts.flatten.Nodup
  reached : ∀ y, y ∈ Ts.flatten ↔
    ∃ s : Fin n, s.val < x ∧ s ∈ Residual.rest I ∧ (Residual.restGraph X I).Reachable s y

theorem Found.zero : Found X I 0 [] :=
  ⟨by simp, by simp, fun y => by simp⟩

/-- The reached vertices are closed under reachability. -/
theorem Found.closed {x : ℕ} {Ts : List (List (Fin n))} (h : Found X I x Ts) {y z : Fin n}
    (hy : y ∈ Ts.flatten) (hyz : (Residual.restGraph X I).Reachable y z) : z ∈ Ts.flatten := by
  obtain ⟨s, h1, h2, h3⟩ := (h.reached y).1 hy
  exact (h.reached z).2 ⟨s, h1, h2, h3.trans hyz⟩

/-- A vertex that is named or already reached adds nothing. -/
theorem Found.skip {x : ℕ} {Ts : List (List (Fin n))} (h : Found X I x Ts) (hx : x < n)
    (hs : (⟨x, hx⟩ : Fin n) ∉ Residual.rest I ∨ (⟨x, hx⟩ : Fin n) ∈ Ts.flatten) :
    Found X I (x + 1) Ts := by
  refine ⟨h.comp, h.nodup, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨s, h1, h2, h3⟩ := (h.reached y).1 hy
    exact ⟨s, Nat.lt_succ_of_lt h1, h2, h3⟩
  · obtain ⟨s, h1, h2, h3⟩ := hy
    by_cases e : s.val < x
    · exact (h.reached y).2 ⟨s, e, h2, h3⟩
    · obtain rfl : s = ⟨x, hx⟩ := Fin.ext (show s.val = x by omega)
      rcases hs with hs | hs
      · exact absurd h2 hs
      · exact h.closed hs h3

/-- A new remaining vertex adds its component. -/
theorem Found.add {x : ℕ} {Ts : List (List (Fin n))} (h : Found X I x Ts) (hx : x < n)
    (hs : (⟨x, hx⟩ : Fin n) ∈ Residual.rest I) {cur : List (Fin n)}
    (hnd : (Ts.flatten ++ cur).Nodup)
    (hcur : cur.toFinset = Residual.compOf X I ⟨x, hx⟩) :
    Found X I (x + 1) (Ts ++ [cur]) := by
  have hmem : ∀ y, y ∈ cur ↔ (Residual.restGraph X I).Reachable ⟨x, hx⟩ y := fun y => by
    rw [← List.mem_toFinset, hcur, Residual.mem_compOf_iff]
  refine ⟨fun T hT => ?_, by simpa using hnd, fun y => ?_⟩
  · rcases List.mem_append.1 hT with hT | hT
    · exact h.comp T hT
    · rw [List.mem_singleton.1 hT]; exact ⟨_, hs, hcur⟩
  · rw [List.flatten_append, List.flatten_singleton, List.mem_append, h.reached, hmem]
    constructor
    · rintro (⟨s, h1, h2, h3⟩ | h3)
      · exact ⟨s, by omega, h2, h3⟩
      · exact ⟨_, Nat.lt_succ_self x, hs, h3⟩
    · rintro ⟨s, h1, h2, h3⟩
      by_cases e : s.val < x
      · exact Or.inl ⟨s, e, h2, h3⟩
      · obtain rfl : s = ⟨x, hx⟩ := Fin.ext (show s.val = x by omega)
        exact Or.inr h3

theorem Found.ne_nil {x : ℕ} {Ts : List (List (Fin n))} (h : Found X I x Ts) {T : List (Fin n)}
    (hT : T ∈ Ts) : T ≠ [] := by
  obtain ⟨s, -, hs⟩ := h.comp T hT
  intro e
  have : s ∈ Residual.compOf X I s := (Residual.mem_compOf_iff X I s s).2 (.refl _)
  rw [← hs, e] at this
  simp at this

theorem Found.nodup_of_mem {x : ℕ} {Ts : List (List (Fin n))} (h : Found X I x Ts)
    {T : List (Fin n)} (hT : T ∈ Ts) : T.Nodup :=
  List.nodup_flatten.1 h.nodup |>.1 T hT

/-- Distinct as lists means distinct as sets. -/
theorem Found.nodup_toFinset {x : ℕ} {Ts : List (List (Fin n))} (h : Found X I x Ts) :
    (Ts.map List.toFinset).Nodup := by
  have hp := (List.nodup_flatten.1 h.nodup).2
  rw [List.Nodup, List.pairwise_map]
  refine hp.imp_of_mem fun {T T'} hT _ hd e => ?_
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil T (h.ne_nil hT)
  have hy' : y ∈ T' := by rw [← List.mem_toFinset, ← e, List.mem_toFinset]; exact hy
  exact hd hy hy'

/-- **The components at the end.** -/
theorem found_final {Ts : List (List (Fin n))} (h : Found X I n Ts) :
    (∀ T ∈ Ts, T.Nodup) ∧ (Ts.map List.toFinset).Nodup ∧
      ∀ T, T ∈ Residual.components X I ↔ T ∈ Ts.map List.toFinset := by
  refine ⟨fun T hT => h.nodup_of_mem hT, h.nodup_toFinset, fun T => ⟨fun hT => ?_, fun hT => ?_⟩⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨T', hT', hsT'⟩ := List.mem_flatten.1 ((h.reached s).2 ⟨s, s.2, hs, .refl _⟩)
    obtain ⟨s', -, hs'⟩ := h.comp T' hT'
    refine List.mem_map.2 ⟨T', hT', ?_⟩
    rw [hs']
    have hss' : (Residual.restGraph X I).Reachable s' s := by
      rw [← Residual.mem_compOf_iff, ← hs', List.mem_toFinset]; exact hsT'
    ext y
    rw [Residual.mem_compOf_iff, Residual.mem_compOf_iff]
    exact ⟨fun h' => hss'.symm.trans h', fun h' => hss'.trans h'⟩
  · obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hT
    obtain ⟨s, hs, e⟩ := h.comp T' hT'
    rw [e]
    exact Finset.mem_image_of_mem _ hs

/-- **The order histogram** is the multiset of the lengths of the found components. -/
theorem histogram_eq {Ts : List (List (Fin n))} (h : Found X I n Ts) :
    Residual.histogram X I = ((Ts.map List.length : List ℕ) : Multiset ℕ) := by
  obtain ⟨-, hnd, hiff⟩ := found_final h
  have hc : Residual.components X I = (Ts.map List.toFinset).toFinset := by
    ext T; rw [hiff, List.mem_toFinset]
  rw [Residual.histogram, hc, List.toFinset_val, List.dedup_eq_self.2 hnd, Multiset.map_coe,
    List.map_map]
  congr 1
  refine List.map_congr_left fun T hT => ?_
  exact List.toFinset_card_of_nodup (h.nodup_of_mem hT)

end GraphLinear.Dense.Comp
