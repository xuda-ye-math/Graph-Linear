import GraphLinear.Dense.Contracts
import GraphLinear.Residual.Exists

/-!
# The listed components of the completion

The completion reads the components of the graph induced on the remaining vertices as a list
`Ts` of duplicate-free lists of vertices (`Listing`): the sets of the lists are the components,
each once. The lists are nonempty and pairwise disjoint, their concatenation lists the remaining
vertices once, a neighbour of a vertex of a list that remains lies in the same list, and the cost
`∑_T f(|T|)` of the local calls is the sum over the lists.

The list number `j` is `Ts.getD j []`; its enumeration, its local instance, its local labelling
and its piece are `enumOf`, `instOf`, `labOf`, `pieceOf`.
-/

namespace GraphLinear.Dense.Complete

open Finset Residual Routines
open scoped Classical

variable {n : ℕ}

/-- A listing of the components: duplicate-free lists of vertices whose sets are the
components, each once. -/
structure Listing (X : Graph n) (I : Input n) (Ts : List (List (Fin n))) : Prop where
  nodup : ∀ T ∈ Ts, T.Nodup
  nodupSets : (Ts.map List.toFinset).Nodup
  comps : ∀ T, T ∈ components X I ↔ T ∈ Ts.map List.toFinset

namespace Listing

variable {X : Graph n} {I : Input n} {Ts : List (List (Fin n))}

theorem mem_comp (h : Listing X I Ts) {T : List (Fin n)} (hT : T ∈ Ts) :
    T.toFinset ∈ components X I :=
  (h.comps _).2 (List.mem_map_of_mem hT)

theorem getD_mem {j : ℕ} (hj : j < Ts.length) : Ts.getD j [] ∈ Ts := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

theorem nodup_getD (h : Listing X I Ts) (j : ℕ) : (Ts.getD j []).Nodup := by
  by_cases hj : j < Ts.length
  · exact h.nodup _ (getD_mem hj)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact List.nodup_nil

theorem mem_rest (h : Listing X I Ts) {T : List (Fin n)} (hT : T ∈ Ts) {x : Fin n}
    (hx : x ∈ T) : x ∈ rest I :=
  mem_rest_of_mem_components (h.mem_comp hT) (List.mem_toFinset.2 hx)

theorem toFinset_eq (h : Listing X I Ts) {T : List (Fin n)} (hT : T ∈ Ts) {x : Fin n}
    (hx : x ∈ T) : T.toFinset = compOf X I x :=
  eq_compOf_of_mem (h.mem_comp hT) (List.mem_toFinset.2 hx)

theorem ne_nil (h : Listing X I Ts) {T : List (Fin n)} (hT : T ∈ Ts) : T ≠ [] := by
  obtain ⟨x, hx, he⟩ := mem_image.1 (h.mem_comp hT)
  have hxx : x ∈ compOf X I x := (mem_compOf_iff X I x x).2 (SimpleGraph.Reachable.refl x)
  rw [he] at hxx
  exact List.ne_nil_of_mem (List.mem_toFinset.1 hxx)

/-- Two lists that share a vertex are the same list. -/
theorem eq_of_mem (h : Listing X I Ts) {i j : ℕ} (hi : i < Ts.length) (hj : j < Ts.length)
    {x : Fin n} (hxi : x ∈ Ts.getD i []) (hxj : x ∈ Ts.getD j []) : i = j := by
  have e1 := h.toFinset_eq (getD_mem hi) hxi
  have e2 := h.toFinset_eq (getD_mem hj) hxj
  rw [List.getD_eq_getElem _ _ hi] at e1
  rw [List.getD_eq_getElem _ _ hj] at e2
  have := h.nodupSets
  have hh : (Ts.map List.toFinset)[i]'(by simpa using hi) =
      (Ts.map List.toFinset)[j]'(by simpa using hj) := by
    simp only [List.getElem_map, e1, e2]
  exact (List.Nodup.getElem_inj_iff this).1 hh

theorem nodup_flatten (h : Listing X I Ts) : Ts.flatten.Nodup := by
  rw [List.nodup_flatten]
  refine ⟨h.nodup, ?_⟩
  have hp := h.nodupSets
  rw [List.Nodup, List.pairwise_map] at hp
  refine hp.imp_of_mem fun {T T'} hT hT' hne => ?_
  intro x hx hx'
  exact hne ((h.toFinset_eq hT hx).trans (h.toFinset_eq hT' hx').symm)

theorem mem_flatten_iff (h : Listing X I Ts) (x : Fin n) : x ∈ Ts.flatten ↔ x ∈ rest I := by
  constructor
  · intro hx
    obtain ⟨T, hT, hxT⟩ := List.mem_flatten.1 hx
    exact h.mem_rest hT hxT
  · intro hx
    obtain ⟨T, hT, he⟩ := List.mem_map.1 ((h.comps _).1 (mem_image_of_mem (compOf X I) hx))
    refine List.mem_flatten.2 ⟨T, hT, List.mem_toFinset.1 ?_⟩
    rw [he]
    exact (mem_compOf_iff X I x x).2 (SimpleGraph.Reachable.refl x)

/-- A remaining neighbour of a vertex of a list lies in the same list. -/
theorem mem_of_adj (h : Listing X I Ts) {T : List (Fin n)} (hT : T ∈ Ts) {x y : Fin n}
    (hx : x ∈ T) (hy : y ∈ rest I) (hxy : X.Adj x y) : y ∈ T := by
  have hxr := h.mem_rest hT hx
  rw [← List.mem_toFinset, h.toFinset_eq hT hx, mem_compOf_iff]
  refine SimpleGraph.Adj.reachable ((restGraph_adj X I x y).2 ⟨hxy, ?_, ?_⟩)
  · exact (mem_rest_iff I x).1 hxr
  · exact (mem_rest_iff I y).1 hy

theorem length_flatten (h : Listing X I Ts) : Ts.flatten.length = #(rest I) := by
  rw [← List.toFinset_card_of_nodup h.nodup_flatten]
  congr 1
  ext x
  rw [List.mem_toFinset, h.mem_flatten_iff]

theorem length_le_flatten (h : Listing X I Ts) : Ts.length ≤ Ts.flatten.length := by
  rw [List.length_flatten]
  have : ∀ T ∈ Ts, 1 ≤ T.length := fun T hT =>
    List.length_pos_iff.2 (h.ne_nil hT)
  calc Ts.length = (Ts.map fun _ => 1).sum := by simp
    _ ≤ (Ts.map List.length).sum := List.sum_le_sum this

theorem length_le (h : Listing X I Ts) : Ts.length ≤ n := by
  have := h.length_le_flatten
  rw [h.length_flatten] at this
  exact this.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))

theorem flatten_le (h : Listing X I Ts) : Ts.flatten.length ≤ n := by
  rw [h.length_flatten]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- The components as the sets of the lists. -/
theorem components_eq (h : Listing X I Ts) :
    components X I = (range Ts.length).image fun j => (Ts.getD j []).toFinset := by
  ext T
  rw [h.comps, mem_image]
  constructor
  · intro hT
    obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hT
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hT'
    exact ⟨j, mem_range.2 hj, by rw [List.getD_eq_getElem _ _ hj]⟩
  · rintro ⟨j, hj, rfl⟩
    exact List.mem_map_of_mem (getD_mem (mem_range.1 hj))

/-- The cost of the local calls as a sum over the lists. -/
theorem componentCost_eq (h : Listing X I Ts) (f : ℕ → ℕ) :
    componentCost f X I = ∑ j ∈ range Ts.length, f (Ts.getD j []).length := by
  rw [componentCost, h.components_eq, sum_image]
  · exact sum_congr rfl fun j _ => by rw [List.toFinset_card_of_nodup (h.nodup_getD j)]
  · intro i hi j hj he
    have hi' := mem_range.1 (mem_coe.1 hi)
    have hj' := mem_range.1 (mem_coe.1 hj)
    have hne := h.ne_nil (getD_mem hi')
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    have hx' : x ∈ Ts.getD j [] := by
      have he' : (Ts.getD i []).toFinset = (Ts.getD j []).toFinset := he
      rw [← List.mem_toFinset, ← he', List.mem_toFinset]
      exact hx
    exact h.eq_of_mem hi' hj' hx hx'

end Listing

/-- The remaining vertices are the vertices that are not named. -/
theorem card_rest {I : Input n} (hI : I.names.Nodup) : #(rest I) + I.names.length = n := by
  have h : rest I = univ \ I.names.toFinset := by
    ext x
    simp [rest]
  rw [h, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    List.toFinset_card_of_nodup hI, Nat.sub_add_cancel]
  exact (List.toFinset_card_of_nodup hI).symm.trans_le
    ((card_le_univ _).trans_eq (Fintype.card_fin n))

end GraphLinear.Dense.Complete
