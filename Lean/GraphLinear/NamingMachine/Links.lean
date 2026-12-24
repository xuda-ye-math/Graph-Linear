import GraphLinear.NamingMachine.Lists
import GraphLinear.Routines.SortSpec

/-!
# The links of the passes of the sides and of the preparation of a side

anchors def::sides on lists: the stable counting sort of the indices by side is the array `VS`
(`sortIdx_sideTab`); the classes of a key on a list are the rankings `Naming.keyCells`
(`keyCellsL_toCells`) and their concatenation is the stable sort of the list by the key
(`cellVals_keyCellsL`); the degree sum inside the remaining vertices is twice the number of
edges of `J` (`restDeg_eq`).
-/

namespace GraphLinear.NamingMachine

open Finset Input Structured Routines GraphLinear.Refine
open Naming (sideOf sideSet)
open scoped Classical

variable {n : ℕ}

/-- The table of the sides read at a vertex. -/
theorem sideTab_getD (X : Graph n) {i : ℕ} (h : i < n) :
    (sideTab X).getD i 0 = sideOf X ⟨i, h⟩ := by
  simp [sideTab, tab, List.getD_eq_getElem?_getD, h]

/-- The stable counting sort of the indices by side with the alphabet `2` is `VS`. -/
theorem sortIdx_sideTab (X : Graph n) :
    sortIdx (fun i => (sideTab X).getD i 0) 2 n = sideOrder X := by
  have e : ∀ c, (List.range n).filter (fun i => (sideTab X).getD i 0 = c) =
      (sideList X c).map Fin.val := by
    intro c
    have hr : (List.finRange n).map Fin.val = List.range n :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [← hr, List.filter_map, sideList]
    congr 1
    exact List.filter_congr fun x _ => by
      simp only [Function.comp_apply, sideTab_getD X x.isLt, Fin.eta]
  simp only [sortIdx, csort, show List.range 2 = [0, 1] from rfl, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, e, sideOrder, List.map_append]

/-- Filtering the positions of a list and reading the values back is filtering the list. -/
theorem map_getD_filter_range {α : Type*} (q f : α → ℕ) (P : ℕ → Bool) :
    ∀ l : List α, ((List.range l.length).filter (fun i => P ((l.map q).getD i 0))).map
      (fun i => (l.map f).getD i 0) = (l.filter fun x => P (q x)).map f
  | [] => rfl
  | x :: l => by
    have ih := map_getD_filter_range q f P l
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.filter_cons]
    by_cases hx : P (q x) = true
    · simp only [List.map_cons, List.getD_cons_zero, hx, ↓reduceIte, List.map_map]
      congr 1
    · simp only [List.map_cons, List.getD_cons_zero, hx, Bool.false_eq_true, ↓reduceIte,
        List.map_map]
      rw [← ih]
      rfl

/-- The vertices of the classes of a key in order are the stable sort of the list by the
key. -/
theorem cellVals_keyCellsL {key : Fin n → ℕ} {K : ℕ} {l : List (Fin n)} :
    cellVals (keyCellsL key K l) =
      (sortIdx (fun i => (l.map key).getD i 0) K l.length).map fun i =>
        (l.map Fin.val).getD i 0 := by
  rw [cellVals, keyCellsL, List.flatten_filter_ne_nil, ← List.flatMap_def, sortIdx, csort,
    List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun c _ => ?_
  exact (map_getD_filter_range key Fin.val (fun k => decide (k = c)) l).symm

/-- The degree sum inside the remaining vertices is twice the number of edges of `J`. -/
theorem restDeg_eq (X : Graph n) (I : Residual.Input n) :
    ∑ x ∈ Residual.rest I, nbrCount X (Residual.rest I) x =
      2 * edgeCount (Residual.restGraph X I) := by
  have h1 : ∀ x, deg (Residual.restGraph X I) x =
      if x ∈ Residual.rest I then nbrCount X (Residual.rest I) x else 0 := by
    intro x
    unfold deg nbrs nbrCount
    split_ifs with hx
    · congr 1
      ext y
      simp only [Residual.rest, mem_filter, mem_univ, true_and] at hx ⊢
      simp only [Residual.restGraph, SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨-, ⟨h, -, hy⟩ | ⟨h, hy, -⟩⟩
        · exact ⟨hy, h⟩
        · exact ⟨hy, h.symm⟩
      · rintro ⟨hy, h⟩
        exact ⟨X.ne_of_adj h, Or.inl ⟨h, hx, hy⟩⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro y _ h
      simp only [Residual.restGraph, SimpleGraph.fromRel_adj] at h
      simp only [Residual.rest, mem_filter, mem_univ, true_and, not_not] at hx
      rcases h.2 with ⟨-, h1, -⟩ | ⟨-, -, h1⟩ <;> exact h1 hx
  have h2 : ∑ x, deg (Residual.restGraph X I) x = 2 * edgeCount (Residual.restGraph X I) := by
    rw [sum_congr rfl fun v _ => deg_eq_degree _ v, SimpleGraph.sum_degrees_eq_twice_card_edges,
      edgeCount, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [← h2, sum_congr rfl fun x _ => h1 x, sum_ite_mem, univ_inter]

/-- The classes of a key on a list are the rankings `Naming.keyCells`. -/
theorem keyCellsL_toCells {key : Fin n → ℕ} {K : ℕ} {l : List (Fin n)}
    (hK : ∀ x ∈ l, key x < K) :
    toCells (keyCellsL key K l) = Naming.keyCells key l.toFinset := by
  have hs : (List.range K).filter (fun k => decide (l.filter (fun x => key x = k) ≠ [])) =
      (l.toFinset.image key).sort (· ≤ ·) := by
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
      ((List.pairwise_lt_range.filter _).imp le_of_lt) (Finset.pairwise_sort _ _) ?_
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (Finset.sort_nodup _ _)]
    intro k
    simp only [List.mem_filter, List.mem_range, Finset.mem_sort, Finset.mem_image,
      List.mem_toFinset, ne_eq, decide_eq_true_eq, List.filter_eq_nil_iff, not_forall,
      not_not, exists_prop]
    constructor
    · rintro ⟨-, x, hx, hkx⟩
      exact ⟨x, hx, by simpa using hkx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hK x hx, x, hx, by simp⟩
  rw [toCells, keyCellsL, List.filter_map, Naming.keyCells]
  rw [show ((fun c => decide (c ≠ [])) ∘ fun k => l.filter fun x => decide (key x = k)) =
    fun k => decide (l.filter (fun x => key x = k) ≠ []) from rfl, hs, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, List.toFinset_filter, decide_eq_true_eq]

end GraphLinear.NamingMachine
