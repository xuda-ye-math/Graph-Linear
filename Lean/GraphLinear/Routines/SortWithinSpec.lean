import GraphLinear.Routines.ListSegment

/-!
# Sorting every list of a family: the functional specification

Sorting all entries of the concatenation of a family of lists stably by value and then stably by
their list gives the entries list by list, each list sorted: the values in this order are the
concatenation of the sorted lists `Lists.msetSort` (`map_valOf_csort_lstOf`). This is the sorted
list of neighbour colours of every vertex used by one round of colour refinement
(`Refine.signature` sorts the multiset of neighbour colours with `Multiset.sort`, which is
`Lists.msetSort`).
-/

namespace GraphLinear.Routines

variable {ls : List (List ℕ)}

theorem flatten_map_range_ite (N i : ℕ) (X : List ℕ) :
    ((List.range N).map fun j => if j = i then X else []).flatten = if i < N then X else [] := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih]
    by_cases h : i < N
    · simp [h, show i < N + 1 by omega, show N ≠ i by omega]
    · by_cases h' : i = N
      · subst h'; simp
      · simp [h, show ¬ i < N + 1 by omega, Ne.symm h']

/-- The values of the entries of the list `i`, in order, are the list `i`. -/
theorem map_valOf_filter_lstOf {i : ℕ} (hi : i < ls.length) :
    ((List.range (ents ls).length).filter fun e => lstOf ls e = i).map (valOf ls) =
      ls.getD i [] := by
  have hg : (List.range (ents ls).length).map (fun e => (ents ls).getD e (0, 0)) = ents ls := by
    refine List.ext_getElem (by simp) fun e h₁ h₂ => ?_
    simp [List.getElem?_eq_getElem h₂]
  set g : ℕ × ℕ → ℕ := fun q => (ls.getD q.1 []).getD q.2 0 with hgdef
  have hv : ∀ e ∈ (List.range (ents ls).length).filter (fun e => lstOf ls e = i),
      valOf ls e = g ((ents ls).getD e (0, 0)) := by
    intro e he
    simp only [List.mem_filter, List.mem_range] at he
    rw [valOf, getD_flatten he.1]
    rfl
  rw [List.map_congr_left hv]
  have : ((List.range (ents ls).length).filter fun e => lstOf ls e = i).map
      (fun e => g ((ents ls).getD e (0, 0))) =
      (((List.range (ents ls).length).map fun e => (ents ls).getD e (0, 0)).filter
        fun q => q.1 = i).map g := by
    rw [List.filter_map, List.map_map]; rfl
  rw [this, hg, ents, List.filter_flatten, List.map_flatten, List.map_map, List.map_map]
  have hblock : ∀ j, (((List.range (len ls j)).map fun k => (j, k)).filter (fun q => q.1 = i)).map g
      = if j = i then ls.getD i [] else [] := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [List.filter_eq_self.2 (by simp), List.map_map]
      simp only [↓reduceIte]
      refine List.ext_getElem (by simp [len]) fun k h₁ h₂ => ?_
      simp only [List.getElem_map, List.getElem_range, hgdef]
      exact List.getD_eq_getElem _ _ h₂
    · rw [List.filter_eq_nil_iff.2 (by simp [hj]), List.map_nil]
      simp only [hj, ↓reduceIte]
  simp only [Function.comp_def, hblock]
  rw [flatten_map_range_ite]
  simp only [hi, ↓reduceIte]

/-- **Sorting every list.** The values of the entries sorted by value and then by list are the
concatenation of the sorted lists. -/
theorem map_valOf_csort_lstOf {M : ℕ} (hM : ∀ e < ls.flatten.length, valOf ls e < M) :
    (csort (lstOf ls) ls.length (byVal ls M)).map (valOf ls) =
      (ls.map Lists.msetSort).flatten := by
  conv_rhs => rw [← range_map_getD (ls := ls), List.map_map]
  rw [csort, List.map_flatMap, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [List.mem_range] at hc
  rw [byVal, sortIdx, filter_csort_eq, map_csort (fun x hx => ?_), ← length_ents,
    map_valOf_filter_lstOf hc]
  · rfl
  · simp only [List.mem_filter, List.mem_range] at hx
    exact hM x hx.1

end GraphLinear.Routines
