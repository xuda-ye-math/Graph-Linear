import GraphLinear.PhasesMachine.Compact
import GraphLinear.Dense.CompLists
import GraphLinear.BlocksMachine.Rows

/-!
# The rows of the compact graph `J` from the incidence lists

The functional layer of the preparation of the phases (`components def::phases`, the input):
the remaining vertices `V = Residual.rest I` in increasing order are `Dense.Comp.restList I`,
whose `a`-th entry is the point `a` of the compact instance (`restList_eq_ofFn`). For every
remaining vertex `x`, the entries of its incidence row that are remaining vertices, renumbered
by their rank in `V` and sorted, form the row of `x` in the compact graph
`matJ (Residual.restGraph X I) V` (`msetSort_restRow`); over all of `V` these are the rows of
the compact graph (`map_msetSort_restFam`), with `onesOn` entries in all.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks BlocksMachine Input Structured Dense.Comp
open scoped Classical

variable {n : ℕ}

namespace PrepRows

/-- The remaining vertices in increasing order are the sorted remaining set. -/
theorem restList_eq_sort (I : Residual.Input n) :
    restList I = (Residual.rest I).sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ (Finset.pairwise_sort _ _) ?_
  · exact ((List.pairwise_lt_finRange n).filter _).imp le_of_lt
  · exact (List.perm_ext_iff_of_nodup nodup_restList (Finset.sort_nodup _ _)).2 fun x => by
      rw [mem_restList, Finset.mem_sort]

/-- The `a`-th remaining vertex is the point `a` of the compact instance. -/
theorem restList_eq_ofFn (I : Residual.Input n) :
    restList I = List.ofFn fun a : Fin #(Residual.rest I) =>
      (Residual.rest I).orderEmbOfFin rfl a := by
  rw [List.ofFn_eq_map, Finset.listMap_orderEmbOfFin_finRange, restList_eq_sort]

theorem length_restList (I : Residual.Input n) : (restList I).length = #(Residual.rest I) := by
  rw [restList_eq_ofFn, List.length_ofFn]

theorem getElem_restList (I : Residual.Input n) {i : ℕ} (hi : i < (restList I).length) :
    (restList I)[i] = (Residual.rest I).orderEmbOfFin rfl ⟨i, by
      rwa [length_restList] at hi⟩ := by
  simp only [restList_eq_ofFn, List.getElem_ofFn]

/-- Every remaining vertex is a point of the compact instance. -/
theorem exists_orderEmb {I : Residual.Input n} {x : Fin n} (hx : x ∈ Residual.rest I) :
    ∃ b : Fin #(Residual.rest I), (Residual.rest I).orderEmbOfFin rfl b = x := by
  have : x ∈ Set.range ((Residual.rest I).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  exact this

/-- The entries of the compact graph: the adjacency of the corresponding remaining vertices. -/
theorem matJ_apply (X : Graph n) (I : Residual.Input n) (a b : Fin #(Residual.rest I)) :
    matJ (Residual.restGraph X I) (Residual.rest I) a b = true ↔
      X.Adj ((Residual.rest I).orderEmbOfFin rfl a) ((Residual.rest I).orderEmbOfFin rfl b) := by
  have ha := (Residual.rest I).orderEmbOfFin_mem rfl a
  have hb := (Residual.rest I).orderEmbOfFin_mem rfl b
  rw [Residual.mem_rest_iff] at ha hb
  simp only [matJ, compressMat, adjMat, decide_eq_true_eq, Residual.restGraph,
    SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h.1
    · exact h.1.symm
  · intro h
    exact ⟨X.ne_of_adj h, Or.inl ⟨h, ha, hb⟩⟩

variable {X : Graph n} {I : Residual.Input n} {es : List (Fin n × Fin n)}

/-- **A row of the compact graph** from the incidence row: the entries `z` that are remaining
vertices (`mk z = 0`), renumbered by `pos` (the rank in `V`) and sorted. -/
theorem msetSort_restRow (hes : IsEdgeList X es) {mk pos : ℕ → ℕ}
    (hmk : ∀ z, z < n → (mk z = 0 ↔ markFn I z ≠ 0))
    (hpos : ∀ b : Fin #(Residual.rest I), pos ((Residual.rest I).orderEmbOfFin rfl b).val = b.val)
    (a : Fin #(Residual.rest I)) :
    Lists.msetSort (((Dense.rowsN es ((Residual.rest I).orderEmbOfFin rfl a).val).filter
        fun z => mk z = 0).map pos) =
      rowL (matJ (Residual.restGraph X I) (Residual.rest I)) a := by
  set e := (Residual.rest I).orderEmbOfFin rfl with he
  set x := e a with hx
  set L := ((Dense.rowsN es x.val).filter fun z => mk z = 0).map pos with hL
  have hrow : (Dense.rowsN es x.val).Nodup := by
    have h := (Incidence.isNeighbourRows_rowsOf hes x).1
    rw [Dense.rowsN, ← Incidence.map_val_rowsOf]
    exact h.map Fin.val_injective
  -- the kept entries are the remaining neighbours
  have hkeep : ∀ z ∈ (Dense.rowsN es x.val).filter (fun z => mk z = 0),
      ∃ b, (e b).val = z ∧ X.Adj x (e b) := by
    intro z hz
    rw [List.mem_filter, decide_eq_true_eq] at hz
    obtain ⟨hzn, hadj⟩ := (Incidence.mem_row_half_iff_adj hes x z).1 hz.1
    have hm := (hmk z hzn).1 hz.2
    rw [markFn_val (I := I) ⟨z, hzn⟩] at hm
    have hr : (⟨z, hzn⟩ : Fin n) ∈ Residual.rest I := by
      by_contra hc
      simp [hc] at hm
    obtain ⟨b, hb⟩ := exists_orderEmb hr
    exact ⟨b, by rw [he, hb], by rw [he, hb]; exact hadj⟩
  have hmem : ∀ j, j ∈ L ↔ j ∈ rowL (matJ (Residual.restGraph X I) (Residual.rest I)) a := by
    intro j
    rw [hL, List.mem_map, mem_rowL]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, rfl, hadj⟩ := hkeep z hz
      rw [hpos b]
      exact ⟨b.2, (matJ_apply X I a b).2 hadj⟩
    · rintro ⟨hj, hM⟩
      have hadj := (matJ_apply X I a ⟨j, hj⟩).1 hM
      have hr := (Residual.rest I).orderEmbOfFin_mem rfl ⟨j, hj⟩
      refine ⟨(e ⟨j, hj⟩).val, ?_, hpos ⟨j, hj⟩⟩
      rw [List.mem_filter, decide_eq_true_eq, Incidence.mem_row_half_iff_adj hes x]
      refine ⟨⟨(e ⟨j, hj⟩).2, hadj⟩, (hmk _ (e ⟨j, hj⟩).2).2 ?_⟩
      have hr' : e ⟨j, hj⟩ ∈ Residual.rest I := hr
      rw [markFn_val]
      simp [hr']
  have hLnd : L.Nodup := by
    refine (hrow.filter _).map_on fun z hz z' hz' hzz => ?_
    obtain ⟨b, rfl, -⟩ := hkeep z hz
    obtain ⟨b', rfl, -⟩ := hkeep z' hz'
    rw [hpos b, hpos b'] at hzz
    rw [Fin.ext hzz]
  have hrnd : (rowL (matJ (Residual.restGraph X I) (Residual.rest I)) a).Nodup :=
    (rowL_sorted _ a).imp ne_of_lt |>.nodup
  have hperm : L.Perm (rowL (matJ (Residual.restGraph X I) (Residual.rest I)) a) :=
    (List.perm_ext_iff_of_nodup hLnd hrnd).2 hmem
  exact List.Perm.eq_of_pairwise' (Lists.msetSort_sorted L) ((rowL_sorted _ a).imp le_of_lt)
    ((Lists.msetSort_perm L).trans hperm)

/-- **The rows of the compact graph** from the incidence lists of the remaining vertices. -/
theorem map_msetSort_restFam (hes : IsEdgeList X es) {mk pos : ℕ → ℕ}
    (hmk : ∀ z, z < n → (mk z = 0 ↔ markFn I z ≠ 0))
    (hpos : ∀ b : Fin #(Residual.rest I), pos ((Residual.rest I).orderEmbOfFin rfl b).val = b.val) :
    (rawFam (Dense.rowsN es) mk pos ((restList I).map Fin.val)).map Lists.msetSort =
      rowsOf (matJ (Residual.restGraph X I) (Residual.rest I)) := by
  rw [restList_eq_ofFn, rawFam, List.map_map, List.map_map, List.map_ofFn, rowsOf]
  exact congrArg List.ofFn (funext fun a => msetSort_restRow hes hmk hpos a)

end PrepRows

end GraphLinear.PhasesMachine
