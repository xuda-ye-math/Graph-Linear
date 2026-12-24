import GraphLinear.Dense.Tables
import GraphLinear.Propagation.Steps
import GraphLinear.Refine.RankBridge
import GraphLinear.Routines.ListRankSpec

/-!
# The tables of the dense branch are the functions of the specification

The links between the functional layer of `Dense/Tables.lean`, which the sorting and ranking
routines compute, and the definitions of the refinement, the propagation phase and the residual
completion, for the incidence rows of an edge list of the graph:

* `refineTab_eq`: the table `refineTab` is the refinement `Refine.refineBy` by a marked set;
* `posFam_eq`, `posFam_names_eq`: the family `posFam` lists the positions
  `Propagation.positionsIn`, and `Residual.namedPositions` for the names of a residual input;
* `stepCol_eq`: the table `sigTab` of the old colours and the positions in the batch is the
  colouring of the next state of the propagation phase;
* `sigRank_eq`: the table `sigTab` of the colours and the positions of the named neighbours is
  the global colouring `Residual.sigRank`.
-/

namespace GraphLinear.Dense

open Finset Input Structured Refine Propagation Routines
open scoped Classical

variable {n : ℕ}

/-! ### Refinement by a marked set -/

theorem natFn_val (c : Fin n → ℕ) (u : Fin n) : natFn c u = c u := by
  simp [natFn, u.2]

theorem indFn_val (A : Finset (Fin n)) (u : Fin n) : indFn A u = if u ∈ A then 1 else 0 := by
  simp [indFn, u.2]

/-- The sorted colours of the marked entries of a row are the sorted colours of the marked
neighbours. -/
theorem msetSort_nbrRow {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (c : Fin n → ℕ) (A : Finset (Fin n)) (v : Fin n) :
    Lists.msetSort (((rowsN es v).filter fun u => indFn A u ≠ 0).map (natFn c)) =
      (nbrColoursIn X c A v).sort (· ≤ ·) := by
  have hrows := Incidence.isNeighbourRows_rowsOf hes v
  have hval : ((Incidence.rowsOf es v : List (Fin n)) : Multiset (Fin n)) = (nbrs X v).val :=
    (Multiset.Nodup.ext (Multiset.coe_nodup.2 hrows.1) (nbrs X v).nodup).2 fun u => by
      rw [Multiset.mem_coe, Finset.mem_val, mem_nbrs, hrows.2]
  have hmap : ((rowsN es v).filter fun u => indFn A u ≠ 0).map (natFn c) =
      ((Incidence.rowsOf es v).filter (· ∈ A)).map c := by
    unfold rowsN
    rw [← Incidence.map_val_rowsOf, List.filter_map, List.map_map]
    have hf : (Incidence.rowsOf es v).filter ((fun u => decide (indFn A u ≠ 0)) ∘ Fin.val) =
        (Incidence.rowsOf es v).filter (· ∈ A) :=
      List.filter_congr fun u _ => by
        simp only [Function.comp_apply, indFn_val]
        by_cases h : u ∈ A <;> simp [h]
    rw [hf]
    exact List.map_congr_left fun u _ => natFn_val c u
  rw [hmap, Lists.msetSort, ← Multiset.map_coe, ← Multiset.filter_coe, hval, nbrColoursIn,
    Finset.filter_val]

/-- The sorted lists of the family `nbrFam` are the sorted lists of the colours of the marked
neighbours. -/
theorem map_msetSort_nbrFam {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (c : Fin n → ℕ) (A : Finset (Fin n)) :
    (nbrFam (rowsN es) (indFn A) (natFn c) n).map Lists.msetSort =
      List.ofFn fun v => (nbrColoursIn X c A v).sort (· ≤ ·) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [nbrFam, List.map_map, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    Function.comp_apply]
  exact msetSort_nbrRow hes c A ⟨i, by simpa using h₂⟩

/-- The table `refineTab` of the rows of `X` is the refinement `refineBy X c A`. -/
theorem refineTab_eq {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (c : Fin n → ℕ) (A : Finset (Fin n)) (v : Fin n) :
    refineTab (rowsN es) (indFn A) (natFn c) n v = refineBy X c A v := by
  rw [refineTab, map_msetSort_nbrFam hes, rankBy_range _ v.2, refineBy_eq_denseRank_listRank]
  congr 1
  funext j
  have hl : lsRank (List.ofFn fun u => (nbrColoursIn X c A u).sort (· ≤ ·)) j =
      Rank.denseRank (fun u => toLex (((nbrColoursIn X c A u).sort (· ≤ ·)).length,
        (nbrColoursIn X c A u).sort (· ≤ ·))) j := by
    rw [lsRank, List.length_ofFn, rankBy_range _ j.2]
    congr 1
    funext u
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rfl
  rw [hl, natFn_val]

/-! ### Positions -/

/-- The family `posFam` of the rows of `X` lists the positions `positionsIn`. -/
theorem posFam_eq {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (W K : List (Fin n)) :
    posFam (rowsN es) (W.map (·.val)) (K.map (·.val)) = K.map (positionsIn X W) := by
  rw [posFam, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, List.length_map, positionsIn]
  refine List.filter_congr fun i hi => ?_
  have hi' : i < W.length := List.mem_range.1 hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map,
    List.getElem?_eq_getElem hi', Option.any_some, decide_eq_decide,
    Incidence.mem_row_half_iff_adj hes]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨W[i].2, h⟩⟩

/-- The family `posFam` against the names of a residual input lists the positions of the named
neighbours. -/
theorem posFam_names_eq {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (I : Residual.Input n) (K : List (Fin n)) :
    posFam (rowsN es) (I.names.map (·.val)) (K.map (·.val)) =
      K.map (Residual.namedPositions X I) :=
  posFam_eq hes I.names K

/-! ### Ranks of signatures -/

/-- The table `sigTab` of an enumerated family: the rank of the pair (colour, list) of a member
among the pairs of all members, the lists in the order of records lem::lists. -/
theorem sigTab_eq_rankIn (K : List (Fin n)) (col : Fin n → ℕ) (pos : Fin n → List ℕ) (i : ℕ)
    (hi : i < K.length) :
    sigTab (fun x => ((K[x]?).map col).getD 0) (K.map pos) i =
      Rank.rankIn (K.toFinset.image fun v => toLex (col v, Lists.shortlexKey (pos v)))
        (toLex (col K[i], Lists.shortlexKey (pos K[i]))) := by
  set ls := K.map pos with hls
  have hlen : ls.length = K.length := by simp [hls]
  have hcol : ∀ x (hx : x < K.length), ((K[x]?).map col).getD 0 = col K[x] := fun x hx => by
    simp [List.getElem?_eq_getElem hx]
  have hpos : ∀ x (hx : x < K.length), ls.getD x [] = pos K[x] := fun x hx => by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hx)]
    simp [hls]
  have hmem : ∀ x, x ∈ List.range ls.length ↔ x < K.length := fun x => by
    rw [List.mem_range, hlen]
  rw [sigTab, rankBy_eq_of_lt_iff (g := fun x => toLex (((K[x]?).map col).getD 0,
    Lists.shortlexKey (ls.getD x []))) (fun x hx y hy => ?_) ((hmem i).2 hi), rankBy,
    hcol i hi, hpos i hi]
  · congr 1
    ext p
    simp only [mem_image, List.mem_toFinset, List.mem_range, hlen]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨K[x], List.getElem_mem hx, by rw [hcol x hx, hpos x hx]⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hu
      exact ⟨x, hx, by rw [hcol x hx, hpos x hx]⟩
  · rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
    simp only [lsRank]
    rw [rankBy_lt_iff hx]

/-- One step of the propagation on lists: for an enumeration `K` of the kept vertices, the new
colours are the table `sigTab` of the old colours and the positions lists. -/
theorem stepCol_eq (X : Graph n) (s : State n) (K : List (Fin n))
    (hKs : K.toFinset = s.kept) (i : ℕ) (hi : i < K.length) :
    sigTab (fun x => ((K[x]?).map s.col).getD 0) (K.map (positionsIn X s.batch)) i =
      (step X s).col K[i] := by
  rw [sigTab_eq_rankIn K s.col (positionsIn X s.batch) i hi, hKs]
  rfl

/-- The global colours of the residual completion on lists: for an enumeration `K` of the
remaining vertices, `sigRank` is the table `sigTab` of the colours and the lists of the
positions of the named neighbours. -/
theorem sigRank_eq (X : Graph n) (I : Residual.Input n) (K : List (Fin n))
    (hKs : K.toFinset = Residual.rest I) (i : ℕ) (hi : i < K.length) :
    sigTab (fun x => ((K[x]?).map I.col).getD 0) (K.map (Residual.namedPositions X I)) i =
      Residual.sigRank X I K[i] := by
  rw [sigTab_eq_rankIn K I.col (Residual.namedPositions X I) i hi, hKs]
  rfl

end GraphLinear.Dense
