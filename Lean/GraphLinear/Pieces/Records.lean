import GraphLinear.Pieces.Basic

/-!
# Canonical records for selected components: equal records on isomorphic instances

records lem::pieces. If no remaining vertex has a named neighbour, the global colours, the local
instances and the components of the residual completion depend on the input only through the
remaining vertices and their colours (`sigRank_congr_rest`). Hence on isomorphic instances the
sorted lists of records of any two admissible lists of pieces agree (`IsRecords.record_eq`).
-/

namespace GraphLinear.Pieces

open Finset Blocks Components
open scoped Classical

variable {n : ℕ} {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}

/-! ### Congruence of the residual completion -/

/-- A remaining vertex without named neighbours has no named positions. -/
theorem namedPositions_eq_nil {G : Graph n} [DecidableRel G.Adj] {I : Residual.Input n}
    {v : Fin n}
    (hG : ∀ w, G.Adj v w → w ∈ Residual.rest I) : Residual.namedPositions G I v = [] := by
  unfold Residual.namedPositions
  rw [List.filter_eq_nil_iff]
  intro i hi
  rw [List.mem_range] at hi
  simp only [List.getElem?_eq_getElem hi, Option.any_some, decide_eq_true_eq]
  intro hadj
  exact (Residual.mem_rest_iff I _).1 (hG _ hadj) (List.getElem_mem hi)

/-- records lem::pieces, congruence: if no remaining vertex has a named neighbour, the global
colours depend on the input only through the set of the remaining vertices and the colours on
it. (The name list of `Pieces.input`, the sorted complement, is not equivariant; this lemma
removes it.) -/
theorem sigRank_congr_rest {G : Graph n} [DecidableRel G.Adj] {I I' : Residual.Input n}
    (hr : Residual.rest I = Residual.rest I') (hc : ∀ v ∈ Residual.rest I, I.col v = I'.col v)
    (hG : ∀ v ∈ Residual.rest I, ∀ w, G.Adj v w → w ∈ Residual.rest I) {v : Fin n}
    (hv : v ∈ Residual.rest I) : Residual.sigRank G I v = Residual.sigRank G I' v := by
  have hsig : ∀ w ∈ Residual.rest I, Residual.sig G I w = Residual.sig G I' w := by
    intro w hw
    rw [Residual.sig, Residual.sig, namedPositions_eq_nil (hG w hw),
      namedPositions_eq_nil (I := I') (fun x hx => hr ▸ hG w hw x hx), hc w hw]
  have himg : (Residual.rest I).image (Residual.sig G I) =
      (Residual.rest I).image (Residual.sig G I') :=
    image_congr fun w hw => hsig w (mem_coe.1 hw)
  rw [Residual.sigRank, Residual.sigRank, ← hr, himg, hsig v hv]

/-- The same for the local instances. -/
theorem localInstance_congr_rest {G : Graph n} [DecidableRel G.Adj] {I I' : Residual.Input n}
    (hr : Residual.rest I = Residual.rest I') (hc : ∀ v ∈ Residual.rest I, I.col v = I'.col v)
    (hG : ∀ v ∈ Residual.rest I, ∀ w, G.Adj v w → w ∈ Residual.rest I) {k : ℕ}
    {ι : Fin k → Fin n} (hι : ∀ a, ι a ∈ Residual.rest I) :
    Residual.localInstance G I ι = Residual.localInstance G I' ι := by
  ext a
  · exact sigRank_congr_rest hr hc hG (hι a)
  · rfl

/-- The components of the library's completion depend only on the set of the remaining
vertices. -/
theorem components_congr_rest (G : Graph n) {I I' : Residual.Input n}
    (hr : Residual.rest I = Residual.rest I') :
    Residual.components G I = Residual.components G I' := by
  rw [components_eq_comps, components_eq_comps, hr]

/-! ### Equal records on isomorphic instances -/

/-- records lem::pieces, isomorphic instances: the graph of the copy is the relabelled graph. -/
theorem graph_smul {σ : Equiv.Perm (Fin n)} {E E' : Mat n} {q q' : Fin n → ℕ}
    {R R' : Finset (Fin n)} (h : IsIso σ E E' q q' R R') : graph E' R' = σ • graph E R := by
  rw [graph, graph, h.set]
  exact inducedOn_offDiag_copy h.mat

/-- The pieces do not depend on the way a graph is written (nor on the decision procedure for
its adjacency). -/
theorem isPieces_congr_graph {G G' : Graph n} [d : DecidableRel G.Adj] [d' : DecidableRel G'.Adj]
    (hG : G' = G) {I : Residual.Input n} {ps : List (Residual.Piece n)} :
    Residual.IsPieces lc G' I ps ↔ Residual.IsPieces lc G I ps := by
  subst hG
  have hd : d = d' := Subsingleton.elim _ _
  subst hd
  rfl

/-- The record of a piece does not depend on the way the graph is written. -/
theorem record_congr_graph {G G' : Graph n} [d : DecidableRel G.Adj] [d' : DecidableRel G'.Adj]
    (hG : G' = G) (I : Residual.Input n) (p : Residual.Piece n) :
    p.record G' I = p.record G I := by
  subst hG
  have hd : d = d' := Subsingleton.elim _ _
  subst hd
  rfl

/-- **records lem::pieces, equal records**: on isomorphic instances the sorted lists of
records agree (from `Residual.IsPieces.record_eq`, `graph_smul`, `localInstance_congr_rest`
and `components_congr_rest` applied to `σ • input E q R` and `input E' q' R'`). -/
theorem IsRecords.record_eq (hlc : ∀ k, IsCanonicalRel (lc k)) {σ : Equiv.Perm (Fin n)}
    {E E' : Mat n} {q q' : Fin n → ℕ} {R R' : Finset (Fin n)} (h : IsIso σ E E' q q' R R')
    {ps ps' : List (Residual.Piece n)} (hps : IsRecords lc E q R ps)
    (hps' : IsRecords lc E' q' R' ps') :
    ps.map (Residual.Piece.record (graph E R) (input E q R)) =
      ps'.map (Residual.Piece.record (graph E' R') (input E' q' R')) := by
  obtain ⟨hp, hsort⟩ := hps
  obtain ⟨hp', hsort'⟩ := hps'
  have hG : graph E' R' = σ • graph E R := graph_smul h
  have hr : Residual.rest (input E' q' R') = Residual.rest (σ • input E q R) := by
    rw [rest_input, Residual.rest_smul, rest_input, h.set]
  have hc : ∀ v ∈ Residual.rest (input E' q' R'),
      (input E' q' R').col v = (σ • input E q R).col v := by
    intro v hv
    rw [rest_input, h.set, mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    show loopCol E' q' (σ x) = loopCol E q (σ⁻¹ (σ x))
    have e : σ⁻¹ (σ x) = x := by simp
    rw [e]
    unfold loopCol
    rw [h.col x hx, h.mat x hx x hx]
  have hadj : ∀ v ∈ Residual.rest (input E' q' R'), ∀ w, (σ • graph E R).Adj v w →
      w ∈ Residual.rest (input E' q' R') := by
    intro v _ w hvw
    rw [← hG, graph_adj] at hvw
    rw [rest_input]
    exact hvw.2.2.2
  -- the pieces of the copy, for the relabelled graph
  have hp1 : Residual.IsPieces lc (σ • graph E R) (input E' q' R') ps' :=
    (isPieces_congr_graph hG).1 hp'
  have hmem : ∀ p ∈ ps', ∀ a, p.enum a ∈ Residual.rest (input E' q' R') := by
    intro p hpp a
    have hT : p.support ∈ Residual.components (σ • graph E R) (input E' q' R') :=
      (hp1.2.2.1 _).2 (List.mem_map_of_mem hpp)
    exact Residual.mem_rest_of_mem_components hT (Residual.Piece.mem_support p a)
  have hloc : ∀ p ∈ ps', Residual.localInstance (σ • graph E R) (input E' q' R') p.enum =
      Residual.localInstance (σ • graph E R) (σ • input E q R) p.enum :=
    fun p hpp => localInstance_congr_rest hr hc hadj (hmem p hpp)
  -- and for the relabelled input
  have hp2 : Residual.IsPieces lc (σ • graph E R) (σ • input E q R) ps' := by
    refine ⟨hp1.1, hp1.2.1, fun T => ?_, fun p hpp => ?_⟩
    · rw [← components_congr_rest (σ • graph E R) hr]
      exact hp1.2.2.1 T
    · rw [← hloc p hpp]
      exact hp1.2.2.2 p hpp
  have hrec : ∀ p ∈ ps', p.record (graph E' R') (input E' q' R') =
      p.record (σ • graph E R) (σ • input E q R) := by
    intro p hpp
    rw [record_congr_graph hG (input E' q' R') p]
    unfold Residual.Piece.record
    rw [hloc p hpp]
  have hsort2 : (ps'.map fun p => Lists.shortlexKey
      (p.record (σ • graph E R) (σ • input E q R))).Pairwise (· ≤ ·) := by
    have e : (ps'.map fun p => Lists.shortlexKey (p.record (σ • graph E R) (σ • input E q R))) =
        ps'.map fun p => Lists.shortlexKey (p.record (graph E' R') (input E' q' R')) :=
      List.map_congr_left fun p hpp => by rw [hrec p hpp]
    rw [e]
    exact hsort'
  rw [Residual.IsPieces.record_eq hlc σ hp hp2 hsort hsort2]
  exact List.map_congr_left fun p hpp => (hrec p hpp).symm

end GraphLinear.Pieces
