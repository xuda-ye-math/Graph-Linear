import GraphLinear.PhasesMachine.Invariants

/-!
# The links of the compact instance and of the records

`CompactLinks` collects the facts that tie the compact instance of a phase to the phases of
`components def::phases`: the compact removed set and histogram are those of the phase, the
compact instance of the next phase is the restriction to the survivors with the dense ranks of
the last colours, and an empty phase leaves the compact instance in the block as it is. Proved
here: the bounds `u ≤ n`, `h ≤ 4 m`, `h_E ≤ 2 h` of every phase (`inst_bounds`) and the offset
bound `off_le`. `RecordLinks` collects the facts that carry an output of the dense completion
on the local instance to records lem::pieces of the phase, and the labelling after the last
phase to an output of the second procedure.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Phases Scales Input Pilot
open scoped Classical

variable {n : ℕ}

/-- **The links of the compact instance** (components def::phases, step 3, on the compressed
instance):
* the compact removed set, read through the enumeration of the active set, is the removed set
  `R_i` of the phase, and the histogram of the compact cut matrix is `Phases.histAt` (the
  components of `offDiag` of a compressed matrix are the preimages of the components inside the
  active set);
* the survivors number `u_{i+1}`; the compact matrix of the next phase is the restriction of the
  compact matrix to the survivors (composition of order embeddings), its colours are the dense
  ranks of the last colours on the survivors (`Phases.nextC`), its active set in increasing
  order is the filtered active set;
* an empty phase (`u_i = 0`) leaves the compact instance in the block as it is. -/
structure CompactLinks : Prop where
  map_remC : ∀ {n : ℕ} (A : Mat n) (s₀ : State n) (i : ℕ),
    (remC A s₀ i).map (embC A s₀ i).toEmbedding = removedAt A s₀ i
  hist_cutC : ∀ {n : ℕ} (A : Mat n) (s₀ : State n) (i : ℕ),
    Pieces.hist (cutC A s₀ i) univ = histAt A s₀ i
  card_survC : ∀ {n : ℕ} (A : Mat n) (s₀ : State n) (i : ℕ),
    #(survC A s₀ i) = uC A s₀ (i + 1)
  matC_succ : ∀ {n : ℕ} (A : Mat n) (s₀ : State n) (i : ℕ),
    matC A s₀ (i + 1) = compressMat (matC A s₀ i) (survC A s₀ i) (card_survC A s₀ i)
  colC_succ : ∀ {n : ℕ} (A : Mat n) (s₀ : State n) (i : ℕ) (b : Fin (uC A s₀ (i + 1))),
    colC A s₀ (i + 1) b = Rank.rankIn ((survC A s₀ i).image (lastC A s₀ i))
      (lastC A s₀ i ((survC A s₀ i).orderEmbOfFin (card_survC A s₀ i) b))
  origL_succ : ∀ {n : ℕ} (A : Mat n) (s₀ : State n) (i : ℕ),
    origL A s₀ (i + 1) = ((List.finRange (uC A s₀ i)).filter (· ∈ survC A s₀ i)).map
      fun a => (embC A s₀ i a).val
  pinst_succ_of_empty : ∀ {n v d i : ℕ} {X : Graph n} {I : Residual.Input n} {σ : HState},
    uC (matOf X I) (stateOf X I) i = 0 → PInst v d X I i σ → PInst v d X I (i + 1) σ

/-- **The facts about the records of a phase** (records lem::pieces, components def::phases):
* (given the links of the compact instance) the cost of the local calls of the dense completion
  on the local instance is the cost of the general calls of the phase (`Phases.phaseCalls`),
  for every cost function;
* the local instance has at most `h_i` edges (`Blocks.onesOn_cut_le`);
* after the last phase the labelling array holds the words of an admissible output of the
  second procedure (`Phases.IsOutput`: every unnamed vertex is removed in a phase `< b n`, the
  positions are injective with values below `n`);
* (given the links of the compact instance) the labelling after the placement of phase `i`: if
  the array held `g` with `OutAt … i g`, and the local run wrote `off + π b` at the vertex
  `embR b` of every removed point `b` (the other cells unchanged), for an output `π` of the
  dense completion on the local instance, then the array holds some `g'` with
  `OutAt … (i + 1) g'` (an output of the dense completion with no names and colours of the
  order type of `Pieces.loopCol` is an admissible order of records lem::pieces on the local
  instance, and that order is carried along the enumeration `embR`, which maps the local
  instance onto `(E_i, q_i, R_i)`). -/
structure RecordLinks : Prop where
  componentCost_R : CompactLinks → ∀ {n : ℕ} (fc : ℕ → ℕ) (A : Mat n) (s₀ : State n) (i : ℕ),
    Residual.componentCost fc (graphR A s₀ i) (inputR A s₀ i) = phaseCalls fc A s₀ i
  edgeCount_graphR_le : ∀ {n : ℕ} (A : Mat n) (s₀ : State n) (i : ℕ),
    edgeCount (graphR A s₀ i) ≤ onesOn A (actAt A s₀ i)
  out_final : ∀ {n : ℕ} {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop},
    (∀ k (Y : Coloured k), ∃ ρ, lc k Y ρ) → ∀ {X : Graph n} {I : Residual.Input n},
    I.names.Nodup → ∀ {g : Fin n → ℕ}, OutAt lc X I (b n) g →
    ∃ π : Equiv.Perm (Fin n), IsOutput lc X I π ∧ permWords π = List.ofFn g
  outAt_succ : CompactLinks → ∀ {n : ℕ} {C : Relations.GraphCanonizer} {X : Graph n}
    {I : Residual.Input n} {i : ℕ} {g : Fin n → ℕ} {L : List ℕ},
    OutAt (fun _ Y ρ => ρ = Relations.localCanon C Y) X I i g →
    ∀ π : Equiv.Perm (Fin (rC (matOf X I) (stateOf X I) i)),
    Residual.IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y)
      (graphR (matOf X I) (stateOf X I) i) (inputR (matOf X I) (stateOf X I) i) π →
    L.length = n →
    (∀ b, L[(embR (matOf X I) (stateOf X I) i b).val]? =
      some (I.names.length + #((stateOf X I).act \ actAt (matOf X I) (stateOf X I) i) +
        (π b : ℕ))) →
    (∀ x : Fin n, (∀ b, x ≠ embR (matOf X I) (stateOf X I) i b) → L[x.val]? = some (g x)) →
    ∃ g', L = List.ofFn g' ∧ OutAt (fun _ Y ρ => ρ = Relations.localCanon C Y) X I (i + 1) g'

namespace CompactLinks

variable (hK : CompactLinks)
include hK

/-- The compact removed set is the removed set of the phase. -/
theorem card_remC_eq (A : Mat n) (s₀ : State n) (i : ℕ) :
    #(remC A s₀ i) = #(removedAt A s₀ i) := by
  rw [← hK.map_remC, card_map]

end CompactLinks

/-- The ones of the first matrix are at most `4 m` (`Thin` at most doubles,
`Blocks.onesOn_thin_le`). -/
theorem onesOn_startMat_le (X : Graph n) (I : Residual.Input n) :
    onesOn (Phases.matOf X I) (Residual.rest I) ≤ 4 * edgeCount X := by
  have h1 := onesOn_thin_le (adjMat (Residual.restGraph X I)) (Residual.rest I)
    (prepCol (Residual.restGraph X I) (Residual.rest I) (Residual.sigRank X I) 3)
  have h2 : onesOn (adjMat (Residual.restGraph X I)) (Residual.rest I) =
      onesOn (matJ (Residual.restGraph X I) (Residual.rest I)) univ :=
    (onesOn_compress _ _ _).symm
  have h3 := onesOn_matJ_le X I
  show onesOn (thin _ _ _) _ ≤ _
  omega

/-- The bounds of the compact instance of phase `i` of a successful naming: `u ≤ n`,
`h ≤ 4 m`, `h_E ≤ 2 h`. -/
theorem inst_bounds {X : Graph n} {I : Residual.Input n} {es : List (Fin n × Fin n)}
    (hes : IsEdgeList X es) (i : ℕ) :
    uC (matOf X I) (stateOf X I) i ≤ n ∧
      onesOn (matC (matOf X I) (stateOf X I) i) univ ≤ 4 * es.length ∧
      onesOn (cutC (matOf X I) (stateOf X I) i) univ ≤
        2 * onesOn (matC (matOf X I) (stateOf X I) i) univ := by
  refine ⟨uC_le _ _ i, ?_, onesOn_cutC_le _ _ i⟩
  rw [hes.length_eq]
  exact (onesOn_matC_le _ _ i).trans (onesOn_startMat_le X I)

/-- The running offset is at most `n`. -/
theorem off_le {X : Graph n} {I : Residual.Input n} (hnd : I.names.Nodup) (i : ℕ) :
    I.names.length + #((stateOf X I).act \ actAt (matOf X I) (stateOf X I) i) ≤ n := by
  have h1 := length_add_card_rest hnd
  have h2 : #((stateOf X I).act \ actAt (matOf X I) (stateOf X I) i) ≤ #(Residual.rest I) :=
    card_le_card sdiff_subset
  omega

end GraphLinear.PhasesMachine
