import GraphLinear.Core.Decomposition
import GraphLinear.Necklace.Canonical

/-!
# Presentations of graphs whose components are unicyclic

A marked graph every vertex of which lies on a pure cycle or on a tree attached to a core vertex
(in the decomposition of `kernel lem::decomposition`: the `2`-core is a disjoint union of cycles,
and every other vertex hangs from it) is the marked graph of a well-formed collection of necklaces
(records lem::necklaces): the cycles are read along the components of the `2`-core, each a cycle
of length at least `3`, and the parent of a vertex outside the core is its neighbour closer to the
core, with the marks of the graph. This construction is the content of `PresentationSteps`; with
it, such a marked graph has an admissible canonical labelling.
-/

namespace GraphLinear.Necklace

open Decomp

/-- The construction of a well-formed presentation of a marked graph whose components are
unicyclic (records lem::necklaces): the cycles are the components of the `2`-core, read in cyclic
order, and the forest roots the trees attached to the cycle vertices at the core, with the marks
of the graph. -/
structure PresentationSteps : Prop where
  /-- A marked graph whose vertices lie on pure cycles or on trees attached to core vertices is
  the marked graph of a well-formed collection of necklaces. -/
  exists_wellFormed : ∀ {N : ℕ} (Y : Forest.MGraph N) [DecidableRel Y.graph.Adj],
    (∀ v, IsCycleVertex Y.graph v ∨ ∃ c, IsAttachedAt Y.graph v c) →
      ∃ X : Necklaces N, X.WellFormed ∧ X.toMGraph = Y

/-- A marked graph whose vertices lie on pure cycles or on trees attached to core vertices has an
admissible canonical labelling as a collection of necklaces. -/
theorem PresentationSteps.exists_canonRel (hP : PresentationSteps) {N : ℕ}
    (Y : Forest.MGraph N) [DecidableRel Y.graph.Adj]
    (hY : ∀ v, IsCycleVertex Y.graph v ∨ ∃ c, IsAttachedAt Y.graph v c) :
    ∃ π, Necklaces.canonRel Y π := by
  obtain ⟨X, hX, rfl⟩ := hP.exists_wellFormed Y hY
  exact Necklaces.exists_canonRel hX

end GraphLinear.Necklace
