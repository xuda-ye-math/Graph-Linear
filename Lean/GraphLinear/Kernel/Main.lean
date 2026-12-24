import GraphLinear.Kernel.CycBlock
import GraphLinear.Kernel.Extend
import GraphLinear.Kernel.NamingOrder
import GraphLinear.Kernel.Partition
import GraphLinear.Kernel.PathKeys
import GraphLinear.Kernel.Pieces
import GraphLinear.Kernel.RestoreMatch
import GraphLinear.Necklace.Build

/-!
# The canonical output of the kernel procedure

The steps of `kernel prop::completion` (the necklace presentation of the pure cycles and its
part block, the partition of the vertices by a restoration, the keys of path lists, the edge
partition, the matching of restorations, the extension argument) and the robustness of the
naming are proved in their own modules. This module collects them into the step structures and
states the results without hypotheses: the output relation `kernelRel` of the kernel procedure
is a canonical labelling relation, it is nonempty on acceptance, and the set `Q` of ambiguous
vertices depends only on the order of the seed names.
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

/-- The step of the necklace presentation holds. -/
theorem presentationSteps : Necklace.PresentationSteps :=
  ⟨Necklace.Necklaces.exists_wellFormed_of_core⟩

/-- The steps of the edge partition and of the keys of path lists hold. -/
theorem pieceSteps : PieceSteps := ⟨adj_iff_of_pieces, pathList_map_pathKey⟩

/-- The steps of the restoration hold. -/
theorem restoreSteps : RestoreSteps :=
  restoreSteps_of pieceSteps (fun G _ => exists_isPartBlock_cycPart G) IsRestoration.nodup_mem

/-- The step of the extension argument holds. -/
theorem extendSteps : ExtendSteps := extendSteps_of pieceSteps

/-- **`kernel prop::completion`**, canonicity: for a canonical local labelling relation, the
output relation of the kernel procedure is a canonical labelling relation. -/
theorem kernelRel_isCanonicalRel {n : ℕ}
    {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (hlc : ∀ k, IsCanonicalRel (lc k)) (ℓ : ℕ) : IsCanonicalRel (kernelRel (n := n) lc ℓ) :=
  isCanonicalRel_kernelRel restoreSteps extendSteps hlc ℓ

/-- **`kernel prop::completion`**, existence: on acceptance the output relation is nonempty. -/
theorem kernelRel_nonempty {n : ℕ} {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (hlc : ∀ k (Y : Coloured k), ∃ ρ, lc k Y ρ) {ℓ : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (h : KernelAccepts G ℓ) : ∃ π, kernelRel lc ℓ G π :=
  exists_kernelRel restoreSteps hlc G h

/-- The kernel procedure with the local canonization `Relations.localCanon C`: a canonical
labelling relation, nonempty on acceptance. -/
theorem kernelRel_localCanon_spec {n : ℕ} (C : Relations.GraphCanonizer) (ℓ : ℕ) :
    IsCanonicalRel (kernelRel (n := n) (localCanonRel C) ℓ) ∧
      ∀ (G : Graph n) [DecidableRel G.Adj], KernelAccepts G ℓ →
        ∃ π, kernelRel (localCanonRel C) ℓ G π :=
  kernelRel_localCanon restoreSteps extendSteps C ℓ

/-- The set `Q` of ambiguous vertices is the same for every naming that orders the seeds as
their names do. -/
theorem ambiguousWith_eq_of_lt_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ℓ : ℕ} {nm : KVert G → ℕ}
    (h : ∀ x ∈ seeds G ℓ, ∀ y ∈ seeds G ℓ, nm x < nm y ↔ seedName G ℓ x < seedName G ℓ y) :
    ambiguousWith G ℓ nm = ambiguousSet G ℓ :=
  namingSteps.ambiguousWith_eq G h

end GraphLinear.Kernel
