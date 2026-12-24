import GraphLinear.Canon.Action
import GraphLinear.Kernel.Accept

/-!
# The values of the kernel procedure checked on a second graph

The comparison of `linear def::algorithm` runs the kernel procedure on both graphs and compares
the outcome of the first test, the number `N*` of candidates, `u = |Q|` and the outcome of the
second test (`kernel prop::completion` step 4). These values are invariant, and acceptance is
read off them. An invariant rule on all finite graphs is invariant under relabelling on
`Graph n`.
-/

namespace GraphLinear

namespace Kernel

open Finset Decomp HEGraph

/-- The values of the kernel procedure that the comparison checks on the second graph
(`kernel prop::completion` step 4, `linear def::algorithm`): the outcome of the first test, the
number of candidates, `u = |Q|` and the outcome of the second test. The procedure computes `u`
and the second test only when the first test passes; as mathematical objects they are always
defined. The number of candidates and `u` are determined by the graph, and `u` together with the
outcome of the first test determines the outcome of the second test, so the record carries some
redundancy; all of its entries are invariant. -/
structure Checks where
  /-- The outcome of the first test. -/
  firstTest : Bool
  /-- The number `N*` of candidates. -/
  numCandidates : ℕ
  /-- `u = |Q|`. -/
  numAmbiguous : ℕ
  /-- The outcome of the second test. -/
  secondTest : Bool

open scoped Classical in
/-- The checked values of a graph. -/
noncomputable def kernelChecks {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ℓ : ℕ) : Checks :=
  ⟨decide (FirstTest G ℓ), numCandidates G ℓ, numAmbiguous G ℓ, decide (SecondTest G ℓ)⟩

/-- The checked values are invariant. -/
theorem isGraphInvariant_kernelChecks (ℓ : ℕ) : IsGraphInvariant fun G _ => kernelChecks G ℓ := by
  intro V W _ _ _ _ G G' _ _ e
  show kernelChecks G' ℓ = kernelChecks G ℓ
  unfold kernelChecks
  rw [numCandidates_iso e, numAmbiguous_iso e, decide_eq_decide.2 (firstTest_iso e ℓ),
    decide_eq_decide.2 (secondTest_iso e ℓ)]

/-- Acceptance is read off the checked values. -/
theorem kernelAccepts_iff_checks {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ℓ : ℕ) :
    KernelAccepts G ℓ ↔
      (kernelChecks G ℓ).firstTest = true ∧ (kernelChecks G ℓ).secondTest = true := by
  simp [kernelChecks, KernelAccepts]

end Kernel

/-- An invariant rule on all finite graphs is invariant under relabelling on `Graph n` (the form
of `model def::canonical` used by the comparison). -/
theorem isInvariant_of_isGraphInvariant {α : Type*}
    {F : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], α}
    (hF : IsGraphInvariant F) (n : ℕ) :
    IsInvariant n (fun G : Graph n => by classical exact F G) := by
  classical
  intro σ G
  exact hF G (σ • G) (smulIso σ G)

end GraphLinear
