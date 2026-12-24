import GraphLinear.Propagation.Extract
import GraphLinear.Propagation.HalfFixed
import GraphLinear.Propagation.HighFixed
import GraphLinear.Propagation.Incidences
import GraphLinear.Propagation.InternalSum

/-!
# Propagation of singleton colours: the bounds on the active sets

The steps of `propagation lem::high`, `lem::internal` and `lem::half` are proved in their own
modules. This module collects them into the step structures and states the results without
hypotheses: the contraction at high degree and in the auxiliary core, the bound on dense small
sets, and, on the whole second range, the bound `4 n` on the sum of the sizes of the active sets
outside a negligible event.
-/

namespace GraphLinear.Propagation

open Finset Real Scales GraphLinear.Random Refine

open scoped Classical

/-- The steps of `propagation lem::high` hold. -/
theorem highSteps : HighSteps := ⟨high_extract, high_fixed⟩

/-- The steps of `propagation lem::half` hold. -/
theorem halfSteps : HalfSteps := ⟨half_pairs, half_incidences, half_fixed⟩

/-- All steps of the contraction lemmas hold. -/
theorem propagationSteps : PropagationSteps := ⟨highSteps, internalSteps_holds, halfSteps⟩

/-- **`propagation lem::high`**: in the high range, outside a negligible event the final set has
at most `L` vertices and the active sets sum to at most `4 n`. -/
theorem highBound (j : ℕ) : HighBound j := high highSteps j

/-- **`propagation lem::internal`**: no dense small set, outside a negligible event. -/
theorem internalBound (j : ℕ) :
    Negligible j DenseRange fun n p => prob n p (InternalBad j n p) :=
  internal internalSteps_holds j

/-- **`propagation lem::half`**: in the intermediate range, outside a negligible event the final
set has at most `L` vertices in the auxiliary core and the active sets sum to at most `4 n`. -/
theorem halfBound (j : ℕ) : HalfBound j := half internalSteps_holds halfSteps j

/-- On the whole second range, outside a negligible event the sizes of the active sets sum to at
most `4 n` whenever the selection succeeds. -/
theorem activeSum_le_of_dense (j : ℕ) : Negligible j DenseRange fun n p =>
    prob n p {G : Graph n | ∃ c, selection G = some c ∧ 4 * n < activeSum G c} :=
  activeSum_dense propagationSteps j

end GraphLinear.Propagation
