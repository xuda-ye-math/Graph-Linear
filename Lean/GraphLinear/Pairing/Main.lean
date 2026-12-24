import GraphLinear.Pairing.Balls
import GraphLinear.Pairing.Count
import GraphLinear.Pairing.Fibres
import GraphLinear.Pairing.FirstMoment
import GraphLinear.Pairing.Match
import GraphLinear.Pairing.SwitchExists

/-!
# The core on the sparse range: few centres near short cycles

The counting steps of `pairing lem::simple` (the number of pairings containing given pairs, the
switching that removes a defect, the fibres of the map from simple pairings to graphs) and the
steps of `pairing lem::cycles` (the matching bound, the first moment over ordered descriptions
of disjoint cycles) are proved in their own modules. This module collects them into the step
structures and states `pairing prop::balls` without hypotheses: throughout the sparse range,
outside a negligible event at most `exp (C₁ ℓ⁹)` branch vertices of the kernel have a ball of
radius `4R` that is not a tree ball.
-/

namespace GraphLinear.Pairing

open Finset Real Scales GraphLinear.Random Decomp HEGraph Kernel

/-- The counting steps of `pairing lem::simple` hold. -/
theorem simpleSteps : SimpleSteps := ⟨pairCount, exists_switch, card_toGraph_eq⟩

/-- The steps of `pairing lem::cycles` hold. -/
theorem cycleSteps : CycleSteps := ⟨matchBound, firstMoment⟩

/-- The steps of `pairing prop::balls` hold. -/
theorem pairingSteps : PairingSteps := ⟨simpleSteps, cycleSteps⟩

open scoped Classical in
/-- **`pairing prop::balls`.** Throughout the sparse range, outside a negligible event at most
`exp (C₁ ℓ⁹)` branch vertices have a radius-`4R` ball in the kernel that is not a tree ball. -/
theorem exists_balls (j : ℕ) (D : ℝ) : ∃ C₁ : ℝ, 0 < C₁ ∧
    Negligible j (SparseRange D) fun n p =>
      prob n p {G | exp (C₁ * (ℓ n : ℝ) ^ 9) < (kernel G).badCount (4 * messageRadius (ℓ n))} :=
  balls pairingSteps j D

open scoped Classical in
/-- **`pairing prop::balls`** on the middle part of the sparse range. -/
theorem exists_balls_middle (j : ℕ) (D : ℝ) : ∃ C₁ : ℝ, 0 < C₁ ∧
    Negligible j (Middle D) fun n p =>
      prob n p {G | exp (C₁ * (ℓ n : ℝ) ^ 9) < (kernel G).badCount (4 * messageRadius (ℓ n))} :=
  balls_middle pairingSteps j D

end GraphLinear.Pairing
