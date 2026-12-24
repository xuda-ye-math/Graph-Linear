import GraphLinear.LinearV2.Main
import GraphLinear.Phases.Sides

/-!
# The new second procedure as the second side of the top level

`secondSide` is the second procedure of the new version in the interface `SecondSide` of the
top level: the naming by sides (`anchors def::sides`), then the phases (`components
def::phases`), with the output relation `Phases.IndepOutput`, the decline `Naming.sides G =
none` and the counted cost `Phases.indepCount`; all its fields are theorems of the phases
(`components lem::order`, the worst case `f (A + 4) j n`).

With this instance the two main theorems are reduced to two inputs
(`theorem1_second`, `theorem2_second`): `components thm::independent` for the counted cost
`Phases.indepCount` (`IndepFacts secondSide j`) and a program with the machine contract.
-/

namespace GraphLinear.LinearV2

open Scales GraphLinear.Random Input Machine Bounds

/-- **The new second procedure** (`linear def::algorithm`, step 3): the naming by sides and
the phases. -/
noncomputable def secondSide : SecondSide where
  output := fun C _ G τ => Phases.IndepOutput Phases.sidesRule C G τ
  fails := fun {_} G => Phases.Fails Phases.sidesRule G
  count := fun A j _ G => Phases.indepCount A j Phases.sidesRule G
  slack := 4
  canonical := fun C n => Phases.sides_canonical C n
  exists_output := fun C _ G => Phases.sides_exists_output C G
  fails_iso := fun φ => Phases.sides_fails_iso φ
  output_of_fails := fun C _ G h => Phases.sides_output_of_fails C G h
  count_iso := fun A j _ _ _ φ => Phases.sides_count_iso A j φ
  le_count_of_fails := fun A j _ G h => Phases.sides_le_count_of_fails A j G h
  count_mono := fun j h _ G => Phases.sides_count_mono j h G
  count_le_f := fun A _ hj _ G => Phases.sides_count_le_f A hj G

/-- The second procedure declines exactly when the naming by sides declines. -/
theorem secondSide_fails_iff {n : ℕ} (G : Graph n) :
    secondSide.fails G ↔ Naming.sides G = none :=
  Iff.rfl

/-- The counted cost of the second procedure is the counted cost of the phases. -/
theorem secondSide_count (A j : ℕ) {n : ℕ} (G : Graph n) :
    secondSide.count A j G = Phases.indepCount A j Phases.sidesRule G :=
  rfl

/-- **Theorem 1 with the new second procedure**, from `components thm::independent` and a
program with the machine contract. -/
theorem theorem1_second
    (hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → External.WiebkingHyp A j →
      External.ShiloachHyp → ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
        MachineContract Linear.kernelSide secondSide fmt κ P A' j K₀)
    (hI : ∀ j, 3 ≤ j → IndepFacts secondSide j)
    (fmt : Format) (A j : ℕ) (hj : 3 ≤ j) (hW : External.WiebkingHyp A j)
    (hSh : External.ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧
      (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K) ∧ ∃ C : ℝ, JointBounds fmt κ P C :=
  theorem1_kernel secondSide hmachine hI fmt A j hj hW hSh

/-- **Theorem 2 with the new second procedure**, from `components thm::independent` and a
program with the machine contract. -/
theorem theorem2_second
    (hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → External.WiebkingHyp A j →
      External.ShiloachHyp → ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
        MachineContract Linear.kernelSide secondSide fmt κ P A' j K₀)
    (hI : ∀ j, 3 ≤ j → IndepFacts secondSide j)
    (fmt : Format) (hW : ∃ A j, External.WiebkingHyp A j) (hSh : External.ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧ JointBounds fmt κ P C ∧
      IndepBounds fmt κ P C D ∧ TemplateBounds fmt κ P C D :=
  theorem2_kernel secondSide hmachine hI fmt hW hSh

end GraphLinear.LinearV2
