import GraphLinear.LinearV2.Independent
import GraphLinear.Transfer.Exports

/-!
# The two main theorems with the anchors discharged

The decline of the sides (`Transfer.sidesDecline`) and the transfer with a side condition
(`Transfer.transferOn`) hold for every exponent, so `components thm::independent` gives the
hypothesis `IndepFacts` of the two main theorems with no hypothesis (`indepFacts_anchored`).
Theorem 1 and Theorem 2 with the new second procedure then need only the machine contract
(`theorem1_anchored`, `theorem2_anchored`), or the contracts of the stages of the kernel branch
and the routine of the second procedure (`main_theorems_anchored`).
-/

namespace GraphLinear

namespace Independent

/-- **`components thm::independent` as the hypothesis `IndepFacts` of the two main theorems**,
with `lem::active`, `anchors lem::success` and `anchors prop::transfer` discharged. -/
theorem indepFacts_anchored : ∀ j, 3 ≤ j → LinearV2.IndepFacts LinearV2.secondSide j :=
  indepFacts (fun j _ => Transfer.sidesDecline j) (fun j _ _ => Transfer.transferOn j)

end Independent

namespace LinearV2

open Scales GraphLinear.Random Input Machine Bounds External

/-- **Theorem 1 with the new second procedure**, from a program with the machine contract: for
every grammar, one program that is exact, has the worst-case bound, the bounds of
`linear thm::uniform` for a constant `K > 0` and the joint bounds for a constant `C`. -/
theorem theorem1_anchored
    (hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → WiebkingHyp A j →
      ShiloachHyp → ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
        MachineContract Linear.kernelSide secondSide fmt κ P A' j K₀)
    (fmt : Format) (A j : ℕ) (hj : 3 ≤ j) (hW : WiebkingHyp A j) (hSh : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧
      (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K) ∧ ∃ C : ℝ, JointBounds fmt κ P C :=
  theorem1_second hmachine Independent.indepFacts_anchored fmt A j hj hW hSh

/-- **Theorem 2 with the new second procedure**, from a program with the machine contract: one
program that is exact, with the joint bounds and the bounds for independent edges with
probabilities in `[D/n, 1 - D/n]` and for the template laws, for constants `C` and `D > 0`. -/
theorem theorem2_anchored
    (hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → WiebkingHyp A j →
      ShiloachHyp → ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
        MachineContract Linear.kernelSide secondSide fmt κ P A' j K₀)
    (fmt : Format) (hW : ∃ A j, WiebkingHyp A j) (hSh : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧ JointBounds fmt κ P C ∧
      IndepBounds fmt κ P C D ∧ TemplateBounds fmt κ P C D :=
  theorem2_second hmachine Independent.indepFacts_anchored fmt hW hSh

/-- **Both main theorems of the new algorithm** for given stage programs `Rk` of the kernel
branch that satisfy their contracts, from the routine of the new second procedure
(`DriverV2.SecondHyp secondSide`). Theorem 1: under the two external hypotheses, for every
grammar, one program that is exact, has the worst-case bound, the bounds of
`linear thm::uniform` for a constant `K > 0` and the joint bounds for a constant `C`. Theorem 2:
one program that is exact, with the joint bounds and the bounds for independent edges with
probabilities in `[D/n, 1 - D/n]` and for the template laws, for constants `C` and `D > 0`. -/
theorem main_theorems_anchored {Rk : KernelMachine.Procs} (hC : KernelMachine.Contracts Rk)
    (h2 : ∀ A j : ℕ, 3 ≤ j → DriverV2.SecondHyp secondSide A j) :
    (∀ (fmt : Format) (A j : ℕ), 3 ≤ j → WiebkingHyp A j → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧
        (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K) ∧
        ∃ C : ℝ, JointBounds fmt κ P C) ∧
    (∀ fmt : Format, (∃ A j, WiebkingHyp A j) → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧
        JointBounds fmt κ P C ∧ IndepBounds fmt κ P C D ∧ TemplateBounds fmt κ P C D) :=
  DriverV2.main_theorems_of_contracts hC h2 Independent.indepFacts_anchored

end LinearV2

end GraphLinear
