import GraphLinear.KernelMachine.Main
import GraphLinear.LinearV2.Anchored

/-!
# The two main theorems with the new second procedure, from its machine contract

`main_theorems_of_second` states both main theorems of the paper for the algorithm with the new
second procedure (the two-round shortcut, the kernel attempt, the naming by sides and the
phases): Theorem 1 (`linear cor::joint` with `lem::exact` and `thm::uniform`) and Theorem 2
(`linear thm::template`: independent edges with probabilities in `[D/n, 1 - D/n]` and the
template laws), for one program per grammar, under the two external hypotheses.

Everything is proved except one input, which is the hypothesis of the theorem: the routine of
the new second procedure on the word RAM with its two contracts (`DriverV2.SecondHyp`). The
stage contracts of the kernel procedure (`KernelMachine.contracts`) and the probability
statement `components thm::independent` (`Independent.indepFacts_anchored`) are theorems.
-/

namespace GraphLinear.StatementV2

open Machine Input Bounds External

/-- **Both main theorems for the algorithm with the new second procedure**, from the routine
of the new second procedure on the word RAM. -/
theorem main_theorems_of_second
    (h2 : ∀ A j : ℕ, 3 ≤ j → DriverV2.SecondHyp LinearV2.secondSide A j) :
    (∀ (fmt : Format) (A j : ℕ), 3 ≤ j → WiebkingHyp A j → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧
        (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K) ∧
        ∃ C : ℝ, JointBounds fmt κ P C) ∧
    (∀ fmt : Format, (∃ A j, WiebkingHyp A j) → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧
        JointBounds fmt κ P C ∧ IndepBounds fmt κ P C D ∧ TemplateBounds fmt κ P C D) :=
  LinearV2.main_theorems_anchored KernelMachine.contracts h2

end GraphLinear.StatementV2
