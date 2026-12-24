import GraphLinear.PhasesMachine.Main

/-!
# The two main theorems

The two main theorems of "Random Graph Isomorphism in Linear Expected Time at Every Edge
Probability" on the unit-cost word RAM of `GraphLinear.Machine`, for the algorithm of the paper:
the two-round shortcut, the kernel procedure, and the second procedure with the naming by sides
and the phases. The two published results that the paper uses, the canonization of graphs in
time `exp (O((log n) ^ j))` and the linear-time least rotation, are the hypotheses
`WiebkingHyp` and `ShiloachHyp` (`GraphLinear.External`); there is no other hypothesis.

* `theorem1` (`linear cor::joint`): for every input grammar there is one deterministic program
  that is exact on every input and whose cost `T(G) = sup_H T(G, H)` satisfies
  `E[T(G)] ≤ C (n + p n²)` and `Pr[T(G) > C (n + p n²)] ≤ exp (-(log₂ n) ^ 4)` under `G(n, p)`,
  for all `n ≥ 1` and all `p ∈ [0, 1]`.
* `theorem2` (`linear thm::template`): for the same program and constants `C`, `D > 0`, the
  same two bounds with `n + μ` in place of `n + p n²` hold for independent edges with
  probabilities in `[D / n, 1 - D / n]` (`μ` the mean number of edges), in particular for the
  template laws `G_F(p)`.
* `theorems`: both statements for one program and one constant `C`.
* `paper`: the deterministic guarantees (`linear lem::exact`), the uniform bounds
  (`linear thm::uniform`) and the joint bounds for one program, for every exponent `j ≥ 3` of
  the hypothesis on the canonization.

The word length factor `κ` and the constants `K`, `C`, `D` are chosen after the two hypotheses:
they depend on the grammar and on the programs that the hypotheses provide, and not on `n`, on
the edge probabilities or on the graphs. `GraphLinear.Statement` has the first theorem for the
algorithm with the second procedure by selection and propagation.
-/

namespace GraphLinear.MainTheorems

open Machine Input Bounds External

/-- **The bundled statement** for the algorithm of the paper: for every grammar and every
exponent `j ≥ 3` of the hypothesis on the canonization of graphs, one program that is exact,
has the worst-case bound `T(G) ≤ exp (O(b ^ j))`, the bounds of `linear thm::uniform` for a
constant `K > 0` and the bounds of `linear cor::joint` for a constant `C`. -/
theorem paper (fmt : Format) (A j : ℕ) (hj : 3 ≤ j) (hW : WiebkingHyp A j) (hS : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧
      (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K) ∧ ∃ C : ℝ, JointBounds fmt κ P C :=
  PhasesMachine.main_theorems.1 fmt A j hj hW hS

/-- **Both main theorems for one program**: an exact program, a constant `C` and a constant
`D > 0` with the joint bounds of Theorem 1, the bounds of Theorem 2 for independent edges with
probabilities in `[D / n, 1 - D / n]`, and the bounds for the template laws. -/
theorem theorems (fmt : Format) (hW : ∃ A j, WiebkingHyp A j) (hS : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧ JointBounds fmt κ P C ∧
      IndepBounds fmt κ P C D ∧ TemplateBounds fmt κ P C D :=
  PhasesMachine.main_theorems.2 fmt hW hS

/-- **Theorem 1** (`linear cor::joint`). Given only the raw presentations of `G` and `H`, in
any grammar, one deterministic machine program on words of `κ ⌈log₂ (n + 2)⌉` bits always
outputs a canonical copy of `G` and its numbering, and either an isomorphism from `G` to `H` or
the report that none exists (`Exact`). For a constant `C`, all `n ≥ 1` and all `p ∈ [0, 1]`,
`E_{G ~ G(n, p)}[sup_H T(G, H)] ≤ C (n + p n²)` and
`Pr_{G ~ G(n, p)}[sup_H T(G, H) > C (n + p n²)] ≤ exp (-(log₂ n) ^ 4)` (`JointBounds`). -/
theorem theorem1 (fmt : Format) (hW : ∃ A j, WiebkingHyp A j) (hS : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program) (C : ℝ), Exact fmt κ P ∧ JointBounds fmt κ P C := by
  obtain ⟨κ, P, C, _, h₁, -, h₂, -, -⟩ := theorems fmt hW hS
  exact ⟨κ, P, C, h₁, h₂⟩

/-- **Theorem 2** (`linear thm::template`). One deterministic exact program and constants `C`
and `D > 0` such that for all `n ≥ 1` and all independent edge probabilities `p_e` in
`[D / n, 1 - D / n]`, with `μ = ∑_e p_e`: `E[sup_H T(G, H)] ≤ C (n + μ)` and
`Pr[sup_H T(G, H) > C (n + μ)] ≤ exp (-(log₂ n) ^ 4)` (`IndepBounds`); in particular for every
graph `F` on `[n]` and every `p ∈ [D / n, 1 - D / n]` under the template law `G_F(p)`, where
`μ = p |E(F)| + (1 - p) |E(F̄)|` (`TemplateBounds`). -/
theorem theorem2 (fmt : Format) (hW : ∃ A j, WiebkingHyp A j) (hS : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧ IndepBounds fmt κ P C D ∧
      TemplateBounds fmt κ P C D := by
  obtain ⟨κ, P, C, D, h₁, hD, -, h₂, h₃⟩ := theorems fmt hW hS
  exact ⟨κ, P, C, D, h₁, hD, h₂, h₃⟩

end GraphLinear.MainTheorems
