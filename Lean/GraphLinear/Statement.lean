import GraphLinear.Dense.Instances
import GraphLinear.Driver.KernelBranch
import GraphLinear.Driver.Second
import GraphLinear.KernelMachine.Main

/-!
# The main theorem

The three statements of `linear.md` on the word RAM of `GraphLinear.Machine`, with the two
published results as hypotheses (`GraphLinear.External`): the canonization of graphs in time
`exp (O((log n) ^ j))` and the linear-time least rotation. `paper` bundles them for one and the
same program; `lem_exact`, `thm_uniform` and `cor_joint` (Theorem 1 of the paper) are derived
from it.

The program is the driver of `GraphLinear.Driver` with the stage routines of the kernel
procedure (`KernelMachine.procs`) and of the second procedure (`Dense.procs`); `branchHyp`
states that these routines meet the contracts that the driver asks of its two branches.
-/

namespace GraphLinear.Statement

open Machine Input Bounds External

/-- **The routines of the two branches exist**: for every tape program of the hypothesis on
the canonization of graphs, the stage routines of the kernel procedure and of the second
procedure satisfy the contracts of the driver. -/
theorem branchHyp (A j : ℕ) (hj : 3 ≤ j) : Driver.BranchHyp A j :=
  Driver.KernelEntry.branchHyp (by omega) KernelMachine.contracts fun W κW _ hW =>
    ⟨Driver.Second.proc Dense.procs W, Driver.Second.Log hW.canonizerAt,
      Dense.Entry.entryA A j W, 32000, max 34 (9 * κW), 13,
      Driver.Second.second_spec Dense.contracts hW (by omega) le_rfl le_rfl (le_max_left _ _)
        (le_max_right _ _) le_rfl,
      Driver.Second.secondCmp_spec Dense.contracts hW (by omega) le_rfl le_rfl
        (le_max_left _ _) (le_max_right _ _) le_rfl,
      Driver.Second.log_congr hW.canonizerAt⟩

/-- **The paper, bundled.** Assume Wiebking's theorem with the constants `A` and `j ≥ 3` and
Shiloach's theorem. Then for every input grammar `fmt` of `def::input` there are a word constant
`κ` and one machine program `P` on words of `κ ⌈log₂ (n + 2)⌉` bits such that:

* `Exact fmt κ P` (`lem::exact`, first sentence; `cor::joint`, first sentence): on every
  presentation of every pair `G, H` of graphs on `[n]` and from every initial memory, `P` halts
  and outputs the sorted edge list of a canonical copy of `G` (an isomorphism invariant), the
  images of a numbering of `G` onto it, and then `0` if `G ≇ H` or `1` and the images of an
  isomorphism `G ≅ H`; it receives no edge probability and no promise;
* `WorstCaseBound fmt κ P j` (`lem::exact`, last sentence): `T(G) ≤ exp (O(b ^ j))`;
* `UniformBounds fmt κ P j K` with a constant `K > 0` (`thm::uniform`): the negligible tail
  beyond `K (n + m)`, the vanishing excess moments and the expectation bound, uniformly in `p`;
* `JointBounds fmt κ P C` with a constant `C` (`cor::joint`): `E[T(G)] ≤ C (n + p n²)` and
  `Pr[T(G) > C (n + p n²)] ≤ exp (-(log₂ n) ^ 4)` for all `n ≥ 1` and `p ∈ [0, 1]`.

The word length factor `κ` and the constants `K`, `C` are chosen after the two hypotheses: they
depend on the grammar and on the programs that the hypotheses provide, and not on `n`, `p`, `G`
or `H`.

`T(G) = sup_H T(G, H)` and `T(G, H)` is the maximum number of machine steps over all
numberings and list orders of both inputs and all initial memories (`def::cost`). -/
theorem paper (fmt : Format) (A j : ℕ) (hj : 3 ≤ j) (hW : WiebkingHyp A j)
    (hS : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧
      (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K) ∧ ∃ C : ℝ, JointBounds fmt κ P C :=
  Driver.paper_of_branches branchHyp fmt A j hj hW hS

/-- **`linear lem::exact`** (Deterministic guarantees). With the constants `A, j ≥ 3` of
`model lem::relations` (Wiebking's theorem) and Shiloach's theorem: one deterministic program,
exact for all graphs without knowing `p` (`Exact`), with worst-case cost
`T(G) ≤ exp (O(b ^ j))`, `b = ⌈log₂ (n + 2)⌉` (`WorstCaseBound`). -/
theorem lem_exact (fmt : Format) (A j : ℕ) (hj : 3 ≤ j) (hW : WiebkingHyp A j)
    (hS : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j := by
  obtain ⟨κ, P, h₁, h₂, -, -⟩ := paper fmt A j hj hW hS
  exact ⟨κ, P, h₁, h₂⟩

/-- **`linear thm::uniform`** (Uniform linear time with excess moments). For the same program
as `lem::exact` and a constant `K > 0` independent of `n`, `p`, `G`, `H`: for all large `n`,
`sup_p Pr[T(G) > K (n + m)] ≤ exp (-Ω(b ^ (j + 2)))`; for every fixed `a > 0`,
`sup_p E[(T(G) - K (n + m))₊ ^ a] = o(1)`; and `E[sup_H T(G, H)] ≤ K (n + p (n choose 2)) + o(1)`
uniformly in `p` (`UniformBounds`). -/
theorem thm_uniform (fmt : Format) (A j : ℕ) (hj : 3 ≤ j) (hW : WiebkingHyp A j)
    (hS : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program) (K : ℝ), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧ 0 < K ∧
      UniformBounds fmt κ P j K := by
  obtain ⟨κ, P, h₁, h₂, ⟨K, hK, h₃⟩, -⟩ := paper fmt A j hj hW hS
  exact ⟨κ, P, K, h₁, h₂, hK, h₃⟩

/-- **Theorem 1, `linear cor::joint`** (A single run producing both outputs). Given only the raw
presentations of `G` and `H` (in any grammar `fmt` of `def::input`), one deterministic machine
program on words of `κ ⌈log₂ (n + 2)⌉` bits always outputs a canonical copy of `G` and its
numbering, and either an isomorphism from `G` to `H` or the report that none exists (`Exact`).
For a constant `C` that does not depend on `n`, `p`, `G`, `H`, all `n ≥ 1` and all `p ∈ [0, 1]`,
`E_{G ~ G(n, p)}[sup_H T(G, H)] ≤ C (n + p n²)` and
`Pr_{G ~ G(n, p)}[sup_H T(G, H) > C (n + p n²)] ≤ exp (-(log₂ n) ^ 4)` (`JointBounds`). The two
external results are the only hypotheses; any constants `A, j` for Wiebking's theorem will do. -/
theorem cor_joint (fmt : Format) (hW : ∃ A j, WiebkingHyp A j) (hS : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program) (C : ℝ), Exact fmt κ P ∧ JointBounds fmt κ P C := by
  obtain ⟨A, j, hW⟩ := hW
  obtain ⟨κ, P, h₁, -, -, C, h₄⟩ :=
    paper fmt A (max j 3) (le_max_right _ _) (hW.mono le_rfl (le_max_left _ _)) hS
  exact ⟨κ, P, C, h₁, h₄⟩

end GraphLinear.Statement
