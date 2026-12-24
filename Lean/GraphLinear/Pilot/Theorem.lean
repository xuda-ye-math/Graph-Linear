import GraphLinear.Pilot.CheckLogs
import GraphLinear.Pilot.Decide
import GraphLinear.Pilot.LogCells
import GraphLinear.Pilot.Main
import GraphLinear.Pilot.NbrLists
import GraphLinear.Pilot.RankSigs
import GraphLinear.Pilot.SortEdges

/-!
# The pilot theorem

Theorem 1 of the paper at a fixed edge probability, by two rounds of colour refinement with the
exact fallback, on the word RAM. The routines of the pilot program are written and their
contracts are proved in their own modules; this module instantiates them. For every input
grammar and under the hypothesis on the canonization of graphs, one machine program, chosen
before `n` and `p`, is exact on every pair of presentations and every initial memory, runs in
time `exp (O (b ^ j))` on every input, and for every fixed `p ∈ (0, 1)` its expected running
time on `G(n, p)`, maximized over the second graph, is at most `C n²`.
-/

namespace GraphLinear.Pilot

open Machine Input External Structured Routines.Tape MeasureTheory
open scoped ENNReal

/-- The routines of the pilot program. -/
def procs : Procs := ⟨nbrLists, rankSigs, sortEdges⟩

/-- The contracts of the routines of the pilot program hold. -/
theorem contracts : Contracts procs :=
  ⟨nbrLists_spec, rankSigs_spec, sortEdges_spec, logCells_spec, checkLogs_spec, decideSpec⟩

/-- **The pilot theorem.** For every input grammar and every exponent `j ≥ 1` of the hypothesis
on the canonization of graphs there are a word length factor `κ` and a machine program `P` such
that `P` is exact, its running time is at most `exp (O (b ^ j))` on every input, and for every
edge probability `p ∈ (0, 1)` the expected value over `G(n, p)` of the running time, maximized
over the second graph, is at most `C n²` for all `n ≥ 1`. -/
theorem pilot_theorem (fmt : Format) (A j : ℕ) (hj : 1 ≤ j) (hW : WiebkingHyp A j) :
    ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ Bounds.WorstCaseBound fmt κ P j ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        ∫⁻ G, (TimeSup fmt κ P G : ℝ≥0∞) ∂(Random.gnp n p) ≤
          ENNReal.ofReal (C * (n : ℝ) ^ 2) :=
  pilot procs contracts fmt A j hj hW

end GraphLinear.Pilot
