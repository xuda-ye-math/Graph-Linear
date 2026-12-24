import GraphLinear.Input.Spec
import GraphLinear.Random.Bridge

/-!
# The bounds of the main results

The random graph `G(n, p)` is Mathlib's binomial random graph `SimpleGraph.binomialRandom`
(`GraphLinear.Random.gnp`, `model def::laws`): each of the `n choose 2` possible edges is present
independently with probability `p`; it is a probability measure and the mass of a graph with `m`
edges is `p ^ m (1 - p) ^ (n choose 2 - m)` (`Random.gnp_singleton`). Expectations are lower
Lebesgue integrals of `ℝ≥0∞`-valued functions and probabilities are measures of sets of graphs.
A running time `⊤` (a run that faults or never halts) is the value `⊤` in `ℝ≥0∞`, so it can only
break a bound.

For a machine program `P` on words of `wordSize κ n` bits and a grammar `fmt`:

* `WorstCaseBound fmt κ P j` (`linear lem::exact`): `T(G) ≤ exp (c b ^ j)` for every graph, with
  `b = ⌈log₂ (n + 2)⌉`;
* `UniformBounds fmt κ P j K` (`linear thm::uniform`), with the same `K` in all three clauses:
  `Pr[T(G) > K (n + m)] ≤ exp (-c b ^ (j + 2))` for all large `n` uniformly in `p`;
  `sup_p E[(T(G) - K (n + m))₊ ^ a] → 0` for every fixed `a > 0`; and
  `E[T(G)] ≤ K (n + p (n choose 2)) + ε n` with `ε n → 0`, uniformly in `p`;
* `JointBounds fmt κ P C` (`linear cor::joint`, Theorem 1): for all `n ≥ 1` and `p ∈ [0, 1]`,
  `E[T(G)] ≤ C (n + p n²)` and `Pr[T(G) > C (n + p n²)] ≤ exp (-(log₂ n) ^ 4)`.

Here `T(G) = sup_H T(G, H)` (`Input.TimeSup`) and `m` is the number of edges of `G`.
-/

namespace GraphLinear.Bounds

open MeasureTheory Filter Topology Input Machine
open scoped ENNReal

/-- `linear lem::exact`, worst case: `T(G) ≤ exp (c ⌈log₂ (n + 2)⌉ ^ j)` for every graph. -/
def WorstCaseBound (fmt : Format) (κ : ℕ) (P : Program) (j : ℕ) : Prop :=
  ∃ c : ℝ, ∀ n (G : Graph n),
    (TimeSup fmt κ P G : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c * (Scales.b n : ℝ) ^ j))

/-- `linear thm::uniform` with the constant `K`: the tail bound beyond `K (n + m)`, the vanishing
excess moments and the expectation bound, all uniform in `p`. -/
def UniformBounds (fmt : Format) (κ : ℕ) (P : Program) (j : ℕ) (K : ℝ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ p : unitInterval,
    Random.gnp n p {G | ENNReal.ofReal (K * (n + edgeCount G)) < (TimeSup fmt κ P G : ℝ≥0∞)} ≤
      ENNReal.ofReal (Real.exp (-(c * (Scales.b n : ℝ) ^ (j + 2))))) ∧
  (∀ a : ℝ, 0 < a → Tendsto (fun n => ⨆ p : unitInterval,
    ∫⁻ G, ((TimeSup fmt κ P G : ℝ≥0∞) - ENNReal.ofReal (K * (n + edgeCount G))) ^ a
      ∂(Random.gnp n p)) atTop (𝓝 0)) ∧
  (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n (p : unitInterval),
    ∫⁻ G, (TimeSup fmt κ P G : ℝ≥0∞) ∂(Random.gnp n p) ≤
      ENNReal.ofReal (K * (n + (p : ℝ) * n.choose 2) + ε n))

/-- `linear cor::joint` (Theorem 1) with the constant `C`: for all `n ≥ 1` and `p ∈ [0, 1]`,
`E[T(G)] ≤ C (n + p n²)` and `Pr[T(G) > C (n + p n²)] ≤ exp (-(log₂ n) ^ 4)`. -/
def JointBounds (fmt : Format) (κ : ℕ) (P : Program) (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ p : unitInterval,
    ∫⁻ G, (TimeSup fmt κ P G : ℝ≥0∞) ∂(Random.gnp n p) ≤
        ENNReal.ofReal (C * (n + (p : ℝ) * (n : ℝ) ^ 2)) ∧
      Random.gnp n p {G | ENNReal.ofReal (C * (n + (p : ℝ) * (n : ℝ) ^ 2)) <
          (TimeSup fmt κ P G : ℝ≥0∞)} ≤
        ENNReal.ofReal (Real.exp (-(Real.logb 2 n ^ 4)))

/-! ### Sanity checks -/

/-- `G(n, p)` is a probability measure, so the bounds are not vacuous. -/
theorem gnp_univ (n : ℕ) (p : unitInterval) : Random.gnp n p Set.univ = 1 := measure_univ

/-- The tail bound of Theorem 1 is `exp (-((log₂ n) ^ 4))`, not `exp ((-log₂ n) ^ 4)`. -/
theorem tail_bound_eq (n : ℕ) :
    Real.exp (-(Real.logb 2 n ^ 4)) = Real.exp (-((Real.logb 2 n) ^ 4)) := rfl

/-- A run that faults or never halts makes `T(G)` infinite, and an infinite value breaks every
bound with a finite right-hand side. -/
theorem coe_top_not_le (x : ℝ) : ¬ (((⊤ : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal x) := by
  simp

end GraphLinear.Bounds
