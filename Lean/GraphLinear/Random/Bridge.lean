import GraphLinear.Random.Gnp
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The measure `G(n, p)` and the finite sums

Mathlib's `SimpleGraph.binomialRandom (Fin n) p`, with `p : unitInterval`, is the law `G(n, p)`
(model `def::laws`). This file shows that singletons of graphs are measurable, so that every set
of graphs on `[n]` is measurable, and identifies the measure of a set, the integral and the lower
Lebesgue integral of a function with the finite sums `prob`, `expect` and their extended
analogue. Later proofs may therefore use either the measure or the finite sums.
-/

open MeasureTheory unitInterval
open scoped ENNReal

namespace GraphLinear.Random

/-- On a countable vertex type, singletons of simple graphs are measurable. -/
instance instMeasurableSingletonClassSimpleGraph {V : Type*} [Countable V] :
    MeasurableSingletonClass (SimpleGraph V) := by
  refine ⟨fun G => ?_⟩
  have h : ({G} : Set (SimpleGraph V)) = SimpleGraph.Adj ⁻¹' {G.Adj} := by
    ext H
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h => h ▸ rfl, fun h => SimpleGraph.ext h⟩
  rw [h]
  exact SimpleGraph.measurable_adj (measurableSet_singleton _)

/-- The law `G(n, p)` of the binomial random graph on `[n]`. -/
noncomputable abbrev gnp (n : ℕ) (p : I) : Measure (Graph n) :=
  SimpleGraph.binomialRandom (Fin n) p

variable {n : ℕ} {p : I}

/-- Every set of graphs on `[n]` is measurable. -/
theorem measurableSet_graph (S : Set (Graph n)) : MeasurableSet S :=
  S.toFinite.measurableSet

/-- The mass of a single graph under `G(n, p)` is its weight. -/
theorem gnp_real_singleton (G : Graph n) : (gnp n p).real {G} = weight n p G := by
  rw [measureReal_def, gnp, SimpleGraph.binomialRandom_singleton, weight, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, unitInterval.coe_symm_eq]

/-- The measure of a single graph under `G(n, p)` is its weight. -/
theorem gnp_singleton (G : Graph n) : gnp n p {G} = ENNReal.ofReal (weight n p G) := by
  rw [← gnp_real_singleton, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The measure of a set of graphs under `G(n, p)` is the finite-sum probability. -/
theorem gnp_real (S : Set (Graph n)) : (gnp n p).real S = prob n p S := by
  classical
  have hS : S = ↑(Finset.univ.filter (· ∈ S)) := by ext; simp
  rw [prob_eq_sum, hS, measureReal_def, ← sum_measure_singleton, ENNReal.toReal_sum
    (fun G _ => measure_ne_top _ _)]
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.ofPred_mem_eq]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [← measureReal_def, gnp_real_singleton]

/-- The measure of a set of graphs under `G(n, p)` is its finite-sum probability. -/
theorem gnp_apply (S : Set (Graph n)) : gnp n p S = ENNReal.ofReal (prob n p S) := by
  rw [← gnp_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The integral of a real function under `G(n, p)` is the finite-sum expectation. -/
theorem integral_gnp (f : Graph n → ℝ) : ∫ G, f G ∂gnp n p = expect n p f := by
  rw [integral_fintype Integrable.of_finite, expect_def]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [gnp_real_singleton, smul_eq_mul]

/-- The lower Lebesgue integral of an extended nonnegative function under `G(n, p)` is the
weighted sum of its values. -/
theorem lintegral_gnp (f : Graph n → ℝ≥0∞) :
    ∫⁻ G, f G ∂gnp n p = ∑ G, ENNReal.ofReal (weight n p G) * f G := by
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [gnp_singleton, mul_comm]

/-- For `p : unitInterval` the weights are nonnegative. -/
theorem weight_unit_nonneg (G : Graph n) : 0 ≤ weight n (p : ℝ) G :=
  weight_nonneg p.2.1 p.2.2 G

/-- For a nonnegative real function, the lower Lebesgue integral under `G(n, p)` of its extended
values is the finite-sum expectation. -/
theorem lintegral_ofReal_gnp {f : Graph n → ℝ} (hf : ∀ G, 0 ≤ f G) :
    ∫⁻ G, ENNReal.ofReal (f G) ∂gnp n p = ENNReal.ofReal (expect n p f) := by
  rw [lintegral_gnp, expect_def, ENNReal.ofReal_sum_of_nonneg
    (fun G _ => mul_nonneg (weight_unit_nonneg G) (hf G))]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [ENNReal.ofReal_mul (weight_unit_nonneg G)]

end GraphLinear.Random
