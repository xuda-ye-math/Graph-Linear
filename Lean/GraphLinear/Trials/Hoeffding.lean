import Mathlib.Probability.Moments.SubGaussian

/-!
# Hoeffding's lemma for a variable with two values

`model lem::differences`, step (c). A variable that takes the value `a` with probability `θ`
and `b` with probability `1 - θ`, centered at its mean, has exponential moment at most
`exp (z² c² / 8)` when `|a - b| ≤ c` (`two_point_mgf_le`). The proof applies Hoeffding's lemma
of Mathlib to the two-point probability measure on `Bool`.
-/

namespace GraphLinear

namespace Trials

open Real

/-- `model lem::differences`, step (c) (Hoeffding's lemma for two points): a centered variable with
two values at distance at most `c` has exponential moment at most `exp (z² c² / 8)`. -/
theorem two_point_mgf_le {θ a b c : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hab : |a - b| ≤ c) (z : ℝ) :
    θ * exp (z * (a - (θ * a + (1 - θ) * b))) + (1 - θ) * exp (z * (b - (θ * a + (1 - θ) * b))) ≤
      exp (z ^ 2 * c ^ 2 / 8) := by
  set m := θ * a + (1 - θ) * b with hm
  let μ : MeasureTheory.Measure Bool := ENNReal.ofReal θ • MeasureTheory.Measure.dirac true +
    ENNReal.ofReal (1 - θ) • MeasureTheory.Measure.dirac false
  have : MeasureTheory.IsFiniteMeasure (ENNReal.ofReal θ • MeasureTheory.Measure.dirac true) :=
    ⟨by simp⟩
  have : MeasureTheory.IsFiniteMeasure
      (ENNReal.ofReal (1 - θ) • MeasureTheory.Measure.dirac false) := ⟨by simp⟩
  have hint : ∀ f : Bool → ℝ, ∫ ω, f ω ∂μ = θ * f true + (1 - θ) * f false := by
    intro f
    simp only [μ]
    rw [MeasureTheory.integral_add_measure MeasureTheory.Integrable.of_finite
        MeasureTheory.Integrable.of_finite, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
      MeasureTheory.integral_dirac, ENNReal.toReal_ofReal h0,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]
  have : MeasureTheory.IsProbabilityMeasure μ := by
    constructor
    have e : μ Set.univ = ENNReal.ofReal θ + ENNReal.ofReal (1 - θ) := by simp [μ]
    rw [e, ← ENNReal.ofReal_add h0 (by linarith)]
    simp
  let X : Bool → ℝ := fun ω => (if ω then a else b) - m
  have hX : ∫ ω, X ω ∂μ = 0 := by
    rw [hint]
    simp only [X, ite_true, Bool.false_eq_true, ite_false]
    rw [hm]
    ring
  have hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (min a b - m) (max a b - m) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    cases ω
    · simp only [X, Bool.false_eq_true, ite_false, Set.mem_Icc]
      constructor <;> linarith [min_le_right a b, le_max_right a b]
    · simp only [X, ite_true, Set.mem_Icc]
      constructor <;> linarith [min_le_left a b, le_max_left a b]
  have key := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_finite X).aemeasurable hb hX).mgf_le z
  have hmgf : ProbabilityTheory.mgf X μ z =
      θ * exp (z * (a - m)) + (1 - θ) * exp (z * (b - m)) := by
    rw [ProbabilityTheory.mgf, hint]
    simp only [X, ite_true, Bool.false_eq_true, ite_false]
  rw [hmgf] at key
  refine key.trans ?_
  rw [exp_le_exp]
  have hw : max a b - m - (min a b - m) = |a - b| := by
    rw [sub_sub_sub_cancel_right, max_sub_min_eq_abs, abs_sub_comm]
  push_cast
  rw [hw, Real.norm_eq_abs, abs_abs]
  have hsq : |a - b| ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
  nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg z)]

end Trials

end GraphLinear
