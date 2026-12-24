import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Moments.Basic

/-!
# Chernoff bounds

`model lem::tails`, first part. If a real random variable `X` satisfies
`mgf X z ≤ exp (μ * (exp z - 1))`, then

* `P (X ≤ μ / 2) ≤ exp (-μ / 8)` (from the bound at `z = -log 2`), and
* `P (X ≥ t) ≤ (e * μ / t) ^ t` for `t ≥ μ`, `t > 0` (from the bounds at `z ≥ 0`).

The moment generating function bound holds for a finite sum of independent random variables
with values in `[0, 1]` (in particular of independent indicators) whose means add up to `μ`, and
for a Poisson variable of mean `μ`. For the upper tail `μ` may be any upper bound on the mean,
and for the lower tail any lower bound on the mean.
-/

namespace GraphLinear.Chernoff

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### The choice of the exponent -/

/-- The choice `z = -log 2`: if `x ≤ exp (log 2 * (μ / 2)) * exp (μ * (exp (-log 2) - 1))`
then `x ≤ exp (-μ / 8)`. -/
theorem le_exp_neg_div_eight {x μ : ℝ} (hμ : 0 ≤ μ)
    (h : x ≤ exp (log 2 * (μ / 2)) * exp (μ * (exp (-log 2) - 1))) : x ≤ exp (-μ / 8) := by
  refine h.trans ?_
  rw [← exp_add, exp_neg, exp_log two_pos, exp_le_exp]
  nlinarith [log_two_lt_d9]

/-- The choice `z = log (t / μ)`: if `x ≤ exp (-z * t + μ * (exp z - 1))` for all `z ≥ 0`, then
`x ≤ (e * μ / t) ^ t`, for `0 ≤ μ ≤ t` and `0 < t`. -/
theorem le_rpow_of_forall_le {x μ t : ℝ} (hμ : 0 ≤ μ) (hμt : μ ≤ t) (ht : 0 < t)
    (key : ∀ z, 0 ≤ z → x ≤ exp (-z * t + μ * (exp z - 1))) : x ≤ (exp 1 * μ / t) ^ t := by
  rcases hμ.eq_or_lt with rfl | hμ0
  · -- mean zero: the bound `exp (-z * t)` tends to zero
    rw [mul_zero, zero_div, zero_rpow ht.ne']
    have hlim : Tendsto (fun z : ℝ => exp (-z * t)) atTop (nhds 0) := by
      have h := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const ht)
      refine h.congr fun z => ?_
      simp [Function.comp, neg_mul]
    refine ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun z hz => ?_)
    simpa using key z hz
  · have hq : 1 ≤ t / μ := by rw [le_div_iff₀ hμ0]; linarith
    have hz : 0 ≤ log (t / μ) := log_nonneg hq
    refine (key _ hz).trans ?_
    rw [exp_log (by positivity), rpow_def_of_pos (by positivity), exp_le_exp,
      log_div (by positivity) ht.ne', log_mul (exp_pos 1).ne' hμ0.ne', log_exp,
      log_div ht.ne' hμ0.ne']
    have : μ * (t / μ - 1) = t - μ := by field_simp
    rw [this]
    nlinarith

/-! ### The tails from a bound on the moment generating function -/

/-- The lower tail `P (X ≤ μ / 2) ≤ exp (-μ / 8)` from `mgf X z ≤ exp (μ * (exp z - 1))` at
`z = -log 2`. -/
theorem lower_tail_of_mgf_le {X : Ω → ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hint : Integrable (fun ω => exp (-log 2 * X ω)) P)
    (hmgf : mgf X P (-log 2) ≤ exp (μ * (exp (-log 2) - 1))) :
    P.real {ω | X ω ≤ μ / 2} ≤ exp (-μ / 8) := by
  have hz : -log 2 ≤ 0 := by linarith [log_pos one_lt_two]
  refine le_exp_neg_div_eight hμ ?_
  calc P.real {ω | X ω ≤ μ / 2} ≤ exp (-(-log 2) * (μ / 2)) * mgf X P (-log 2) :=
        measure_le_le_exp_mul_mgf (μ / 2) hz hint
    _ ≤ exp (-(-log 2) * (μ / 2)) * exp (μ * (exp (-log 2) - 1)) :=
        mul_le_mul_of_nonneg_left hmgf (exp_pos _).le
    _ = exp (log 2 * (μ / 2)) * exp (μ * (exp (-log 2) - 1)) := by rw [neg_neg]

/-- The upper tail `P (X ≥ t) ≤ (e * μ / t) ^ t` for `0 ≤ μ ≤ t`, `0 < t`, from
`mgf X z ≤ exp (μ * (exp z - 1))` for all `z ≥ 0`. -/
theorem upper_tail_of_mgf_le {X : Ω → ℝ} {μ t : ℝ} (hμ : 0 ≤ μ) (hμt : μ ≤ t) (ht : 0 < t)
    (hint : ∀ z, 0 ≤ z → Integrable (fun ω => exp (z * X ω)) P)
    (hmgf : ∀ z, 0 ≤ z → mgf X P z ≤ exp (μ * (exp z - 1))) :
    P.real {ω | t ≤ X ω} ≤ (exp 1 * μ / t) ^ t := by
  refine le_rpow_of_forall_le hμ hμt ht fun z hz => ?_
  calc P.real {ω | t ≤ X ω} ≤ exp (-z * t) * mgf X P z :=
        measure_ge_le_exp_mul_mgf t hz (hint z hz)
    _ ≤ exp (-z * t) * exp (μ * (exp z - 1)) :=
        mul_le_mul_of_nonneg_left (hmgf z hz) (exp_pos _).le
    _ = exp (-z * t + μ * (exp z - 1)) := (exp_add _ _).symm

/-! ### Sums of independent random variables with values in `[0, 1]` -/

/-- For `Y` with values in `[0, 1]`, `mgf Y z ≤ exp (E[Y] * (exp z - 1))`. -/
theorem mgf_le_of_mem_Icc {Y : Ω → ℝ} (hY : Measurable Y) (h01 : ∀ ω, Y ω ∈ Icc (0 : ℝ) 1)
    (z : ℝ) : mgf Y P z ≤ exp (P[Y] * (exp z - 1)) := by
  have hYint : Integrable Y P := Integrable.of_mem_Icc 0 1 hY.aemeasurable (ae_of_all _ h01)
  have hpt : ∀ ω, exp (z * Y ω) ≤ 1 + Y ω * (exp z - 1) := by
    intro ω
    obtain ⟨h0, h1⟩ := h01 ω
    have := convexOn_exp.2 (mem_univ 0) (mem_univ z) (sub_nonneg.2 h1) h0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at this
    calc exp (z * Y ω) = exp (Y ω * z) := by rw [mul_comm]
      _ ≤ 1 - Y ω + Y ω * exp z := this
      _ = 1 + Y ω * (exp z - 1) := by ring
  have hint : Integrable (fun ω => exp (z * Y ω)) P := by
    refine Integrable.of_bound ((hY.const_mul z).exp.aestronglyMeasurable) (exp |z|)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    obtain ⟨h0, h1⟩ := h01 ω
    calc z * Y ω ≤ |z * Y ω| := le_abs_self _
      _ = |z| * Y ω := by rw [abs_mul, abs_of_nonneg h0]
      _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg z)
      _ = |z| := mul_one _
  calc mgf Y P z = ∫ ω, exp (z * Y ω) ∂P := rfl
    _ ≤ ∫ ω, (1 + Y ω * (exp z - 1)) ∂P :=
        integral_mono hint ((integrable_const 1).add (hYint.mul_const _)) hpt
    _ = 1 + P[Y] * (exp z - 1) := by
        rw [integral_add (integrable_const 1) (hYint.mul_const _), integral_const,
          integral_mul_const]
        simp
    _ ≤ exp (P[Y] * (exp z - 1)) := by linarith [add_one_le_exp (P[Y] * (exp z - 1))]

variable {ι : Type*} {Y : ι → Ω → ℝ}

/-- A finite sum of variables with values in `[0, 1]` has exponential moments of all orders. -/
theorem integrable_exp_mul_sum (hmeas : ∀ i, Measurable (Y i))
    (h01 : ∀ i ω, Y i ω ∈ Icc (0 : ℝ) 1) (s : Finset ι) (z : ℝ) :
    Integrable (fun ω => exp (z * ∑ i ∈ s, Y i ω)) P := by
  refine Integrable.of_bound
    ((Finset.measurable_sum s fun i _ => hmeas i).const_mul z).exp.aestronglyMeasurable
    (exp (|z| * s.card))
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
  have h0 : 0 ≤ ∑ i ∈ s, Y i ω := Finset.sum_nonneg fun i _ => (h01 i ω).1
  have h1 : ∑ i ∈ s, Y i ω ≤ s.card := by
    simpa using Finset.sum_le_card_nsmul s (fun i => Y i ω) 1 fun i _ => (h01 i ω).2
  calc z * ∑ i ∈ s, Y i ω ≤ |z * ∑ i ∈ s, Y i ω| := le_abs_self _
    _ = |z| * ∑ i ∈ s, Y i ω := by rw [abs_mul, abs_of_nonneg h0]
    _ ≤ |z| * s.card := mul_le_mul_of_nonneg_left h1 (abs_nonneg z)

/-- For independent `Y i` with values in `[0, 1]`, the moment generating function of the sum is
at most `exp ((∑ E[Y i]) * (exp z - 1))`. -/
theorem mgf_sum_le (hind : iIndepFun Y P) (hmeas : ∀ i, Measurable (Y i))
    (h01 : ∀ i ω, Y i ω ∈ Icc (0 : ℝ) 1) (s : Finset ι) (z : ℝ) :
    mgf (fun ω => ∑ i ∈ s, Y i ω) P z ≤ exp ((∑ i ∈ s, P[Y i]) * (exp z - 1)) := by
  have hfun : (fun ω => ∑ i ∈ s, Y i ω) = ∑ i ∈ s, Y i := by
    funext ω; simp [Finset.sum_apply]
  rw [hfun, hind.mgf_sum hmeas s, Finset.sum_mul, exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ =>
    mgf_le_of_mem_Icc (hmeas i) (h01 i) z

/-- `model lem::tails`, lower tail: for independent `Y i` with values in `[0, 1]` and
`0 ≤ μ ≤ ∑ E[Y i]`, `P (∑ Y i ≤ μ / 2) ≤ exp (-μ / 8)`. -/
theorem lower_tail_sum (hind : iIndepFun Y P) (hmeas : ∀ i, Measurable (Y i))
    (h01 : ∀ i ω, Y i ω ∈ Icc (0 : ℝ) 1) (s : Finset ι) {μ : ℝ} (hμ : 0 ≤ μ)
    (hμle : μ ≤ ∑ i ∈ s, P[Y i]) :
    P.real {ω | ∑ i ∈ s, Y i ω ≤ μ / 2} ≤ exp (-μ / 8) := by
  refine lower_tail_of_mgf_le hμ (integrable_exp_mul_sum hmeas h01 s _) ?_
  refine (mgf_sum_le hind hmeas h01 s _).trans ?_
  rw [exp_le_exp]
  have : exp (-log 2) - 1 ≤ 0 := by
    rw [sub_nonpos, exp_le_one_iff]; linarith [log_pos one_lt_two]
  nlinarith

/-- `model lem::tails`, upper tail: for independent `Y i` with values in `[0, 1]`,
`∑ E[Y i] ≤ μ ≤ t` and `0 < t`, `P (∑ Y i ≥ t) ≤ (e * μ / t) ^ t`. -/
theorem upper_tail_sum (hind : iIndepFun Y P) (hmeas : ∀ i, Measurable (Y i))
    (h01 : ∀ i ω, Y i ω ∈ Icc (0 : ℝ) 1) (s : Finset ι) {μ t : ℝ}
    (hle : ∑ i ∈ s, P[Y i] ≤ μ) (hμt : μ ≤ t) (ht : 0 < t) :
    P.real {ω | t ≤ ∑ i ∈ s, Y i ω} ≤ (exp 1 * μ / t) ^ t := by
  have hm0 : 0 ≤ ∑ i ∈ s, P[Y i] :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => (h01 i ω).1
  refine upper_tail_of_mgf_le (hm0.trans hle) hμt ht
    (fun z _ => integrable_exp_mul_sum hmeas h01 s z) fun z hz => ?_
  refine (mgf_sum_le hind hmeas h01 s z).trans ?_
  rw [exp_le_exp]
  have : 0 ≤ exp z - 1 := by rw [sub_nonneg]; exact one_le_exp hz
  nlinarith

/-! ### Counts of independent events -/

/-- The lower tail for the number of independent events `A i`, `i ∈ s`, that occur, when
`0 ≤ μ ≤ ∑ P (A i)`. -/
theorem lower_tail_count {A : ι → Set Ω} (hind : iIndepSet A P) (hA : ∀ i, MeasurableSet (A i))
    (s : Finset ι) {μ : ℝ} (hμ : 0 ≤ μ) (hμle : μ ≤ ∑ i ∈ s, P.real (A i)) :
    P.real {ω | ∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ)) ω ≤ μ / 2} ≤ exp (-μ / 8) := by
  refine lower_tail_sum hind.iIndepFun_indicator (fun i => measurable_const.indicator (hA i))
    (fun i ω => ?_) s hμ ?_
  · by_cases h : ω ∈ A i <;> simp [h]
  · refine hμle.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    exact (integral_indicator_one (hA i)).symm

/-- The upper tail for the number of independent events `A i`, `i ∈ s`, that occur, when
`∑ P (A i) ≤ μ ≤ t` and `0 < t`. -/
theorem upper_tail_count {A : ι → Set Ω} (hind : iIndepSet A P) (hA : ∀ i, MeasurableSet (A i))
    (s : Finset ι) {μ t : ℝ} (hle : ∑ i ∈ s, P.real (A i) ≤ μ) (hμt : μ ≤ t) (ht : 0 < t) :
    P.real {ω | t ≤ ∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ)) ω} ≤ (exp 1 * μ / t) ^ t := by
  refine upper_tail_sum hind.iIndepFun_indicator (fun i => measurable_const.indicator (hA i))
    (fun i ω => ?_) s ?_ hμt ht
  · by_cases h : ω ∈ A i <;> simp [h]
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hle
    exact integral_indicator_one (hA i)

/-! ### Poisson variables -/

/-- The series of the moment generating function of the Poisson law of mean `r`. -/
theorem hasSum_poisson_exp_mul (r : ℝ≥0) (z : ℝ) :
    HasSum (fun n : ℕ => exp (-r) * r ^ n / n.factorial * exp (z * n))
      (exp (r * (exp z - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * exp z)).mul_left (exp (-r))
  rw [← exp_eq_exp_ℝ, ← exp_add] at h
  convert h using 1
  · funext n
    rw [mul_pow, ← exp_nat_mul]
    ring_nf
  · ring_nf

/-- The Poisson law has exponential moments of all orders. -/
theorem integrable_poisson_exp_mul (r : ℝ≥0) (z : ℝ) :
    Integrable (fun n : ℕ => exp (z * n)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine (hasSum_poisson_exp_mul r z).summable.congr fun n => ?_
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]

/-- The moment generating function of a Poisson variable of mean `r`. -/
theorem mgf_poisson (r : ℝ≥0) (z : ℝ) :
    mgf (fun n : ℕ => (n : ℝ)) (poissonMeasure r) z = exp (r * (exp z - 1)) := by
  rw [mgf, integral_poissonMeasure]
  simpa [smul_eq_mul] using (hasSum_poisson_exp_mul r z).tsum_eq

/-- `model lem::tails` for a Poisson variable of mean `r`, lower tail. -/
theorem poisson_lower_tail (r : ℝ≥0) :
    (poissonMeasure r).real {n : ℕ | (n : ℝ) ≤ r / 2} ≤ exp (-r / 8) :=
  lower_tail_of_mgf_le r.2 (integrable_poisson_exp_mul r _) (mgf_poisson r _).le

/-- `model lem::tails` for a Poisson variable of mean `r ≤ μ`, upper tail: for `μ ≤ t` and
`0 < t`, `P (X ≥ t) ≤ (e * μ / t) ^ t`. -/
theorem poisson_upper_tail (r : ℝ≥0) {μ t : ℝ} (hrμ : r ≤ μ) (hμt : μ ≤ t) (ht : 0 < t) :
    (poissonMeasure r).real {n : ℕ | t ≤ (n : ℝ)} ≤ (exp 1 * μ / t) ^ t := by
  refine upper_tail_of_mgf_le (r.2.trans hrμ) hμt ht
    (fun z _ => integrable_poisson_exp_mul r z) fun z hz => ?_
  rw [mgf_poisson, exp_le_exp]
  have : 0 ≤ exp z - 1 := by rw [sub_nonneg]; exact one_le_exp hz
  nlinarith

omit [IsProbabilityMeasure P] in
/-- The lower tail for a random variable `X` with law `Po(r)`. -/
theorem lower_tail_of_hasLaw_poisson {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P) :
    P.real {ω | (X ω : ℝ) ≤ r / 2} ≤ exp (-r / 8) := by
  rw [hX.measureReal_eq (p := fun n : ℕ => (n : ℝ) ≤ r / 2) (MeasurableSet.of_discrete)]
  exact poisson_lower_tail r

omit [IsProbabilityMeasure P] in
/-- The upper tail for a random variable `X` with law `Po(r)`, `r ≤ μ ≤ t`, `0 < t`. -/
theorem upper_tail_of_hasLaw_poisson {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P)
    {μ t : ℝ} (hrμ : r ≤ μ) (hμt : μ ≤ t) (ht : 0 < t) :
    P.real {ω | t ≤ (X ω : ℝ)} ≤ (exp 1 * μ / t) ^ t := by
  rw [hX.measureReal_eq (p := fun n : ℕ => t ≤ (n : ℝ)) (MeasurableSet.of_discrete)]
  exact poisson_upper_tail r hrμ hμt ht

end GraphLinear.Chernoff
