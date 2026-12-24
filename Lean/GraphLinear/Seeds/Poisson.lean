import GraphLinear.Scales
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Poisson masses, Poisson tails and the Stirling ratio

The Poisson mass `e^(-μ) μ^k / k!`, the Poisson tail `P(Poi(μ) ≥ t)`, and the Stirling ratio
`N! e^N / N^N ≤ e √(N + 1)` that compares the multinomial law of the attachment counts with
independent Poisson counts (`seeds lem::occupancy`). The mark probability `π = 1 - e^(-μ)` is
bounded away from `0` and `1` for `e^(-(2D+1)ℓ) ≤ μ ≤ 2Dℓ` (`markProb_bounds`).
-/

namespace GraphLinear.Seeds

open Finset Real Scales

/-- The Poisson mass `e^(-μ) μ^k / k!`. -/
noncomputable def poissonPMF (μ : ℝ) (k : ℕ) : ℝ := exp (-μ) * μ ^ k / k.factorial

/-- The Poisson tail `P(Poi(μ) ≥ t)`. The mark probability is `π = poissonTail μ 1 = 1 - e^(-μ)`
and the candidate probability is `ρ = poissonTail μ s`. -/
noncomputable def poissonTail (μ : ℝ) (t : ℕ) : ℝ := 1 - ∑ k ∈ range t, poissonPMF μ k

/-- The Stirling ratio `N! e^N / N^N`: the reciprocal of `P(Poi(N) = N)`. -/
noncomputable def stirlingRatio (N : ℕ) : ℝ := N.factorial * exp N / (N : ℝ) ^ N

theorem poissonTail_one (μ : ℝ) : poissonTail μ 1 = 1 - exp (-μ) := by
  simp [poissonTail, poissonPMF]

theorem stirlingRatio_zero : stirlingRatio 0 = 1 := by simp [stirlingRatio]

theorem stirlingRatio_one : stirlingRatio 1 = exp 1 := by simp [stirlingRatio]

theorem poissonPMF_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) : 0 ≤ poissonPMF μ k := by
  unfold poissonPMF
  positivity

theorem stirlingRatio_nonneg (N : ℕ) : 0 ≤ stirlingRatio N := by
  unfold stirlingRatio
  positivity

/-- `seeds lem::occupancy`, step 3 (Stirling): `N! e^N / N^N ≤ e √(N + 1)` (`N! ≤ e √N (N/e)^N`
for `N ≥ 1`; the ratio is `1` at `N = 0`). -/
theorem stirlingRatio_le (N : ℕ) : stirlingRatio N ≤ exp 1 * √(N + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [stirlingRatio_zero, Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]
    linarith [add_one_le_exp (1 : ℝ)]
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have h1 : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at h1
  set x : ℝ := ((m + 1 : ℕ) : ℝ) with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have he : exp (x : ℝ) = exp 1 ^ (m + 1) := by
    rw [← Real.exp_nat_mul, hx]; push_cast; ring_nf
  have hs2 : √(2 * x) = √2 * √x := Real.sqrt_mul (by norm_num) x
  have hpos : 0 < √(2 * x) * (x / exp 1) ^ (m + 1) := by positivity
  rw [div_le_iff₀ hpos, hs2, div_pow] at h1
  have hsx : √x ≤ √(x + 1) := Real.sqrt_le_sqrt (by linarith)
  have hxe : (0 : ℝ) < exp 1 ^ (m + 1) := by positivity
  have hxp : (0 : ℝ) < x ^ (m + 1) := by positivity
  have h2 : (((m + 1).factorial : ℕ) : ℝ) ≤ exp 1 * √x * x ^ (m + 1) / exp 1 ^ (m + 1) := by
    have hs : √2 ≠ 0 := by positivity
    calc (((m + 1).factorial : ℕ) : ℝ) ≤ exp 1 / √2 * (√2 * √x * (x ^ (m + 1) /
          exp 1 ^ (m + 1))) := h1
      _ = exp 1 * √x * x ^ (m + 1) / exp 1 ^ (m + 1) := by field_simp
  unfold stirlingRatio
  rw [he, div_le_iff₀ hxp]
  calc (((m + 1).factorial : ℕ) : ℝ) * exp 1 ^ (m + 1)
      ≤ exp 1 * √x * x ^ (m + 1) / exp 1 ^ (m + 1) * exp 1 ^ (m + 1) :=
        mul_le_mul_of_nonneg_right h2 hxe.le
    _ = exp 1 * √x * x ^ (m + 1) := by field_simp
    _ ≤ exp 1 * √(x + 1) * x ^ (m + 1) := by gcongr

/-- Poisson tails are probabilities. -/
theorem poissonTail_mem_Icc {μ : ℝ} (hμ : 0 ≤ μ) (t : ℕ) :
    0 ≤ poissonTail μ t ∧ poissonTail μ t ≤ 1 := by
  have hs : ∑ k ∈ range t, poissonPMF μ k =
      exp (-μ) * ∑ k ∈ range t, μ ^ k / (k.factorial : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold poissonPMF
    ring
  have h1 : ∑ k ∈ range t, μ ^ k / (k.factorial : ℝ) ≤ exp μ := Real.sum_le_exp_of_nonneg hμ t
  have h0 : 0 ≤ ∑ k ∈ range t, μ ^ k / (k.factorial : ℝ) := sum_nonneg fun k _ => by positivity
  unfold poissonTail
  rw [hs]
  constructor
  · have h2 : exp (-μ) * ∑ k ∈ range t, μ ^ k / (k.factorial : ℝ) ≤ exp (-μ) * exp μ :=
      mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h2
    linarith
  · have := mul_nonneg (exp_pos (-μ)).le h0
    linarith

/-- `seeds lem::occupancy`, step 5 (mark probability): for `e^(-(2D+1)ℓ) ≤ μ ≤ 2Dℓ`,
`π = 1 - e^(-μ) ≥ min(μ, 1)/2 ≥ e^(-(2D+2)ℓ)` and `1 - π = e^(-μ) ≥ e^(-2Dℓ) ≥ e^(-(2D+2)ℓ)`.
This holds for every `n`. -/
theorem markProb_bounds (D : ℝ) (n : ℕ) (μ : ℝ) (hlo : exp (-(2 * D + 1) * ℓ n) ≤ μ)
    (hhi : μ ≤ 2 * D * ℓ n) :
    exp (-(2 * D + 2) * ℓ n) ≤ poissonTail μ 1 ∧
      exp (-(2 * D + 2) * ℓ n) ≤ 1 - poissonTail μ 1 := by
  rw [poissonTail_one]
  have hℓ : (2 : ℝ) ≤ ℓ n := by exact_mod_cast two_le_ℓ n
  set a := exp (-(2 * D + 1) * ℓ n)
  have ha0 : 0 < a := exp_pos _
  have ha1 : a ≤ 1 := by rw [exp_le_one_iff]; nlinarith
  have hsplit : exp (-(2 * D + 2) * ℓ n) = a * exp (-(ℓ n : ℝ)) := by
    rw [← exp_add]; ring_nf
  have hl : exp (-(ℓ n : ℝ)) ≤ 1 / 2 := by
    have := add_one_le_exp (ℓ n : ℝ)
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith
  constructor
  · have h1 : exp (-μ) ≤ exp (-a) := exp_le_exp.mpr (by linarith)
    have h2 : exp (-a) * (1 + a) ≤ 1 := by
      have := add_one_le_exp a
      rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]; linarith
    rw [hsplit]
    have h3 : a * exp (-(ℓ n : ℝ)) ≤ a / 2 := by nlinarith
    nlinarith
  · simp only [sub_sub_cancel]
    rw [exp_le_exp]
    nlinarith

end GraphLinear.Seeds
