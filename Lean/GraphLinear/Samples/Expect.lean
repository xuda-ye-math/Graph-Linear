import GraphLinear.Samples.Basic

/-!
# Expectations of one sample

The expectation of a constant, and of a function plus a multiple of the indicator of an event.
-/

namespace GraphLinear

open Finset

namespace Samples

variable {n : ℕ}

/-- The expectation of a constant is the constant. -/
theorem sampleExpect_const (c : ℝ) : sampleExpect (fun _ : Sample n => c) = c := by
  unfold sampleExpect Trials.expect
  rw [Random.wexpect_const, Trials.sum_weight, one_mul]

/-- `E[g + c 1_S] = E g + c Pr(S)`. -/
theorem sampleExpect_add_indicator (g : Sample n → ℝ) (c : ℝ) (S : Set (Sample n)) :
    sampleExpect (fun M => g M + c * S.indicator 1 M) = sampleExpect g + c * sampleProb S := by
  unfold sampleExpect sampleProb Trials.expect Trials.prob Random.wexpect Random.wprob
  simp_rw [mul_add]
  rw [sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun M _ => by ring

end Samples

end GraphLinear
