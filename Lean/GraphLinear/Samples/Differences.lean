import GraphLinear.Trials.Differences
import GraphLinear.Samples.Basic

/-!
# Bounded differences for one sample of marks

`model lem::differences` for a function of one sample: a function that changes by at most `h`
when one vertex is added to or removed from the sample exceeds its mean by `t` with
probability at most `exp (-2 t² / (n h²))` (`sample_differences`), and with `k` in place of `n`
when it depends only on the membership of `k` given vertices (`sample_differences_on`). The
bound is weaker for more variables (`exp_differences_mono`).
-/

namespace GraphLinear

open Finset

namespace Samples

open Random Real

variable {n : ℕ}

/-- The bound of `model lem::differences` is weaker for more variables: a function of
`k ≤ m` variables satisfies the bound for `m` variables, so `model lem::differences` holds
for a function of at most `n` variables with `n` in the bound. -/
theorem exp_differences_mono {t h : ℝ} {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hh : 0 < h) :
    exp (-2 * t ^ 2 / (k * h ^ 2)) ≤ exp (-2 * t ^ 2 / (m * h ^ 2)) := by
  apply Real.exp_le_exp.2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have h1 : 2 * t ^ 2 / (m * h ^ 2) ≤ 2 * t ^ 2 / (k * h ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hkm' (by positivity))
  have e1 : -2 * t ^ 2 / (k * h ^ 2) = -(2 * t ^ 2 / (k * h ^ 2)) := by ring
  have e2 : -2 * t ^ 2 / (m * h ^ 2) = -(2 * t ^ 2 / (m * h ^ 2)) := by ring
  rw [e1, e2]
  exact neg_le_neg h1

/-- **`model lem::differences` on one sample** (`isolation lem::third`, `lem::fourth`): a
function of the sample that changes by at most `h` when one vertex is added or removed
exceeds its mean by `t` with probability at most `exp (-2 t² / (n h²))`. -/
theorem sample_differences (g : Sample n → ℝ) {h : ℝ} (hh : 0 < h)
    (hg : ∀ (M : Sample n) (v : Fin n),
      |g (Function.update M v true) - g (Function.update M v false)| ≤ h)
    {t : ℝ} (ht : 0 < t) :
    sampleProb {M | sampleExpect g + t < g M} ≤ exp (-2 * t ^ 2 / (n * h ^ 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, div_zero, Real.exp_zero]
    exact sampleProb_le_one _
  · have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h1 := Trials.differences isRates_markRate g hh hg ht
    rw [Fintype.card_fin] at h1
    exact h1

/-- **`model lem::differences` on one sample with the number of variables as a parameter**
(`disparity lem::down` step D7, `lem::up` step U7): a function that depends only on the
membership of the `k = |act|` vertices of `act`. -/
theorem sample_differences_on (act : Finset (Fin n)) (hact : act.Nonempty) (g : Sample n → ℝ)
    (hdet : Trials.DetBy (↑act) g) {h : ℝ} (hh : 0 < h)
    (hg : ∀ (M : Sample n), ∀ v ∈ act,
      |g (Function.update M v true) - g (Function.update M v false)| ≤ h)
    {t : ℝ} (ht : 0 < t) :
    sampleProb {M | sampleExpect g + t < g M} ≤ exp (-2 * t ^ 2 / (#act * h ^ 2)) :=
  Trials.differences_on isRates_markRate act hact g hdet hh hg ht

end Samples

end GraphLinear
