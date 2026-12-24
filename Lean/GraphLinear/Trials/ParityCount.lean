import GraphLinear.Trials.Counts
import GraphLinear.Trials.Fibre

/-!
# The parity of the number of successes, and fair trials

For independent trials with rates `θ` the number of successes among the trials of `s` is even
with probability `(1 + ∏_{i ∈ s} (1 - 2 θ i)) / 2` and odd with probability
`(1 - ∏_{i ∈ s} (1 - 2 θ i)) / 2` (`prob_even_count`, `prob_odd_count`); for a row of `m` trials
of rate `α` the bias is `(1 - 2 α)^m`. If the trials of `s` are fair, the average over them is
`2^(-|s|)` times the fibre sum (`condExpect_eq_mul_fibreSum`).
-/

namespace GraphLinear

open Finset

namespace Trials

open Random

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A probability is the expectation of the indicator. -/
theorem prob_eq_expect_indicator (θ : ι → ℝ) (S : Set (ι → Bool)) :
    prob θ S = expect θ (S.indicator 1) := rfl

/-- `(-1)` to the number of successes among the trials of `s`. -/
theorem neg_one_pow_count (s : Finset ι) (x : ι → Bool) :
    (-1 : ℝ) ^ count s x = ∏ i, if x i then (if i ∈ s then (-1 : ℝ) else 1) else 1 := by
  unfold count
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_subset (Finset.subset_univ s)]
  · refine Finset.prod_congr rfl fun i hi => ?_
    by_cases hx : x i = true <;> simp [hx, hi]
  · intro i _ hi
    by_cases hx : x i = true <;> simp [hx, hi]

/-- The bias of the parity: the expectation of `(-1)` to the number of successes among the
trials of `s` is `∏_{i ∈ s} (1 - 2 θ i)`. -/
theorem expect_neg_one_pow_count (θ : ι → ℝ) (s : Finset ι) :
    expect θ (fun x => (-1 : ℝ) ^ count s x) = ∏ i ∈ s, (1 - 2 * θ i) := by
  simp_rw [neg_one_pow_count]
  rw [expect_prod θ (fun i => if i ∈ s then (-1 : ℝ) else 1) (fun _ => 1)]
  rw [← Finset.prod_subset (Finset.subset_univ s)]
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hi, ite_true]
    ring
  · intro i _ hi
    simp only [hi, ite_false]
    ring

/-- **The parity of a row**: the number of successes among the trials of `s` is even with
probability `(1 + ∏_{i ∈ s} (1 - 2 θ i)) / 2`. -/
theorem prob_even_count (θ : ι → ℝ) (s : Finset ι) :
    prob θ {x | Even (count s x)} = (1 + ∏ i ∈ s, (1 - 2 * θ i)) / 2 := by
  have e : ({x | Even (count s x)} : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) =
      fun x => (1 + (-1 : ℝ) ^ count s x) / 2 := by
    funext x
    by_cases h : Even (count s x)
    · rw [Set.indicator_of_mem (show x ∈ {x | Even (count s x)} from h), h.neg_one_pow]
      norm_num
    · rw [Set.indicator_of_notMem (show x ∉ {x | Even (count s x)} from h),
        (Nat.not_even_iff_odd.1 h).neg_one_pow]
      norm_num
  rw [prob_eq_expect_indicator, e, ← expect_neg_one_pow_count θ s]
  unfold expect wexpect
  rw [show (1 + ∑ x, weight θ x * (-1 : ℝ) ^ count s x) / 2 =
      (∑ x, weight θ x + ∑ x, weight θ x * (-1 : ℝ) ^ count s x) / 2 by rw [sum_weight],
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The number of successes among the trials of `s` is odd with probability
`(1 - ∏_{i ∈ s} (1 - 2 θ i)) / 2`. -/
theorem prob_odd_count (θ : ι → ℝ) (s : Finset ι) :
    prob θ {x | ¬ Even (count s x)} = (1 - ∏ i ∈ s, (1 - 2 * θ i)) / 2 := by
  have h := prob_compl θ {x | Even (count s x)}
  rw [prob_even_count] at h
  rw [show ({x | ¬ Even (count s x)} : Set (ι → Bool)) = {x | Even (count s x)}ᶜ from rfl, h]
  ring

/-- The average over fair trials is `2^(-|s|)` times the fibre sum. -/
theorem condExpect_eq_mul_fibreSum (θ : ι → ℝ) (s : Finset ι) (h : ∀ i ∈ s, θ i = 1 / 2)
    (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    condExpect θ s g x = (1 / 2) ^ #s * fibreSum s g x := by
  unfold condExpect fibreSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [Finset.prod_congr rfl fun i hi => show (if y i then θ i else 1 - θ i) = 1 / 2 by
      rw [h i hi]; split_ifs <;> norm_num, Finset.prod_const]
  · rw [mul_zero]

end Trials

end GraphLinear
