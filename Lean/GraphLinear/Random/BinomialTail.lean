import GraphLinear.Random.Atom
import GraphLinear.Random.Chernoff

/-!
# Tails of the binomial weights

`model lem::tails` for the binomial law written as explicit finite sums of the weights
`binomWeight a θ k = choose a k * θ ^ k * (1 - θ) ^ (a - k)`, `0 ≤ k ≤ a`: the generating function
is `∑ binomWeight a θ k * exp (z * k) = (1 - θ + θ * exp z) ^ a ≤ exp (a θ (exp z - 1))`, and
with the choices of `z` of the measure-theoretic bounds,

* `∑_{k ≤ μ / 2} binomWeight a θ k ≤ exp (-μ / 8)` for `0 ≤ μ ≤ a θ`, and
* `∑_{k ≥ t} binomWeight a θ k ≤ (e * μ / t) ^ t` for `a θ ≤ μ ≤ t`, `0 < t`.
-/

namespace GraphLinear.Atom

open Finset Real

/-- The generating function of the binomial weights. -/
theorem sum_binomWeight_mul_exp (a : ℕ) (θ z : ℝ) :
    ∑ k ∈ range (a + 1), binomWeight a θ k * exp (z * k) = (1 - θ + θ * exp z) ^ a := by
  rw [show 1 - θ + θ * exp z = θ * exp z + (1 - θ) by ring, add_pow]
  refine sum_congr rfl fun k _ => ?_
  unfold binomWeight
  rw [mul_pow, mul_comm z, exp_nat_mul]
  ring

/-- The generating function of the binomial weights is at most `exp (a θ (exp z - 1))`. -/
theorem sum_binomWeight_mul_exp_le (a : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (z : ℝ) :
    ∑ k ∈ range (a + 1), binomWeight a θ k * exp (z * k) ≤ exp (a * θ * (exp z - 1)) := by
  rw [sum_binomWeight_mul_exp]
  have hb : 0 ≤ 1 - θ + θ * exp z := by nlinarith [exp_pos z]
  calc (1 - θ + θ * exp z) ^ a ≤ exp (θ * (exp z - 1)) ^ a :=
        pow_le_pow_left₀ hb (by linarith [add_one_le_exp (θ * (exp z - 1))]) a
    _ = exp (a * θ * (exp z - 1)) := by rw [← exp_nat_mul]; ring_nf

/-- `model lem::tails`, lower tail for binomial weights: for `0 ≤ μ ≤ a θ`,
`∑_{k ≤ μ / 2} binomWeight a θ k ≤ exp (-μ / 8)`. -/
theorem binomial_lower_tail (a : ℕ) {θ μ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hμ : 0 ≤ μ)
    (hμle : μ ≤ a * θ) :
    ∑ k ∈ (range (a + 1)).filter (fun k : ℕ => (k : ℝ) ≤ μ / 2), binomWeight a θ k ≤
      exp (-μ / 8) := by
  refine Chernoff.le_exp_neg_div_eight hμ ?_
  have hw : ∀ k, 0 ≤ binomWeight a θ k := fun k => binomWeight_nonneg a k h0 h1
  have hl : 0 < log 2 := log_pos one_lt_two
  set E := exp (log 2 * (μ / 2)) with hE
  calc ∑ k ∈ (range (a + 1)).filter (fun k : ℕ => (k : ℝ) ≤ μ / 2), binomWeight a θ k
      ≤ ∑ k ∈ (range (a + 1)).filter (fun k : ℕ => (k : ℝ) ≤ μ / 2),
          binomWeight a θ k * (E * exp (-log 2 * k)) := by
        refine sum_le_sum fun k hk => ?_
        have hk' := (mem_filter.1 hk).2
        have : 1 ≤ E * exp (-log 2 * k) := by
          rw [hE, ← exp_add, one_le_exp_iff]; nlinarith
        nlinarith [hw k]
    _ ≤ ∑ k ∈ range (a + 1), binomWeight a θ k * (E * exp (-log 2 * k)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ =>
          mul_nonneg (hw k) (by positivity)
    _ = E * ∑ k ∈ range (a + 1), binomWeight a θ k * exp (-log 2 * k) := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ ≤ E * exp (a * θ * (exp (-log 2) - 1)) :=
        mul_le_mul_of_nonneg_left (sum_binomWeight_mul_exp_le a h0 h1 _) (exp_pos _).le
    _ ≤ E * exp (μ * (exp (-log 2) - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        rw [exp_le_exp]
        have : exp (-log 2) - 1 ≤ 0 := by
          rw [sub_nonpos, exp_le_one_iff]; linarith
        nlinarith

/-- `model lem::tails`, upper tail for binomial weights: for `a θ ≤ μ ≤ t` and `0 < t`,
`∑_{k ≥ t} binomWeight a θ k ≤ (e * μ / t) ^ t`. -/
theorem binomial_upper_tail (a : ℕ) {θ μ t : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hle : a * θ ≤ μ)
    (hμt : μ ≤ t) (ht : 0 < t) :
    ∑ k ∈ (range (a + 1)).filter (fun k : ℕ => t ≤ (k : ℝ)), binomWeight a θ k ≤
      (exp 1 * μ / t) ^ t := by
  have hμ : 0 ≤ μ := le_trans (by positivity) hle
  have hw : ∀ k, 0 ≤ binomWeight a θ k := fun k => binomWeight_nonneg a k h0 h1
  refine Chernoff.le_rpow_of_forall_le hμ hμt ht fun z hz => ?_
  calc ∑ k ∈ (range (a + 1)).filter (fun k : ℕ => t ≤ (k : ℝ)), binomWeight a θ k
      ≤ ∑ k ∈ (range (a + 1)).filter (fun k : ℕ => t ≤ (k : ℝ)),
          binomWeight a θ k * (exp (-z * t) * exp (z * k)) := by
        refine sum_le_sum fun k hk => ?_
        have hk' := (mem_filter.1 hk).2
        have : 1 ≤ exp (-z * t) * exp (z * k) := by
          rw [← exp_add, one_le_exp_iff]; nlinarith
        nlinarith [hw k]
    _ ≤ ∑ k ∈ range (a + 1), binomWeight a θ k * (exp (-z * t) * exp (z * k)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ =>
          mul_nonneg (hw k) (by positivity)
    _ = exp (-z * t) * ∑ k ∈ range (a + 1), binomWeight a θ k * exp (z * k) := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ ≤ exp (-z * t) * exp (a * θ * (exp z - 1)) :=
        mul_le_mul_of_nonneg_left (sum_binomWeight_mul_exp_le a h0 h1 _) (exp_pos _).le
    _ ≤ exp (-z * t) * exp (μ * (exp z - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        rw [exp_le_exp]
        have : 0 ≤ exp z - 1 := by rw [sub_nonneg]; exact one_le_exp hz
        nlinarith
    _ = exp (-z * t + μ * (exp z - 1)) := (exp_add _ _).symm

end GraphLinear.Atom
