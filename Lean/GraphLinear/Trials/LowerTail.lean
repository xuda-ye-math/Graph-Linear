import GraphLinear.Trials.Counts
import GraphLinear.Trials.Product

/-!
# The exponential moment of a count of independent events and the lower tail

`model lem::tails`, first bound, as finite sums for independent trials with individual rates.
For events `A k`, `k ∈ K`, that depend on pairwise disjoint sets of trials, the number `X` of
the events that occur has `E e^(z X) ≤ exp (μ (e^z - 1))`, `μ = ∑ Pr(A k)`
(`expect_exp_occur_le`, from the product formula), and `Pr(X ≤ μ / 2) ≤ exp (-μ / 8)` for
every `0 ≤ μ ≤ ∑ Pr(A k)` (`lower_tail_events`, with `z = -ln 2`, since
`(1 - ln 2) / 2 > 1 / 8`). For the trials themselves this is `lower_tail`.
-/

namespace GraphLinear

open Finset

namespace Trials

open Random Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `model lem::tails`, step (a): the exponential moment of the number of independent events
that occur is at most `exp (μ (e^z - 1))`, `μ` the sum of their probabilities. -/
theorem expect_exp_occur_le {κ : Type*} {θ : ι → ℝ} (hθ : IsRates θ) (K : Finset κ)
    (B : κ → Set ι) (hB : (K : Set κ).PairwiseDisjoint B) (A : κ → Set (ι → Bool))
    (hA : ∀ k ∈ K, DetBy (B k) (· ∈ A k)) (z : ℝ) :
    expect θ (fun x => exp (z * occur K A x)) ≤ exp ((∑ k ∈ K, prob θ (A k)) * (exp z - 1)) := by
  classical
  have e1 : ∀ x, exp (z * occur K A x) = ∏ k ∈ K, (1 + (exp z - 1) * (A k).indicator 1 x) := by
    intro x
    have h1 : ∀ k, (1 + (exp z - 1) * (A k).indicator (1 : (ι → Bool) → ℝ) x) =
        if x ∈ A k then exp z else 1 := by
      intro k
      by_cases hx : x ∈ A k
      · rw [Set.indicator_of_mem hx, ite_eq_left hx]
        simp
      · rw [Set.indicator_of_notMem hx, ite_eq_right hx]
        simp
    simp_rw [h1]
    rw [prod_ite, prod_const, prod_const_one, mul_one, ← exp_nat_mul, occur]
    congr 1
    rw [mul_comm]
  have hdet : ∀ k ∈ K, DetBy (B k) (fun x => 1 + (exp z - 1) * (A k).indicator 1 x) := by
    intro k hk x y hxy
    show 1 + (exp z - 1) * (A k).indicator 1 x = 1 + (exp z - 1) * (A k).indicator 1 y
    have hm : (x ∈ A k) = (y ∈ A k) := hA k hk x y hxy
    by_cases hx : x ∈ A k
    · have hy : y ∈ A k := hm ▸ hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
      rfl
    · have hy : y ∉ A k := fun hy => hx (hm ▸ hy)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
  have e2 : ∀ k, expect θ (fun x => 1 + (exp z - 1) * (A k).indicator 1 x) =
      1 + prob θ (A k) * (exp z - 1) := by
    intro k
    unfold expect wexpect prob wprob
    simp_rw [mul_add, sum_add_distrib, mul_one, sum_weight, mul_left_comm _ (exp z - 1),
      ← mul_sum]
    ring
  simp_rw [e1]
  rw [expect_prod_of_disjoint θ K B hB _ hdet, sum_mul, exp_sum]
  simp_rw [e2]
  refine prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
  · have h0 := prob_nonneg hθ (A k)
    have h1 := prob_le_one hθ (A k)
    nlinarith [exp_pos z]
  · linarith [add_one_le_exp (prob θ (A k) * (exp z - 1))]

/-- `model lem::tails`, lower tail, step (b): for events depending on pairwise disjoint sets
of trials and `0 ≤ μ ≤ ∑ Pr(A k)`: `Pr(#occurring ≤ μ / 2) ≤ exp (-μ / 8)`. -/
theorem lower_tail_events {κ : Type*} {θ : ι → ℝ} (hθ : IsRates θ) (K : Finset κ)
    (B : κ → Set ι) (hB : (K : Set κ).PairwiseDisjoint B) (A : κ → Set (ι → Bool))
    (hA : ∀ k ∈ K, DetBy (B k) (· ∈ A k)) {μ : ℝ} (hμ : 0 ≤ μ)
    (hμle : μ ≤ ∑ k ∈ K, prob θ (A k)) :
    prob θ {x | (occur K A x : ℝ) ≤ μ / 2} ≤ exp (-μ / 8) := by
  have hl0 : 0 < log 2 := log_pos one_lt_two
  have hl1 : log 2 ≤ 3 / 4 := by
    have := log_two_lt_d9
    linarith
  have hsub : {x | (occur K A x : ℝ) ≤ μ / 2} ⊆
      {x | -log 2 * (μ / 2) ≤ -log 2 * occur K A x} := by
    intro x hx
    have hx' : (occur K A x : ℝ) ≤ μ / 2 := hx
    show -log 2 * (μ / 2) ≤ -log 2 * occur K A x
    nlinarith
  refine (prob_mono hθ hsub).trans ?_
  refine (wprob_le_exp_mul_wexpect_exp (weight_nonneg hθ)
    (fun x => -log 2 * occur K A x) (-log 2 * (μ / 2))).trans ?_
  have hm := expect_exp_occur_le hθ K B hB A hA (-log 2)
  rw [exp_neg (log 2), exp_log two_pos] at hm
  refine (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  nlinarith

/-- `model lem::tails`, lower tail for the trials themselves. -/
theorem lower_tail {θ : ι → ℝ} (hθ : IsRates θ) (s : Finset ι) {μ : ℝ} (hμ : 0 ≤ μ)
    (hμle : μ ≤ ∑ i ∈ s, θ i) : prob θ {x | (count s x : ℝ) ≤ μ / 2} ≤ exp (-μ / 8) := by
  have hsum : ∑ i ∈ s, prob θ {x | x i = true} = ∑ i ∈ s, θ i :=
    Finset.sum_congr rfl fun i _ => prob_coord θ i
  have h := lower_tail_events hθ s (fun i => ({i} : Set ι))
    (fun i _ j _ hij => Set.disjoint_singleton.2 hij) (fun i => {x | x i = true})
    (coord_detBy s) hμ (hμle.trans_eq hsum.symm)
  simp only [occur_coord] at h
  exact h

end Trials

end GraphLinear
