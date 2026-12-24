import GraphLinear.Random.Subgraphs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Cast

/-!
# The number of edges of `G(n, p)`

The number of edges `m = |E(G)|` of `G(n, p)` has the binomial law with parameters
`N = n.choose 2` and `p`. Consequently `E[x ^ m] = (p x + 1 - p) ^ N`, in particular
`E[2 ^ m] = (1 + p) ^ N`, and `E[m] = p N`. Markov's inequality for `2 ^ m` gives the tail bound
`P(m ≥ a) ≤ exp (p N - a log 2)`, and from it the explicit bounds used by the top-level
argument (linear `cor::joint`, `cor::sparse` and `thm::uniform`):
* `P(m > n + p n²) ≤ 2 ^ (-n)`;
* `P(m > (C + 1) n) ≤ exp (-n / 2)` when `n p ≤ C`;
* for `p ≤ 1/4`, `P(2 m ≥ N) ≤ exp (-N / 11)`, which is at most `exp (-n² / 44)` for `n ≥ 2`.
-/

namespace GraphLinear.Random

open Finset

variable {n : ℕ} {p : ℝ}

/-- The law of the number of edges is binomial with parameters `n.choose 2` and `p`: the
expectation of a function of the number of edges is the corresponding binomial sum. -/
theorem expect_comp_ncard (h : ℕ → ℝ) :
    expect n p (fun G => h G.edgeSet.ncard) =
      ∑ j ∈ range (n.choose 2 + 1),
        (n.choose 2).choose j * p ^ j * (1 - p) ^ (n.choose 2 - j) * h j := by
  rw [expect_def, ← subgraphs_top]
  simp_rw [weight_eq_weightOn_top]
  have := sum_subgraphs_ncard (⊤ : Graph n)
    (fun j => p ^ j * (1 - p) ^ ((⊤ : Graph n).edgeSet.ncard - j) * h j)
  simp only [weightOn]
  rw [this, ncard_edgeSet_top]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- The number of edges equals `k` with probability `N.choose k * p ^ k * (1 - p) ^ (N - k)`,
where `N = n.choose 2`. -/
theorem prob_ncard_eq (k : ℕ) :
    prob n p {G | G.edgeSet.ncard = k} =
      (n.choose 2).choose k * p ^ k * (1 - p) ^ (n.choose 2 - k) := by
  have hi : ({G | G.edgeSet.ncard = k} : Set (Graph n)).indicator (1 : Graph n → ℝ) =
      fun G => (if G.edgeSet.ncard = k then 1 else 0 : ℝ) := by
    ext G
    by_cases hG : G.edgeSet.ncard = k <;> simp [hG]
  rw [prob_def, hi]
  refine (expect_comp_ncard (fun j => if j = k then (1 : ℝ) else 0)).trans ?_
  by_cases hk : k ≤ n.choose 2
  · rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (fun h => absurd
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h)]
    simp
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hk), Nat.cast_zero, zero_mul, zero_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : j ≠ k := by
      intro h
      rw [Finset.mem_range] at hj
      omega
    simp [this]

/-- The generating function of the number of edges: `E[x ^ m] = (p x + 1 - p) ^ N`. -/
theorem expect_pow_ncard (x : ℝ) :
    expect n p (fun G => x ^ G.edgeSet.ncard) = (p * x + (1 - p)) ^ n.choose 2 := by
  rw [expect_comp_ncard, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

/-- `E[2 ^ m] = (1 + p) ^ N`. -/
theorem expect_two_pow_ncard :
    expect n p (fun G => (2 : ℝ) ^ G.edgeSet.ncard) = (1 + p) ^ n.choose 2 := by
  rw [expect_pow_ncard]
  ring_nf

/-- The number of edges is the number of pairs of `⊤` that are edges. -/
theorem ncard_edgeSet_eq_sum (G : Graph n) :
    (G.edgeSet.ncard : ℝ) =
      ∑ e ∈ (⊤ : Graph n).edgeFinset, ({G | e ∈ G.edgeSet} : Set (Graph n)).indicator 1 G := by
  classical
  have h1 : (⊤ : Graph n).edgeFinset.filter (· ∈ G.edgeSet) = G.edgeFinset := by
    ext e
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, and_iff_right_iff_imp]
    exact fun he => SimpleGraph.edgeSet_subset_edgeSet.mpr le_top he
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← h1, Finset.card_filter,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ G.edgeSet <;> simp [he]

/-- `E[m] = p N`. -/
theorem expect_ncard : expect n p (fun G => (G.edgeSet.ncard : ℝ)) = p * n.choose 2 := by
  simp_rw [ncard_edgeSet_eq_sum]
  rw [expect_sum]
  have : ∀ e ∈ (⊤ : Graph n).edgeFinset,
      expect n p (({G | e ∈ G.edgeSet} : Set (Graph n)).indicator 1) = p := by
    intro e he
    rw [← prob_def, prob_mem_edgeSet]
    rw [SimpleGraph.mem_edgeFinset] at he
    exact SimpleGraph.not_isDiag_of_mem_edgeSet _ he
  have hT := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  rw [Fintype.card_fin] at hT
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm, hT]

/-- The bound `1 / 2 < log 2`. -/
theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

/-- The bound `n.choose 2 ≤ n² / 2`. -/
theorem choose_two_le_sq_div_two : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  rw [Nat.cast_choose_two]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

section Tails

variable (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
include hp0 hp1

/-- The exponential tail of the number of edges: `P(m ≥ a) ≤ exp (p N - a log 2)`. -/
theorem prob_le_ncard_le (a : ℝ) :
    prob n p {G | a ≤ (G.edgeSet.ncard : ℝ)} ≤
      Real.exp (p * n.choose 2 - a * Real.log 2) := by
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have hsub : {G : Graph n | a ≤ (G.edgeSet.ncard : ℝ)} ⊆
      {G | Real.exp (a * Real.log 2) ≤ (2 : ℝ) ^ G.edgeSet.ncard} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [hpow]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hG (Real.log_pos one_lt_two).le)
  refine (prob_mono hp0 hp1 hsub).trans ?_
  refine (prob_le_expect_div hp0 hp1 (fun G => by positivity) (Real.exp_pos _)).trans ?_
  rw [expect_two_pow_ncard, Real.exp_sub]
  refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp p]) _

/-- `P(m > n + p n²) ≤ 2 ^ (-n)` (linear `cor::joint`). -/
theorem prob_ncard_gt_le :
    prob n p {G | (n : ℝ) + p * n ^ 2 < G.edgeSet.ncard} ≤ ((2 : ℝ) ^ n)⁻¹ := by
  have hsub : {G : Graph n | (n : ℝ) + p * n ^ 2 < G.edgeSet.ncard} ⊆
      {G | (n : ℝ) + p * n ^ 2 ≤ G.edgeSet.ncard} := fun G hG => by
    simp only [Set.mem_ofPred_eq] at hG ⊢
    exact hG.le
  refine (prob_mono hp0 hp1 hsub).trans ((prob_le_ncard_le hp0 hp1 _).trans ?_)
  have hN := choose_two_le_sq_div_two (n := n)
  have hl := half_lt_log_two
  have h2 : ((2 : ℝ) ^ n)⁻¹ = Real.exp (-(n * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos]
  rw [h2, Real.exp_le_exp]
  have hpn : 0 ≤ p * (n : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hN hp0]

/-- `P(m > (C + 1) n) ≤ exp (-n / 2)` when `n p ≤ C` (linear `cor::sparse`). -/
theorem prob_ncard_gt_sparse {C : ℝ} (hC : 0 ≤ C) (hpC : n * p ≤ C) :
    prob n p {G | (C + 1) * n < G.edgeSet.ncard} ≤ Real.exp (-(n : ℝ) / 2) := by
  have hsub : {G : Graph n | (C + 1) * n < G.edgeSet.ncard} ⊆
      {G | (C + 1) * n ≤ G.edgeSet.ncard} := fun G hG => by
    simp only [Set.mem_ofPred_eq] at hG ⊢
    exact hG.le
  refine (prob_mono hp0 hp1 hsub).trans ((prob_le_ncard_le hp0 hp1 _).trans ?_)
  rw [Real.exp_le_exp]
  have hN := choose_two_le_sq_div_two (n := n)
  have hl := half_lt_log_two
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : p * (n.choose 2 : ℝ) ≤ C * n / 2 := by
    calc p * (n.choose 2 : ℝ) ≤ p * ((n : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left hN hp0
      _ = (n * p) * n / 2 := by ring
      _ ≤ C * n / 2 := by gcongr
  nlinarith [mul_nonneg (add_nonneg hC zero_le_one) hn]

end Tails

/-- Orientation: for `p ≤ 1/4`, the probability that at least half of the `N` pairs are edges is
at most `exp (-N / 11)`. -/
theorem prob_half_le_ncard (hp0 : 0 ≤ p) (hp : p ≤ 1 / 4) :
    prob n p {G | n.choose 2 ≤ 2 * G.edgeSet.ncard} ≤ Real.exp (-(n.choose 2 : ℝ) / 11) := by
  have hp1 : p ≤ 1 := by linarith
  have hsub : {G : Graph n | n.choose 2 ≤ 2 * G.edgeSet.ncard} ⊆
      {G | (n.choose 2 : ℝ) / 2 ≤ G.edgeSet.ncard} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    have : ((n.choose 2 : ℕ) : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) := by exact_mod_cast hG
    linarith
  refine (prob_mono hp0 hp1 hsub).trans ((prob_le_ncard_le hp0 hp1 _).trans ?_)
  rw [Real.exp_le_exp]
  have hl := Real.log_two_gt_d9
  have hN : (0 : ℝ) ≤ n.choose 2 := Nat.cast_nonneg _
  norm_num at hl
  nlinarith [mul_le_mul_of_nonneg_right hp hN]

/-- Orientation in terms of `n`: for `p ≤ 1/4` and `n ≥ 2`, the probability that at least half
of the pairs are edges is at most `exp (-n² / 44)`. -/
theorem prob_half_le_ncard_sq (hn : 2 ≤ n) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 4) :
    prob n p {G | n.choose 2 ≤ 2 * G.edgeSet.ncard} ≤ Real.exp (-(n : ℝ) ^ 2 / 44) := by
  refine (prob_half_le_ncard hp0 hp).trans (Real.exp_le_exp.mpr ?_)
  rw [Nat.cast_choose_two]
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

end GraphLinear.Random
