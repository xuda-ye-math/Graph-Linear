import GraphLinear.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The binomial random graph as a finite weighted sum

In `G(n, p)` each of the `N = n.choose 2` pairs of distinct vertices of `[n]` is an edge
independently with probability `p` (model `def::laws`). A graph `G` with `m` edges then has
probability `p ^ m * (1 - p) ^ (N - m)`. This file defines this weight, the probability of a set
of graphs and the expectation of a real function of the graph as finite sums over the finite type
`Graph n`, and proves the elementary rules: total mass one, linearity, monotonicity, the union
bound over a `Finset` and Markov's inequality.

The parameter `p` is a real number. The algebraic identities hold for every real `p`; the order
statements assume `0 ≤ p ≤ 1`. The bridge to Mathlib's measure `SimpleGraph.binomialRandom` is in
`GraphLinear.Random.Bridge`.
-/

namespace GraphLinear.Random

open Finset

variable {n : ℕ}

/-- The number of edges of a graph is at most the number `n.choose 2` of pairs. -/
theorem ncard_edgeSet_le (G : Graph n) : G.edgeSet.ncard ≤ n.choose 2 := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  simpa using G.card_edgeFinset_le_card_choose_two

/-- A sum over all graphs on `[n]` of a function of the number of edges equals the sum over all
sets of pairs of distinct vertices. -/
theorem sum_ncard_edgeSet {M : Type*} [AddCommMonoid M] (h : ℕ → M) :
    ∑ G : Graph n, h G.edgeSet.ncard =
      ∑ s ∈ (⊤ : Graph n).edgeFinset.powerset, h #s := by
  classical
  refine Finset.sum_nbij' (fun G => G.edgeFinset) (fun s => SimpleGraph.fromEdgeSet ↑s)
    ?_ ?_ ?_ ?_ ?_
  · intro G _
    simpa using SimpleGraph.edgeFinset_mono (le_top : G ≤ ⊤)
  · intro s _
    simp
  · intro G _
    simp
  · intro s hs
    rw [Finset.mem_powerset] at hs
    rw [← Finset.coe_inj, SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    constructor
    · exact fun he => he.1
    · intro he
      refine ⟨he, fun hd => ?_⟩
      have := hs he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_top] at this
      exact this hd
  · intro G _
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- The weight of a graph `G` on `[n]` in `G(n, p)`: `p ^ m * (1 - p) ^ (N - m)`, where `m` is
the number of edges of `G` and `N = n.choose 2`. -/
noncomputable def weight (n : ℕ) (p : ℝ) (G : Graph n) : ℝ :=
  p ^ G.edgeSet.ncard * (1 - p) ^ (n.choose 2 - G.edgeSet.ncard)

/-- The expectation of a real function of the graph under `G(n, p)`. -/
noncomputable def expect (n : ℕ) (p : ℝ) (f : Graph n → ℝ) : ℝ :=
  ∑ G, weight n p G * f G

/-- The probability of a set of graphs under `G(n, p)`. -/
noncomputable def prob (n : ℕ) (p : ℝ) (S : Set (Graph n)) : ℝ :=
  expect n p (S.indicator 1)

variable {p : ℝ}

/-- For `0 ≤ p ≤ 1` the weights are nonnegative. -/
theorem weight_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : Graph n) : 0 ≤ weight n p G :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- The weights of `G(n, p)` sum to one, for every real `p`. -/
theorem sum_weight (n : ℕ) (p : ℝ) : ∑ G : Graph n, weight n p G = 1 := by
  classical
  have h := sum_ncard_edgeSet (n := n) (fun k => p ^ k * (1 - p) ^ (n.choose 2 - k))
  simp only [weight]
  rw [h]
  have hT : #(⊤ : Graph n).edgeFinset = n.choose 2 := by
    simpa using (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))
  rw [← hT, Finset.sum_pow_mul_eq_add_pow]
  simp

/-- The expectation is the weighted sum of the values. -/
theorem expect_def (f : Graph n → ℝ) : expect n p f = ∑ G, weight n p G * f G := rfl

/-- The probability of a set is the expectation of its indicator. -/
theorem prob_def (S : Set (Graph n)) : prob n p S = expect n p (S.indicator 1) := rfl

/-- The probability of a set is the sum of the weights of its elements. -/
theorem prob_eq_sum (S : Set (Graph n)) [DecidablePred (· ∈ S)] :
    prob n p S = ∑ G ∈ univ.filter (· ∈ S), weight n p G := by
  rw [prob_def, expect_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases hG : G ∈ S <;> simp [hG]

/-! ### Expectation -/

/-- The expectation of a constant is the constant. -/
@[simp] theorem expect_const (c : ℝ) : expect n p (fun _ => c) = c := by
  rw [expect_def, ← Finset.sum_mul, sum_weight, one_mul]

/-- The expectation of zero is zero. -/
@[simp] theorem expect_zero : expect n p (0 : Graph n → ℝ) = 0 := by
  simp [expect_def]

/-- The expectation is additive. -/
theorem expect_add (f g : Graph n → ℝ) :
    expect n p (f + g) = expect n p f + expect n p g := by
  simp only [expect_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The expectation commutes with subtraction. -/
theorem expect_sub (f g : Graph n → ℝ) :
    expect n p (f - g) = expect n p f - expect n p g := by
  simp only [expect_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- A constant factor on the left comes out of the expectation. -/
theorem expect_const_mul (c : ℝ) (f : Graph n → ℝ) :
    expect n p (fun G => c * f G) = c * expect n p f := by
  simp only [expect_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun G _ => by ring

/-- A constant factor on the right comes out of the expectation. -/
theorem expect_mul_const (c : ℝ) (f : Graph n → ℝ) :
    expect n p (fun G => f G * c) = expect n p f * c := by
  simp only [expect_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun G _ => by ring

/-- The expectation of a finite sum is the sum of the expectations. -/
theorem expect_sum {ι : Type*} (s : Finset ι) (f : ι → Graph n → ℝ) :
    expect n p (fun G => ∑ i ∈ s, f i G) = ∑ i ∈ s, expect n p (f i) := by
  simp only [expect_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Functions with the same values have the same expectation. -/
theorem expect_congr {f g : Graph n → ℝ} (h : ∀ G, f G = g G) :
    expect n p f = expect n p g := by
  simp only [expect_def, h]

section Order

variable (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
include hp0 hp1

/-- For `0 ≤ p ≤ 1` the expectation is monotone. -/
theorem expect_mono {f g : Graph n → ℝ} (h : ∀ G, f G ≤ g G) :
    expect n p f ≤ expect n p g :=
  Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (h G) (weight_nonneg hp0 hp1 G)

/-- For `0 ≤ p ≤ 1` a nonnegative function has nonnegative expectation. -/
theorem expect_nonneg {f : Graph n → ℝ} (h : ∀ G, 0 ≤ f G) : 0 ≤ expect n p f := by
  simpa using expect_mono hp0 hp1 (f := fun _ => 0) h

/-- For `0 ≤ p ≤ 1` a function bounded above by `c` has expectation at most `c`. -/
theorem expect_le_of_le {f : Graph n → ℝ} {c : ℝ} (h : ∀ G, f G ≤ c) : expect n p f ≤ c := by
  simpa using expect_mono hp0 hp1 (g := fun _ => c) h

/-- For `0 ≤ p ≤ 1` a function bounded below by `c` has expectation at least `c`. -/
theorem le_expect_of_le {f : Graph n → ℝ} {c : ℝ} (h : ∀ G, c ≤ f G) : c ≤ expect n p f := by
  simpa using expect_mono hp0 hp1 (f := fun _ => c) h

end Order

/-! ### Probability -/

/-- The set of all graphs has probability one. -/
@[simp] theorem prob_univ : prob n p Set.univ = 1 := by
  rw [prob_def, ← expect_const (n := n) (p := p) 1]
  exact expect_congr fun G => by simp

/-- The empty set has probability zero. -/
@[simp] theorem prob_empty : prob n p ∅ = 0 := by
  simp [prob_def]

/-- A single graph has probability equal to its weight. -/
theorem prob_singleton (G : Graph n) : prob n p {G} = weight n p G := by
  rw [prob_def, expect_def, Finset.sum_eq_single G (fun H _ hH => by simp [hH]) (by simp)]
  simp

/-- The complement of a set has probability one minus its probability. -/
theorem prob_compl (S : Set (Graph n)) : prob n p Sᶜ = 1 - prob n p S := by
  rw [← prob_univ (n := n) (p := p), prob_def, prob_def, prob_def, ← expect_sub]
  refine expect_congr fun G => ?_
  by_cases hG : G ∈ S <;> simp [hG]

/-- The probability of the union of two disjoint sets is the sum of their probabilities. -/
theorem prob_union {S T : Set (Graph n)} (h : Disjoint S T) :
    prob n p (S ∪ T) = prob n p S + prob n p T := by
  rw [prob_def, prob_def, prob_def, ← expect_add]
  refine expect_congr fun G => ?_
  by_cases hS : G ∈ S <;> by_cases hT : G ∈ T
  · exact absurd hT (Set.disjoint_left.mp h hS)
  all_goals simp [hS, hT]

section Order

variable (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
include hp0 hp1

/-- For `0 ≤ p ≤ 1` probabilities are nonnegative. -/
theorem prob_nonneg (S : Set (Graph n)) : 0 ≤ prob n p S :=
  expect_nonneg hp0 hp1 fun G => by by_cases hG : G ∈ S <;> simp [hG]

/-- For `0 ≤ p ≤ 1` the probability is monotone. -/
theorem prob_mono {S T : Set (Graph n)} (h : S ⊆ T) : prob n p S ≤ prob n p T :=
  expect_mono hp0 hp1 fun G => by
    by_cases hS : G ∈ S
    · simp [hS, h hS]
    · by_cases hT : G ∈ T <;> simp [hS, hT]

/-- For `0 ≤ p ≤ 1` probabilities are at most one. -/
theorem prob_le_one (S : Set (Graph n)) : prob n p S ≤ 1 := by
  simpa using prob_mono hp0 hp1 (Set.subset_univ S)

/-- The union bound for two sets. -/
theorem prob_union_le (S T : Set (Graph n)) : prob n p (S ∪ T) ≤ prob n p S + prob n p T := by
  rw [prob_def, prob_def, prob_def, ← expect_add]
  refine expect_mono hp0 hp1 fun G => ?_
  by_cases hS : G ∈ S <;> by_cases hT : G ∈ T <;> simp [hS, hT]

/-- The union bound over a `Finset` of indices. -/
theorem prob_biUnion_le {ι : Type*} (s : Finset ι) (S : ι → Set (Graph n)) :
    prob n p (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, prob n p (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (prob_union_le hp0 hp1 _ _).trans (by linarith)

/-- The union bound over all elements of a finite type of indices. -/
theorem prob_iUnion_le {ι : Type*} [Fintype ι] (S : ι → Set (Graph n)) :
    prob n p (⋃ i, S i) ≤ ∑ i, prob n p (S i) := by
  simpa using prob_biUnion_le hp0 hp1 univ S

/-- Markov's inequality: for a nonnegative function `f` and `a > 0`,
`P(f ≥ a) ≤ E[f] / a`. -/
theorem prob_le_expect_div {f : Graph n → ℝ} (hf : ∀ G, 0 ≤ f G) {a : ℝ} (ha : 0 < a) :
    prob n p {G | a ≤ f G} ≤ expect n p f / a := by
  rw [le_div_iff₀ ha, prob_def, ← expect_mul_const]
  refine expect_mono hp0 hp1 fun G => ?_
  by_cases hG : a ≤ f G
  · simp [hG]
  · simp [hG, hf G]

end Order

end GraphLinear.Random
