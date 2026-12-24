import GraphLinear.Random.Edges

/-!
# The number of edges of `G(n, p)` inside a block

For a block of pairs `K` with `k` pairs, the number of edges `|E(G ⊓ K)|` of the restriction of
`G(n, p)` to `K` has the binomial law with parameters `k` and `p`, and
`E[x ^ |E(G ⊓ K)|] = (p x + 1 - p) ^ k`. This file proves the tail bounds used for degrees and for
edges inside vertex sets:
* first moment over `t`-sets: `P(|E(G ⊓ K)| ≥ t) ≤ k.choose t * p ^ t ≤ (e k p / t) ^ t`; if the
  restriction has at least `t` edges then `G` contains one of the `k.choose t` subgraphs of `K`
  with `t` edges, so no moment generating function is needed;
* the exponential upper tail `P(|E(G ⊓ K)| ≥ a) ≤ exp (p k - a log 2)`;
* the exponential lower tail `P(|E(G ⊓ K)| ≤ a) ≤ exp (a log 2 - p k / 2)`, and for the whole
  graph `P(m ≤ p N / 2) ≤ exp (-p N / 7)`.
-/

namespace GraphLinear.Random

open Finset

variable {n : ℕ} {p : ℝ}

/-- The law of the number of edges of the restriction `G ⊓ K` is binomial with parameters
`k = |E(K)|` and `p`. -/
theorem expect_comp_ncard_inf (K : Graph n) (h : ℕ → ℝ) :
    expect n p (fun G => h (G ⊓ K).edgeSet.ncard) =
      ∑ j ∈ range (K.edgeSet.ncard + 1),
        K.edgeSet.ncard.choose j * p ^ j * (1 - p) ^ (K.edgeSet.ncard - j) * h j := by
  rw [expect_comp_inf K (fun A => h A.edgeSet.ncard)]
  have := sum_subgraphs_ncard K (fun j => p ^ j * (1 - p) ^ (K.edgeSet.ncard - j) * h j)
  simp only [weightOn] at this ⊢
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- A graph with at least `t` edges has a subgraph with exactly `t` edges. -/
theorem exists_le_ncard_eq {B : Graph n} {t : ℕ} (h : t ≤ B.edgeSet.ncard) :
    ∃ A ≤ B, A.edgeSet.ncard = t := by
  obtain ⟨s, hs, hst⟩ := Set.exists_subset_card_eq h
  refine ⟨SimpleGraph.fromEdgeSet s, ?_, ?_⟩
  · rw [SimpleGraph.fromEdgeSet_le]
    exact Set.sdiff_subset.trans hs
  · rw [SimpleGraph.edgeSet_fromEdgeSet, ← hst]
    congr 1
    ext e
    refine ⟨fun he => he.1, fun he => ⟨he, fun hd => ?_⟩⟩
    exact B.edgeSet_subset_compl_diagSet (hs he) hd

/-- First-moment bound for the edges inside a block: the restriction of `G(n, p)` to a block
with `k` pairs has at least `t` edges with probability at most `k.choose t * p ^ t`. -/
theorem prob_le_ncard_inf (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : Graph n) (t : ℕ) :
    prob n p {G | t ≤ (G ⊓ K).edgeSet.ncard} ≤ K.edgeSet.ncard.choose t * p ^ t := by
  classical
  set T := (subgraphs K).filter (fun A => A.edgeSet.ncard = t)
  have hsub : {G : Graph n | t ≤ (G ⊓ K).edgeSet.ncard} ⊆ ⋃ A ∈ T, {G | A ≤ G} := by
    intro G hG
    obtain ⟨A, hA, hAt⟩ := exists_le_ncard_eq hG
    simp only [Set.mem_iUnion]
    exact ⟨A, Finset.mem_filter.mpr ⟨mem_subgraphs.mpr (hA.trans inf_le_right), hAt⟩,
      hA.trans inf_le_left⟩
  refine (prob_mono hp0 hp1 hsub).trans ((prob_biUnion_le hp0 hp1 _ _).trans ?_)
  have hT : #T = K.edgeSet.ncard.choose t := by
    rw [Finset.card_filter, sum_subgraphs_ncard K (fun j => if j = t then (1 : ℕ) else 0),
      Finset.sum_eq_single t]
    · simp
    · intro j _ hj
      simp [hj]
    · intro ht
      rw [Finset.mem_range, not_lt] at ht
      simp [Nat.choose_eq_zero_of_lt (by omega : K.edgeSet.ncard < t)]
  rw [Finset.sum_congr rfl fun A hA => by rw [prob_le, (Finset.mem_filter.mp hA).2],
    Finset.sum_const, nsmul_eq_mul, hT]

/-- The bound `k.choose t * x ^ t ≤ (e k x / t) ^ t` for `x ≥ 0`. -/
theorem cast_choose_mul_pow_le (k t : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (k.choose t : ℝ) * x ^ t ≤ (Real.exp 1 * k * x / t) ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have h1 : (k.choose t : ℝ) ≤ (k : ℝ) ^ t / t.factorial := Nat.choose_le_pow_div t k
  have h2 : (t : ℝ) ^ t / t.factorial ≤ Real.exp t := Real.pow_div_factorial_le_exp _ htR.le t
  have hf : (0 : ℝ) < t.factorial := by exact_mod_cast t.factorial_pos
  have h3 : (t : ℝ) ^ t ≤ Real.exp 1 ^ t * t.factorial := by
    rw [← Real.exp_nat_mul, mul_one]
    rwa [div_le_iff₀ hf] at h2
  calc (k.choose t : ℝ) * x ^ t ≤ (k : ℝ) ^ t / t.factorial * x ^ t :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hx t)
    _ = (k * x) ^ t / t.factorial := by rw [mul_pow]; ring
    _ ≤ (k * x) ^ t * Real.exp 1 ^ t / t ^ t := by
        rw [div_le_div_iff₀ hf (pow_pos htR t), mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 (pow_nonneg (by positivity) t)
    _ = (Real.exp 1 * k * x / t) ^ t := by
        rw [div_pow, mul_pow, mul_pow]
        ring

/-- The generating function of the number of edges inside a block:
`E[x ^ |E(G ⊓ K)|] = (p x + 1 - p) ^ k`. -/
theorem expect_pow_ncard_inf (K : Graph n) (x : ℝ) :
    expect n p (fun G => x ^ (G ⊓ K).edgeSet.ncard) = (p * x + (1 - p)) ^ K.edgeSet.ncard := by
  rw [expect_comp_ncard_inf, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

section Tails

variable (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
include hp0 hp1

/-- The exponential upper tail of the number of edges inside a block:
`P(|E(G ⊓ K)| ≥ a) ≤ exp (p k - a log 2)`. -/
theorem prob_le_ncard_inf_exp (K : Graph n) (a : ℝ) :
    prob n p {G | a ≤ ((G ⊓ K).edgeSet.ncard : ℝ)} ≤
      Real.exp (p * K.edgeSet.ncard - a * Real.log 2) := by
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have hsub : {G : Graph n | a ≤ ((G ⊓ K).edgeSet.ncard : ℝ)} ⊆
      {G | Real.exp (a * Real.log 2) ≤ (2 : ℝ) ^ (G ⊓ K).edgeSet.ncard} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [hpow]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hG (Real.log_pos one_lt_two).le)
  refine (prob_mono hp0 hp1 hsub).trans ?_
  refine (prob_le_expect_div hp0 hp1 (fun G => by positivity) (Real.exp_pos _)).trans ?_
  rw [expect_pow_ncard_inf, Real.exp_sub]
  refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [mul_comm p (K.edgeSet.ncard : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp p]) _

/-- The exponential lower tail of the number of edges inside a block:
`P(|E(G ⊓ K)| ≤ a) ≤ exp (a log 2 - p k / 2)`. -/
theorem prob_ncard_inf_le_exp (K : Graph n) (a : ℝ) :
    prob n p {G | ((G ⊓ K).edgeSet.ncard : ℝ) ≤ a} ≤
      Real.exp (a * Real.log 2 - p * K.edgeSet.ncard / 2) := by
  have hpow : ∀ k : ℕ, (1 / 2 : ℝ) ^ k = Real.exp (-(k * Real.log 2)) := fun k => by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
  have hsub : {G : Graph n | ((G ⊓ K).edgeSet.ncard : ℝ) ≤ a} ⊆
      {G | Real.exp (-(a * Real.log 2)) ≤ (1 / 2 : ℝ) ^ (G ⊓ K).edgeSet.ncard} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [hpow]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact mul_le_mul_of_nonneg_right hG (Real.log_pos one_lt_two).le
  refine (prob_mono hp0 hp1 hsub).trans ?_
  refine (prob_le_expect_div hp0 hp1 (fun G => by positivity) (Real.exp_pos _)).trans ?_
  rw [expect_pow_ncard_inf, div_eq_mul_inv, ← Real.exp_neg, neg_neg,
    show a * Real.log 2 - p * K.edgeSet.ncard / 2 = (K.edgeSet.ncard : ℝ) * (-(p / 2)) +
      a * Real.log 2 by ring, Real.exp_add, Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(p / 2))]) _

/-- The lower tail of the number of edges: `P(m ≤ p N / 2) ≤ exp (-p N / 7)`. -/
theorem prob_ncard_le_half_mean :
    prob n p {G | (G.edgeSet.ncard : ℝ) ≤ p * n.choose 2 / 2} ≤
      Real.exp (-(p * n.choose 2) / 7) := by
  have h := prob_ncard_inf_le_exp hp0 hp1 (⊤ : Graph n) (p * n.choose 2 / 2)
  simp only [inf_top_eq, ncard_edgeSet_top] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hl := Real.log_two_lt_d9
  have hN : 0 ≤ p * (n.choose 2 : ℝ) := mul_nonneg hp0 (Nat.cast_nonneg _)
  norm_num at hl
  nlinarith

end Tails

end GraphLinear.Random
