import GraphLinear.Random.Edges

/-!
# The complement of `G(n, p)`

The complement `Gᶜ` of a graph on `[n]` has `N - m` edges, where `N = n.choose 2` and `m` is the
number of edges of `G`. The weights satisfy `w_{1-p}(Gᶜ) = w_p(G)`, so the complement of `G(n, p)`
has the law `G(n, 1 - p)`: `E_{1-p}[f] = E_p[f ∘ compl]`. As a consequence the orientation bound
of `Edges` transfers to `p ≥ 3/4`: the probability that at most half of the pairs are edges is
at most `exp (-N / 11)`.
-/

namespace GraphLinear.Random

open Finset

variable {n : ℕ} {p : ℝ}

/-- A graph and its complement have `n.choose 2` edges together. -/
theorem ncard_edgeSet_add_compl (G : Graph n) :
    G.edgeSet.ncard + Gᶜ.edgeSet.ncard = n.choose 2 := by
  rw [← ncard_edgeSet_sup disjoint_compl_right, sup_compl_eq_top, ncard_edgeSet_top]

/-- The complement of a graph with `m` edges has `N - m` edges. -/
theorem ncard_edgeSet_compl (G : Graph n) :
    Gᶜ.edgeSet.ncard = n.choose 2 - G.edgeSet.ncard := by
  have := ncard_edgeSet_add_compl G
  omega

/-- The weight of the complement under `1 - p` is the weight under `p`. -/
theorem weight_compl (p : ℝ) (G : Graph n) : weight n (1 - p) Gᶜ = weight n p G := by
  have h := ncard_edgeSet_add_compl G
  rw [weight, weight, ncard_edgeSet_compl, sub_sub_cancel,
    show n.choose 2 - (n.choose 2 - G.edgeSet.ncard) = G.edgeSet.ncard by omega]
  ring

/-- The complement of `G(n, p)` has the law `G(n, 1 - p)`: `E_{1-p}[f] = E_p[f ∘ compl]`. -/
theorem expect_one_sub (p : ℝ) (f : Graph n → ℝ) :
    expect n (1 - p) f = expect n p (fun G => f Gᶜ) := by
  rw [expect_def, expect_def]
  refine (Fintype.sum_bijective compl compl_involutive.bijective _ _ fun G => ?_).symm
  rw [weight_compl]

/-- `P_{1-p}(S) = P_p(Gᶜ ∈ S)`. -/
theorem prob_one_sub (p : ℝ) (S : Set (Graph n)) :
    prob n (1 - p) S = prob n p {G | Gᶜ ∈ S} := by
  rw [prob_def, prob_def, expect_one_sub]
  refine expect_congr fun G => ?_
  by_cases hG : Gᶜ ∈ S <;> simp [hG]

/-- `P_p(S) = P_{1-p}(Gᶜ ∈ S)`. -/
theorem prob_eq_prob_one_sub_compl (p : ℝ) (S : Set (Graph n)) :
    prob n p S = prob n (1 - p) {G | Gᶜ ∈ S} := by
  conv_lhs => rw [show p = 1 - (1 - p) by ring]
  exact prob_one_sub (1 - p) S

/-- At most half of the pairs are edges of `Gᶜ` iff at least half of the pairs are edges
of `G`. -/
theorem compl_mem_ncard_le_half :
    {G : Graph n | Gᶜ ∈ {G : Graph n | 2 * G.edgeSet.ncard ≤ n.choose 2}} =
      {G | n.choose 2 ≤ 2 * G.edgeSet.ncard} := by
  ext G
  simp only [Set.mem_ofPred_eq, ncard_edgeSet_compl]
  have := ncard_edgeSet_le G
  omega

/-- Orientation for dense graphs: for `p ≥ 3/4`, the probability that at most half of the `N`
pairs are edges is at most `exp (-N / 11)`. -/
theorem prob_ncard_le_half (hp : 3 / 4 ≤ p) (hp1 : p ≤ 1) :
    prob n p {G | 2 * G.edgeSet.ncard ≤ n.choose 2} ≤ Real.exp (-(n.choose 2 : ℝ) / 11) := by
  rw [prob_eq_prob_one_sub_compl, compl_mem_ncard_le_half]
  exact prob_half_le_ncard (by linarith) (by linarith)

/-- Orientation for dense graphs in terms of `n`: for `p ≥ 3/4` and `n ≥ 2`, the probability that
at most half of the pairs are edges is at most `exp (-n² / 44)`. -/
theorem prob_ncard_le_half_sq (hn : 2 ≤ n) (hp : 3 / 4 ≤ p) (hp1 : p ≤ 1) :
    prob n p {G | 2 * G.edgeSet.ncard ≤ n.choose 2} ≤ Real.exp (-(n : ℝ) ^ 2 / 44) := by
  rw [prob_eq_prob_one_sub_compl, compl_mem_ncard_le_half]
  exact prob_half_le_ncard_sq hn (by linarith) (by linarith)

end GraphLinear.Random
