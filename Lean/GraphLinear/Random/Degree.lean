import GraphLinear.Random.BlockCount

/-!
# Degrees in `G(n, p)`

The edges at a vertex `v` are the edges of `G ⊓ starGraph v`, where `starGraph v` is the graph of
the `n - 1` pairs containing `v`. Hence the degree of `v` in `G(n, p)` has the binomial law with
parameters `n - 1` and `p`.

The tail bounds of `BlockCount` give `P(deg v ≥ t) ≤ (e (n - 1) p / t) ^ t`, the maximum degree
is at least `t` with probability at most `n (e (n - 1) p / t) ^ t`, and
`P(deg v ≤ a) ≤ exp (a log 2 - (n - 1) p / 2)`.
-/

namespace GraphLinear.Random

open Finset

variable {n : ℕ} {p : ℝ}

/-! ### The star of a vertex -/

/-- The graph of the pairs containing the vertex `v`. -/
def starGraph (v : Fin n) : Graph n := SimpleGraph.fromEdgeSet {e | v ∈ e}

/-- The edges of `G ⊓ starGraph v` are the edges of `G` at `v`. -/
theorem edgeSet_inf_starGraph (G : Graph n) (v : Fin n) :
    (G ⊓ starGraph v).edgeSet = G.incidenceSet v := by
  ext e
  simp only [SimpleGraph.edgeSet_inf, starGraph, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, SimpleGraph.incidenceSet]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun hd => ?_⟩⟩
  exact G.edgeSet_subset_compl_diagSet h.1 hd

/-- The degree of `v` is the number of edges of `G ⊓ starGraph v`. -/
theorem ncard_neighborSet_eq (G : Graph n) (v : Fin n) :
    (G.neighborSet v).ncard = (G ⊓ starGraph v).edgeSet.ncard := by
  rw [edgeSet_inf_starGraph, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (G.incidenceSetEquivNeighborSet v)]

/-- The degree of `v` is the number of neighbours of `v`. -/
theorem degree_eq_ncard (G : Graph n) (v : Fin n) [Fintype (G.neighborSet v)] :
    G.degree v = (G.neighborSet v).ncard := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card',
    Set.toFinset_card]

/-- The star of a vertex has `n - 1` pairs. -/
theorem ncard_edgeSet_starGraph (v : Fin n) : (starGraph v).edgeSet.ncard = n - 1 := by
  rw [← top_inf_eq (starGraph v), ← ncard_neighborSet_eq, SimpleGraph.neighborSet_top,
    Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The degree of a vertex of `G(n, p)` has the binomial law with parameters `n - 1` and `p`. -/
theorem prob_degree_eq (v : Fin n) (k : ℕ) :
    prob n p {G | (G.neighborSet v).ncard = k} =
      (n - 1).choose k * p ^ k * (1 - p) ^ (n - 1 - k) := by
  have hi : ({G | (G.neighborSet v).ncard = k} : Set (Graph n)).indicator (1 : Graph n → ℝ) =
      fun G => (fun j => if j = k then (1 : ℝ) else 0) (G ⊓ starGraph v).edgeSet.ncard := by
    ext G
    rw [← ncard_neighborSet_eq]
    by_cases hG : (G.neighborSet v).ncard = k <;> simp [hG]
  rw [prob_def, hi]
  refine (expect_comp_ncard_inf (starGraph v) (fun j => if j = k then (1 : ℝ) else 0)).trans ?_
  rw [ncard_edgeSet_starGraph]
  by_cases hk : k ≤ n - 1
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

/-- The upper tail of a degree: `P(deg v ≥ t) ≤ (e (n - 1) p / t) ^ t`. -/
theorem prob_degree_ge (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : Fin n) (t : ℕ) :
    prob n p {G | t ≤ (G.neighborSet v).ncard} ≤ (Real.exp 1 * (n - 1 : ℕ) * p / t) ^ t := by
  have hset : {G : Graph n | t ≤ (G.neighborSet v).ncard} =
      {G | t ≤ (G ⊓ starGraph v).edgeSet.ncard} := by
    ext G
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ncard_neighborSet_eq]
  rw [hset]
  refine (prob_le_ncard_inf hp0 hp1 _ t).trans ?_
  rw [ncard_edgeSet_starGraph]
  exact cast_choose_mul_pow_le _ _ hp0

/-- The lower tail of a degree: `P(deg v ≤ a) ≤ exp (a log 2 - (n - 1) p / 2)`. -/
theorem prob_degree_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : Fin n) (a : ℝ) :
    prob n p {G | ((G.neighborSet v).ncard : ℝ) ≤ a} ≤
      Real.exp (a * Real.log 2 - p * (n - 1 : ℕ) / 2) := by
  have hset : {G : Graph n | ((G.neighborSet v).ncard : ℝ) ≤ a} =
      {G | ((G ⊓ starGraph v).edgeSet.ncard : ℝ) ≤ a} := by
    ext G
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ncard_neighborSet_eq]
  rw [hset, ← ncard_edgeSet_starGraph v]
  exact prob_ncard_inf_le_exp hp0 hp1 _ a

/-- The upper tail of the maximum degree:
`P(∃ v, deg v ≥ t) ≤ n (e (n - 1) p / t) ^ t`. -/
theorem prob_exists_degree_ge (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    prob n p {G | ∃ v, t ≤ (G.neighborSet v).ncard} ≤
      n * (Real.exp 1 * (n - 1 : ℕ) * p / t) ^ t := by
  have hset : {G : Graph n | ∃ v, t ≤ (G.neighborSet v).ncard} =
      ⋃ v, {G | t ≤ (G.neighborSet v).ncard} := by
    ext G
    simp
  rw [hset]
  refine (prob_iUnion_le hp0 hp1 _).trans ?_
  calc ∑ v : Fin n, prob n p {G | t ≤ (G.neighborSet v).ncard}
      ≤ ∑ _v : Fin n, (Real.exp 1 * (n - 1 : ℕ) * p / t) ^ t :=
        Finset.sum_le_sum fun v _ => prob_degree_ge hp0 hp1 v t
    _ = n * (Real.exp 1 * (n - 1 : ℕ) * p / t) ^ t := by simp

end GraphLinear.Random
