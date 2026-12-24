import GraphLinear.Random.Flips

/-!
# The flip laws as a mixture

refinement def::flips, the mixture lemma. Sample a template `T` with independent edges of
probabilities `(pe - θ) / (1 - 2θ)`, then switch every adjacency bit of `T` independently with
probability `θ`. The result has independent edges with probabilities `pe`. The identity holds
for every real `θ` with `2θ ≠ 1`. The proof substitutes `G = T ∆ F` in the flip law and factors
the sum over the templates into a product over the pairs. On one pair the identity reads
`t (1 - θ) + (1 - t) θ = pe`.
-/

namespace GraphLinear.Random

open Finset
open scoped symmDiff

variable {n : ℕ}

/-- A pair is an edge of `T ∆ G` iff it is an edge of exactly one of `T` and `G`. -/
theorem mem_edgeSet_symmDiff (T G : Graph n) (e : Sym2 (Fin n)) :
    e ∈ (T ∆ G).edgeSet ↔ ¬ (e ∈ T.edgeSet ↔ e ∈ G.edgeSet) := by
  induction e using Sym2.ind with
  | h a b =>
    simp only [SimpleGraph.mem_edgeSet]
    exact symmDiff_adj T G a b

open Classical in
/-- A sum over all graphs of a product over the pairs of distinct vertices, whose factor at a
pair depends only on whether the pair is an edge: `∑_G ∏_e (f e or g e) = ∏_e (f e + g e)`. -/
theorem sum_prod_vertexPairs (f g : Sym2 (Fin n) → ℝ) :
    ∑ G : Graph n, ∏ e ∈ vertexPairs n, (if e ∈ G.edgeSet then f e else g e) =
      ∏ e ∈ vertexPairs n, (f e + g e) := by
  rw [prod_add]
  refine sum_nbij' (fun G => (vertexPairs n).filter (· ∈ G.edgeSet))
    (fun t => SimpleGraph.fromEdgeSet ↑t) ?_ ?_ ?_ ?_ ?_
  · intro G _
    exact mem_powerset.2 (filter_subset _ _)
  · intro t _
    exact mem_univ _
  · intro G _
    ext a b
    simp only [SimpleGraph.fromEdgeSet_adj, coe_filter, vertexPairs, mem_filter, mem_univ,
      true_and, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨G.ne_of_adj h, h⟩, G.ne_of_adj h⟩⟩
  · intro t ht
    rw [mem_powerset] at ht
    ext e
    simp only [mem_filter, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe]
    refine ⟨fun h => h.2.1, fun h => ⟨ht h, h, ?_⟩⟩
    exact (mem_filter.1 (ht h)).2
  · intro G _
    rw [prod_ite, filter_not]

/-- The flip law of a template as a sum over the outcomes `G = T ∆ F`. -/
theorem flipProb_eq_sum (T : Graph n) (θ : ℝ) (S : Set (Graph n)) :
    flipProb T θ S = ∑ G, weight n θ (T ∆ G) * S.indicator 1 G := by
  rw [flipProb, prob_def, expect_def]
  refine Fintype.sum_equiv ⟨fun F => T ∆ F, fun G => T ∆ G,
    fun F => symmDiff_symmDiff_cancel_left T F, fun G => symmDiff_symmDiff_cancel_left T G⟩
    _ _ fun F => ?_
  simp only [Equiv.coe_fn_mk, symmDiff_symmDiff_cancel_left]
  rfl

/-- def::flips, one outcome: averaging the flip law over the templates gives the weight of
`G` with edge probabilities `pe`. -/
theorem sum_hetWeight_mul_weight {θ : ℝ} (hθ : 2 * θ ≠ 1) (pe : Sym2 (Fin n) → ℝ)
    (G : Graph n) :
    ∑ T, hetWeight (templateRate θ pe) T * weight n θ (T ∆ G) = hetWeight pe G := by
  classical
  simp_rw [← hetWeight_const θ, hetWeight, ← prod_mul_distrib]
  have hpt : ∀ T : Graph n, ∀ e : Sym2 (Fin n),
      (if e ∈ T.edgeSet then templateRate θ pe e else 1 - templateRate θ pe e) *
        (if e ∈ (T ∆ G).edgeSet then θ else 1 - θ) =
      if e ∈ T.edgeSet then templateRate θ pe e * (if e ∈ G.edgeSet then 1 - θ else θ)
        else (1 - templateRate θ pe e) * (if e ∈ G.edgeSet then θ else 1 - θ) := by
    intro T e
    have h3 := mem_edgeSet_symmDiff T G e
    by_cases h1 : e ∈ T.edgeSet <;> by_cases h2 : e ∈ G.edgeSet <;> simp_all
  simp_rw [hpt]
  rw [sum_prod_vertexPairs]
  refine prod_congr rfl fun e _ => ?_
  have h := templateRate_identity hθ pe e
  by_cases h2 : e ∈ G.edgeSet
  · simp only [h2, ↓reduceIte]
    linarith
  · simp only [h2, ↓reduceIte]
    linarith

/-- def::flips, the mixture lemma: sampling the template with the probabilities
`(pe - θ) / (1 - 2θ)` and then flipping at rate `θ` gives the law with edge probabilities
`pe`, for every real `θ` with `2θ ≠ 1`. -/
theorem hetProb_eq_mixture : ∀ {n : ℕ} {θ : ℝ}, 2 * θ ≠ 1 →
    ∀ (pe : Sym2 (Fin n) → ℝ) (S : Set (Graph n)),
      hetProb pe S = ∑ T, hetWeight (templateRate θ pe) T * flipProb T θ S := by
  intro n θ hθ pe S
  rw [hetProb]
  simp_rw [flipProb_eq_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [← sum_hetWeight_mul_weight hθ pe G, sum_mul]
  exact sum_congr rfl fun T _ => by ring

/-- The step of def::flips holds. -/
theorem flipSteps : FlipSteps := ⟨hetProb_eq_mixture⟩

end GraphLinear.Random
