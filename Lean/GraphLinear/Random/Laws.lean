import GraphLinear.Random.Blocks
import GraphLinear.Random.Bridge
import GraphLinear.Random.Complement
import GraphLinear.Random.Degree
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Independence.Basic

/-!
# Laws and independence for the measure `G(n, p)`

This file restates the finite-sum results for Mathlib's measure `G(n, p)`
(`SimpleGraph.binomialRandom`), with `p : unitInterval`:
* the number of edges has the binomial law `Bin(n.choose 2, p)`, and the degree of a vertex has
  the law `Bin(n - 1, p)`;
* the image of `G(n, p)` under complementation is `G(n, 1 - p)`;
* functions determined by pairwise disjoint blocks of pairs are mutually independent; in
  particular the edge indicators are independent, and each pair of distinct vertices is an edge
  with probability `p`.
-/

open MeasureTheory ProbabilityTheory unitInterval

namespace GraphLinear.Random

variable {n : ℕ} {p : I}

/-- The number of edges of `G(n, p)` has the binomial law `Bin(n.choose 2, p)`. -/
theorem gnp_map_ncard_edgeSet :
    (gnp n p).map (fun G => G.edgeSet.ncard) = binomial (n.choose 2) p := by
  refine Measure.ext_iff_singleton.mpr fun k => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k), binomial_singleton,
    gnp_apply]
  congr 1
  exact prob_ncard_eq k

/-- The degree of a vertex of `G(n, p)` has the binomial law `Bin(n - 1, p)`. -/
theorem gnp_map_ncard_neighborSet (v : Fin n) :
    (gnp n p).map (fun G => (G.neighborSet v).ncard) = binomial (n - 1) p := by
  refine Measure.ext_iff_singleton.mpr fun k => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k), binomial_singleton,
    gnp_apply]
  congr 1
  exact prob_degree_eq v k

/-- The complement of `G(n, p)` has the law `G(n, 1 - p)`. -/
theorem gnp_map_compl : (gnp n p).map compl = gnp n (σ p) := by
  refine Measure.ext_iff_singleton.mpr fun G => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton G)]
  have : (compl ⁻¹' {G} : Set (Graph n)) = {Gᶜ} := by
    ext H
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => h ▸ (compl_compl H).symm, fun h => h ▸ compl_compl G⟩
  rw [this, gnp_singleton, gnp_singleton, coe_symm_eq, ← weight_compl (p : ℝ) Gᶜ, compl_compl]

/-- Functions of the graph determined by pairwise disjoint blocks of pairs are mutually
independent under `G(n, p)`. -/
theorem iIndepFun_of_determinedBy {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (Q : ι → Graph n) (hQ : Pairwise fun i j => Disjoint (Q i) (Q j)) (f : ∀ i, Graph n → β i)
    (hf : ∀ i, DeterminedBy (Q i) (f i)) : iIndepFun f (gnp n p) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  rw [gnp_apply, prob_biInter_of_disjoint S Q (hQ.set_pairwise _) (fun i => f i ⁻¹' sets i)
    (fun i _ G H h => by simp only [Set.mem_preimage, hf i G H h]),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => prob_nonneg p.2.1 p.2.2 _)]
  exact Finset.prod_congr rfl fun i _ => (gnp_apply _).symm

/-- Functions of the graph determined by disjoint blocks of pairs are independent under
`G(n, p)`. -/
theorem indepFun_of_determinedBy {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {K₁ K₂ : Graph n} (h : Disjoint K₁ K₂) {f : Graph n → β} {g : Graph n → γ}
    (hf : DeterminedBy K₁ f) (hg : DeterminedBy K₂ g) : IndepFun f g (gnp n p) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  rw [gnp_apply, gnp_apply, gnp_apply, prob_inter_of_disjoint h
    (fun G H hGH => by simp only [Set.mem_preimage, hf G H hGH])
    (fun G H hGH => by simp only [Set.mem_preimage, hg G H hGH]),
    ENNReal.ofReal_mul (prob_nonneg p.2.1 p.2.2 _)]

/-- The restrictions of `G(n, p)` to disjoint blocks of pairs are independent. -/
theorem indepFun_inf {K₁ K₂ : Graph n} (h : Disjoint K₁ K₂) :
    IndepFun (fun G => G ⊓ K₁) (fun G => G ⊓ K₂) (gnp n p) :=
  indepFun_of_determinedBy h (determinedBy_comp_inf K₁ id) (determinedBy_comp_inf K₂ id)

/-- The edge indicators of `G(n, p)` are mutually independent. -/
theorem iIndepFun_mem_edgeSet :
    iIndepFun (fun (e : Sym2 (Fin n)) (G : Graph n) => e ∈ G.edgeSet) (gnp n p) :=
  iIndepFun_of_determinedBy (fun e => SimpleGraph.fromEdgeSet {e})
    (fun _ _ h => disjoint_fromEdgeSet_singleton h) _ determinedBy_mem_edgeSet

/-- Each pair of distinct vertices is an edge of `G(n, p)` with probability `p`. -/
theorem gnp_real_mem_edgeSet {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    (gnp n p).real {G | e ∈ G.edgeSet} = p := by
  rw [gnp_real, prob_mem_edgeSet he]

end GraphLinear.Random
