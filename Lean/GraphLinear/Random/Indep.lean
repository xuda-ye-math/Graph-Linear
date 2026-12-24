import GraphLinear.Random.IndepSums
import GraphLinear.Random.Bridge

/-!
# The law of independent edges with individual probabilities

`model def::laws`. `indep n pe` is the law on the graphs on `[n]` under which each pair `e` of
distinct vertices is an edge independently with probability `pe e`; the values of `pe` on the
diagonal pairs play no role. It is the finite sum of point masses with the product weights
`hetWeight`. `template n F p` is the law `G_F(p)`: probability `p` on the edges of `F` and
`1 - p` on the other pairs.

The sanity theorems determine the law: total mass one, the product formula for a single graph,
the finite sum `hetProb` for every set, the constant case `G(n, p)`, `G(n, p) = G_{K_n}(p)`,
`G_F(p) = G_{F̄}(1 - p)`, the law of the complement graph and the probability `pe e` of each
pair. The independence of the pairs is `Random.indep_iIndepFun` (`Trials/Bits.lean`).
-/

namespace GraphLinear

open Finset

namespace Random

open MeasureTheory unitInterval
open scoped ENNReal

variable {n : ℕ}

/-- `model def::laws`, the general law: every pair `e` of distinct vertices is an edge
independently with probability `pe e`. -/
noncomputable def indep (n : ℕ) (pe : Sym2 (Fin n) → I) : Measure (Graph n) :=
  ∑ G : Graph n, ENNReal.ofReal (hetWeight (fun e => (pe e : ℝ)) G) • Measure.dirac G

open scoped Classical in
/-- The edge probabilities of `G_F(p)`: `p` on the edges of `F` and `1 - p` on the other
pairs. -/
noncomputable def templateProbs (F : Graph n) (p : I) : Sym2 (Fin n) → I :=
  fun e => if e ∈ F.edgeSet then p else σ p

/-- `model def::laws`, the law `G_F(p)` for a fixed graph `F` on `[n]`. -/
noncomputable def template (n : ℕ) (F : Graph n) (p : I) : Measure (Graph n) :=
  indep n (templateProbs F p)

/-- The weights of `indep` are nonnegative. -/
theorem hetWeight_unit_nonneg (pe : Sym2 (Fin n) → I) (G : Graph n) :
    0 ≤ hetWeight (fun e => (pe e : ℝ)) G :=
  hetWeight_nonneg (fun e _ => ⟨(pe e).2.1, (pe e).2.2⟩) G

/-- Sanity: the measure of a set under `indep` is the finite-sum probability `hetProb`. -/
theorem indep_apply (pe : Sym2 (Fin n) → I) (S : Set (Graph n)) :
    indep n pe S = ENNReal.ofReal (hetProb (fun e => (pe e : ℝ)) S) := by
  classical
  have hw := hetWeight_unit_nonneg pe
  rw [indep, FunLike.coe_sum, Finset.sum_apply, hetProb, ENNReal.ofReal_sum_of_nonneg
    fun G _ => mul_nonneg (hw G) (indicator_one_nonneg S G)]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [smul_apply, Measure.dirac_apply' _ (measurableSet_graph S), smul_eq_mul,
    ENNReal.ofReal_mul (hw G)]
  congr 1
  by_cases hG : G ∈ S <;> simp [hG]

/-- Sanity, the product formula: the mass of a single graph is
`∏_{e ∈ E(G)} pe e * ∏_{e ∉ E(G)} (1 - pe e)`, the products over the pairs of distinct
vertices. -/
theorem indep_singleton (pe : Sym2 (Fin n) → I) (G : Graph n) :
    indep n pe {G} = ENNReal.ofReal (hetWeight (fun e => (pe e : ℝ)) G) := by
  classical
  rw [indep_apply, hetProb, Finset.sum_eq_single G]
  · simp
  · intro H _ hH
    simp [hH]
  · intro h
    exact absurd (Finset.mem_univ G) h

/-- Sanity: total mass one. -/
instance instIsProbabilityMeasureIndep (pe : Sym2 (Fin n) → I) :
    IsProbabilityMeasure (indep n pe) := by
  refine ⟨?_⟩
  rw [indep_apply, hetProb_eq_wprob, wprob_univ, sum_hetWeight, ENNReal.ofReal_one]

instance instIsProbabilityMeasureTemplate (F : Graph n) (p : I) :
    IsProbabilityMeasure (template n F p) :=
  instIsProbabilityMeasureIndep _

/-- Sanity: with a constant probability the law is `G(n, p)`. -/
theorem indep_const (n : ℕ) (p : I) : indep n (fun _ => p) = gnp n p := by
  refine Measure.ext_of_singleton fun G => ?_
  rw [indep_singleton, gnp_singleton, hetWeight_const]

/-- Sanity: `G(n, p) = G_{K_n}(p)`. -/
theorem template_top (n : ℕ) (p : I) : template n ⊤ p = gnp n p := by
  classical
  rw [← indep_const]
  refine Measure.ext_of_singleton fun G => ?_
  rw [template, indep_singleton, indep_singleton]
  congr 1
  refine Finset.prod_congr rfl fun e he => ?_
  have hd : ¬ e.IsDiag := (Finset.mem_filter.1 he).2
  simp [templateProbs, hd]

/-- Sanity: `G_F(p) = G_{F̄}(1 - p)`. -/
theorem template_compl (F : Graph n) (p : I) : template n Fᶜ (σ p) = template n F p := by
  classical
  refine Measure.ext_of_singleton fun G => ?_
  rw [template, template, indep_singleton, indep_singleton]
  congr 1
  refine Finset.prod_congr rfl fun e he => ?_
  have hd : ¬ e.IsDiag := (Finset.mem_filter.1 he).2
  have hc := mem_edgeSet_compl_iff F hd
  by_cases h : e ∈ F.edgeSet
  · simp [templateProbs, hc, h]
  · simp [templateProbs, hc, h]

/-- The law of the complement: the image of `indep n pe` under the complement is
`indep n (1 - pe)`. -/
theorem indep_map_compl (pe : Sym2 (Fin n) → I) :
    (indep n pe).map compl = indep n (fun e => σ (pe e)) := by
  refine Measure.ext_of_singleton fun G => ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_graph _), indep_apply,
    indep_apply]
  have h : (compl ⁻¹' {G} : Set (Graph n)) = {H | Hᶜ ∈ ({G} : Set (Graph n))} := rfl
  rw [h, hetProb_compl_preimage]
  simp only [unitInterval.coe_symm_eq]

/-- The lower Lebesgue integral under `indep` is the weighted sum of the values. -/
theorem lintegral_indep (pe : Sym2 (Fin n) → I) (f : Graph n → ℝ≥0∞) :
    ∫⁻ G, f G ∂indep n pe = ∑ G, ENNReal.ofReal (hetWeight (fun e => (pe e : ℝ)) G) * f G := by
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [indep_singleton, mul_comm]

/-- For a nonnegative real function the lower integral of its extended values is the
finite-sum expectation. -/
theorem lintegral_ofReal_indep (pe : Sym2 (Fin n) → I) {f : Graph n → ℝ} (hf : ∀ G, 0 ≤ f G) :
    ∫⁻ G, ENNReal.ofReal (f G) ∂indep n pe =
      ENNReal.ofReal (hetExpect (fun e => (pe e : ℝ)) f) := by
  rw [lintegral_indep, hetExpect, ENNReal.ofReal_sum_of_nonneg
    (fun G _ => mul_nonneg (hetWeight_unit_nonneg pe G) (hf G))]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [ENNReal.ofReal_mul (hetWeight_unit_nonneg pe G)]

/-- Sanity: a pair of distinct vertices is an edge with probability `pe e`. -/
theorem indep_mem_edgeSet (pe : Sym2 (Fin n) → I) {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    indep n pe {G | e ∈ G.edgeSet} = ENNReal.ofReal (pe e) := by
  rw [indep_apply, hetProb_mem_edgeSet _ he]

open scoped Classical in
/-- Sanity: under `G_F(p)` a pair of distinct vertices is an edge with probability `p` if it is
an edge of `F` and `1 - p` otherwise. -/
theorem template_mem_edgeSet (F : Graph n) (p : unitInterval) {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    template n F p {G | e ∈ G.edgeSet} =
      ENNReal.ofReal (if e ∈ F.edgeSet then (p : ℝ) else 1 - p) := by
  rw [template, indep_mem_edgeSet _ he]
  unfold templateProbs
  split_ifs
  · rfl
  · rw [unitInterval.coe_symm_eq]

/-- Sanity: the values of the edge probabilities on the diagonal pairs play no role. -/
theorem indep_congr {pe pe' : Sym2 (Fin n) → I} (h : ∀ e, ¬ e.IsDiag → pe e = pe' e) :
    indep n pe = indep n pe' := by
  unfold indep
  refine Finset.sum_congr rfl fun G _ => ?_
  have hw : hetWeight (fun e => (pe e : ℝ)) G = hetWeight (fun e => (pe' e : ℝ)) G := by
    unfold hetWeight
    exact Finset.prod_congr rfl fun e he => by simp only [h e (Finset.mem_filter.1 he).2]
  rw [hw]

end Random

end GraphLinear
