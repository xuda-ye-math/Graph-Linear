import GraphLinear.Random.Exposure

/-!
# Block factorization and independence in `G(n, p)`

This file states the product structure of `G(n, p)` in the forms used by the probability
estimates.

* Block factorization: for a common block `Q₀` and blocks `Q i` that are pairwise
  disjoint and disjoint from `Q₀`, and factors `g i` determined by `Q₀ ⊔ Q i`,
  `E[∏ g i] = E_{Q₀}[∏ E_{Q i}[g i]]`, where the inner averages are functions of the pairs of
  `Q₀` only. In particular `E[∏ g i] ≤ ∏ M i` when `0 ≤ g i` and `E_{Q i}[g i] ≤ M i` for every
  configuration of `Q₀`.
* Independence: functions and events determined by pairwise disjoint blocks are independent;
  restrictions of `G(n, p)` to disjoint blocks are independent.
* The edge indicators are independent Bernoulli variables with parameter `p`: a prescribed
  pattern on a finite set `F` of pairs has probability `∏ (p or 1 - p)`.
-/

namespace GraphLinear.Random

open Finset

variable {n : ℕ} {p : ℝ} {ι : Type*}

/-- The expectation of a function determined by `K` is its weighted sum over the subgraphs
of `K`. -/
theorem DeterminedBy.expect_eq {K : Graph n} {f : Graph n → ℝ} (hf : DeterminedBy K f) :
    expect n p f = ∑ A ∈ subgraphs K, weightOn p K A * f A := by
  rw [← expect_comp_inf]
  exact expect_congr fun G => (hf.apply_inf G).symm

/-- The indicator of an event determined by `K` is determined by `K`. -/
theorem DeterminedBy.indicator {K : Graph n} {S : Set (Graph n)} (hS : DeterminedBy K (· ∈ S)) :
    DeterminedBy K (S.indicator (1 : Graph n → ℝ)) := by
  intro G H h
  have hGH : (G ∈ S) = (H ∈ S) := hS G H h
  by_cases hG : G ∈ S
  · have hH : H ∈ S := hGH ▸ hG
    simp [hG, hH]
  · have hH : H ∉ S := hGH ▸ hG
    simp [hG, hH]

/-- The average over the union of pairwise disjoint blocks of a product of factors, each of
which does not depend on the pairs of the other blocks, is the product of the averages. -/
theorem expectOn_sup_prod (s : Finset ι) (Q : ι → Graph n)
    (hQ : (s : Set ι).PairwiseDisjoint Q) (g : ι → Graph n → ℝ)
    (hg : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → DeterminedBy (Q j)ᶜ (g i)) (G : Graph n) :
    expectOn p (s.sup Q) (fun H => ∏ i ∈ s, g i H) G = ∏ i ∈ s, expectOn p (Q i) (g i) G := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expectOn_const (p := p) ⊥ 1 G
  | insert a s ha ih =>
    have hQ' : (s : Set ι).PairwiseDisjoint Q := hQ.subset (by simp)
    have hne : ∀ j ∈ s, j ≠ a := fun j hj h => ha (h ▸ hj)
    have hdis : Disjoint (Q a) (s.sup Q) := Finset.disjoint_sup_right.mpr fun j hj =>
      hQ (by simp) (by simp [hj]) (hne j hj).symm
    rw [Finset.sup_insert, Finset.prod_insert ha]
    simp_rw [Finset.prod_insert ha]
    rw [expectOn_sup_mul hdis, ih hQ' fun i hi j hj hji =>
      hg i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hji]
    · exact determinedBy_compl_sup s Q fun j hj =>
        hg a (mem_insert_self a s) j (mem_insert_of_mem hj) (hne j hj)
    · exact determinedBy_prod s fun i hi =>
        hg i (mem_insert_of_mem hi) a (mem_insert_self a s) (hne i hi).symm

section Blocks

variable (Q₀ : Graph n) (s : Finset ι) (Q : ι → Graph n)
  (hQ : (s : Set ι).PairwiseDisjoint Q) (h₀ : ∀ i ∈ s, Disjoint Q₀ (Q i))
  (g : ι → Graph n → ℝ) (hg : ∀ i ∈ s, DeterminedBy (Q₀ ⊔ Q i) (g i))
include hQ h₀ hg

omit hQ in
/-- The average of a factor `g i` over its own block is determined by the common block. -/
theorem determinedBy_expectOn_block {i : ι} (hi : i ∈ s) :
    DeterminedBy Q₀ (expectOn p (Q i) (g i)) := by
  have := (hg i hi).expectOn (K := Q i) (p := p)
  rwa [sup_sdiff_right_self, (h₀ i hi).sdiff_eq_left] at this

/-- Block factorization: `E[∏ g i] = E_{Q₀}[∏ E_{Q i}[g i]]`. The outer
expectation over the common block `Q₀` is the weighted sum over the subgraphs of `Q₀`. -/
theorem expect_prod_blocks :
    expect n p (fun G => ∏ i ∈ s, g i G) =
      ∑ A ∈ subgraphs Q₀, weightOn p Q₀ A * ∏ i ∈ s, expectOn p (Q i) (g i) A := by
  have hg' : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → DeterminedBy (Q j)ᶜ (g i) := by
    intro i hi j hj hji
    refine (hg i hi).mono ?_
    rw [le_compl_iff_disjoint_right]
    exact disjoint_sup_left.mpr ⟨h₀ j hj, hQ hi hj hji.symm⟩
  have hdet : DeterminedBy Q₀ (fun G => ∏ i ∈ s, expectOn p (Q i) (g i) G) :=
    determinedBy_prod s fun i hi => determinedBy_expectOn_block Q₀ s Q h₀ g hg hi
  rw [← expect_expectOn (s.sup Q), expect_congr (expectOn_sup_prod s Q hQ g hg'),
    hdet.expect_eq]

/-- The supremum bound of block factorization: if the factors are nonnegative and the average of
each factor over its block is at most `M i` for every configuration of the common block, then
`E[∏ g i] ≤ ∏ M i`. -/
theorem expect_prod_blocks_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hg0 : ∀ i ∈ s, ∀ G, 0 ≤ g i G)
    (M : ι → ℝ) (hM : ∀ i ∈ s, ∀ A ≤ Q₀, expectOn p (Q i) (g i) A ≤ M i) :
    expect n p (fun G => ∏ i ∈ s, g i G) ≤ ∏ i ∈ s, M i := by
  rw [expect_prod_blocks Q₀ s Q hQ h₀ g hg]
  calc ∑ A ∈ subgraphs Q₀, weightOn p Q₀ A * ∏ i ∈ s, expectOn p (Q i) (g i) A
      ≤ ∑ A ∈ subgraphs Q₀, weightOn p Q₀ A * ∏ i ∈ s, M i := by
        refine Finset.sum_le_sum fun A hA =>
          mul_le_mul_of_nonneg_left ?_ (weightOn_nonneg hp0 hp1 _ _)
        exact Finset.prod_le_prod₀ (fun i hi => expectOn_nonneg hp0 hp1 _ (hg0 i hi) A)
          (fun i hi => hM i hi A (mem_subgraphs.mp hA))
    _ = ∏ i ∈ s, M i := by rw [← Finset.sum_mul, sum_weightOn, one_mul]

end Blocks

/-- The empty graph is its only subgraph. -/
theorem subgraphs_bot : subgraphs (⊥ : Graph n) = {⊥} := by
  ext A
  simp [le_bot_iff]

/-- Functions determined by pairwise disjoint blocks are independent: the expectation of their
product is the product of their expectations. -/
theorem expect_prod_of_disjoint (s : Finset ι) (Q : ι → Graph n)
    (hQ : (s : Set ι).PairwiseDisjoint Q) (g : ι → Graph n → ℝ)
    (hg : ∀ i ∈ s, DeterminedBy (Q i) (g i)) :
    expect n p (fun G => ∏ i ∈ s, g i G) = ∏ i ∈ s, expect n p (g i) := by
  rw [expect_prod_blocks ⊥ s Q hQ (fun _ _ => disjoint_bot_left) g
    (fun i hi => by simpa using hg i hi), subgraphs_bot, Finset.sum_singleton, weightOn_self,
    SimpleGraph.edgeSet_bot, Set.ncard_empty, pow_zero, one_mul]
  exact Finset.prod_congr rfl fun i hi => expectOn_of_determinedBy (hg i hi) ⊥

/-- Functions determined by disjoint blocks are independent. -/
theorem expect_mul_of_disjoint {K₁ K₂ : Graph n} (h : Disjoint K₁ K₂) {f g : Graph n → ℝ}
    (hf : DeterminedBy K₁ f) (hg : DeterminedBy K₂ g) :
    expect n p (fun G => f G * g G) = expect n p f * expect n p g := by
  rw [← expect_expectOn (K₁ ⊔ K₂), expect_congr (expectOn_sup_mul h
    (hf.mono (le_compl_iff_disjoint_right.mpr h))
    (hg.mono (le_compl_iff_disjoint_right.mpr h.symm))), ← expect_const (n := n) (p := p)
    (expect n p f * expect n p g)]
  exact expect_congr fun G => by
    rw [expectOn_of_determinedBy hf, expectOn_of_determinedBy hg]

/-- The restrictions of `G(n, p)` to disjoint blocks are independent. -/
theorem expect_restrict_mul {K₁ K₂ : Graph n} (h : Disjoint K₁ K₂) (φ ψ : Graph n → ℝ) :
    expect n p (fun G => φ (G ⊓ K₁) * ψ (G ⊓ K₂)) =
      expect n p (fun G => φ (G ⊓ K₁)) * expect n p (fun G => ψ (G ⊓ K₂)) :=
  expect_mul_of_disjoint h (determinedBy_comp_inf K₁ φ) (determinedBy_comp_inf K₂ ψ)

/-- Events determined by pairwise disjoint blocks are independent. -/
theorem prob_biInter_of_disjoint (s : Finset ι) (Q : ι → Graph n)
    (hQ : (s : Set ι).PairwiseDisjoint Q) (S : ι → Set (Graph n))
    (hS : ∀ i ∈ s, DeterminedBy (Q i) (· ∈ S i)) :
    prob n p (⋂ i ∈ s, S i) = ∏ i ∈ s, prob n p (S i) := by
  have hi : (⋂ i ∈ s, S i).indicator (1 : Graph n → ℝ) =
      fun G => ∏ i ∈ s, (S i).indicator (1 : Graph n → ℝ) G := by
    ext G
    by_cases hG : ∀ i ∈ s, G ∈ S i
    · rw [Set.indicator_of_mem (Set.mem_iInter₂.mpr hG)]
      exact (Finset.prod_eq_one fun i hi => by simp [hG i hi]).symm
    · push Not at hG
      obtain ⟨i, hi, hGi⟩ := hG
      rw [Set.indicator_of_notMem (fun h => hGi (Set.mem_iInter₂.mp h i hi))]
      exact (Finset.prod_eq_zero hi (by simp [hGi])).symm
  rw [prob_def, hi, expect_prod_of_disjoint s Q hQ _ fun i hi => (hS i hi).indicator]
  rfl

/-- Events determined by disjoint blocks are independent. -/
theorem prob_inter_of_disjoint {K₁ K₂ : Graph n} (h : Disjoint K₁ K₂) {S T : Set (Graph n)}
    (hS : DeterminedBy K₁ (· ∈ S)) (hT : DeterminedBy K₂ (· ∈ T)) :
    prob n p (S ∩ T) = prob n p S * prob n p T := by
  have hi : (S ∩ T).indicator (1 : Graph n → ℝ) =
      fun G => S.indicator (1 : Graph n → ℝ) G * T.indicator 1 G := by
    ext G
    by_cases hG : G ∈ S <;> by_cases hH : G ∈ T <;> simp [hG, hH]
  rw [prob_def, hi, expect_mul_of_disjoint h hS.indicator hT.indicator]
  rfl

/-! ### Edge indicators -/

/-- Whether a pair `e` is an edge is determined by the block consisting of `e` alone. -/
theorem determinedBy_mem_edgeSet (e : Sym2 (Fin n)) :
    DeterminedBy (SimpleGraph.fromEdgeSet {e}) (fun G : Graph n => e ∈ G.edgeSet) := by
  intro G H h
  have := congrArg SimpleGraph.edgeSet h
  simp only [SimpleGraph.edgeSet_inf, SimpleGraph.edgeSet_fromEdgeSet] at this
  by_cases he : e.IsDiag
  · simp [SimpleGraph.notMem_edgeSet_of_isDiag _ he]
  · have hmem : e ∈ ({e} : Set (Sym2 (Fin n))) \ Sym2.diagSet := ⟨rfl, by simpa using he⟩
    have h2 := Set.ext_iff.mp this e
    simp only [Set.mem_inter_iff] at h2
    exact propext ⟨fun hG => (h2.mp ⟨hG, hmem⟩).1, fun hH => (h2.mpr ⟨hH, hmem⟩).1⟩

/-- The blocks of two different pairs are disjoint. -/
theorem disjoint_fromEdgeSet_singleton {e e' : Sym2 (Fin n)} (h : e ≠ e') :
    Disjoint (SimpleGraph.fromEdgeSet {e} : Graph n) (SimpleGraph.fromEdgeSet {e'}) := by
  rw [← SimpleGraph.disjoint_edgeSet, SimpleGraph.edgeSet_fromEdgeSet,
    SimpleGraph.edgeSet_fromEdgeSet]
  exact (Set.disjoint_singleton.mpr h).mono Set.sdiff_subset Set.sdiff_subset

/-- The edge indicators of `G(n, p)` are independent Bernoulli variables with parameter `p`: the
probability that the edges of `G(n, p)` among a finite set `F` of pairs of distinct vertices are
exactly the pairs of `F` in `B` is `∏_{e ∈ F} (if e ∈ B then p else 1 - p)`. -/
theorem prob_edges_eq (F : Finset (Sym2 (Fin n))) (hF : ∀ e ∈ F, ¬ e.IsDiag)
    (B : Finset (Sym2 (Fin n))) :
    prob n p {G | ∀ e ∈ F, (e ∈ G.edgeSet ↔ e ∈ B)} =
      ∏ e ∈ F, (if e ∈ B then p else 1 - p) := by
  have hset : {G : Graph n | ∀ e ∈ F, (e ∈ G.edgeSet ↔ e ∈ B)} =
      ⋂ e ∈ F, {G | e ∈ G.edgeSet ↔ e ∈ B} := by
    ext G
    simp
  rw [hset, prob_biInter_of_disjoint F (fun e => SimpleGraph.fromEdgeSet {e})
    (fun e _ e' _ h => disjoint_fromEdgeSet_singleton h)]
  · refine Finset.prod_congr rfl fun e he => ?_
    by_cases heB : e ∈ B
    · simp only [heB, iff_true, ↓reduceIte]
      exact prob_mem_edgeSet (hF e he)
    · simp only [heB, iff_false, ↓reduceIte]
      rw [show {G : Graph n | e ∉ G.edgeSet} = {G | e ∈ G.edgeSet}ᶜ from rfl, prob_compl,
        prob_mem_edgeSet (hF e he)]
  · intro e _ G H h
    have := determinedBy_mem_edgeSet e G H h
    simp only at this
    simp only [Set.mem_ofPred_eq, this]

end GraphLinear.Random
