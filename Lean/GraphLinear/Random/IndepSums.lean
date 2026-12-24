import GraphLinear.Random.Weights
import GraphLinear.Random.Edges
import GraphLinear.Random.Mixture

/-!
# Finite sums for independent edges with individual probabilities

The finite-sum toolkit for `hetProb pe` (`model def::laws`, edges independent with individual
probabilities `pe e`): the expectation `hetExpect`, the hypothesis `IsProbs` that the
probabilities lie in `[0, 1]`, monotonicity, the union bound, Markov's inequality, the product
formula for functions that factor over the pairs, the probability of one pair, the expected
edge count `∑ p_e`, the tail `Pr[m > n + 2 μ] ≤ 2^(-n)` (`linear lem::mean`), and the law of
the complement graph.
-/

namespace GraphLinear

open Finset

namespace Random

open unitInterval

variable {n : ℕ}

/-- A pair of distinct vertices is an edge of the complement iff it is not an edge. -/
theorem mem_edgeSet_compl_iff (G : Graph n) {e : Sym2 (Fin n)} (hd : ¬ e.IsDiag) :
    e ∈ Gᶜ.edgeSet ↔ e ∉ G.edgeSet := by
  induction e using Sym2.ind with
  | h a b =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
    have hab : a ≠ b := fun h => hd (by simp [h])
    tauto

/-- The number of pairs of distinct vertices that are edges, for any decidability instance. -/
theorem card_filter_mem_edgeSet (G : Graph n) [DecidablePred (· ∈ G.edgeSet)] :
    #((vertexPairs n).filter (· ∈ G.edgeSet)) = G.edgeSet.ncard := by
  rw [← ncard_vertexPairs_filter G]
  congr 1
  ext e
  simp only [Finset.mem_filter]

/-- The number of pairs of distinct vertices that are not edges. -/
theorem card_filter_not_mem_edgeSet (G : Graph n) [DecidablePred (· ∈ G.edgeSet)] :
    #((vertexPairs n).filter (fun e => ¬ e ∈ G.edgeSet)) = Gᶜ.edgeSet.ncard := by
  rw [← ncard_vertexPairs_filter Gᶜ]
  congr 1
  ext e
  simp only [Finset.mem_filter]
  exact and_congr_right fun he => (mem_edgeSet_compl_iff G (Finset.mem_filter.1 he).2).symm

/-- The weight of the complement under the probabilities `1 - pe` is the weight under `pe`. -/
theorem hetWeight_compl (pe : Sym2 (Fin n) → ℝ) (G : Graph n) :
    hetWeight (fun e => 1 - pe e) Gᶜ = hetWeight pe G := by
  classical
  unfold hetWeight
  refine Finset.prod_congr rfl fun e he => ?_
  have hd : ¬ e.IsDiag := (Finset.mem_filter.1 he).2
  have hc := mem_edgeSet_compl_iff G hd
  by_cases h : e ∈ G.edgeSet
  · simp [hc, h]
  · simp [hc, h]

/-- **The complement** (`model def::laws`, used by `linear prop::excess` step 1c): the
complement of a graph with independent edges of probabilities `pe` has independent edges of
probabilities `1 - pe`. -/
theorem hetProb_compl_preimage (pe : Sym2 (Fin n) → ℝ) (S : Set (Graph n)) :
    hetProb pe {G | Gᶜ ∈ S} = hetProb (fun e => 1 - pe e) S := by
  unfold hetProb
  refine Fintype.sum_bijective compl compl_involutive.bijective _ _ fun G => ?_
  rw [hetWeight_compl]
  by_cases hG : Gᶜ ∈ S <;> simp [hG]

/-- The expectation of a real function under independent edges, as a finite sum. -/
noncomputable def hetExpect (pe : Sym2 (Fin n) → ℝ) (g : Graph n → ℝ) : ℝ :=
  ∑ G, hetWeight pe G * g G

theorem hetExpect_eq_wexpect (pe : Sym2 (Fin n) → ℝ) (g : Graph n → ℝ) :
    hetExpect pe g = wexpect (hetWeight pe) g := rfl

/-- The edge probabilities lie in `[0, 1]` on the pairs of distinct vertices. -/
def IsProbs (pe : Sym2 (Fin n) → ℝ) : Prop := ∀ e, ¬ e.IsDiag → 0 ≤ pe e ∧ pe e ≤ 1

theorem isProbs_unit (pe : Sym2 (Fin n) → I) : IsProbs fun e => (pe e : ℝ) :=
  fun e _ => ⟨(pe e).2.1, (pe e).2.2⟩

theorem IsProbs.compl {pe : Sym2 (Fin n) → ℝ} (h : IsProbs pe) : IsProbs fun e => 1 - pe e :=
  fun e he => ⟨by linarith [(h e he).2], by linarith [(h e he).1]⟩

theorem hetProb_nonneg {pe : Sym2 (Fin n) → ℝ} (hpe : IsProbs pe) (S : Set (Graph n)) :
    0 ≤ hetProb pe S :=
  wprob_nonneg (hetWeight_nonneg hpe) S

theorem hetProb_mono {pe : Sym2 (Fin n) → ℝ} (hpe : IsProbs pe) {S T : Set (Graph n)}
    (h : S ⊆ T) : hetProb pe S ≤ hetProb pe T :=
  wprob_mono (hetWeight_nonneg hpe) h

theorem hetProb_le_one {pe : Sym2 (Fin n) → ℝ} (hpe : IsProbs pe) (S : Set (Graph n)) :
    hetProb pe S ≤ 1 :=
  (wprob_le_total (hetWeight_nonneg hpe) S).trans_eq (sum_hetWeight pe)

theorem hetProb_univ (pe : Sym2 (Fin n) → ℝ) : hetProb pe Set.univ = 1 := by
  rw [hetProb_eq_wprob, wprob_univ, sum_hetWeight]

theorem hetProb_empty (pe : Sym2 (Fin n) → ℝ) : hetProb pe ∅ = 0 := wprob_empty _

theorem hetProb_union_le {pe : Sym2 (Fin n) → ℝ} (hpe : IsProbs pe) (S T : Set (Graph n)) :
    hetProb pe (S ∪ T) ≤ hetProb pe S + hetProb pe T :=
  wprob_union_le (hetWeight_nonneg hpe) S T

theorem hetProb_biUnion_le {ι : Type*} {pe : Sym2 (Fin n) → ℝ} (hpe : IsProbs pe)
    (s : Finset ι) (S : ι → Set (Graph n)) :
    hetProb pe (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, hetProb pe (S i) :=
  wprob_biUnion_le (hetWeight_nonneg hpe) s S

theorem hetProb_compl (pe : Sym2 (Fin n) → ℝ) (S : Set (Graph n)) :
    hetProb pe Sᶜ = 1 - hetProb pe S := by
  rw [hetProb_eq_wprob, wprob_compl, sum_hetWeight]
  rfl

/-- Markov's inequality under independent edges. -/
theorem hetProb_markov {pe : Sym2 (Fin n) → ℝ} (hpe : IsProbs pe) {g : Graph n → ℝ}
    (hg : ∀ G, 0 ≤ g G) {a : ℝ} (ha : 0 < a) :
    hetProb pe {G | a ≤ g G} ≤ hetExpect pe g / a :=
  wprob_markov (hetWeight_nonneg hpe) hg ha

open scoped Classical in
/-- A product over the pairs of distinct vertices of a factor that depends on the pair and on
whether it is an edge has the expectation `∏ (pe e * f e + (1 - pe e) * g e)`: the product
formula for functions that factor over the pairs. -/
theorem hetExpect_prod (pe f g : Sym2 (Fin n) → ℝ) :
    hetExpect pe (fun G => ∏ e ∈ vertexPairs n, if e ∈ G.edgeSet then f e else g e) =
      ∏ e ∈ vertexPairs n, (pe e * f e + (1 - pe e) * g e) := by
  rw [← sum_prod_vertexPairs, hetExpect]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [hetWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs <;> rfl

/-- `linear lem::mean` step 2: `E 2^m = ∏_e (1 + p_e)`. -/
theorem sum_hetWeight_two_pow (pe : Sym2 (Fin n) → ℝ) :
    ∑ G : Graph n, hetWeight pe G * (2 : ℝ) ^ G.edgeSet.ncard =
      ∏ e ∈ vertexPairs n, (1 + pe e) := by
  classical
  have h2 : ∀ G : Graph n, (2 : ℝ) ^ G.edgeSet.ncard =
      ∏ e ∈ vertexPairs n, if e ∈ G.edgeSet then (2 : ℝ) else 1 := by
    intro G
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      ncard_vertexPairs_filter]
  have h := hetExpect_prod pe (fun _ => 2) (fun _ => 1)
  rw [hetExpect] at h
  refine (Finset.sum_congr rfl fun G _ => ?_).trans (h.trans ?_)
  · rw [h2 G]
  · exact Finset.prod_congr rfl fun e _ => by ring

/-- A pair of distinct vertices is an edge with probability `pe e`. -/
theorem hetProb_mem_edgeSet (pe : Sym2 (Fin n) → ℝ) {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    hetProb pe {G | e ∈ G.edgeSet} = pe e := by
  classical
  have hmem : e ∈ vertexPairs n := Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
  have h := hetExpect_prod pe (fun _ => 1) (fun e' => if e' = e then 0 else 1)
  have h2 : ∀ G : Graph n, ({G | e ∈ G.edgeSet} : Set (Graph n)).indicator (1 : Graph n → ℝ) G =
      ∏ e' ∈ vertexPairs n, if e' ∈ G.edgeSet then (1 : ℝ) else if e' = e then 0 else 1 := by
    intro G
    by_cases hG : e ∈ G.edgeSet
    · rw [Finset.prod_eq_one]
      · simp [hG]
      · intro e' _
        split_ifs with h1 h2
        · rfl
        · exact absurd (h2 ▸ hG) h1
        · rfl
    · rw [Finset.prod_eq_zero hmem (by simp [hG])]
      simp [hG]
  rw [hetProb]
  refine (Finset.sum_congr rfl fun G _ => by rw [h2 G]).trans (h.trans ?_)
  rw [Finset.prod_eq_single_of_mem e hmem]
  · simp
  · intro e' _ hne
    simp [hne]

/-- **The expected edge count**: `E m = ∑_e p_e`, the sum over the pairs of distinct vertices
(`model def::laws`). -/
theorem sum_hetWeight_ncard (pe : Sym2 (Fin n) → ℝ) :
    ∑ G : Graph n, hetWeight pe G * (G.edgeSet.ncard : ℝ) = ∑ e ∈ vertexPairs n, pe e := by
  classical
  have h1 : ∀ G : Graph n, (G.edgeSet.ncard : ℝ) =
      ∑ e ∈ vertexPairs n, ({G | e ∈ G.edgeSet} : Set (Graph n)).indicator 1 G := by
    intro G
    rw [← ncard_vertexPairs_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ G.edgeSet <;> simp [he]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  exact hetProb_mem_edgeSet pe (Finset.mem_filter.1 he).2

/-- `linear lem::mean` step 3: `Pr[m > n + 2 μ] ≤ 2^(-n)` with `μ = ∑_e p_e`. -/
theorem hetProb_ncard_gt_le {pe : Sym2 (Fin n) → ℝ} (hpe : IsProbs pe) :
    hetProb pe {G | (n : ℝ) + 2 * ∑ e ∈ vertexPairs n, pe e < G.edgeSet.ncard} ≤
      ((2 : ℝ) ^ n)⁻¹ := by
  set μ := ∑ e ∈ vertexPairs n, pe e with hμ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun e he => (hpe e (Finset.mem_filter.1 he).2).1
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have hsub : {G : Graph n | (n : ℝ) + 2 * μ < G.edgeSet.ncard} ⊆
      {G | Real.exp (((n : ℝ) + 2 * μ) * Real.log 2) ≤ (2 : ℝ) ^ G.edgeSet.ncard} := by
    intro G hG
    have hG' : (n : ℝ) + 2 * μ < G.edgeSet.ncard := hG
    show Real.exp (((n : ℝ) + 2 * μ) * Real.log 2) ≤ (2 : ℝ) ^ G.edgeSet.ncard
    rw [hpow]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hG'.le (Real.log_pos one_lt_two).le)
  refine (hetProb_mono hpe hsub).trans ?_
  refine (hetProb_markov hpe (fun G => by positivity) (Real.exp_pos _)).trans ?_
  rw [hetExpect, sum_hetWeight_two_pow]
  have hprod : ∏ e ∈ vertexPairs n, (1 + pe e) ≤ Real.exp μ := by
    rw [hμ, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun e he => ?_) (fun e he => ?_)
    · linarith [(hpe e (Finset.mem_filter.1 he).2).1]
    · linarith [Real.add_one_le_exp (pe e)]
  rw [div_le_iff₀ (Real.exp_pos _)]
  refine hprod.trans ?_
  have h2 : ((2 : ℝ) ^ n)⁻¹ = Real.exp (-(n * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos]
  rw [h2, ← Real.exp_add, Real.exp_le_exp]
  have hl := half_lt_log_two
  nlinarith [mul_nonneg hμ0 (sub_nonneg.2 hl.le)]
end Random

end GraphLinear
