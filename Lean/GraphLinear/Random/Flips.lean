import GraphLinear.Random.Negligible
import GraphLinear.Random.Subgraphs

/-!
# Independent flips

refinement def::flips. Under the flip law with template `T` and rate `θ`, every adjacency bit
of `T` is switched independently with probability `θ`: the law of `T ∆ F` with `F ∼ G(n, θ)`.
A law with independent edges of probabilities `pe e` is a mixture of flip laws: sampling the
template with the probabilities `(pe - θ) / (1 - 2θ)` and then flipping at rate `θ` gives back
the probabilities `pe` (`FlipSteps.mixture`). Hence a bound that holds uniformly over the
templates transfers to every law with edge probabilities in `[θ, 1 - θ]`, in particular to
`G(n, p)` for `θ ≤ p ≤ 1 - θ`. The rate used by the refinement is `q = λ / n` with the flip
scale `λ = D ℓ`; for large `n` it lies in `(0, 1/4]`.
-/

namespace GraphLinear.Random

open Finset Real Scales
open scoped symmDiff

variable {n : ℕ}

/-! ### The flip law -/

/-- The flip law with template `T`: the probability that `T ∆ F ∈ E` for `F ∼ G(n, θ)`, that is
every adjacency bit of `T` is switched independently with probability `θ`. -/
noncomputable def flipProb (T : Graph n) (θ : ℝ) (E : Set (Graph n)) : ℝ :=
  prob n θ {F | T ∆ F ∈ E}

/-- The expectation under the flip law with template `T`. -/
noncomputable def flipExpect (T : Graph n) (θ : ℝ) (g : Graph n → ℝ) : ℝ :=
  expect n θ (fun F => g (T ∆ F))

/-- With the empty template the flip law is `G(n, θ)`. -/
theorem flipProb_bot (θ : ℝ) (E : Set (Graph n)) : flipProb ⊥ θ E = prob n θ E := by
  simp [flipProb]

/-- Adjacency after the flips: `T ∆ F` and `T` differ exactly on the edges of `F`. -/
theorem symmDiff_adj (T F : Graph n) (x y : Fin n) :
    (T ∆ F).Adj x y ↔ ¬ (T.Adj x y ↔ F.Adj x y) := by
  rw [symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, SimpleGraph.sdiff_adj]
  tauto

theorem flipProb_mono {T : Graph n} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {E E' : Set (Graph n)}
    (h : E ⊆ E') : flipProb T θ E ≤ flipProb T θ E' :=
  prob_mono h0 h1 fun _ hF => h hF

theorem flipProb_union_le {T : Graph n} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (E E' : Set (Graph n)) : flipProb T θ (E ∪ E') ≤ flipProb T θ E + flipProb T θ E' :=
  prob_union_le h0 h1 _ _

theorem flipProb_empty (T : Graph n) (θ : ℝ) : flipProb T θ ∅ = 0 := by
  simp [flipProb, prob_empty]

theorem flipProb_iUnion_le {T : Graph n} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {ι : Type*}
    [Fintype ι] (S : ι → Set (Graph n)) :
    flipProb T θ (⋃ i, S i) ≤ ∑ i, flipProb T θ (S i) := by
  have h : {F : Graph n | T ∆ F ∈ ⋃ i, S i} = ⋃ i, {F | T ∆ F ∈ S i} := by
    ext F
    simp
  rw [flipProb, h]
  exact prob_iUnion_le h0 h1 _

theorem flipProb_biUnion_le {T : Graph n} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {ι : Type*}
    (s : Finset ι) (S : ι → Set (Graph n)) :
    flipProb T θ (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, flipProb T θ (S i) := by
  have h : {F : Graph n | T ∆ F ∈ ⋃ i ∈ s, S i} = ⋃ i ∈ s, {F | T ∆ F ∈ S i} := by
    ext F
    simp
  rw [flipProb, h]
  exact prob_biUnion_le h0 h1 s _

/-- Two exponentially small bounds add up to an exponentially small bound. -/
theorem exp_add_exp_le {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, exp (-c₁ * n) + exp (-c₂ * n) ≤ exp (-c * n) := by
  set m := min c₁ c₂ with hm_def
  have hm : 0 < m := lt_min h₁ h₂
  refine ⟨m / 2, by positivity, ⌈2 / m⌉₊, fun n hn => ?_⟩
  have hn' : 2 / m ≤ n := Nat.ceil_le.1 hn
  have hmn : 1 ≤ m / 2 * n := by
    have h := (div_le_iff₀ hm).1 hn'
    nlinarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 : exp (-c₁ * n) ≤ exp (-m * n) :=
    exp_le_exp.2 (by nlinarith [min_le_left c₁ c₂])
  have e2 : exp (-c₂ * n) ≤ exp (-m * n) :=
    exp_le_exp.2 (by nlinarith [min_le_right c₁ c₂])
  have hsplit : exp (-(m / 2) * n) = exp (-m * n) * exp (m / 2 * n) := by
    rw [← exp_add]
    ring_nf
  have h2 : 2 ≤ exp (m / 2 * n) := by linarith [add_one_le_exp (m / 2 * n)]
  have e3 : 2 * exp (-m * n) ≤ exp (-(m / 2) * n) := by
    rw [hsplit]
    nlinarith [exp_pos (-m * n)]
  linarith

open Classical in
/-- The number of pairs `(x, w) ∈ P × W` on which `G` differs from the template `T`; for
disjoint `P` and `W` these are the flips across `P` and `W` when `G = T ∆ F`. -/
noncomputable def crossFlips (T G : Graph n) (P W : Finset (Fin n)) : ℕ :=
  #((P ×ˢ W).filter (fun xw => ¬ (G.Adj xw.1 xw.2 ↔ T.Adj xw.1 xw.2)))

/-! ### Independent edges with individual probabilities -/

/-- The pairs of distinct vertices. -/
def vertexPairs (n : ℕ) : Finset (Sym2 (Fin n)) := univ.filter fun e => ¬ e.IsDiag

open Classical in
/-- The weight of `G` when each pair `e` of distinct vertices is an edge independently with
probability `pe e`. -/
noncomputable def hetWeight (pe : Sym2 (Fin n) → ℝ) (G : Graph n) : ℝ :=
  ∏ e ∈ vertexPairs n, if e ∈ G.edgeSet then pe e else 1 - pe e

/-- The probability of a set of graphs when the edges are independent with probabilities
`pe`. -/
noncomputable def hetProb (pe : Sym2 (Fin n) → ℝ) (S : Set (Graph n)) : ℝ :=
  ∑ G, hetWeight pe G * S.indicator 1 G

open Classical in
/-- The pairs of distinct vertices that are edges of `G` are the edges of `G`. -/
theorem ncard_vertexPairs_filter (G : Graph n) :
    #((vertexPairs n).filter (· ∈ G.edgeSet)) = G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp only [vertexPairs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨G.not_isDiag_of_mem_edgeSet h, h⟩⟩

/-- There are `n.choose 2` pairs of distinct vertices. -/
theorem card_vertexPairs : #(vertexPairs n) = n.choose 2 := by
  rw [← Set.ncard_coe_finset, ← ncard_edgeSet_top (n := n), SimpleGraph.edgeSet_top]
  congr 1
  ext e
  simp [vertexPairs]

/-- With a constant edge probability the weight is the weight of `G(n, p)`. -/
theorem hetWeight_const (p : ℝ) (G : Graph n) : hetWeight (fun _ => p) G = weight n p G := by
  classical
  rw [hetWeight, prod_ite, prod_const, prod_const, weight]
  have h2 := card_filter_add_card_filter_not (s := vertexPairs n) (· ∈ G.edgeSet)
  rw [card_vertexPairs] at h2
  have h1 := ncard_vertexPairs_filter G
  have hB : #((vertexPairs n).filter (fun e => ¬ e ∈ G.edgeSet)) =
      n.choose 2 - G.edgeSet.ncard := by
    omega
  rw [h1, hB]

/-- With a constant edge probability the law is `G(n, p)`. -/
theorem hetProb_const (p : ℝ) (S : Set (Graph n)) : hetProb (fun _ => p) S = prob n p S := by
  simp only [hetProb, prob, expect, hetWeight_const]

/-- The heterogeneous weights sum to one. -/
theorem sum_hetWeight (pe : Sym2 (Fin n) → ℝ) : ∑ G, hetWeight pe G = 1 := by
  classical
  have h1 : ∏ e ∈ vertexPairs n, (pe e + (1 - pe e)) = 1 := by simp
  rw [prod_add] at h1
  rw [← h1]
  refine sum_nbij' (fun G => (vertexPairs n).filter (· ∈ G.edgeSet))
    (fun t => SimpleGraph.fromEdgeSet ↑t) ?_ ?_ ?_ ?_ ?_
  · intro G _
    exact mem_powerset.2 (filter_subset _ _)
  · intro t _
    exact mem_univ _
  · intro G _
    ext a b
    simp only [SimpleGraph.fromEdgeSet_adj, coe_filter, vertexPairs, mem_filter, mem_univ, true_and,
      Set.mem_ofPred_eq, Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨G.ne_of_adj h, h⟩, G.ne_of_adj h⟩⟩
  · intro t ht
    rw [mem_powerset] at ht
    ext e
    simp only [mem_filter, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe]
    refine ⟨fun h => h.2.1, fun h => ⟨ht h, h, ?_⟩⟩
    exact (mem_filter.1 (ht h)).2
  · intro G _
    rw [hetWeight, prod_ite, filter_not]

/-- The heterogeneous weights are nonnegative when the probabilities of the pairs of distinct
vertices lie in `[0, 1]`. -/
theorem hetWeight_nonneg {pe : Sym2 (Fin n) → ℝ}
    (hpe : ∀ e, ¬ e.IsDiag → 0 ≤ pe e ∧ pe e ≤ 1) (G : Graph n) : 0 ≤ hetWeight pe G := by
  classical
  refine prod_nonneg fun e he => ?_
  have h := hpe e (mem_filter.1 he).2
  split_ifs
  · exact h.1
  · linarith [h.2]

/-- The template probability `(pe - θ) / (1 - 2θ)` of def::flips. -/
noncomputable def templateRate (θ : ℝ) (pe : Sym2 (Fin n) → ℝ) (e : Sym2 (Fin n)) : ℝ :=
  (pe e - θ) / (1 - 2 * θ)

/-- def::flips, the identity for one pair: a template edge survives the flips with probability
`1 - θ` and a template non-edge becomes an edge with probability `θ`. -/
theorem templateRate_identity {θ : ℝ} (hθ : 2 * θ ≠ 1) (pe : Sym2 (Fin n) → ℝ)
    (e : Sym2 (Fin n)) :
    templateRate θ pe e * (1 - θ) + (1 - templateRate θ pe e) * θ = pe e := by
  have h : 1 - 2 * θ ≠ 0 := sub_ne_zero.2 (Ne.symm hθ)
  have e1 : templateRate θ pe e * (1 - θ) + (1 - templateRate θ pe e) * θ =
      θ + templateRate θ pe e * (1 - 2 * θ) := by ring
  rw [e1, templateRate, div_mul_cancel₀ _ h]
  ring

/-- def::flips: the template probabilities lie in `[0, 1]` when `θ < 1/2` and
`θ ≤ pe e ≤ 1 - θ`. -/
theorem templateRate_mem_Icc {θ : ℝ} (h1 : θ < 1 / 2) {pe : Sym2 (Fin n) → ℝ}
    {e : Sym2 (Fin n)} (he : θ ≤ pe e ∧ pe e ≤ 1 - θ) :
    0 ≤ templateRate θ pe e ∧ templateRate θ pe e ≤ 1 := by
  have hd : 0 < 1 - 2 * θ := by linarith
  unfold templateRate
  constructor
  · exact div_nonneg (by linarith [he.1]) hd.le
  · rw [div_le_one hd]
    linarith [he.2]

/-- The step of def::flips taken as a hypothesis by the transfer below: the mixture identity.
Sampling the template with the probabilities `(pe - θ) / (1 - 2θ)` and then flipping at rate `θ`
gives the law with edge probabilities `pe` (a bijection `F ↦ T ∆ G` and the product over the
pairs). -/
structure FlipSteps : Prop where
  /-- def::flips, the mixture lemma, for every real `θ` with `2θ ≠ 1`. -/
  mixture : ∀ {n : ℕ} {θ : ℝ}, 2 * θ ≠ 1 → ∀ (pe : Sym2 (Fin n) → ℝ) (S : Set (Graph n)),
    hetProb pe S = ∑ T, hetWeight (templateRate θ pe) T * flipProb T θ S

/-- def::flips: an estimate uniform over templates transfers to every law with independent
edges of probabilities in `[θ, 1 - θ]`. -/
theorem FlipSteps.hetProb_le_of_flipProb_le (hF : FlipSteps) {θ ε : ℝ} (h1 : θ < 1 / 2)
    (pe : Sym2 (Fin n) → ℝ) (hpe : ∀ e, ¬ e.IsDiag → θ ≤ pe e ∧ pe e ≤ 1 - θ)
    (S : Set (Graph n)) (h : ∀ T : Graph n, flipProb T θ S ≤ ε) : hetProb pe S ≤ ε := by
  rw [hF.mixture (by linarith) pe S]
  have hw : ∀ T, 0 ≤ hetWeight (templateRate θ pe) T :=
    hetWeight_nonneg fun e he => templateRate_mem_Icc h1 (hpe e he)
  calc ∑ T, hetWeight (templateRate θ pe) T * flipProb T θ S
      ≤ ∑ T, hetWeight (templateRate θ pe) T * ε :=
        sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (h T) (hw T)
    _ = ε := by rw [← sum_mul, sum_hetWeight, one_mul]

/-- def::flips, the homogeneous case `G(n, p)` with `θ ≤ p ≤ 1 - θ`. -/
theorem FlipSteps.prob_le_of_flipProb_le (hF : FlipSteps) {θ ε p : ℝ} (h1 : θ < 1 / 2)
    (hp : θ ≤ p) (hp' : p ≤ 1 - θ) (S : Set (Graph n))
    (h : ∀ T : Graph n, flipProb T θ S ≤ ε) : prob n p S ≤ ε := by
  rw [← hetProb_const]
  exact hF.hetProb_le_of_flipProb_le h1 _ (fun _ _ => ⟨hp, hp'⟩) S h

end GraphLinear.Random

namespace GraphLinear.Refine

open Real Scales

/-! ### The flip rate of the refinement -/

/-- The flip scale `λ = D ℓ`. -/
noncomputable def flipScale (n : ℕ) : ℝ := D * ℓ n

/-- The flip rate `q = λ / n = D ℓ / n`. -/
noncomputable def flipRate (n : ℕ) : ℝ := flipScale n / n

/-- The flip scale is positive. -/
theorem flipScale_pos (n : ℕ) : 0 < flipScale n := by
  have := two_le_ℓ n
  have : (2 : ℝ) ≤ ℓ n := by exact_mod_cast this
  unfold flipScale
  have := D_pos
  positivity

/-- `n q = λ` for `n ≥ 1`. -/
theorem mul_flipRate {n : ℕ} (hn : 1 ≤ n) : n * flipRate n = flipScale n := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp [flipRate, mul_div_cancel₀ _ this]

/-- `ℓ ≤ b` from `n = 1` on. -/
theorem ℓ_le_b {n : ℕ} (hn : 1 ≤ n) : ℓ n ≤ b n := by
  have h1 := two_pow_ℓ_sub_one_le_b hn
  have h2 : ℓ n - 1 < 2 ^ (ℓ n - 1) := Nat.lt_two_pow_self
  have := two_le_ℓ n
  omega

/-- For sufficiently large `n`, `0 < q ≤ 1/4`; in particular `q < 1/2` (def::flips) and
`3/4 ≤ 1 - q`. -/
theorem flipRate_bounds : ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < flipRate n ∧ flipRate n ≤ 1 / 4 := by
  obtain ⟨N₁, h₁⟩ := exists_b_pow_le 2
  obtain ⟨N₂, h₂⟩ := exists_le_mul_b (4 * D) one_pos
  refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hℓb : (ℓ n : ℝ) ≤ b n := by exact_mod_cast ℓ_le_b (by omega)
  have hb2 := h₁ n (by omega)
  have hbD := h₂ n (by omega)
  have hD := D_pos
  have hℓ0 : (0 : ℝ) ≤ ℓ n := Nat.cast_nonneg _
  refine ⟨div_pos (flipScale_pos n) hn0, ?_⟩
  rw [flipRate, flipScale, div_le_iff₀ hn0]
  nlinarith [mul_le_mul_of_nonneg_left hℓb (by linarith : (0 : ℝ) ≤ 4 * D)]

end GraphLinear.Refine
