import GraphLinear.Random.Exposure
import GraphLinear.Random.SignedMass

/-!
# Signed counts of the edges in a block

For a block of pairs `K` and signs `s` on its pairs, the signed count
`blockSum K s F = ∑_{e ∈ K} s e [e ∈ F]` is determined by the pairs of `K`. Enumerating the
pairs of `K` identifies the subgraphs of `K` with the `0/1` vectors of length `|E(K)|`, and the
restriction of `G(n, θ)` to `K` with independent Bernoulli(θ) coordinates. Hence, given the
pairs outside `K`, the signed count equals a target determined by these pairs with probability
equal to a point mass of a signed sum, and lem::atom bounds it:
`min(exp(-min(|K| θ, 1) / 8), 4 / √(|K| θ))` for `0 < θ ≤ 1/2`, and
`exp(-min(|K| θ (1 - θ), 1) / 8)` for `0 < θ < 1`.
-/

namespace GraphLinear.Random

open Finset Real

variable {n : ℕ}

open Classical in
/-- The pairs of a block `K` as a finite set. -/
noncomputable def blockPairs (K : Graph n) : Finset (Sym2 (Fin n)) :=
  univ.filter (· ∈ K.edgeSet)

theorem mem_blockPairs {K : Graph n} {e : Sym2 (Fin n)} : e ∈ blockPairs K ↔ e ∈ K.edgeSet := by
  classical
  simp [blockPairs]

/-- A block `K` has `|E(K)|` pairs. -/
theorem card_blockPairs (K : Graph n) : #(blockPairs K) = K.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp [mem_blockPairs]

open Classical in
/-- The signed count as a sum over the pairs of the block. -/
theorem blockSum_eq (K : Graph n) (s : Sym2 (Fin n) → ℤ) (F : Graph n) :
    blockSum K s F = ∑ e ∈ blockPairs K, if e ∈ F.edgeSet then s e else 0 := by
  rw [blockSum]
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  simp [mem_blockPairs]

/-- The signed count of a block is determined by the pairs of the block. -/
theorem determinedBy_blockSum (K : Graph n) (s : Sym2 (Fin n) → ℤ) :
    DeterminedBy K (blockSum K s) := by
  classical
  intro F F' h
  have h' := congrArg SimpleGraph.edgeSet h
  simp only [SimpleGraph.edgeSet_inf] at h'
  rw [blockSum_eq, blockSum_eq]
  refine sum_congr rfl fun e he => ?_
  have hK := mem_blockPairs.1 he
  have hiff : e ∈ F.edgeSet ↔ e ∈ F'.edgeSet := by
    have := Set.ext_iff.1 h' e
    simp only [Set.mem_inter_iff] at this
    tauto
  by_cases hF : e ∈ F.edgeSet
  · simp [hF, hiff.1 hF]
  · simp [hF, mt hiff.2 hF]

/-- The signed count over two disjoint blocks is the sum of the signed counts. -/
theorem blockSum_sup {K₁ K₂ : Graph n} (h : Disjoint K₁ K₂) (s : Sym2 (Fin n) → ℤ)
    (F : Graph n) : blockSum (K₁ ⊔ K₂) s F = blockSum K₁ s F + blockSum K₂ s F := by
  classical
  have hu : blockPairs (K₁ ⊔ K₂) = blockPairs K₁ ∪ blockPairs K₂ := by
    ext e
    simp [mem_blockPairs, SimpleGraph.edgeSet_sup]
  have hd : Disjoint (blockPairs K₁) (blockPairs K₂) := by
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    exact Set.disjoint_left.1 (SimpleGraph.disjoint_edgeSet.2 h) (mem_blockPairs.1 h₁)
      (mem_blockPairs.1 h₂)
  rw [blockSum_eq, blockSum_eq, blockSum_eq, hu, sum_union hd]

/-- The signed count depends only on the signs of the pairs of the block. -/
theorem blockSum_congr {K : Graph n} {s s' : Sym2 (Fin n) → ℤ}
    (h : ∀ e ∈ K.edgeSet, s e = s' e) (F : Graph n) : blockSum K s F = blockSum K s' F := by
  classical
  rw [blockSum_eq, blockSum_eq]
  exact sum_congr rfl fun e he => by rw [h e (mem_blockPairs.1 he)]

/-- Opposite signs give the opposite signed count. -/
theorem blockSum_neg (K : Graph n) (s : Sym2 (Fin n) → ℤ) (F : Graph n) :
    blockSum K (fun e => -s e) F = -blockSum K s F := by
  classical
  rw [blockSum_eq, blockSum_eq, ← sum_neg_distrib]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp

/-! ### Subgraphs of a block as `0/1` vectors -/

open Classical in
/-- The `0/1` vector over the enumerated pairs of `K` of a graph: `1` at the edges. -/
noncomputable def toVec (K A : Graph n) : Fin #(blockPairs K) → Bool := fun i =>
  decide (((blockPairs K).equivFin.symm i : Sym2 (Fin n)) ∈ A.edgeSet)

/-- The subgraph of `K` with the edges at which a `0/1` vector over the enumerated pairs of
`K` is `1`. -/
def ofVec (K : Graph n) (x : Fin #(blockPairs K) → Bool) : Graph n :=
  SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ blockPairs K, x ((blockPairs K).equivFin ⟨e, h⟩) = true}

theorem ofVec_le (K : Graph n) (x : Fin #(blockPairs K) → Bool) : ofVec K x ≤ K := by
  rw [ofVec, SimpleGraph.fromEdgeSet_le]
  rintro e ⟨⟨h, -⟩, -⟩
  exact mem_blockPairs.1 h

theorem ofVec_toVec {K A : Graph n} (hA : A ≤ K) : ofVec K (toVec K A) = A := by
  rw [← SimpleGraph.edgeSet_inj, ofVec, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [toVec, Equiv.symm_apply_apply, decide_eq_true_eq, Set.mem_sdiff,
    Set.mem_ofPred_eq, Sym2.mem_diagSet]
  constructor
  · rintro ⟨⟨-, h⟩, -⟩
    exact h
  · intro h
    exact ⟨⟨mem_blockPairs.2 (SimpleGraph.edgeSet_mono hA h), h⟩,
      A.not_isDiag_of_mem_edgeSet h⟩

theorem toVec_ofVec (K : Graph n) (x : Fin #(blockPairs K) → Bool) :
    toVec K (ofVec K x) = x := by
  funext i
  have hK : ((blockPairs K).equivFin.symm i : Sym2 (Fin n)) ∈ K.edgeSet :=
    mem_blockPairs.1 ((blockPairs K).equivFin.symm i).2
  simp only [toVec, ofVec, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
    Sym2.mem_diagSet, Subtype.coe_eta, Equiv.apply_symm_apply, K.not_isDiag_of_mem_edgeSet hK,
    not_false_eq_true, and_true]
  cases x i <;> simp

open Classical in
/-- The weight of the vector of a subgraph is its weight in the restriction of `G(n, θ)` to the
block. -/
theorem bernWeight_toVec {K A : Graph n} (hA : A ≤ K) (θ : ℝ) :
    Signed.bernWeight θ (toVec K A) = weightOn θ K A := by
  have h1 : Signed.bernWeight θ (toVec K A) =
      ∏ e ∈ blockPairs K, if e ∈ A.edgeSet then θ else 1 - θ := by
    rw [Signed.bernWeight,
      ← prod_coe_sort (blockPairs K) (fun e => if e ∈ A.edgeSet then θ else 1 - θ)]
    refine (Fintype.prod_equiv (blockPairs K).equivFin _ _ fun e => ?_).symm
    simp [toVec]
  have hf : (blockPairs K).filter (· ∈ A.edgeSet) = blockPairs A := by
    ext e
    simp only [mem_filter, mem_blockPairs]
    exact ⟨fun h => h.2, fun h => ⟨SimpleGraph.edgeSet_mono hA h, h⟩⟩
  have hc := card_filter_add_card_filter_not (s := blockPairs K) (· ∈ A.edgeSet)
  rw [hf, card_blockPairs, card_blockPairs] at hc
  rw [h1, prod_ite, prod_const, prod_const, hf, card_blockPairs, weightOn]
  congr 2
  omega

open Classical in
/-- The signed sum of the vector of a subgraph is its signed count. -/
theorem signedSum_toVec (K A : Graph n) (s : Sym2 (Fin n) → ℤ) :
    Signed.signedSum (fun i => s ((blockPairs K).equivFin.symm i)) (toVec K A) =
      blockSum K s A := by
  rw [Signed.signedSum, blockSum_eq,
    ← sum_coe_sort (blockPairs K) (fun e => if e ∈ A.edgeSet then s e else 0)]
  refine (Fintype.sum_equiv (blockPairs K).equivFin _ _ fun e => ?_).symm
  simp [toVec]

/-- The restriction of `G(n, θ)` to the block `K`: the signed count equals `c` with
probability equal to a point mass of a signed sum of `|E(K)|` independent Bernoulli(θ)
indicators. -/
theorem sum_weightOn_blockSum (K : Graph n) (s : Sym2 (Fin n) → ℤ) (θ : ℝ) (c : ℤ) :
    ∑ A ∈ subgraphs K, weightOn θ K A * (if blockSum K s A = c then 1 else 0) =
      Signed.signedMass #(blockPairs K) θ (fun i => s ((blockPairs K).equivFin.symm i)) c := by
  rw [Signed.signedMass]
  refine sum_nbij' (toVec K) (ofVec K) (fun _ _ => mem_univ _)
    (fun x _ => mem_subgraphs.2 (ofVec_le K x)) (fun A hA => ofVec_toVec (mem_subgraphs.1 hA))
    (fun x _ => toVec_ofVec K x) fun A hA => ?_
  rw [signedSum_toVec, bernWeight_toVec (mem_subgraphs.1 hA)]
  split_ifs <;> simp

/-- Given the pairs outside the block `K`, the signed count equals a target determined by these
pairs with probability equal to a point mass of a signed sum. -/
theorem expectOn_blockSum_eq_signedMass (K : Graph n) (s : Sym2 (Fin n) → ℤ) {t : Graph n → ℤ}
    (ht : DeterminedBy Kᶜ t) (θ : ℝ) (G : Graph n) :
    expectOn θ K (Set.indicator {F | blockSum K s F = t F} 1) G =
      Signed.signedMass #(blockPairs K) θ (fun i => s ((blockPairs K).equivFin.symm i))
        (t G) := by
  rw [← sum_weightOn_blockSum, expectOn]
  refine sum_congr rfl fun A hA => ?_
  rw [mem_subgraphs] at hA
  have e₁ : blockSum K s (A ⊔ G \ K) = blockSum K s A := by
    refine determinedBy_blockSum K s _ _ (inf_eq_inf_iff.mpr fun u v hK => ?_)
    simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
    tauto
  have e₂ : t (A ⊔ G \ K) = t G := by
    refine ht _ _ (inf_eq_inf_iff.mpr fun u v hK => ?_)
    simp only [SimpleGraph.compl_adj] at hK
    simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
    have := @hA u v
    tauto
  congr 1
  by_cases hc : blockSum K s A = t G <;> simp [e₁, e₂, hc]

theorem isSigns_of_block {K : Graph n} {s : Sym2 (Fin n) → ℤ}
    (hs : ∀ e ∈ K.edgeSet, s e = 1 ∨ s e = -1) :
    Signed.IsSigns (fun i => s ((blockPairs K).equivFin.symm i)) := fun i =>
  hs _ (mem_blockPairs.1 ((blockPairs K).equivFin.symm i).2)

/-- lem::atom on a block of pairs of `G(n, θ)`, conditionally on the pairs outside the block:
for every configuration `G` of the other pairs and every integer target `t` determined by them,
the signed count equals the target with probability at most
`min(exp(-min(|K| θ, 1) / 8), 4 / √(|K| θ))`. -/
theorem expectOn_blockSum_eq_le (hS : Signed.SignedSteps) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ ≤ 1 / 2) (K : Graph n) (hK : 1 ≤ K.edgeSet.ncard) (s : Sym2 (Fin n) → ℤ)
    (hs : ∀ e ∈ K.edgeSet, s e = 1 ∨ s e = -1) (t : Graph n → ℤ) (ht : DeterminedBy Kᶜ t)
    (G : Graph n) :
    expectOn θ K (Set.indicator {F | blockSum K s F = t F} 1) G ≤
      min (exp (-(1 / 8) * min (K.edgeSet.ncard * θ) 1)) (4 / √(K.edgeSet.ncard * θ)) := by
  rw [expectOn_blockSum_eq_signedMass K s ht, ← card_blockPairs]
  exact hS.signedMass_le (by rwa [card_blockPairs]) h0 h1 (isSigns_of_block hs) _

/-- The same for every parameter in `(0, 1)`, with the first bound only. -/
theorem expectOn_blockSum_eq_le_exp (hS : Signed.SignedSteps) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (K : Graph n) (hK : 1 ≤ K.edgeSet.ncard) (s : Sym2 (Fin n) → ℤ)
    (hs : ∀ e ∈ K.edgeSet, s e = 1 ∨ s e = -1) (t : Graph n → ℤ) (ht : DeterminedBy Kᶜ t)
    (G : Graph n) :
    expectOn θ K (Set.indicator {F | blockSum K s F = t F} 1) G ≤
      exp (-(1 / 8) * min (K.edgeSet.ncard * θ * (1 - θ)) 1) := by
  rw [expectOn_blockSum_eq_signedMass K s ht, ← card_blockPairs]
  exact hS.signedMass_le_exp (by rwa [card_blockPairs]) h0 h1 (isSigns_of_block hs) _

end GraphLinear.Random
