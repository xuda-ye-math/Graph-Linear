import GraphLinear.Trials.Atom
import GraphLinear.Trials.Bits

/-!
# The point mass bound given the other trials, and on a block of pairs

`model lem::tails`, third bound, in the forms in which it is used: the signed count of the
trials of `s` hits a target that depends only on the other trials with probability at most
`7 / √v` (`atom_le_variance_cond`, by conditioning on the other trials); with all rates of `s`
in `[τ, 1 - τ]` the bound is `10 / √(|s| τ)` (`atom_le_of_rates`). Through the bridge of
`Trials/Bits.lean` the same holds for the signed count of the edges of a block of pairs under
independent edges with individual probabilities, the target being determined by the other
pairs (`Random.hetProb_blockSum_eq_le`).
-/

namespace GraphLinear

open Finset

namespace Trials

open Random Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `lem::tails` (3) with a target that depends on the other trials: the form in which the
bound is used ("each row hits its target with probability `O(v^(-1/2))` given everything
else", anchors `lem::success` step S1, refinement `prop::two_rounds` step P8). -/
theorem atom_le_variance_cond {θ : ι → ℝ} (hθ : IsRates θ) (s : Finset ι) (ε : ι → ℤ)
    (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) (t : (ι → Bool) → ℤ) (ht : DetBy (↑s)ᶜ t)
    (hv : 0 < ∑ i ∈ s, θ i * (1 - θ i)) :
    prob θ {x | signedCount ε s x = t x} ≤ 7 / √(∑ i ∈ s, θ i * (1 - θ i)) := by
  have hw := weight_nonneg hθ
  have h1 : prob θ {x | signedCount ε s x = t x} =
      expect θ (condExpect θ s (Set.indicator {x | signedCount ε s x = t x} 1)) := by
    rw [expect_condExpect]
    rfl
  rw [h1]
  have key : ∀ x, condExpect θ s (Set.indicator {x | signedCount ε s x = t x} 1) x ≤
      7 / √(∑ i ∈ s, θ i * (1 - θ i)) := by
    intro x
    rw [condExpect_indicator_eq θ s (signedCount_detBy ε s) ht x]
    exact atom_le_variance hθ s ε hε (t x) hv
  refine (wexpect_mono hw key).trans_eq ?_
  rw [wexpect_const, sum_weight, one_mul]

/-- The consumer form: all rates of `s` in `[τ, 1 - τ]`, `0 < τ ≤ 1/2`: the signed count of
the `|s| ≥ 1` trials hits a target that depends on the other trials with probability at most
`10 / √(|s| τ)`. -/
theorem atom_le_of_rates {θ : ι → ℝ} (hθ : IsRates θ) (s : Finset ι) (hs : s.Nonempty) {τ : ℝ}
    (h0 : 0 < τ) (h1 : τ ≤ 1 / 2) (hτ : ∀ i ∈ s, τ ≤ θ i ∧ θ i ≤ 1 - τ) (ε : ι → ℤ)
    (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) (t : (ι → Bool) → ℤ) (ht : DetBy (↑s)ᶜ t) :
    prob θ {x | signedCount ε s x = t x} ≤ 10 / √(#s * τ) := by
  have hcard : (0 : ℝ) < #s := by exact_mod_cast Finset.card_pos.2 hs
  have hpos : 0 < (#s : ℝ) * τ := by positivity
  have hterm : ∀ i ∈ s, τ / 2 ≤ θ i * (1 - θ i) := by
    intro i hi
    have h := hτ i hi
    nlinarith [mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)]
  have hv : (#s : ℝ) * τ / 2 ≤ ∑ i ∈ s, θ i * (1 - θ i) := by
    have := Finset.card_nsmul_le_sum s (fun i => θ i * (1 - θ i)) (τ / 2) hterm
    rw [nsmul_eq_mul] at this
    linarith
  have hvpos : 0 < ∑ i ∈ s, θ i * (1 - θ i) := by linarith
  refine (atom_le_variance_cond hθ s ε hε t ht hvpos).trans ?_
  rw [div_le_div_iff₀ (sqrt_pos.2 hvpos) (sqrt_pos.2 hpos)]
  have hA : √((#s : ℝ) * τ) ≤ √(2 * ∑ i ∈ s, θ i * (1 - θ i)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hB : √(2 * ∑ i ∈ s, θ i * (1 - θ i)) = √2 * √(∑ i ∈ s, θ i * (1 - θ i)) :=
    Real.sqrt_mul (by norm_num) _
  have hC : √(2 : ℝ) ≤ 10 / 7 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hD : 0 ≤ √(∑ i ∈ s, θ i * (1 - θ i)) := Real.sqrt_nonneg _
  nlinarith

end Trials

namespace Random

variable {n : ℕ}

/-- **The atom bound on a block of pairs under independent edges** (the graph form of
`Trials.atom_le_of_rates`; extends `expectOn_blockSum_eq_le` from the flip laws to individual
probabilities): if the pairs of the block `K` have probabilities in `[τ, 1 - τ]`,
`0 < τ ≤ 1/2`, then the signed count of the edges in `K` equals a target determined by the
other pairs with probability at most `10 / √(|K| τ)`. -/
theorem hetProb_blockSum_eq_le {pe : Sym2 (Fin n) → ℝ} (hpe : IsProbs pe) (K : Graph n)
    (hK : 1 ≤ K.edgeSet.ncard) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 2)
    (hτ : ∀ e ∈ K.edgeSet, τ ≤ pe e ∧ pe e ≤ 1 - τ) (s : Sym2 (Fin n) → ℤ)
    (hs : ∀ e ∈ K.edgeSet, s e = 1 ∨ s e = -1) (t : Graph n → ℤ) (ht : DeterminedBy Kᶜ t) :
    hetProb pe {G | blockSum K s G = t G} ≤ 10 / √(K.edgeSet.ncard * τ) := by
  classical
  set S : Finset (Pair n) := univ.filter fun e => e.1 ∈ K.edgeSet with hS
  have hmemS : ∀ e : Pair n, e ∈ S ↔ e.1 ∈ K.edgeSet := fun e => by simp [hS]
  have hcard : #S = K.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun e _ => e.1) (fun e he => by simpa using (hmemS e).1 he)
      (fun e _ e' _ h => Subtype.ext h) fun e he => ?_
    have he' : e ∈ K.edgeSet := by simpa using he
    exact ⟨⟨e, K.not_isDiag_of_mem_edgeSet he'⟩, (hmemS _).2 he', rfl⟩
  have hsum : ∀ x : Pair n → Bool,
      blockSum K s (ofBits x) = Trials.signedCount (fun e : Pair n => s e.1) S x := by
    intro x
    unfold blockSum Trials.signedCount
    symm
    refine Finset.sum_bij (fun e _ => e.1) (fun e he => by simpa using (hmemS e).1 he)
      (fun e _ e' _ h => Subtype.ext h) (fun e he => ?_) fun e _ => ?_
    · have he' : e ∈ K.edgeSet := by simpa using he
      exact ⟨⟨e, K.not_isDiag_of_mem_edgeSet he'⟩, (hmemS _).2 he', rfl⟩
    · have h := mem_edgeSet_ofBits x e
      by_cases hx : x e = true
      · simp [hx, h.2 hx]
      · have : e.1 ∉ (ofBits x).edgeSet := fun h' => hx (h.1 h')
        simp [hx, this]
  have hset : {x : Pair n → Bool | ofBits x ∈ {G : Graph n | blockSum K s G = t G}} =
      {x | Trials.signedCount (fun e : Pair n => s e.1) S x = t (ofBits x)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [hsum x]
  have ht' : Trials.DetBy (↑S)ᶜ (fun x => t (ofBits x)) := by
    refine ((determinedBy_iff_detBy Kᶜ t).1 ht).mono fun e he => ?_
    have he' : e.1 ∈ Kᶜ.edgeSet := he
    have hn : e.1 ∉ K.edgeSet := fun h =>
      Set.disjoint_left.1 (SimpleGraph.disjoint_edgeSet.2 disjoint_compl_left) he' h
    simpa [hmemS] using hn
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  rw [hetProb_eq_prob, hset, ← hcard]
  exact Trials.atom_le_of_rates (isRates_of_isProbs hpe) S hne h0 h1
    (fun e he => hτ e.1 ((hmemS e).1 he)) _ (fun e he => hs e.1 ((hmemS e).1 he)) _ ht'

end Random

end GraphLinear
