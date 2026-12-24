import GraphLinear.Random.Mixture
import GraphLinear.Trials.Bits
import GraphLinear.Trials.Layers

/-!
# Flips, layers and choices for graphs with independent edges

The flip law of a template is a law of independent edges (`flipProb_eq_hetProb`); a law of
independent edges is a combination of layers of elementary bits on the pairs
(`hetProb_eq_layers`, `anchors lem::tree`, part 1); a relative bound for the flip law of every
template holds for every law with edge probabilities in `[θ, 1 - θ]`
(`hetProb_inter_le_of_flipProb`); and a bound can be split by the value of a choice
(`hetProb_le_of_choice`).
-/

namespace GraphLinear

open Finset

namespace Random

variable {n : ℕ}

open Classical in
/-- The flip law of a template is a law of independent edges: the edges of `T` are kept with
probability `1 - θ` and the other pairs become edges with probability `θ`. -/
theorem flipProb_eq_hetProb (T : Graph n) (θ : ℝ) (S : Set (Graph n)) :
    flipProb T θ S = hetProb (fun e => if e ∈ T.edgeSet then 1 - θ else θ) S := by
  rw [flipProb_eq_sum, hetProb]
  refine Finset.sum_congr rfl fun G _ => ?_
  congr 1
  rw [← hetWeight_const, hetWeight, hetWeight]
  refine Finset.prod_congr rfl fun e _ => ?_
  have h3 := mem_edgeSet_symmDiff T G e
  by_cases h1 : e ∈ T.edgeSet <;> by_cases h2 : e ∈ G.edgeSet <;> simp_all

/-- **The representation by layers** (`anchors lem::tree`, part 1): for `q = α + β/2 - α β`
with `2 q ≠ 1`, a graph with independent edges of probabilities `pe` is `ξ xor (μ and φ) xor υ`
for independent layers of bits on the pairs: auxiliary bits of rate `α`, a mask of rate `β`,
fair bits, and remaining bits of the rates `(pe - q) / (1 - 2 q)` (`templateRate q pe`). An
identity for arbitrary reals; the rates are probabilities when `0 ≤ α, β ≤ 1`, `q < 1/2` and
`q ≤ pe ≤ 1 - q` (`templateRate_mem_Icc`). -/
theorem hetProb_eq_layers {α β : ℝ} (hq : 2 * Trials.layerBase α β ≠ 1)
    (pe : Sym2 (Fin n) → ℝ) (S : Set (Graph n)) :
    hetProb pe S =
      Trials.prob (Trials.layerRates α β
          (fun e : Pair n => templateRate (Trials.layerBase α β) pe e.1))
        {y | ofBits (Trials.combine y) ∈ S} := by
  have h := Trials.prob_layers α β
    (fun e : Pair n => templateRate (Trials.layerBase α β) pe e.1) {x | ofBits x ∈ S}
  rw [hetProb_eq_prob]
  refine Eq.trans ?_ h.symm
  congr 1
  funext e
  have hne : 1 - 2 * Trials.layerBase α β ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
  unfold templateRate
  rw [div_mul_cancel₀ _ hne]
  ring

/-- **The mixture over templates with a relative bound**: a bound of the form
`Pr(E ∩ A) ≤ ε Pr(A) + δ` that holds for the flip law of every template holds for every law
with independent edges of probabilities in `[θ, 1 - θ]`. With `A = Set.univ` this is
`FlipSteps.hetProb_le_of_flipProb_le`. -/
theorem hetProb_inter_le_of_flipProb {θ ε δ : ℝ} (h1 : θ < 1 / 2) (pe : Sym2 (Fin n) → ℝ)
    (hpe : ∀ e, ¬ e.IsDiag → θ ≤ pe e ∧ pe e ≤ 1 - θ) (E A : Set (Graph n))
    (h : ∀ T : Graph n, flipProb T θ (E ∩ A) ≤ ε * flipProb T θ A + δ) :
    hetProb pe (E ∩ A) ≤ ε * hetProb pe A + δ := by
  have hθ : 2 * θ ≠ 1 := fun h' => by linarith
  rw [hetProb_eq_mixture hθ pe (E ∩ A), hetProb_eq_mixture hθ pe A]
  have hw : ∀ T, 0 ≤ hetWeight (templateRate θ pe) T :=
    hetWeight_nonneg fun e he => templateRate_mem_Icc h1 (hpe e he)
  refine (Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (h T) (hw T)).trans_eq ?_
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_hetWeight, one_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun T _ => by ring

/-- **The split by the value of a choice for graphs** (`anchors lem::success` step S3): if
for every value `c` of a choice (a candidate side) the part of `E` on which the choice is `c`
has probability at most `ε Pr(choice = c) + δ c`, then `Pr(E) ≤ ε + ∑ δ c`. Every term may be
bounded with its own representation of the law (`hetProb_inter_le_of_flipProb` with a rate
depending on `c`, `hetProb_eq_layers`). -/
theorem hetProb_le_of_choice {γ : Type*} [DecidableEq γ] (pe : Sym2 (Fin n) → ℝ)
    (choice : Graph n → γ) (E : Set (Graph n)) {ε : ℝ} (δ : γ → ℝ)
    (h : ∀ c, hetProb pe (E ∩ {G | choice G = c}) ≤ ε * hetProb pe {G | choice G = c} + δ c) :
    hetProb pe E ≤ ε + ∑ c ∈ univ.image choice, δ c := by
  have h2 := wprob_le_of_choice (hetWeight pe) choice E δ h
  rw [sum_hetWeight, mul_one] at h2
  exact h2

end Random

end GraphLinear
