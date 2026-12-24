import GraphLinear.Random.Mixture
import GraphLinear.Random.SignedMass
import GraphLinear.Refine.ClassSizeTail
import GraphLinear.Refine.RectProduct
import GraphLinear.Refine.Selection
import GraphLinear.Refine.SquareExtract
import GraphLinear.Refine.StartExtract
import GraphLinear.Refine.StartRecord
import GraphLinear.Refine.StartSums
import GraphLinear.Refine.TwoRoundsCond

/-!
# The selection theorem and two rounds of refinement

The steps of refinement lem::atom, lem::start, lem::rectangles, lem::square and prop::two_rounds
are proved in their own modules. This module collects them into the step structures and states,
without hypotheses, the results used by the later sections:

* lem::atom: the atom bounds for signed sums of independent indicators;
* thm::selection: the selection fails with probability at most `exp(-c n)` under a fixed
  template, for independent edges with individual probabilities, for `G(n, p)`, and in the
  negligible form on the range `D ℓ ≤ n p`, `p ≤ 3/4`;
* prop::two_rounds: two full rounds leave a repeated colour with probability at most
  `C n³ exp(-c √(n p (1 - p)))`.
-/

namespace GraphLinear.Signed

open Real

/-- lem::atom, second bound, with `C₁ = 4`. -/
theorem signedMass_le_sqrt {a : ℕ} (ha : 1 ≤ a) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2)
    {ε : Fin a → ℤ} (hε : IsSigns ε) (k : ℤ) : signedMass a θ ε k ≤ 4 / √(a * θ) :=
  signedSteps.signedMass_le_sqrt ha h0 h1 hε k

/-- lem::atom, first bound with `c = 1/8`. -/
theorem signedMass_le_exp_min {a : ℕ} (ha : 1 ≤ a) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2)
    {ε : Fin a → ℤ} (hε : IsSigns ε) (k : ℤ) :
    signedMass a θ ε k ≤ exp (-(1 / 8) * min (a * θ) 1) :=
  signedSteps.signedMass_le_exp_min ha h0 h1 hε k

/-- lem::atom with the explicit constants `c = 1/8` and `C₁ = 4`. -/
theorem signedMass_le {a : ℕ} (ha : 1 ≤ a) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2)
    {ε : Fin a → ℤ} (hε : IsSigns ε) (k : ℤ) :
    signedMass a θ ε k ≤ min (exp (-(1 / 8) * min (a * θ) 1)) (4 / √(a * θ)) :=
  signedSteps.signedMass_le ha h0 h1 hε k

/-- lem::atom with absolute constants `c, C₁ > 0`. -/
theorem exists_atom_constants : ∃ c C₁ : ℝ, 0 < c ∧ 0 < C₁ ∧ ∀ a : ℕ, 1 ≤ a → ∀ θ : ℝ,
    0 < θ → θ ≤ 1 / 2 → ∀ ε : Fin a → ℤ, IsSigns ε → ∀ k : ℤ,
    signedMass a θ ε k ≤ min (exp (-c * min (a * θ) 1)) (C₁ / √(a * θ)) :=
  signedSteps.exists_atom_constants

/-- lem::atom, first bound for every parameter in `(0, 1)`. -/
theorem signedMass_le_exp {a : ℕ} (ha : 1 ≤ a) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {ε : Fin a → ℤ} (hε : IsSigns ε) (k : ℤ) :
    signedMass a θ ε k ≤ exp (-(1 / 8) * min (a * θ * (1 - θ)) 1) :=
  signedSteps.signedMass_le_exp ha h0 h1 hε k

end GraphLinear.Signed

namespace GraphLinear.Refine

open Finset Real Scales GraphLinear.Random

/-- The steps of refinement lem::start hold. -/
theorem startSteps : StartSteps :=
  ⟨start_step1_extract, start_step1_record, start_step1_sum, start_step2_extract,
    start_step2_record, start_step2_sum⟩

/-- The step of refinement lem::square holds. -/
theorem squareSteps : SquareSteps := ⟨square_extract⟩

/-- The steps of refinement thm::selection hold. -/
theorem selectionSteps_holds : SelectionSteps := ⟨flipSteps, startSteps, rectSteps, squareSteps⟩

/-- The steps of refinement prop::two_rounds hold. -/
theorem twoRoundsSteps : TwoRoundsSteps := ⟨tr_classSizes, tr_conditional⟩

/-- thm::selection under a fixed template: the selection fails with probability at most
`exp(-c n)` under the flips of rate `D ℓ / n`. -/
theorem selection_flip : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ T : Graph n,
    flipProb T (flipRate n) {G | selection G = none} ≤ exp (-c * n) :=
  selectionSteps_holds.selection_flip

/-- thm::selection: for independent edges with individual probabilities in
`[D ℓ / n, 1 - D ℓ / n]`, the selection fails with probability at most `exp(-c n)`. -/
theorem selection_het : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ pe : Sym2 (Fin n) → ℝ,
    (∀ e, ¬ e.IsDiag → flipRate n ≤ pe e ∧ pe e ≤ 1 - flipRate n) →
    hetProb pe {G | selection G = none} ≤ exp (-c * n) :=
  selectionSteps_holds.selection_het

/-- thm::selection for `G(n, p)` with `D ℓ ≤ n p ≤ n - D ℓ`. -/
theorem selection_gnp : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℝ, flipRate n ≤ p →
    p ≤ 1 - flipRate n → prob n p {G : Graph n | selection G = none} ≤ exp (-c * n) :=
  selectionSteps_holds.selection_gnp

/-- thm::selection for the measure `G(Fin n, p)` of Mathlib. -/
theorem selection_gnp_measure : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval,
    flipRate n ≤ p → (p : ℝ) ≤ 1 - flipRate n →
      (gnp n p).real {G : Graph n | selection G = none} ≤ exp (-c * n) :=
  selectionSteps_holds.selection_gnp_measure

/-- thm::selection in the form used by propagation def::range: the failure probability is
negligible uniformly over `D ℓ ≤ n p` and `p ≤ 3/4`. -/
theorem negligible_selection_fail (j : ℕ) :
    Negligible j (fun n (p : ℝ) => D * ℓ n ≤ n * p ∧ p ≤ 3 / 4)
      (fun n p => prob n p {G : Graph n | selection G = none}) :=
  selectionSteps_holds.negligible_selection_fail j

/-- prop::two_rounds for one pair: `Pr(c₂(x) = c₂(y)) ≤ C n exp(-c √(n p (1 - p)))`. -/
theorem tr_pair : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (p : ℝ), 0 < p → p < 1 →
    1 ≤ n * p * (1 - p) → ∀ x y : Fin n, x ≠ y →
    prob n p {G | rounds G 2 x = rounds G 2 y} ≤
      C * n * exp (-(c * √(n * p * (1 - p)))) :=
  twoRoundsSteps.tr_pair

/-- prop::two_rounds for every `n` and every `p ∈ [0, 1]`: the probability that two full rounds
leave a repeated colour is at most `C n³ exp(-c √(n p (1 - p)))`. -/
theorem two_rounds : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
    prob n p {G : Graph n | ¬ IsDiscrete (rounds G 2)} ≤
      C * n ^ 3 * exp (-(c * √(n * p * (1 - p)))) :=
  twoRoundsSteps.two_rounds

/-- prop::two_rounds for `n p ≥ 1` and `p ≤ 3/4`: the probability is at most
`C n³ exp(-c √(n p))`. -/
theorem two_rounds_np : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (p : ℝ), 1 ≤ n * p →
    p ≤ 3 / 4 →
    prob n p {G : Graph n | ¬ IsDiscrete (rounds G 2)} ≤ C * n ^ 3 * exp (-(c * √(n * p))) :=
  twoRoundsSteps.two_rounds_np

end GraphLinear.Refine
