import GraphLinear.Random.Bridge
import GraphLinear.Refine.Square
import GraphLinear.Refine.Start

/-!
# Few nonsingletons after selection

refinement thm::selection: for independent edges with individual probabilities in
`[Dℓ/n, 1 - Dℓ/n]`, the selection phase fails with probability at most `exp(-cn)`; on success
at most `δ n` vertices lie in nonsingleton cells, on every input (`selection_nonsingletons`).

Deterministic part: if the first size test passes and no squaring fails (the complement of the
bad event of lem::square), the loop succeeds, by induction along the loop with the feasibility
and the shape of completed selections of lem::cost. Probabilistic part: under every flip law at
rate `q = Dℓ/n`, the first test fails with probability `exp(-cn)` (lem::start) and the bad
event of lem::square has probability `exp(-cn)`; the mixture lemma of def::flips transfers the
bound to independent edges. The steps of def::flips, lem::start, lem::rectangles and lem::square
taken as hypotheses are collected in `SelectionSteps`.
-/

namespace GraphLinear.Refine

open Finset Real Scales GraphLinear.Random

variable {n : ℕ}

/-- thm::selection, the deterministic induction along the loop: outside the bad event of
lem::square, a passed size test at a scale `z ≥ n` or `ℓ⁶ ≤ z < n` on a colouring that refines
the degree partition leads to success (lem::cost feasibility and shape of the selection, then
lem::square for the next test). -/
theorem selectFrom_isSome_of_good {G : Graph n} (hn : 1 ≤ n) (hG : ¬ SquareBad G)
    (c : Fin n → ℕ) (z : ℕ) (hc : Refines c (rounds G 1)) (hz : n ≤ z ∨ ℓ n ^ 6 ≤ z ∧ z < n)
    (hT : SizeTest c z) : ((selectFrom G c z).1).isSome := by
  by_cases hnz : n ≤ z
  · rw [selectFrom_of_le hT hnz]
    rfl
  · have hz' : ℓ n ^ 6 ≤ z ∧ z < n := hz.resolve_left hnz
    have h64 : 2 ≤ ℓ n ^ 6 := le_trans (two_le_ℓ n) (Nat.le_self_pow (by norm_num) _)
    have hz1 : ¬ z ≤ 1 := by omega
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 (selectCells_isSome hn hc hT)
    obtain ⟨hU, hsmall, hA1, -⟩ := selectCells_spec hA
    have hℓz : ℓ n ≤ z := le_trans (Nat.le_self_pow (by norm_num) _) hz'.1
    have hA2 := selectCells_card_lt hA hℓz
    have hT' : SizeTest (refineBy G c A) (min n (z ^ 2)) := by
      by_contra hbad
      exact hG ⟨z, hz'.1, hz'.2, c, A, hU, fun v hv => (hsmall v hv).1, hA1, hA2.le, hbad⟩
    have hz'' : n ≤ min n (z ^ 2) ∨ ℓ n ^ 6 ≤ min n (z ^ 2) ∧ min n (z ^ 2) < n := by
      rcases le_or_gt n (z ^ 2) with h2 | h2
      · exact Or.inl (min_eq_left h2).ge
      · rw [min_eq_right h2.le]
        exact Or.inr ⟨le_trans hz'.1 (Nat.le_self_pow (by norm_num) z), h2⟩
    rw [selectFrom_of_selectCells_some hT hnz hz1 hA]
    exact selectFrom_isSome_of_good hn hG (refineBy G c A) (min n (z ^ 2))
      ((refineBy_refines G c A).trans hc) hz'' hT'
termination_by n - z
decreasing_by
  have h2 : z * 2 ≤ z ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left z (by omega)
  omega

/-- thm::selection, deterministic part: if the first test passes and the bad event of
lem::square does not occur, the selection succeeds. This holds for every `n`. -/
theorem selection_isSome_of_good (G : Graph n) (hT : SizeTest (rounds G 2) (startScale n))
    (hS : ¬ SquareBad G) : (selection G).isSome := by
  by_cases hn : n ≤ 1
  · rw [selection_of_le_one G hn]
    rfl
  · refine selectFrom_isSome_of_good (by omega) hS _ _ (rounds_two_refines G) ?_ hT
    unfold startScale
    rcases le_or_gt n (ℓ n ^ 6) with h | h
    · exact Or.inl (min_eq_left h).ge
    · exact Or.inr (by rw [min_eq_right h.le]; exact ⟨le_rfl, h⟩)

/-- The steps of def::flips, lem::start, lem::rectangles and lem::square taken as hypotheses by
the probability bounds of thm::selection. -/
structure SelectionSteps : Prop where
  flips : FlipSteps
  start : StartSteps
  rect : RectSteps
  square : SquareSteps

namespace SelectionSteps

variable (hS : SelectionSteps)
include hS

/-- thm::selection under a fixed template (lem::start and lem::square). -/
theorem selection_flip : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ T : Graph n,
    flipProb T (flipRate n) {G | selection G = none} ≤ exp (-c * n) := by
  obtain ⟨c₁, hc₁, N₁, h₁⟩ := hS.start.start
  obtain ⟨c₂, hc₂, N₂, h₂⟩ := hS.square.square hS.rect
  obtain ⟨N₄, h₄⟩ := flipRate_bounds
  obtain ⟨c, hc, N₅, h₅⟩ := exp_add_exp_le hc₁ hc₂
  refine ⟨c, hc, max (max N₁ N₂) (max N₄ N₅), fun n hn T => ?_⟩
  obtain ⟨hq0, hq1⟩ := h₄ n (by omega)
  have hsub : {G : Graph n | selection G = none} ⊆
      {G | ¬ SizeTest (rounds G 2) (startScale n)} ∪ {G | SquareBad G} := by
    intro G hG
    by_contra hc'
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc'
    have h := selection_isSome_of_good G hc'.1 hc'.2
    rw [Set.mem_ofPred_eq] at hG
    rw [hG] at h
    exact absurd h (by simp)
  calc flipProb T (flipRate n) {G | selection G = none}
      ≤ flipProb T (flipRate n) ({G | ¬ SizeTest (rounds G 2) (startScale n)} ∪
          {G | SquareBad G}) := flipProb_mono hq0.le (by linarith) hsub
    _ ≤ _ := flipProb_union_le hq0.le (by linarith) _ _
    _ ≤ exp (-c₁ * n) + exp (-c₂ * n) := add_le_add (h₁ n (by omega) T) (h₂ n (by omega) T)
    _ ≤ exp (-c * n) := h₅ n (by omega)

/-- thm::selection: for independent edges with individual probabilities in
`[Dℓ/n, 1 - Dℓ/n]`, the selection fails with probability at most `exp(-cn)`. On success at most
`δ n` vertices lie in nonsingleton cells (`selection_nonsingletons`, every input). -/
theorem selection_het : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ pe : Sym2 (Fin n) → ℝ,
    (∀ e, ¬ e.IsDiag → flipRate n ≤ pe e ∧ pe e ≤ 1 - flipRate n) →
    hetProb pe {G | selection G = none} ≤ exp (-c * n) := by
  obtain ⟨c, hc, N, hN⟩ := hS.selection_flip
  obtain ⟨N', hN'⟩ := flipRate_bounds
  refine ⟨c, hc, max N N', fun n hn pe hpe => ?_⟩
  obtain ⟨_, hq1⟩ := hN' n (by omega)
  exact hS.flips.hetProb_le_of_flipProb_le (by linarith) pe hpe _ (hN n (by omega))

/-- thm::selection for `G(n, p)` with `Dℓ ≤ np ≤ n - Dℓ`. -/
theorem selection_gnp : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℝ, flipRate n ≤ p →
    p ≤ 1 - flipRate n → prob n p {G : Graph n | selection G = none} ≤ exp (-c * n) := by
  obtain ⟨c, hc, N, hN⟩ := hS.selection_het
  exact ⟨c, hc, N, fun n hn p h1 h2 => by
    rw [← hetProb_const]
    exact hN n hn _ fun _ _ => ⟨h1, h2⟩⟩

/-- thm::selection for the measure `G(Fin n, p)` of Mathlib. -/
theorem selection_gnp_measure : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval,
    flipRate n ≤ p → (p : ℝ) ≤ 1 - flipRate n →
      (gnp n p).real {G : Graph n | selection G = none} ≤ exp (-c * n) := by
  obtain ⟨c, hc, N, hN⟩ := hS.selection_gnp
  exact ⟨c, hc, N, fun n hn p h1 h2 => (gnp_real _).trans_le (hN n hn p h1 h2)⟩

/-- thm::selection, the form used by propagation def::range: the failure probability is
negligible uniformly over `Dℓ ≤ np` and `p ≤ 3/4`. -/
theorem negligible_selection_fail (j : ℕ) :
    Negligible j (fun n (p : ℝ) => D * ℓ n ≤ n * p ∧ p ≤ 3 / 4)
      (fun n p => prob n p {G : Graph n | selection G = none}) := by
  obtain ⟨c, hc, N, hN⟩ := hS.selection_gnp
  obtain ⟨N', hN'⟩ := flipRate_bounds
  refine (negligible_exp_neg_mul j (fun n (p : ℝ) => D * ℓ n ≤ n * p ∧ p ≤ 3 / 4) hc).mono
    (max (max N N') 1) fun n hn p ⟨h1, h2⟩ => ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨_, hq1⟩ := hN' n (by omega)
  have hq : flipRate n ≤ p := by
    rw [flipRate, flipScale, div_le_iff₀ hn0]
    linarith [h1]
  exact hN n (by omega) p hq (by linarith)

end SelectionSteps

end GraphLinear.Refine
