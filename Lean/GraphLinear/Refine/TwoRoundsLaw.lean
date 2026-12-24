import GraphLinear.Random.Bridge
import GraphLinear.Refine.TwoRounds

/-!
# The pilot statements for the measure `G(n, p)`

The probability bound of two rounds of refinement, stated for Mathlib's binomial random graph
`G(Fin n, p)` with `p : unitInterval`, and the expectation of a cost that is paid only when the
colouring after two rounds is not discrete.
-/

namespace GraphLinear.Refine

open GraphLinear.Random Real MeasureTheory unitInterval

/-- Two rounds of refinement for the measure `G(Fin n, p)`: for every `p` with `0 < p < 1` there
are `c > 0` and `n₀` such that for all `n ≥ n₀` the colouring after two rounds is not discrete
with probability at most `exp (-c √n)`. -/
theorem exists_gnp_not_isDiscrete_rounds_two_le {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (gnp n p).real {G : Graph n | ¬ IsDiscrete (rounds G 2)} ≤ exp (-(c * √n)) := by
  obtain ⟨c, hc, n₀, h⟩ := exists_prob_not_isDiscrete_rounds_two_le hp0 hp1
  exact ⟨c, hc, n₀, fun n hn => (gnp_real _).trans_le (h n hn)⟩

/-- A cost paid only on the graphs whose colouring after two rounds is not discrete: if `F`
vanishes on the other graphs and `F G ≤ M` on these, its expectation is at most
`M exp (-c √n)` for `n ≥ n₀`. -/
theorem exists_expect_cost_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (F : Graph n → ℝ) (M : ℝ), 0 ≤ M →
      (∀ G, ¬ IsDiscrete (rounds G 2) → F G ≤ M) →
        (∀ G, IsDiscrete (rounds G 2) → F G = 0) →
          expect n p F ≤ M * exp (-(c * √n)) := by
  obtain ⟨c, hc, n₀, h⟩ := exists_prob_not_isDiscrete_rounds_two_le hp0 hp1
  refine ⟨c, hc, n₀, fun n hn F M hM0 hFM hF1 => ?_⟩
  set S := {G : Graph n | ¬ IsDiscrete (rounds G 2)}
  have hM : ∀ G, F G ≤ M * S.indicator 1 G := by
    intro G
    by_cases hG : G ∈ S
    · simpa [Set.indicator_of_mem hG] using hFM G hG
    · rw [hF1 G (not_not.mp hG), Set.indicator_of_notMem hG]
      simp
  calc expect n p F ≤ expect n p (fun G => M * S.indicator 1 G) := expect_mono hp0.le hp1.le hM
    _ = M * prob n p S := by rw [expect_const_mul, prob_def]
    _ ≤ M * exp (-(c * √n)) := mul_le_mul_of_nonneg_left (h n hn) hM0

end GraphLinear.Refine
