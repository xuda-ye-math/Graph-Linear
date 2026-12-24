import GraphLinear.Probability.Bounds
import GraphLinear.Random.Indep

/-!
# The bounds of the second main theorem

`linear thm::template` (Theorem 2) and `linear prop::excess` for independent edges, in the
vocabulary of `Probability/Bounds.lean`:

* `InRange D n pe`: every pair of distinct vertices has its probability in `[D / n, 1 - D / n]`;
* `meanEdges n pe = ∑_e p_e`, the mean number of edges;
* `IndepBounds fmt κ P C D` (Theorem 2, general form): for all `n ≥ 1` and all independent edge
  probabilities in the range, `E[T(G)] ≤ C (n + μ)` and
  `Pr[T(G) > C (n + μ)] ≤ exp (-(log₂ n) ^ 4)`, with `μ = ∑_e p_e`;
* `TemplateBounds fmt κ P C D` (Theorem 2 for `G_F(p)`), with `μ = p |E(F)| + (1 - p) |E(F̄)|`;
* `IndepExcess fmt κ P j K D` (`prop::excess` for the second class of laws).

The constants `C`, `D`, `K` are parameters. The range is stated with `1 ≤ n` (in Lean
`D / 0 = 0`); for `2 ≤ n < 2 D` it is empty and the bounds are vacuous, and from `n ≥ 2 D` on it
contains the constant probability `1 / 2` (`InRange.half`).
-/

namespace GraphLinear

open Finset

namespace Bounds

open MeasureTheory Filter Topology Input Machine Random
open scoped ENNReal

variable {n : ℕ}

/-- The range of the second main theorem: every pair of distinct vertices has its
probability in `[D / n, 1 - D / n]`. -/
def InRange (D : ℝ) (n : ℕ) (pe : Sym2 (Fin n) → unitInterval) : Prop :=
  ∀ e, ¬ e.IsDiag → D / n ≤ (pe e : ℝ) ∧ (pe e : ℝ) ≤ 1 - D / n

/-- The mean number of edges `μ = ∑_e p_e`, the sum over the pairs of distinct
vertices. -/
noncomputable def meanEdges (n : ℕ) (pe : Sym2 (Fin n) → unitInterval) : ℝ :=
  ∑ e ∈ vertexPairs n, (pe e : ℝ)

/-- `linear thm::template`, general form, with the constants `C` and `D`: for all `n ≥ 1` and
all independent edge probabilities in `[D / n, 1 - D / n]`, `E[T(G)] ≤ C (n + μ)` and
`Pr[T(G) > C (n + μ)] ≤ exp (-(log₂ n) ^ 4)`, with `μ = ∑_e p_e`. -/
def IndepBounds (fmt : Format) (κ : ℕ) (P : Program) (C D : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ pe : Sym2 (Fin n) → unitInterval, InRange D n pe →
    ∫⁻ G, (TimeSup fmt κ P G : ℝ≥0∞) ∂(indep n pe) ≤
        ENNReal.ofReal (C * (n + meanEdges n pe)) ∧
      indep n pe {G | ENNReal.ofReal (C * (n + meanEdges n pe)) <
          (TimeSup fmt κ P G : ℝ≥0∞)} ≤
        ENNReal.ofReal (Real.exp (-(Real.logb 2 n ^ 4)))

/-- `linear thm::template` (Theorem 2) with the constants `C` and `D`: for all `n ≥ 1`, every
graph `F` on `[n]` and every `p` with `D / n ≤ p ≤ 1 - D / n`, under `G_F(p)`:
`E[T(G)] ≤ C (n + μ)` and `Pr[T(G) > C (n + μ)] ≤ exp (-(log₂ n) ^ 4)`, with
`μ = p |E(F)| + (1 - p) |E(F̄)|`. -/
def TemplateBounds (fmt : Format) (κ : ℕ) (P : Program) (C D : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (F : Graph n) (p : unitInterval), D / n ≤ (p : ℝ) → (p : ℝ) ≤ 1 - D / n →
    ∫⁻ G, (TimeSup fmt κ P G : ℝ≥0∞) ∂(template n F p) ≤
        ENNReal.ofReal (C * (n + ((p : ℝ) * edgeCount F + (1 - (p : ℝ)) * edgeCount Fᶜ))) ∧
      template n F p {G | ENNReal.ofReal
          (C * (n + ((p : ℝ) * edgeCount F + (1 - (p : ℝ)) * edgeCount Fᶜ))) <
            (TimeSup fmt κ P G : ℝ≥0∞)} ≤
        ENNReal.ofReal (Real.exp (-(Real.logb 2 n ^ 4)))

/-- `linear prop::excess` for the second class of laws, with the constants `K` and `D`: the
tail bound beyond `K (n + m)` for all large `n`, uniformly over the range, and the vanishing
excess moments. -/
def IndepExcess (fmt : Format) (κ : ℕ) (P : Program) (j : ℕ) (K D : ℝ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ pe : Sym2 (Fin n) → unitInterval, InRange D n pe →
    indep n pe {G | ENNReal.ofReal (K * (n + edgeCount G)) < (TimeSup fmt κ P G : ℝ≥0∞)} ≤
      ENNReal.ofReal (Real.exp (-(c * (Scales.b n : ℝ) ^ (j + 2))))) ∧
  (∀ a : ℝ, 0 < a → Tendsto (fun n => ⨆ (pe : Sym2 (Fin n) → unitInterval)
      (_ : InRange D n pe),
    ∫⁻ G, ((TimeSup fmt κ P G : ℝ≥0∞) - ENNReal.ofReal (K * (n + edgeCount G))) ^ a
      ∂(indep n pe)) atTop (𝓝 0))

/-! #### Sanity checks of the bounds -/

/-- The probabilities of `G_F(p)` are in the range when `p` is. -/
theorem inRange_templateProbs {D : ℝ} (F : Graph n) {p : unitInterval} (h0 : D / n ≤ (p : ℝ))
    (h1 : (p : ℝ) ≤ 1 - D / n) : InRange D n (templateProbs F p) := by
  classical
  intro e _
  unfold templateProbs
  split_ifs
  · exact ⟨h0, h1⟩
  · rw [unitInterval.coe_symm_eq]
    exact ⟨by linarith, by linarith⟩

/-- The range is closed under `p_e ↦ 1 - p_e` (the law of the complement). -/
theorem InRange.symm {D : ℝ} {pe : Sym2 (Fin n) → unitInterval} (h : InRange D n pe) :
    InRange D n (fun e => unitInterval.symm (pe e)) := by
  intro e he
  rw [unitInterval.coe_symm_eq]
  exact ⟨by linarith [(h e he).2], by linarith [(h e he).1]⟩

/-- With a constant probability the mean is `p (n choose 2)`. -/
theorem meanEdges_const (n : ℕ) (p : unitInterval) :
    meanEdges n (fun _ => p) = (p : ℝ) * n.choose 2 := by
  rw [meanEdges, Finset.sum_const, card_vertexPairs, nsmul_eq_mul, mul_comm]

/-- The mean of `G_F(p)` is `p |E(F)| + (1 - p) |E(F̄)|` (`model def::laws`). -/
theorem meanEdges_templateProbs (F : Graph n) (p : unitInterval) :
    meanEdges n (templateProbs F p) =
      (p : ℝ) * edgeCount F + (1 - (p : ℝ)) * edgeCount Fᶜ := by
  classical
  have hval : ∀ e : Sym2 (Fin n), ((templateProbs F p e : unitInterval) : ℝ) =
      if e ∈ F.edgeSet then (p : ℝ) else 1 - (p : ℝ) := by
    intro e
    unfold templateProbs
    split_ifs
    · rfl
    · exact unitInterval.coe_symm_eq p
  unfold meanEdges edgeCount
  simp_rw [hval]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_filter_mem_edgeSet, card_filter_not_mem_edgeSet]
  ring

/-- Theorem 2 for `G_F(p)` is a special case of its general form. -/
theorem templateBounds_of_indepBounds {fmt : Format} {κ : ℕ} {P : Program} {C D : ℝ}
    (h : IndepBounds fmt κ P C D) : TemplateBounds fmt κ P C D := by
  intro n hn F p hp hp'
  have h1 := h n hn (templateProbs F p) (inRange_templateProbs F hp hp')
  rw [meanEdges_templateProbs] at h1
  exact h1

/-- The general form contains `G(n, p)` on `D / n ≤ p ≤ 1 - D / n`, with the mean
`p (n choose 2)`: the bounds are those of `JointBounds` on this range, up to the constant. -/
theorem IndepBounds.gnp {fmt : Format} {κ : ℕ} {P : Program} {C D : ℝ}
    (h : IndepBounds fmt κ P C D) {n : ℕ} (hn : 1 ≤ n) (p : unitInterval)
    (h0 : D / n ≤ (p : ℝ)) (h1 : (p : ℝ) ≤ 1 - D / n) :
    ∫⁻ G, (TimeSup fmt κ P G : ℝ≥0∞) ∂(gnp n p) ≤
        ENNReal.ofReal (C * (n + (p : ℝ) * n.choose 2)) ∧
      gnp n p {G | ENNReal.ofReal (C * (n + (p : ℝ) * n.choose 2)) <
          (TimeSup fmt κ P G : ℝ≥0∞)} ≤
        ENNReal.ofReal (Real.exp (-(Real.logb 2 n ^ 4))) := by
  have h2 := h n hn (fun _ => p) (fun _ _ => ⟨h0, h1⟩)
  rw [meanEdges_const, indep_const] at h2
  exact h2

/-- The mean edge count under `indep` is `meanEdges` (the form used by `linear lem::mean`). -/
theorem lintegral_edgeCount_indep (pe : Sym2 (Fin n) → unitInterval) :
    ∫⁻ G, ENNReal.ofReal (edgeCount G) ∂(indep n pe) = ENNReal.ofReal (meanEdges n pe) := by
  rw [lintegral_ofReal_indep pe (fun G => Nat.cast_nonneg _), hetExpect, meanEdges]
  exact congrArg ENNReal.ofReal (sum_hetWeight_ncard _)

/-- `linear lem::mean` step 3 under `indep`: `Pr[m > n + 2 μ] ≤ 2^(-n)`. -/
theorem indep_edgeCount_gt_le (pe : Sym2 (Fin n) → unitInterval) :
    indep n pe {G | (n : ℝ) + 2 * meanEdges n pe < edgeCount G} ≤
      ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) := by
  rw [indep_apply]
  exact ENNReal.ofReal_le_ofReal (hetProb_ncard_gt_le (isProbs_unit pe))


/-- The constant probability `p` is in the range when `D / n ≤ p ≤ 1 - D / n`. -/
theorem inRange_const {D : ℝ} {p : unitInterval} (h0 : D / n ≤ (p : ℝ))
    (h1 : (p : ℝ) ≤ 1 - D / n) : InRange D n (fun _ => p) :=
  fun _ _ => ⟨h0, h1⟩

/-- Sanity: the range is not empty from `n ≥ 2 D` on; it contains the constant `1 / 2`. -/
theorem InRange.half {D : ℝ} (hn : 1 ≤ n) (h : 2 * D ≤ n) :
    InRange D n (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : D / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    linarith
  exact inRange_const hD (by show (1 / 2 : ℝ) ≤ 1 - D / n; linarith)

end Bounds

end GraphLinear
