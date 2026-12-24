import GraphLinear.Transfer.Good
import GraphLinear.Transfer.RowsLaw
import GraphLinear.Transfer.RowPairs
import GraphLinear.Transfer.RowsValid
import GraphLinear.Transfer.TreeBits
import GraphLinear.Transfer.Budget

/-!
# The transfer on the event of success (`anchors prop::transfer`, steps X4 to X9)

For independent rows whose bad rows are rare, the violations and the collisions of good rows are
bounded by the probability on the marked graph (`Rows.expect_bound_le`, `Rows.expect_viol_le`).
Given a good choice, the rows are independent with prescribed parities (`rows_law`) and valid
(`rows_valid`), so the property fails with conditional probability at most `errRows`
(`cond_fails_le`); with the mask bound and the budget, the event that the naming succeeds and the
property fails is negligible (`transfer_core`).
-/

namespace GraphLinear

open Finset

namespace Transfer

open Random Samples Trials Real Scales
open Anchors (Bits graphOf layerGraph layerPos graphOf_adj_congr MaskGood)
open scoped Classical

variable {n : ℕ}

namespace Rows

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Rows ι n}

/-- **Steps X5 to X8 for independent rows**: if a row is bad with conditional probability at
most `10⁻⁸`, then, given the requirements of all rows, the event "the sample of the good rows is
in the event of the erased samples, or `l / 3 + 1` disjoint pairs collide" has probability at
most `(n + 1)^l 100^(4 l) markProb … + (n² + 1)^(l/3+1) β^(l/3+1)`. -/
theorem expect_bound_le (R : Rows ι n) {θ : ι → ℝ} (hθ : IsRates θ) {β : ℝ} (hβ : 0 ≤ β)
    (hR : R.Valid θ (1 - unionRate) β) (V : (Fin n → ℕ) → Prop) (l : ℕ) :
    expect θ (fun y => R.okAll y * ((erasedViol R.act V l).indicator 1 (R.goodSample y) +
        (R.Paired (l / 3 + 1)).indicator 1 y)) ≤
      (((n : ℝ) + 1) ^ l * (100 : ℝ) ^ (4 * l) *
          markProb {M : Marks n | ∃ χ, Respects R.act M χ ∧ V χ} +
        ((n : ℝ) ^ 2 + 1) ^ (l / 3 + 1) * β ^ (l / 3 + 1)) * expect θ R.okAll := by
  have hsplit : expect θ (fun y => R.okAll y *
      ((erasedViol R.act V l).indicator 1 (R.goodSample y) +
        (R.Paired (l / 3 + 1)).indicator 1 y)) =
      expect θ (fun y => R.okAll y * (erasedViol R.act V l).indicator 1 (R.goodSample y)) +
        expect θ (fun y => R.okAll y * (R.Paired (l / 3 + 1)).indicator 1 y) := by
    unfold Trials.expect wexpect
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hsplit, expect_sample hR, add_mul]
  have hδ : (0 : ℝ) ≤ 1 - unionRate := by
    unfold unionRate
    norm_num
  obtain ⟨hrates, hge⟩ := rate_ge hθ hR hδ
  have h1 := prob_erasedViol_le_of_rates hrates (fun v => by linarith [hge v]) R.act V l
  have h2 := expect_paired_le hθ hβ hR (l / 3 + 1)
  have h0 := expect_okAll_nonneg (R := R) hθ
  nlinarith [mul_le_mul_of_nonneg_left h1 h0]

/-- **Steps X5 to X9 for independent rows**: under the same hypotheses a colouring whose equal
colours are collisions is a violation with at most the probability of `expect_bound_le`. -/
theorem expect_viol_le (R : Rows ι n) {θ : ι → ℝ} (hθ : IsRates θ) {β : ℝ} (hβ : 0 ≤ β)
    (hR : R.Valid θ (1 - unionRate) β) (V : (Fin n → ℕ) → Prop)
    (χ : (ι → Bool) → Fin n → ℕ)
    (hχ : ∀ y, ∀ v ∈ R.act, ∀ w ∈ R.act, v ≠ w → χ y v = χ y w → y ∈ R.coll v w) (l : ℕ) :
    expect θ (fun y => R.okAll y * ({y | V (χ y)} : Set (ι → Bool)).indicator 1 y) ≤
      (((n : ℝ) + 1) ^ l * (100 : ℝ) ^ (4 * l) *
          markProb {M : Marks n | ∃ χ, Respects R.act M χ ∧ V χ} +
        ((n : ℝ) ^ 2 + 1) ^ (l / 3 + 1) * β ^ (l / 3 + 1)) * expect θ R.okAll := by
  have hw := weight_nonneg hθ
  have hpt : ∀ y, R.okAll y * ({y | V (χ y)} : Set (ι → Bool)).indicator 1 y ≤
      R.okAll y * ((erasedViol R.act V l).indicator 1 (R.goodSample y) +
        (R.Paired (l / 3 + 1)).indicator 1 y) := by
    intro y
    have h0 : 0 ≤ R.okAll y := R.okAll_nonneg y
    have ha := indicator_one_nonneg (erasedViol R.act V l) (R.goodSample y)
    have hb := indicator_one_nonneg (R.Paired (l / 3 + 1)) y
    refine mul_le_mul_of_nonneg_left ?_ h0
    by_cases hV : V (χ y)
    · rw [ind_one_of_mem (show y ∈ {y | V (χ y)} from hV)]
      rcases viol_subset R V χ hχ l y hV with h | h
      · rw [ind_one_of_mem h]
        linarith
      · rw [ind_one_of_mem h]
        linarith
    · rw [ind_one_of_not_mem (show y ∉ {y | V (χ y)} from hV)]
      exact add_nonneg ha hb
  exact (wexpect_mono hw hpt).trans (expect_bound_le R hθ hβ hR V l)

end Rows

/-- **Steps X4 to X9 for one choice**: given a good choice and all bits outside its free
positions, the property fails for the output of the naming with conditional probability at most
`errRows` (relative to the conditional probability of the choice). -/
theorem cond_fails_le (j : ℕ) (Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop)
    {c₀ : ℝ} {N₁ : ℕ} (hQ : MarkedBound j Q c₀ N₁) {D : ℝ} (hD : (dMark : ℝ) + aMark ≤ D)
    {pe : Sym2 (Fin n) → ℝ} (hpe : HetRange D n pe) (hn1 : N₁ ≤ n)
    (hn : 16 * Naming.etaInv + 2 ≤ n) (c : Choice n) (hc : c ∈ Good (kMask n)) (x : Bits n) :
    condExpect (rates pe) (c.free (kMask n))
        (({y | graphOf y ∈ FailsOn Q n} ∩ {y | choice y = c}).indicator 1) x ≤
      errRows j c₀ n * condExpect (rates pe) (c.free (kMask n))
        (({y | choice y = c} : Set (Bits n)).indicator 1) x := by
  obtain ⟨hrates, -, hα0, -, -, -⟩ := rates_spec hD hpe (by omega)
  have hfair : ∀ e, rates pe (Layer.fair, e) = 1 / 2 := fun e => rfl
  obtain ⟨κ, hκ, A, hlaw⟩ := rows_law hrates hfair (kMask n) c hc
  -- the violations for the residual graph of the outside `x`, and the bound of the indicator
  obtain ⟨V, hV⟩ : ∃ V : (Fin n → ℕ) → Prop, V = fun χ =>
      ¬ Q n (Residual.restGraph (graphOf x) c.inp) (Residual.rest c.inp) χ := ⟨_, rfl⟩
  obtain ⟨hb, hhb⟩ : ∃ hb : Bits n → ℝ, hb = fun y =>
      (erasedViol (Residual.rest c.inp) V (lCol j n)).indicator (1 : Sample n → ℝ)
          (c.goodS (kMask n) y) +
        (c.pairedSet (kMask n) (lCol j n / 3 + 1)).indicator (1 : Bits n → ℝ) y := ⟨_, rfl⟩
  have hdet : DetBy (↑(c.treeBits (kMask n)))ᶜ hb := by
    rw [hhb]
    exact detBy_bound hc V (lCol j n) (lCol j n / 3 + 1)
  have hone : DetBy (↑(c.treeBits (kMask n)))ᶜ (fun _ : Bits n => (1 : ℝ)) := fun _ _ _ => rfl
  have hpt : ∀ y, (∀ z, z ∉ c.free (kMask n) → y z = x z) →
      ({y | graphOf y ∈ FailsOn Q n} ∩ {y | choice y = c}).indicator (1 : Bits n → ℝ) y ≤
        ({y | choice y = c} : Set (Bits n)).indicator 1 y * hb y := by
    intro y hy
    have hb0 : 0 ≤ hb y := by
      rw [hhb]
      exact add_nonneg (indicator_one_nonneg _ _) (indicator_one_nonneg _ _)
    by_cases hyc : choice y = c
    · rw [ind_one_of_mem (show y ∈ {y | choice y = c} from hyc), one_mul]
      by_cases hf : graphOf y ∈ FailsOn Q n
      · rw [ind_one_of_mem (show y ∈ {y | graphOf y ∈ FailsOn Q n} ∩ {y | choice y = c} from
          ⟨hf, hyc⟩)]
        obtain ⟨I, hI, hnQ⟩ := hf
        have hIc : c.inp = I := by
          have h1 : c.out = some I := by
            rw [← hyc]
            exact hI
          unfold Choice.inp
          rw [h1]
          rfl
        have hVy : V (Residual.sigRank (graphOf y) c.inp) := by
          rw [hV]
          show ¬ Q n (Residual.restGraph (graphOf x) c.inp) (Residual.rest c.inp)
            (Residual.sigRank (graphOf y) c.inp)
          rw [← restGraph_congr_free hy, hIc]
          exact hnQ
        rw [hhb]
        by_cases hcol : #(collSet (Residual.rest c.inp) (c.goodS (kMask n) y)
            (Residual.sigRank (graphOf y) c.inp)) ≤ lCol j n
        · have h1 := mem_erasedViol_of_card_collSet_le hVy hcol
          show (1 : ℝ) ≤ _ + _
          rw [ind_one_of_mem h1]
          linarith [indicator_one_nonneg (c.pairedSet (kMask n) (lCol j n / 3 + 1)) y]
        · obtain ⟨prs, hlen, hpair, hp⟩ := exists_pairing_of_collSet (not_le.1 hcol)
          have hmem : y ∈ c.pairedSet (kMask n) (lCol j n / 3 + 1) := by
            refine ⟨prs, hlen, hpair, fun p hp' => ?_⟩
            obtain ⟨h1, h2, h3, h4⟩ := hp p hp'
            exact ⟨h1, h2, (of_decide_eq_true h3) h1, collEv_of_sigRank hyc hc h1 h2 h4⟩
          show (1 : ℝ) ≤ _ + _
          rw [ind_one_of_mem hmem]
          linarith [indicator_one_nonneg (erasedViol (Residual.rest c.inp) V (lCol j n))
            (c.goodS (kMask n) y)]
      · rw [ind_one_of_not_mem (show y ∉ {y | graphOf y ∈ FailsOn Q n} ∩ {y | choice y = c} from
          fun h => hf h.1)]
        exact hb0
    · rw [ind_one_of_not_mem (show y ∉ {y | graphOf y ∈ FailsOn Q n} ∩ {y | choice y = c} from
          fun h => hyc h.2),
        ind_one_of_not_mem (show y ∉ {y | choice y = c} from hyc), zero_mul]
  refine (condExpect_mono_fibre hrates (c.free (kMask n)) x hpt).trans ?_
  rw [hlaw hb hdet x]
  have e0 : condExpect (rates pe) (c.free (kMask n))
      (({y | choice y = c} : Set (Bits n)).indicator 1) x =
      κ * A.indicator 1 x * expect (rates pe) (c.rows (kMask n) x).okAll := by
    have h1 := hlaw (fun _ => 1) hone x
    simp only [mul_one] at h1
    exact h1
  rw [e0]
  have hvalid := rows_valid hD hpe hn c hc x
  have hβ : (0 : ℝ) ≤ 3 * alpha n ^ 12 := by positivity
  have hbound := Rows.expect_bound_le (c.rows (kMask n) x) hrates hβ hvalid V (lCol j n)
  have hmark : markProb {M : Marks n | ∃ χ, Respects (Residual.rest c.inp) M χ ∧ V χ} ≤
      exp (-c₀ * (L j n : ℝ)) := by
    rw [hV]
    exact hQ n hn1 _ _
  have hE0 := Rows.expect_okAll_nonneg (R := c.rows (kMask n) x) hrates
  have hκA : 0 ≤ κ * A.indicator 1 x := mul_nonneg hκ (indicator_one_nonneg _ _)
  have hle : expect (rates pe) (fun y => (c.rows (kMask n) x).okAll y *
      hb (patch (c.allRows (kMask n)) x y)) ≤
      errRows j c₀ n * expect (rates pe) (c.rows (kMask n) x).okAll := by
    rw [hhb]
    refine le_trans hbound (mul_le_mul_of_nonneg_right ?_ hE0)
    have h1 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ lCol j n * (100 : ℝ) ^ (4 * lCol j n) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hmark h1
    unfold errRows
    exact add_le_add h2 le_rfl
  calc κ * A.indicator 1 x * expect (rates pe) (fun y => (c.rows (kMask n) x).okAll y *
        hb (patch (c.allRows (kMask n)) x y))
      ≤ κ * A.indicator 1 x * (errRows j c₀ n * expect (rates pe) (c.rows (kMask n) x).okAll) :=
        mul_le_mul_of_nonneg_left hle hκA
    _ = errRows j c₀ n * (κ * A.indicator 1 x * expect (rates pe) (c.rows (kMask n) x).okAll) := by
        ring

/-- **`prop::transfer` on the event of success** (steps X1 to X9): for `D ≥ d' + a`, if the
property holds on the marked graph except with probability `e^(-c₀ L)`, then the event "the
naming succeeds and the property fails for its output" is negligible, uniformly over the laws
of the range. No hypothesis on the naming is used. -/
theorem transfer_core (j : ℕ) (Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {N₁ : ℕ} (hQ : MarkedBound j Q c₀ N₁) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ D : ℝ, (dMark : ℝ) + aMark ≤ D →
      ∀ pe : Sym2 (Fin n) → ℝ, HetRange D n pe →
        hetProb pe (FailsOn Q n) ≤ exp (-c' * (b n : ℝ) ^ (j + 2)) := by
  obtain ⟨c', hc', N, hN⟩ := budget j hc₀
  refine ⟨c', hc', max N (max N₁ (16 * Naming.etaInv + 2)), fun n hn D hD pe hpe => ?_⟩
  have hn1 : N ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : 16 * Naming.etaInv + 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨hrates, hq, -, -, hβ0, hβ1⟩ := rates_spec hD hpe (by omega)
  rw [hetProb_eq_prob_rates hq]
  have h1 := prob_le_of_choice_rel hrates choice (fun c => c.free (kMask n)) (Good (kMask n))
    {y | graphOf y ∈ FailsOn Q n} (errRows_nonneg j c₀ n)
    (fun c hc x => cond_fails_le j Q hQ hD hpe hn2 hn3 c hc x)
  have h2 : prob (rates pe) ({y | graphOf y ∈ FailsOn Q n} ∩
      {y | choice y ∉ Good (kMask n)}) ≤ (3 : ℝ) ^ n * exp (-beta n * (kMask n : ℝ) ^ 2) := by
    refine (prob_mono hrates ?_).trans (mask_bound hβ0 hβ1 (alpha n) pe (kMask n))
    rintro y ⟨⟨I, hI, -⟩, hy⟩ hm
    exact hy (good_of_mask hI hm)
  exact (h1.trans (add_le_add le_rfl h2)).trans (hN n hn1)

end Transfer

end GraphLinear
