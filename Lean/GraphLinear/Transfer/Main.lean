import GraphLinear.Transfer.Core
import GraphLinear.Anchors.Sides

/-!
# The transfer (`anchors prop::transfer`)

With the decline of the sides (`SidesDecline`): the event that the naming declines, or that it
succeeds and a property fails for its output, is negligible whenever the property holds on the
marked graph except with probability `exp (-c L)` (`transfer`), also with a side condition that
the output of the naming always satisfies (`transfer_on`). From the probability bound of the
naming procedure: `sidesDecline_of_names` and `transfer_negligible`.
-/

namespace GraphLinear

open Finset

namespace Transfer

open Random Samples Trials Real Scales
open Anchors (Bits graphOf layerGraph layerPos graphOf_adj_congr MaskGood)
open scoped Classical

variable {n : ℕ}

/-- **`anchors prop::transfer`**. From the success of the naming (`SidesDecline`, `anchors
lem::success`): there is `D₀` such that for every `D ≥ D₀`, every property `Q` of a graph on `[n]`
with an active set and a colouring, and every `c > 0`: if for all large `n` and every graph `J` and
active set the property holds for every colouring respecting the marks except with probability `exp
(-c L)` over the four mark sets, then the event "the naming declines, or it succeeds and `Q` fails
for the residual graph with its initial colours" is negligible: at most `exp (-c' b^(j+2))` for `n ≥
N₀`, uniformly over the laws with independent edges of probabilities in `[D/n, 1 - D/n]`. `D₀` does
not depend on `Q`; `c'` and `N₀` depend on `Q` only through `c` and `N₁`. -/
theorem transfer (j : ℕ) (hdec : SidesDecline j) :
    ∃ D₀ : ℝ, ∀ D, D₀ ≤ D →
      ∀ (Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop) (c : ℝ), 0 < c →
        (∃ N₁, MarkedBound j Q c N₁) →
        ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ pe : Sym2 (Fin n) → ℝ,
          HetRange D n pe → hetProb pe (Fails Q n) ≤ exp (-c' * (b n : ℝ) ^ (j + 2)) := by
  obtain ⟨Ds, hDs⟩ := hdec
  refine ⟨max Ds ((dMark : ℝ) + aMark), fun D hD Q c hc ⟨N₁, hQ⟩ => ?_⟩
  have hD1 : Ds ≤ D := (le_max_left _ _).trans hD
  have hD2 : (dMark : ℝ) + aMark ≤ D := (le_max_right _ _).trans hD
  have hD0 : (0 : ℝ) ≤ D := le_trans (by positivity) hD2
  obtain ⟨c₁, hc₁, Na, hNa⟩ := hDs D hD1
  obtain ⟨c₂, hc₂, Nb, hNb⟩ := transfer_core j Q hc hQ
  obtain ⟨c', hc', Nc, hNc⟩ := exp_add_exp_le hc₁ hc₂
  refine ⟨c', hc', max Na (max Nb Nc), fun n hn pe hpe => ?_⟩
  have hn1 : Na ≤ n := (le_max_left _ _).trans hn
  have hn2 : Nb ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : Nc ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hp := hpe.isProbs hD0
  refine (hetProb_mono hp (fails_subset Q n)).trans ((hetProb_union_le hp _ _).trans ?_)
  exact (add_le_add (hNa n hn1 pe hpe) (hNb n hn2 D hD2 pe hpe)).trans (hNc n hn3 j)

/-- **`prop::transfer` with a side condition**: the
hypothesis on the marked graph is needed only for the triples `(J, act, χ)` that satisfy a
condition `R` which the output of the naming always satisfies; for instance `Supported J act`
(no edge of `J` outside the active set, `supported_restGraph`). -/
theorem transfer_on (j : ℕ) (hdec : SidesDecline j) :
    ∃ D₀ : ℝ, ∀ D, D₀ ≤ D →
      ∀ (R Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop),
        (∀ (n : ℕ) (G : Graph n) (I : Residual.Input n), Naming.sides G = some I →
          R n (Residual.restGraph G I) (Residual.rest I) (Residual.sigRank G I)) →
        ∀ c : ℝ, 0 < c →
        (∃ N₁ : ℕ, ∀ n, N₁ ≤ n → ∀ (J : Graph n) (act : Finset (Fin n)),
          markProb {M : Marks n | ∃ χ, Respects act M χ ∧ R n J act χ ∧ ¬ Q n J act χ} ≤
            exp (-c * (L j n : ℝ))) →
        ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ pe : Sym2 (Fin n) → ℝ,
          HetRange D n pe → hetProb pe (Fails Q n) ≤ exp (-c' * (b n : ℝ) ^ (j + 2)) := by
  obtain ⟨D₀, h⟩ := transfer j hdec
  refine ⟨D₀, fun D hD R Q hR c hc ⟨N₁, hQ⟩ => ?_⟩
  have hQ' : MarkedBound j (fun n J act χ => R n J act χ → Q n J act χ) c N₁ := by
    intro n hn J act
    refine le_trans (le_of_eq ?_) (hQ n hn J act)
    refine congrArg markProb (Set.ext fun M => ?_)
    constructor
    · rintro ⟨χ, h1, h2⟩
      exact ⟨χ, h1, not_imp.1 h2⟩
    · rintro ⟨χ, h1, h2⟩
      exact ⟨χ, h1, not_imp.2 h2⟩
  obtain ⟨c', hc', N₀, hN⟩ := h D hD _ c hc ⟨N₁, hQ'⟩
  refine ⟨c', hc', N₀, fun n hn pe hpe => ?_⟩
  refine le_trans (le_of_eq (congrArg (hetProb pe) (Set.ext fun G => ?_))) (hN n hn pe hpe)
  constructor
  · intro hG I hI h2
    exact hG I hI (h2 (hR n G I hI))
  · intro hG I hI h2
    exact hG I hI fun _ => h2

/-- The hypothesis `SidesDecline j` of the transfer from the naming probability
(`anchors lem::success`). -/
theorem sidesDecline_of_names (hnames : ∃ c > 0, ∃ N₀, Naming.NamesDecline c N₀) (j : ℕ) :
    SidesDecline j :=
  Anchors.sides_decline hnames j

/-- **`anchors prop::transfer`** as a negligible family on the class of the second main
theorem: from the naming probability, there is `D₀` (independent of the property) such that for
every `D ≥ D₀`, every property `Q` with a bound `MarkedBound j Q c N₁` on the marked graph makes
the event `Fails Q n` negligible. -/
theorem transfer_negligible (hnames : ∃ c > 0, ∃ N₀, Naming.NamesDecline c N₀) (j : ℕ) :
    ∃ D₀ : ℝ, ∀ D, D₀ ≤ D →
      ∀ (Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop) (c : ℝ), 0 < c →
        (∃ N₁, MarkedBound j Q c N₁) →
        Negligible j (IndepRange D) fun n pe => hetProb (pe n) (Fails Q n) := by
  obtain ⟨D₀, h⟩ := transfer j (sidesDecline_of_names hnames j)
  refine ⟨D₀, fun D hD Q c hc hQ => ?_⟩
  obtain ⟨c', hc', N₀, hN⟩ := h D hD Q c hc hQ
  exact negligible_of_forall_het (S := fun n => Fails Q n) ⟨c', hc', N₀, fun n hn pe hpe =>
    hN n hn pe hpe⟩

end Transfer

end GraphLinear
