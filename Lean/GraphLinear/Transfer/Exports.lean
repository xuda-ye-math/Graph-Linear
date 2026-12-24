import GraphLinear.Transfer.Main
import GraphLinear.Transfer.MarkedOn
import GraphLinear.Renew.Decline

/-!
# The anchors without hypotheses (`anchors lem::success`, `anchors prop::transfer`)

The probability bound of the naming procedure (`propagation prop::names`,
`Naming.names_decline`) is the hypothesis `∃ c > 0, ∃ N₀, NamesDecline c N₀` of the decline of the
sides. With it discharged: the procedure `Naming.sides` declines with probability at most
`exp (-c n^(2/3))` (`Anchors.success_strong`), at most `exp (-c b^(j+2))` (`Anchors.success`),
a negligible family on the class of the second main theorem (`Anchors.success_negligible`); the
statements `SidesDecline j` (`Transfer.sidesDecline`) and `TransferOn j` (`Transfer.transferOn`)
hold for every `j`, and so do the transfer (`Transfer.fails_le`) and its negligible form
(`Transfer.fails_negligible`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

/-- **`propagation prop::names` in the form of the hypothesis of the anchors**: there are
`c > 0` and `N₀` such that the naming procedure on a reservoir of `N ≥ N₀` vertices with the
one-bit conditional bounds `[d / (4 N), 4 d / N]` declines with relative weight at most
`exp (-c N^(2/3))`. -/
theorem exists_namesDecline : ∃ c > 0, ∃ N₀, NamesDecline c N₀ :=
  Naming.names_decline

/-- **anchors lem::success, the true rate**: there are `D₀`, `c > 0` and `N₁` such that for every
`D ≥ D₀`, every `n ≥ N₁` and every family of edge probabilities in `[D / n, 1 - D / n]`, the
procedure `Naming.sides` declines with probability at most `exp (-c n^(2/3))`. -/
theorem success_strong :
    ∃ D₀ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∀ D ≥ D₀, ∀ n ≥ N₁, ∀ pe : Sym2 (Fin n) → ℝ,
      HetRange D n pe →
      hetProb pe {G | sides G = none} ≤ Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
  sides_decline_strong exists_namesDecline

/-- **anchors lem::success** (obtaining two ordered sets): for every exponent `j` the two
induced naming attempts succeed except with probability `exp (-c b^(j+2))`, uniformly over the
families of edge probabilities in `[D / n, 1 - D / n]` for `D ≥ D₀`. -/
theorem success (j : ℕ) :
    ∃ D₀ : ℝ, ∀ D ≥ D₀, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ pe : Sym2 (Fin n) → ℝ,
      HetRange D n pe →
      hetProb pe {G | sides G = none} ≤ Real.exp (-c * (Scales.b n : ℝ) ^ (j + 2)) :=
  sides_decline exists_namesDecline j

/-- **anchors lem::success** as a negligible family on the class of the second main theorem. -/
theorem success_negligible (j : ℕ) :
    ∃ D₀ : ℝ, ∀ D ≥ D₀,
      Negligible j (IndepRange D) fun n pe => hetProb (pe n) {G : Graph n | sides G = none} :=
  sides_negligible exists_namesDecline j

end Anchors

namespace Transfer

open Random Samples Scales

/-- **The decline of the sides** (`anchors lem::success`) holds for every exponent `j`. -/
theorem sidesDecline (j : ℕ) : SidesDecline j :=
  sidesDecline_of_names Anchors.exists_namesDecline j

/-- **`anchors prop::transfer`**: there is `D₀` such that for every `D ≥ D₀`, every property `Q`
and every `c > 0`: if for all large `n` and every graph `J` and active set the property holds
for every colouring respecting the marks except with probability `exp (-c L)`, then the event
"the naming declines, or it succeeds and `Q` fails for the residual graph with its initial
colours" has probability at most `exp (-c' b^(j+2))` for `n ≥ N₀`, uniformly over the laws with
independent edges of probabilities in `[D/n, 1 - D/n]`. -/
theorem fails_le (j : ℕ) :
    ∃ D₀ : ℝ, ∀ D, D₀ ≤ D →
      ∀ (Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop) (c : ℝ), 0 < c →
        (∃ N₁, MarkedBound j Q c N₁) →
        ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ pe : Sym2 (Fin n) → ℝ,
          HetRange D n pe → hetProb pe (Fails Q n) ≤ Real.exp (-c' * (b n : ℝ) ^ (j + 2)) :=
  transfer j (sidesDecline j)

/-- **`anchors prop::transfer` with a side condition** holds for every exponent `j`: the
statement `TransferOn j`. -/
theorem transferOn (j : ℕ) : TransferOn j :=
  transfer_on j (sidesDecline j)

/-- **`anchors prop::transfer`** as a negligible family on the class of the second main theorem:
there is `D₀`, independent of the property, such that for every `D ≥ D₀` every property `Q` with
a bound `MarkedBound j Q c N₁` on the marked graph makes the event `Fails Q n` negligible. -/
theorem fails_negligible (j : ℕ) :
    ∃ D₀ : ℝ, ∀ D, D₀ ≤ D →
      ∀ (Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop) (c : ℝ), 0 < c →
        (∃ N₁, MarkedBound j Q c N₁) →
        Negligible j (IndepRange D) fun n pe => hetProb (pe n) (Fails Q n) :=
  transfer_negligible Anchors.exists_namesDecline j

end Transfer

end GraphLinear
