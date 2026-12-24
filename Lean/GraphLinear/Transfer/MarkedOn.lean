import GraphLinear.Transfer.Marks

/-!
# The marked bound with a side condition and the statement of the transfer

`MarkedOn R j Q c N₁` is `Transfer.MarkedBound j Q c N₁` restricted to the colourings that
satisfy a side condition `R`: the hypothesis of `anchors prop::transfer` in its form with a side
condition. `TransferOn j` is the statement of `anchors prop::transfer` with a side condition:
for every `D ≥ D₀`, a property that holds on the marked graph except with probability
`exp (-c L)` holds for the residual graph of the naming except with probability
`exp (-c' b^(j+2))`, uniformly over the laws with independent edges of probabilities in
`[D / n, 1 - D / n]`. A consequence of a property holds with the same rate and threshold
(`MarkedOn.mono`, `MarkedBound.mono`).
-/

namespace GraphLinear

open Finset

namespace Transfer

open Random Samples Scales
open scoped Classical

variable {n : ℕ}

/-- The hypothesis of `anchors prop::transfer` with a side condition: `MarkedBound` restricted
to the triples `(J, act, χ)` that satisfy a side condition `R`. For every `n ≥ N₁`, every graph `J`
on `[n]` and every active set, except with probability `exp (-c L)` over the four mark sets the
property `Q n J act` holds simultaneously for every colouring that respects the marks and
satisfies `R n J act`. -/
def MarkedOn (R : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop) (j : ℕ)
    (Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop) (c : ℝ) (N₁ : ℕ) : Prop :=
  ∀ n, N₁ ≤ n → ∀ (J : Graph n) (act : Finset (Fin n)),
    markProb {M : Marks n | ∃ χ, Respects act M χ ∧ R n J act χ ∧ ¬ Q n J act χ} ≤
      Real.exp (-c * (L j n : ℝ))

/-- **The statement of `anchors prop::transfer` with a side condition** for the exponent `j`
(the conclusion of the transfer from the decline of the sides). There is `D₀` such that for every
`D ≥ D₀`, every side condition `R` that the output of the naming always satisfies, every property
`Q` and every `c > 0`: if for all large `n` and every graph `J` and active set the property holds
for every colouring that respects the marks and satisfies `R`, except with probability
`exp (-c L)` over the four mark sets (the hypothesis `∃ N₁, MarkedOn R j Q c N₁`, written out),
then the event `Fails Q n` (the naming declines, or it succeeds and `Q` fails for the residual
graph with its initial colours) has probability at most `exp (-c' b^(j+2))` for `n ≥ N₀`,
uniformly over the laws with independent edges of probabilities in `[D / n, 1 - D / n]`. `D₀`
does not depend on `R`, `Q` and `c`. -/
def TransferOn (j : ℕ) : Prop :=
  ∃ D₀ : ℝ, ∀ D, D₀ ≤ D →
    ∀ (R Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop),
      (∀ (n : ℕ) (G : Graph n) (I : Residual.Input n), Naming.sides G = some I →
        R n (Residual.restGraph G I) (Residual.rest I) (Residual.sigRank G I)) →
      ∀ c : ℝ, 0 < c →
      (∃ N₁ : ℕ, ∀ n, N₁ ≤ n → ∀ (J : Graph n) (act : Finset (Fin n)),
        markProb {M : Marks n | ∃ χ, Respects act M χ ∧ R n J act χ ∧ ¬ Q n J act χ} ≤
          Real.exp (-c * (L j n : ℝ))) →
      ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ pe : Sym2 (Fin n) → ℝ,
        HetRange D n pe → hetProb pe (Fails Q n) ≤ Real.exp (-c' * (b n : ℝ) ^ (j + 2))

/-- The bound without a side condition gives the bound with every side condition. -/
theorem MarkedBound.on {j : ℕ} {Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop}
    {c : ℝ} {N₁ : ℕ} (h : MarkedBound j Q c N₁)
    (R : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop) : MarkedOn R j Q c N₁ := by
  intro n hn J act
  refine (markProb_mono ?_).trans (h n hn J act)
  rintro M ⟨χ, h1, -, h3⟩
  exact ⟨χ, h1, h3⟩

/-- The bound with the trivial side condition is the bound without a side condition. -/
theorem markedOn_true_iff {j : ℕ} {Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop}
    {c : ℝ} {N₁ : ℕ} : MarkedOn (fun _ _ _ _ => True) j Q c N₁ ↔ MarkedBound j Q c N₁ := by
  refine ⟨fun h n hn J act => ?_, fun h => h.on _⟩
  refine (markProb_mono ?_).trans (h n hn J act)
  rintro M ⟨χ, h1, h3⟩
  exact ⟨χ, h1, trivial, h3⟩

/-- **A consequence of a property holds on the marked graph with the same rate and
threshold**: if `Q` implies `Q'` under the side condition, a bound for `Q` is a bound for
`Q'`. -/
theorem MarkedOn.mono {R : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop} {j : ℕ}
    {Q Q' : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop} {c : ℝ} {N₁ : ℕ}
    (h : MarkedOn R j Q c N₁)
    (hQ : ∀ (n : ℕ) (J : Graph n) (act : Finset (Fin n)) (χ : Fin n → ℕ),
      R n J act χ → Q n J act χ → Q' n J act χ) :
    MarkedOn R j Q' c N₁ := by
  intro n hn J act
  refine (markProb_mono ?_).trans (h n hn J act)
  rintro M ⟨χ, h1, h2, h3⟩
  exact ⟨χ, h1, h2, fun hq => h3 (hQ n J act χ h2 hq)⟩

/-- A consequence of a property holds on the marked graph with the same rate and threshold. -/
theorem MarkedBound.mono {j : ℕ}
    {Q Q' : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop} {c : ℝ} {N₁ : ℕ}
    (h : MarkedBound j Q c N₁)
    (hQ : ∀ (n : ℕ) (J : Graph n) (act : Finset (Fin n)) (χ : Fin n → ℕ),
      Q n J act χ → Q' n J act χ) :
    MarkedBound j Q' c N₁ :=
  markedOn_true_iff.1 ((h.on _).mono fun n J act χ _ => hQ n J act χ)

end Transfer

end GraphLinear
