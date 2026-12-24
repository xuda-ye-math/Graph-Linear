import GraphLinear.Components.Residual
import GraphLinear.Random.Ranges

/-!
# Linear counted cost on the dense range

components thm::dense (the paper's Proposition `prop:dense`): uniformly on the dense range
`D ℓ ≤ n p`, `p ≤ 3/4`, outside a negligible event the selection succeeds, `n ℓ ≤ m`, the active
sum `∑_{i<b} |S_{i-1}|` is at most `4 n` and the local calls of the residual completion cost
`∑_T f(|T|) ≤ n`. No machine occurs here: the statement bounds the counted quantities the
machine is charged with (`denseCount`), and on the good event `DenseGood` they add up to at most
`5 (n + m)`.

On the high range the bound `|S| ≤ L` of propagation lem::high gives `∑_T f(|T|) ≤ L f(L) ≤ n`;
on the intermediate range lem::residual at `ε = 1` gives `∑_T f(|T|) ≤ n`. The dense range and
the sparse range of pairing def::range cover every `q ∈ [0, 3/4]` (`sparse_or_dense`).
-/

namespace GraphLinear.Components

open Finset Real Scales GraphLinear.Random GraphLinear.Refine GraphLinear.Propagation
open scoped Classical

variable {n : ℕ}

/-- The good event of thm::dense (it does not depend on `p`): the selection succeeds with a
colouring `c`, `n ℓ ≤ m` (which pays for the selection phase, refinement lem::cost), the active
sum is at most `4 n`, and the local calls of the completion cost at most `n`. -/
def DenseGood (A j : ℕ) (G : Graph n) : Prop :=
  ∃ c, selection G = some c ∧ n * ℓ n ≤ Input.edgeCount G ∧ activeSum G c ≤ 4 * n ∧
    componentCostOf (f A j) G c ≤ n

/-- The counted cost of the second procedure on `G`: the quantities the machine is charged with,
`n ℓ + m` for the selection phase (refinement lem::cost, on every input), then on success
`∑_{i<b} |S_{i-1}|` for the propagation steps (propagation lem::active) and `∑_T f(|T|)` for the
local calls of the completion, and on failure `f(n)` for the call on the whole graph. The
remaining work of lem::active, `O(n + m)`, is covered by the terms `n ℓ + m`. -/
noncomputable def denseCount (A j : ℕ) (G : Graph n) : ℕ :=
  n * ℓ n + Input.edgeCount G +
    (selection G).elim (f A j n) fun c => activeSum G c + componentCostOf (f A j) G c

/-- The counted cost on a successful selection. -/
theorem denseCount_of_eq_some {A j : ℕ} {G : Graph n} {c : Fin n → ℕ}
    (h : selection G = some c) : denseCount A j G =
      n * ℓ n + Input.edgeCount G + (activeSum G c + componentCostOf (f A j) G c) := by
  rw [denseCount, h]
  rfl

/-- The counted cost on a failed selection. -/
theorem denseCount_of_eq_none {A j : ℕ} {G : Graph n} (h : selection G = none) :
    denseCount A j G = n * ℓ n + Input.edgeCount G + f A j n := by
  rw [denseCount, h]
  rfl

/-- thm::dense, the counted cost on the good event:
`n ℓ + m + ∑ |S_{i-1}| + ∑ f(|T|) ≤ m + m + 4 n + n ≤ 5 (n + m)`. -/
theorem denseCount_le_of_good {A j : ℕ} {G : Graph n} (h : DenseGood A j G) :
    denseCount A j G ≤ 5 * (n + Input.edgeCount G) := by
  obtain ⟨c, hc, h1, h2, h3⟩ := h
  rw [denseCount_of_eq_some hc]
  omega

/-- thm::dense, step 1 (deterministic): on the dense range, `m ≥ n² p / 8` gives `n ℓ ≤ m`
(`n² p ≥ n D ℓ ≥ 8 n ℓ`). -/
theorem mul_ℓ_le_edgeCount {p : ℝ} (hp : DenseRange n p) {G : Graph n}
    (hG : (n : ℝ) ^ 2 * p / 8 ≤ G.edgeSet.ncard) : n * ℓ n ≤ Input.edgeCount G := by
  have hD : (8 : ℝ) ≤ D := by rw [D]; norm_num
  have hℓ : (0 : ℝ) ≤ ℓ n := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : (n : ℝ) * (8 * ℓ n) ≤ n * (D * ℓ n) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hn
  have h2 : (n : ℝ) * (D * ℓ n) ≤ n * (n * p) := mul_le_mul_of_nonneg_left hp.1 hn
  have : ((n * ℓ n : ℕ) : ℝ) ≤ G.edgeSet.ncard := by
    push_cast
    nlinarith
  exact_mod_cast this

/-- thm::dense on the high range: the selection fails, `m < n² p / 8`, or the consequences of
propagation lem::high fail, only with negligible probability; otherwise `|S| ≤ L` bounds the
component cost by `|S| f(|S|) ≤ L f(L) ≤ n` (`componentCost_le_card`, `budget_high`). -/
theorem dense_high (hH : HighSteps) (A j : ℕ) :
    Negligible j HighRange fun n p => prob n p {G : Graph n | ¬ DenseGood A j G} := by
  obtain ⟨N, hN⟩ := budget_high A j
  refine (((negligible_selection_fail j).mono_range fun n p hp => hp.1).add
    (((range_edges j).mono_range fun n p hp => hp.1).add (high hH j))).mono N
    fun n hn p hp => ?_
  have hp0 : 0 ≤ p := hp.1.nonneg
  have hp1 : p ≤ 1 := hp.1.le_one
  refine (prob_mono hp0 hp1 ?_).trans
    (prob_union_le_of_le hp0 hp1 le_rfl (prob_union_le_of_le hp0 hp1 le_rfl le_rfl))
  intro G hG
  rcases hsel : selection G with _ | c
  · exact Or.inl hsel
  · by_cases h2 : (G.edgeSet.ncard : ℝ) < n ^ 2 * p / 8
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : #(finalSet G c) ≤ L j n ∧ activeSum G c ≤ 4 * n
      · exfalso
        refine hG ⟨c, hsel, mul_ℓ_le_edgeCount hp.1 (not_lt.1 h2), h3.2, ?_⟩
        calc componentCostOf (f A j) G c
            ≤ #(Residual.rest (residualInput G c)) *
                f A j #(Residual.rest (residualInput G c)) :=
              componentCost_le_card (f_mono A j) G _
          _ = #(finalSet G c) * f A j #(finalSet G c) := by rw [rest_residualInput]
          _ ≤ L j n * f A j (L j n) := Nat.mul_le_mul h3.1 (f_mono A j h3.1)
          _ ≤ n := hN n hn
      · exact Or.inr (Or.inr ⟨c, hsel, h3⟩)

/-- thm::dense on the intermediate range: the selection fails, `m < n² p / 8`, the consequences
of propagation lem::half fail, or lem::residual at `ε = 1` fails, only with negligible
probability. -/
theorem dense_mid (hI : InternalSteps) (hF : HalfSteps) (A j : ℕ) :
    Negligible j MidRange fun n p => prob n p {G : Graph n | ¬ DenseGood A j G} := by
  refine (((negligible_selection_fail j).mono_range fun n p hp => hp.1).add
    (((range_edges j).mono_range fun n p hp => hp.1).add
      ((half hI hF j).add (residual hI hF A j one_pos)))).mono 0 fun n _ p hp => ?_
  have hp0 : 0 ≤ p := hp.1.nonneg
  have hp1 : p ≤ 1 := hp.1.le_one
  refine (prob_mono hp0 hp1 ?_).trans (prob_union_le_of_le hp0 hp1 le_rfl
    (prob_union_le_of_le hp0 hp1 le_rfl (prob_union_le_of_le hp0 hp1 le_rfl le_rfl)))
  intro G hG
  rcases hsel : selection G with _ | c
  · exact Or.inl hsel
  · by_cases h2 : (G.edgeSet.ncard : ℝ) < n ^ 2 * p / 8
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : #(finalSet G c \ exterior G p) ≤ L j n ∧ activeSum G c ≤ 4 * n
      · by_cases h4 : (1 : ℝ) * n < componentCostOf (f A j) G c
        · exact Or.inr (Or.inr (Or.inr ⟨c, hsel, h4⟩))
        · exfalso
          refine hG ⟨c, hsel, mul_ℓ_le_edgeCount hp.1 (not_lt.1 h2), h3.2, ?_⟩
          have h4' : (componentCostOf (f A j) G c : ℝ) ≤ n := by linarith [not_lt.1 h4]
          exact_mod_cast h4'
      · exact Or.inr (Or.inr (Or.inl ⟨c, hsel, h3⟩))

/-- components thm::dense (the paper's Proposition `prop:dense`), the event form: uniformly on
the dense range `D ℓ ≤ n p`, `p ≤ 3/4`, outside a negligible event the selection succeeds,
`n ℓ ≤ m`, `∑_{i<b} |S_{i-1}| ≤ 4 n` and `∑_T f(|T|) ≤ n`. The hypothesis is the step
structure of propagation lem::high, lem::internal and lem::half. -/
theorem dense (hP : PropagationSteps) (A j : ℕ) :
    Negligible j DenseRange fun n p => prob n p {G : Graph n | ¬ DenseGood A j G} :=
  ((dense_high hP.highSteps A j).or
    (dense_mid hP.internalSteps hP.halfSteps A j)).mono_range fun _ _ hp => hp.high_or_mid

/-- components thm::dense, the counted form: uniformly on the dense range, outside a negligible
event the selection succeeds and the counted cost of the second procedure is at most `5 (n + m)`
(`K = 5`). -/
theorem dense_count (hP : PropagationSteps) (A j : ℕ) :
    Negligible j DenseRange fun n p => prob n p {G : Graph n |
      selection G = none ∨ 5 * (n + Input.edgeCount G) < denseCount A j G} := by
  refine (dense hP A j).mono 0 fun n _ p hp => ?_
  refine prob_mono hp.nonneg hp.le_one fun G hG hgood => ?_
  rcases hG with h | h
  · obtain ⟨c, hc, -⟩ := hgood
    rw [hc] at h
    exact absurd h (by simp)
  · exact absurd (denseCount_le_of_good hgood) (not_le.2 h)

/-- components thm::dense for Mathlib's measure `G(Fin n, p)`. -/
theorem dense_gnp (hP : PropagationSteps) (A j : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval, DenseRange n p →
      (gnp n p).real {G : Graph n | ¬ DenseGood A j G} ≤ exp (-c * (b n : ℝ) ^ (j + 2)) := by
  obtain ⟨c, hc, N₀, h⟩ := dense hP A j
  exact ⟨c, hc, N₀, fun n hn p hp => (gnp_real _).trans_le (h n hn p hp)⟩

/-- The sparse range of pairing def::range and the dense range cover every `q ∈ [0, 3/4]`; they
meet exactly at `n q = D ℓ`. -/
theorem sparse_or_dense {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 3 / 4) :
    SparseRange D n q ∨ DenseRange n q := by
  rcases le_total ((n : ℝ) * q) (D * ℓ n) with h | h
  · exact Or.inl ⟨h0, by linarith, h⟩
  · exact Or.inr ⟨h, h1⟩

end GraphLinear.Components
