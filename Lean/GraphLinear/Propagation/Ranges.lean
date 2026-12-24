import GraphLinear.Core.KCore
import GraphLinear.Propagation.Steps
import GraphLinear.Random.Gnp
import GraphLinear.Random.Negligible

/-!
# The ranges of the second estimate and the auxiliary core

propagation def::range and def::exterior. The second estimate covers the dense range
`D ℓ ≤ n p`, `p ≤ 3/4`, split at `n p = 1000 log₂ n` into the high range and the intermediate
range. In the intermediate range the analysis uses the auxiliary core `B`, the `k`-core of `G`
for `k = ⌊n p / 4⌋`, and its exterior `U = V \ B`. These objects occur only in the probability
estimates: the algorithm has no access to `p` or `k`.

The module also states, as propositions, the conclusions of propagation lem::outside, lem::high
and lem::half used by components.md: `OutsideBound`, `HighContraction`, `HighBound`,
`HalfContraction` and `HalfBound`. They are proved from their steps in the modules `Outside`,
`High` and `Half`.
-/

namespace GraphLinear.Propagation

open Finset Real Scales GraphLinear.Random GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- def::range: the range of the second estimate, `n p ≥ D ℓ` and `p ≤ 3/4`. It is the range of
the selection theorem in the form `Refine.negligible_selection_fail`. -/
def DenseRange (n : ℕ) (p : ℝ) : Prop := D * ℓ n ≤ n * p ∧ p ≤ 3 / 4

/-- def::range: the high range `n p ≥ 1000 log₂ n` inside the dense range. -/
def HighRange (n : ℕ) (p : ℝ) : Prop := DenseRange n p ∧ 1000 * logb 2 n ≤ n * p

/-- def::range: the intermediate range `D ℓ ≤ n p ≤ 1000 log₂ n`. It is empty unless
`log₂ n ≥ 10¹² ℓ`. -/
def MidRange (n : ℕ) (p : ℝ) : Prop := DenseRange n p ∧ n * p ≤ 1000 * logb 2 n

/-- In the dense range `p > 0` and `n ≥ 1`. -/
theorem DenseRange.pos {p : ℝ} (h : DenseRange n p) : 0 < p ∧ 1 ≤ n := by
  have hD : (0 : ℝ) < D * ℓ n := mul_pos D_pos (by exact_mod_cast (by have := two_le_ℓ n; omega))
  have hnp : 0 < (n : ℝ) * p := hD.trans_le h.1
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp at hnp
  · exact ⟨pos_of_mul_pos_right hnp (Nat.cast_nonneg n), h0⟩

/-- In the dense range `p` is a probability. -/
theorem DenseRange.nonneg {p : ℝ} (h : DenseRange n p) : 0 ≤ p := h.pos.1.le

/-- In the dense range `p` is a probability. -/
theorem DenseRange.le_one {p : ℝ} (h : DenseRange n p) : p ≤ 1 := by linarith [h.2]

/-- Every dense parameter is high or intermediate. -/
theorem DenseRange.high_or_mid {p : ℝ} (h : DenseRange n p) : HighRange n p ∨ MidRange n p := by
  rcases le_total (1000 * logb 2 n) (n * p) with h' | h'
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h, h'⟩

/-- In the dense range `n p ≥ 2 · 10¹⁵`. -/
theorem DenseRange.le_mul {p : ℝ} (h : DenseRange n p) : 2 * 10 ^ 15 ≤ (n : ℝ) * p := by
  have hl : (2 : ℝ) ≤ ℓ n := by exact_mod_cast two_le_ℓ n
  have h1 := h.1
  rw [D] at h1
  nlinarith

/-- def::exterior: the degree threshold `k = ⌊n p / 4⌋` of the auxiliary core. -/
noncomputable def kOf (n : ℕ) (p : ℝ) : ℕ := ⌊(n : ℝ) * p / 4⌋₊

/-- `k ≤ n p / 4`. -/
theorem kOf_le {p : ℝ} (hp : 0 ≤ p) : (kOf n p : ℝ) ≤ n * p / 4 :=
  Nat.floor_le (by positivity)

/-- `k > n p / 4 - 1`. -/
theorem lt_kOf_add_one (p : ℝ) : (n : ℝ) * p / 4 < kOf n p + 1 :=
  Nat.lt_floor_add_one _

/-- def::exterior: the auxiliary core `B`, the `k`-core of `G` with `k = ⌊n p / 4⌋`. -/
noncomputable def auxCore (G : Graph n) (p : ℝ) : Finset (Fin n) := Decomp.kCore G (kOf n p)

/-- def::exterior: the exterior `U = V \ B` of the auxiliary core. -/
noncomputable def exterior (G : Graph n) (p : ℝ) : Finset (Fin n) := univ \ auxCore G p

/-- Every vertex of the auxiliary core has at least `k` neighbours in the core. -/
theorem le_degIn_auxCore (G : Graph n) (p : ℝ) {v : Fin n} (hv : v ∈ auxCore G p) :
    kOf n p ≤ Decomp.degIn G (auxCore G p) v :=
  Decomp.kCore_isDense G (kOf n p) v hv

/-- A vertex lies in the exterior iff it lies outside the auxiliary core. -/
theorem mem_exterior {G : Graph n} {p : ℝ} {v : Fin n} :
    v ∈ exterior G p ↔ v ∉ auxCore G p := by
  simp [exterior]

/-! ### The headline statements -/

/-- lem::outside: in the intermediate range, outside a negligible event, `|U| ≤ n / b⁴` and the
maximum degree is at most `L`. -/
def OutsideBound (j : ℕ) : Prop :=
  Negligible j MidRange fun n p => prob n p {G : Graph n |
    (n : ℝ) / (b n : ℝ) ^ 4 < #(exterior G p) ∨ ∃ v, L j n < deg G v}

/-- lem::half, the contraction: in the intermediate range, outside a negligible event, on
successful selection `|B ∩ S_{i+1}| ≤ max(L, |B ∩ S_i| / 2)` for `0 ≤ i < b`. -/
def HalfContraction (j : ℕ) : Prop :=
  Negligible j MidRange fun n p => prob n p {G : Graph n | ∃ c, selection G = some c ∧
    ∃ i < b n, L j n < #(auxCore G p ∩ Sset G c (i + 2)) ∧
      #(auxCore G p ∩ Sset G c (i + 1)) < 2 * #(auxCore G p ∩ Sset G c (i + 2))}

/-- lem::high, the contraction: in the high range, outside a negligible event, on successful
selection `|S_{i+1}| ≤ max(L, |S_i| / 2)` for `0 ≤ i < b`. -/
def HighContraction (j : ℕ) : Prop :=
  Negligible j HighRange fun n p => prob n p {G : Graph n | ∃ c, selection G = some c ∧
    ∃ i < b n, L j n < #(Sset G c (i + 2)) ∧ #(Sset G c (i + 1)) < 2 * #(Sset G c (i + 2))}

/-- lem::half, the consequences: in the intermediate range, outside a negligible event, on
successful selection `|S \ U| ≤ L` and `∑_{i<b} |S_{i-1}| ≤ 4 n`. -/
def HalfBound (j : ℕ) : Prop :=
  Negligible j MidRange fun n p => prob n p {G : Graph n | ∃ c, selection G = some c ∧
    ¬ (#(finalSet G c \ exterior G p) ≤ L j n ∧ activeSum G c ≤ 4 * n)}

/-- lem::high, the consequences: in the high range, outside a negligible event, on successful
selection `|S| ≤ L` and `∑_{i<b} |S_{i-1}| ≤ 4 n`. -/
def HighBound (j : ℕ) : Prop :=
  Negligible j HighRange fun n p => prob n p {G : Graph n | ∃ c, selection G = some c ∧
    ¬ (#(finalSet G c) ≤ L j n ∧ activeSum G c ≤ 4 * n)}

end GraphLinear.Propagation
