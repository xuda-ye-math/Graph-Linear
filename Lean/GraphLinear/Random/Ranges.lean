import GraphLinear.Scales

/-!
# The sparse range of edge probabilities

`pairing def::range`: the sparse range `0 ≤ n p ≤ D ℓ`, its middle part `1/16 ≤ n p ≤ D ℓ`, and
the small part `0 ≤ n p ≤ 1/16`. Each range contains the condition `0 ≤ p ≤ 1`, and `D` is an
arbitrary real parameter (the paper's value is `Scales.D`).
-/

namespace GraphLinear

open Scales

/-- The sparse range (`pairing def::range`): `0 ≤ p ≤ 1` and `n p ≤ D ℓ`. -/
def SparseRange (D : ℝ) (n : ℕ) (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1 ∧ (n : ℝ) * p ≤ D * ℓ n

/-- The middle part of the sparse range (`pairing def::range`): `1/16 ≤ n p ≤ D ℓ`. -/
def Middle (D : ℝ) (n : ℕ) (p : ℝ) : Prop := 1 / 16 ≤ (n : ℝ) * p ∧ SparseRange D n p

/-- The small part of the sparse range (`pairing lem::small` (1)): `0 ≤ p ≤ 1` and
`n p ≤ 1/16`. -/
def SmallRange (n : ℕ) (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1 ∧ (n : ℝ) * p ≤ 1 / 16

/-- The middle range lies in the sparse range. -/
theorem Middle.sparseRange {D : ℝ} {n : ℕ} {p : ℝ} (h : Middle D n p) : SparseRange D n p :=
  h.2

/-- The small range lies in the sparse range as soon as `D ≥ 1/32` (since `ℓ ≥ 2`). -/
theorem SmallRange.sparseRange {D : ℝ} (hD : 1 / 32 ≤ D) {n : ℕ} {p : ℝ} (h : SmallRange n p) :
    SparseRange D n p := by
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  have h2 : (2 : ℝ) ≤ ℓ n := by exact_mod_cast two_le_ℓ n
  nlinarith

/-- A point of the sparse range lies in the small range or in the middle range. -/
theorem SparseRange.small_or_middle {D : ℝ} {n : ℕ} {p : ℝ} (h : SparseRange D n p) :
    SmallRange n p ∨ Middle D n p := by
  by_cases hs : (n : ℝ) * p ≤ 1 / 16
  · exact Or.inl ⟨h.1, h.2.1, hs⟩
  · exact Or.inr ⟨by linarith, h⟩

end GraphLinear
