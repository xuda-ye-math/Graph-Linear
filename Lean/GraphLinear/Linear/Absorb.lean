import GraphLinear.Scales

/-!
# The canonization bound absorbs encodings and polynomial terms

The machine contract charges a local canonization on `u` points with `f A j u` for a constant
`A` chosen by the machine. This module shows that such a constant always exists: when the
external canonization runs on an encoding of `c (u + 1) ^ k` points within `f A₀ j` of that
order, and the surrounding work is a polynomial `d (u + 1) ^ e + R`, the total is at most
`f A j u` for a constant `A` that does not depend on `u` (`exists_f_absorb`). The reason is that
the bit length of `c (u + 1) ^ k` is at most a constant multiple of the bit length of `u`
(`b_mul_pow_le`).
-/

namespace GraphLinear.Linear

open Scales

/-- The bit length of `c (u + 1) ^ k` is at most `⌈log₂ (c + 2)⌉ + k` times the bit length of
`u`. -/
theorem b_mul_pow_le (c k u : ℕ) : b (c * (u + 1) ^ k) ≤ (Nat.clog 2 (c + 2) + k) * b u := by
  have h1 : c + 2 ≤ 2 ^ Nat.clog 2 (c + 2) := Nat.le_pow_clog one_lt_two _
  have h2 : u + 2 ≤ 2 ^ b u := add_two_le_two_pow_b u
  have hb := one_le_b u
  have h3 : c * (u + 1) ^ k + 2 ≤ (c + 2) * (u + 2) ^ k := by
    have h4 : (u + 1) ^ k ≤ (u + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have h5 : 1 ≤ (u + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left c h4]
  refine Nat.clog_le_of_le_pow ?_
  calc c * (u + 1) ^ k + 2 ≤ (c + 2) * (u + 2) ^ k := h3
    _ ≤ 2 ^ Nat.clog 2 (c + 2) * (2 ^ b u) ^ k := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 k)
    _ = 2 ^ (Nat.clog 2 (c + 2) + b u * k) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((Nat.clog 2 (c + 2) + k) * b u) := by
        refine Nat.pow_le_pow_right two_pos ?_
        nlinarith [Nat.mul_le_mul_left (Nat.clog 2 (c + 2)) hb]

/-- The canonization bound on an encoding of `c (u + 1) ^ k` points is a canonization bound on
`u` points with a larger constant. -/
theorem f_mul_pow_le (A j c k u : ℕ) :
    f A j (c * (u + 1) ^ k) ≤ f (A * (Nat.clog 2 (c + 2) + k) ^ j) j u := by
  unfold f
  refine Nat.pow_le_pow_right two_pos ?_
  calc A * b (c * (u + 1) ^ k) ^ j ≤ A * ((Nat.clog 2 (c + 2) + k) * b u) ^ j :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (b_mul_pow_le c k u) j)
    _ = A * (Nat.clog 2 (c + 2) + k) ^ j * b u ^ j := by rw [mul_pow, mul_assoc]

/-- A constant factor is absorbed by the canonization bound: `K ≤ f ⌈log₂ K⌉ j u`. -/
theorem le_f_clog (K j u : ℕ) : K ≤ f (Nat.clog 2 K) j u := by
  refine (Nat.le_pow_clog one_lt_two K).trans (Nat.pow_le_pow_right two_pos ?_)
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (one_le_b u))

/-- **Absorption.** For `j ≥ 1` there is a constant `A` such that, for every `u`, a
canonization within `f A₀ j` on an encoding of `c (u + 1) ^ k` points together with work
`d (u + 1) ^ e + R` costs at most `f A j u`. -/
theorem exists_f_absorb (A₀ : ℕ) {j : ℕ} (hj : 1 ≤ j) (c k d e R : ℕ) :
    ∃ A : ℕ, ∀ u : ℕ, d * (u + 1) ^ e + f A₀ j (c * (u + 1) ^ k) + R ≤ f A j u := by
  refine ⟨Nat.clog 2 (d + 1 + R) + (A₀ * (Nat.clog 2 (c + 2) + k) ^ j + e), fun u => ?_⟩
  rw [← f_mul_f, ← f_mul_f]
  have h1 : f A₀ j (c * (u + 1) ^ k) ≤ f (A₀ * (Nat.clog 2 (c + 2) + k) ^ j) j u :=
    f_mul_pow_le A₀ j c k u
  have h2 : (u + 1) ^ e ≤ f e j u :=
    (Nat.pow_le_pow_left (by omega) e).trans (add_two_pow_le_f e u hj)
  have h3 : d + 1 + R ≤ f (Nat.clog 2 (d + 1 + R)) j u := le_f_clog _ j u
  have h4 := one_le_f (A₀ * (Nat.clog 2 (c + 2) + k) ^ j) j u
  have h5 := one_le_f e j u
  set x := f (A₀ * (Nat.clog 2 (c + 2) + k) ^ j) j u
  set y := f e j u
  calc d * (u + 1) ^ e + f A₀ j (c * (u + 1) ^ k) + R ≤ d * y + x + R :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left d h2) h1) R
    _ ≤ (d + 1 + R) * (x * y) := by
        have hx : x ≤ x * y := Nat.le_mul_of_pos_right x h5
        have hy : y ≤ x * y := Nat.le_mul_of_pos_left y h4
        have hp : 1 ≤ x * y := h4.trans hx
        nlinarith [Nat.mul_le_mul_left d hy, Nat.mul_le_mul_left R hp]
    _ ≤ f (Nat.clog 2 (d + 1 + R)) j u * (x * y) := Nat.mul_le_mul_right _ h3

end GraphLinear.Linear
