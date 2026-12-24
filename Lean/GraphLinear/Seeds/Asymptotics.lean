import GraphLinear.Budget
import GraphLinear.Random.Ranges

/-!
# Explicit asymptotics of `seeds.md`

The `o(1)` and `n^{o(1)}` of the outline in explicit form: `b^k e^(K ℓ^m) ≤ c n` for large `n`
(for all `k, m`, real `K` and `c > 0`), `ℓ n ≥ m` for large `n`, and `p ≤ 1/2` on the sparse
range for large `n`; also the elementary bound `1 - p ≥ e^(-2p)` on `[0, 1/2]`.
-/

namespace GraphLinear.Seeds

open Real Scales

/-- `b^k e^(K ℓ^m) ≤ c n` for large `n`, for all `k, m`, real `K` and `c > 0`: `b` and
`e^(K ℓ^m) ≤ 2^(⌈K/log 2⌉ ℓ^m)` are subpolynomial (`subpoly_b`, `subpoly_two_pow_ℓ`,
`Subpoly.mul_le_self`). -/
theorem exists_pow_mul_exp_le (k m : ℕ) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, (b n : ℝ) ^ k * exp (K * (ℓ n : ℝ) ^ m) ≤ c * n := by
  set K' : ℕ := ⌈K / log 2⌉₊
  have hK' : K ≤ K' * log 2 := by
    have h := Nat.le_ceil (K / log 2)
    rw [div_le_iff₀ (log_pos one_lt_two)] at h
    exact h
  have hsub : Subpoly (fun n => (b n : ℝ) ^ k * ((2 ^ (K' * ℓ n ^ m) : ℕ) : ℝ)) :=
    (subpoly_b.pow (fun n => Nat.cast_nonneg _) k).mul (subpoly_two_pow_ℓ K' m)
      (fun n => pow_nonneg (Nat.cast_nonneg _) k)
  obtain ⟨N, hN⟩ := hsub.mul_le_self (C := 1 / c) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hexp : exp (K * (ℓ n : ℝ) ^ m) ≤ ((2 ^ (K' * ℓ n ^ m) : ℕ) : ℝ) := by
    have h2' : ((2 ^ (K' * ℓ n ^ m) : ℕ) : ℝ) = exp (((K' * ℓ n ^ m : ℕ) : ℝ) * log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]; push_cast; ring
    rw [h2', exp_le_exp]
    push_cast
    have : 0 ≤ (ℓ n : ℝ) ^ m := by positivity
    nlinarith
  have hb : 0 ≤ (b n : ℝ) ^ k := by positivity
  have h2 : (b n : ℝ) ^ k * exp (K * (ℓ n : ℝ) ^ m) ≤
      (b n : ℝ) ^ k * ((2 ^ (K' * ℓ n ^ m) : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hexp hb
  have h3 : (b n : ℝ) ^ k * ((2 ^ (K' * ℓ n ^ m) : ℕ) : ℝ) ≤ c * n := by
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hc] at h
    linarith
  exact h2.trans h3

/-- `ℓ n ≥ m` for large `n` (`tendsto_ℓ`). -/
theorem exists_le_ℓ (m : ℕ) : ∃ N : ℕ, ∀ n ≥ N, m ≤ ℓ n :=
  Filter.eventually_atTop.mp (tendsto_ℓ.eventually_ge_atTop m)

/-- On the sparse range `p ≤ 1/2` for large `n` (`Dℓ ≤ n/2`). -/
theorem exists_le_half (D : ℝ) : ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, SparseRange D n p → p ≤ 1 / 2 := by
  obtain ⟨N, hN⟩ := exists_pow_mul_exp_le 0 1 D (c := 1 / 2) (by norm_num)
  refine ⟨max N 1, fun n hn p hp => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have h2 : D * ℓ n ≤ exp (D * (ℓ n : ℝ) ^ 1) := by
    rw [pow_one]; linarith [add_one_le_exp (D * ℓ n)]
  simp only [pow_zero, one_mul] at h1
  have h3 : (n : ℝ) * p ≤ 1 / 2 * n := by linarith [hp.2.2]
  nlinarith

/-- On the sparse range `p < 1` for large `n`. -/
theorem exists_lt_one (D : ℝ) : ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, SparseRange D n p → p < 1 := by
  obtain ⟨N, hN⟩ := exists_le_half D
  exact ⟨N, fun n hn p hp => by linarith [hN n hn p hp]⟩

/-- `1 - p ≥ e^(-2p)` on `[0, 1/2]`. -/
theorem exp_neg_two_mul_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) : exp (-2 * p) ≤ 1 - p := by
  have ha := add_one_le_exp (2 * p)
  have hpos : 0 < exp (2 * p) := exp_pos _
  have he : exp (-2 * p) = (exp (2 * p))⁻¹ := by rw [← exp_neg]; ring_nf
  rw [he, inv_le_comm₀ hpos (by linarith)]
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
  nlinarith

end GraphLinear.Seeds
