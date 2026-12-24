import GraphLinear.Refine.StartExtract

/-!
# The sums over the records of the initial size test

refinement lem::start, the sums over the records, with `λ = Dℓ` and `w = ⌊λ^{1/100}⌋`.

* Step 1: `(1 + w)^n (4 / √λ)^⌊n/8⌋ ≤ exp(-n)` for large `n`. With `L = log λ`, the logarithm of
  the left side is at most `n (log 2 + L/100) + (n/8 - 1)(log 4 - L/2)`, because
  `1 + w ≤ 2λ^{1/100}`, `⌊n/8⌋ ≥ n/8 - 1` and `4 / √λ < 1`; the coefficient of `n` is
  `log 2 + (log 4)/8 - 21L/400`, which is below `-1` with room to spare once `L ≥ 80`.
* Step 2: `(1 + w + ℓ⁶)^n exp(-(1/8)(δn/4)(δw/16)) ≤ exp(-n)` for large `n`. Since
  `ℓ ≤ λ < (w + 1)^{100}`, the base is at most `2 (w + 1)^{600}`, and the claim reduces to
  `log 2 + 1 + 600 log(w + 1) ≤ δ² w / 512`, which holds once `w ≥ 10^{60}`.
-/

namespace GraphLinear.Refine

open Finset Real Scales GraphLinear.Random

variable {n : ℕ}

/-- `ℓ ≤ λ = Dℓ`. -/
theorem ℓ_le_flipScale (n : ℕ) : (ℓ n : ℝ) ≤ flipScale n := by
  rw [flipScale, show D = 10 ^ 15 from rfl]
  have : (0 : ℝ) ≤ ℓ n := Nat.cast_nonneg _
  nlinarith

/-- `w + 1 ≤ 2 λ^{1/100}`. -/
theorem wStart_add_one_le (n : ℕ) :
    ((wStart n + 1 : ℕ) : ℝ) ≤ 2 * flipScale n ^ (1 / 100 : ℝ) := by
  have h1 : 1 ≤ flipScale n ^ (1 / 100 : ℝ) :=
    Real.one_le_rpow (one_le_flipScale n) (by norm_num)
  have h2 : (wStart n : ℝ) ≤ flipScale n ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
  push_cast
  linarith

/-- lem::start, step 1, the sum over the `(1 + w)^n` records:
`(1 + w)^n (4 / √λ)^⌊n/8⌋ ≤ exp(-n)` for large `n`, because `w ≤ λ^{1/100}` and
`1/100 < 1/16`. -/
theorem start_step1_sum : ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ((wStart n + 1 : ℕ) : ℝ) ^ n * (4 / √(flipScale n)) ^ (n / 8) ≤ exp (-(n : ℝ)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (tendsto_ℓ.eventually_ge_atTop ⌈exp 80⌉₊)
  refine ⟨max N 20, fun n hn => ?_⟩
  set lam := flipScale n with hlam
  have hlam1 : 1 ≤ lam := one_le_flipScale n
  have hlam0 : 0 < lam := by linarith
  set L := log lam with hL
  have hL80 : 80 ≤ L := by
    have h1 : exp 80 ≤ (ℓ n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN n (le_of_max_le_left hn))
    have h2 := ℓ_le_flipScale n
    rw [hL, ← Real.log_exp 80]
    exact Real.log_le_log (exp_pos 80) (h1.trans h2)
  have hn20 : (20 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  set u : ℝ := ((wStart n + 1 : ℕ) : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hlogu : log u ≤ log 2 + L / 100 := by
    have h := wStart_add_one_le n
    have h' : log u ≤ log (2 * lam ^ (1 / 100 : ℝ)) :=
      Real.log_le_log hu0 h
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hlam0] at h'
    linarith
  set β : ℝ := 4 / √lam with hβ
  have hsq : 0 < √lam := Real.sqrt_pos.2 hlam0
  have hβ0 : 0 < β := by positivity
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hlogβ : log β = log 4 - L / 2 := by
    rw [hβ, Real.log_div (by norm_num) hsq.ne', Real.log_sqrt hlam0.le]
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < log 2 := Real.log_pos (by norm_num)
  set m := n / 8 with hm
  have hm8 : (n : ℝ) / 8 - 1 ≤ m := by
    have : n < 8 * m + 8 := by omega
    have : (n : ℝ) < 8 * m + 8 := by exact_mod_cast this
    linarith
  rw [← Real.exp_log (pow_pos hu0 n), ← Real.exp_log (pow_pos hβ0 m), ← exp_add,
    Real.log_pow, Real.log_pow]
  refine exp_le_exp.2 ?_
  have h1 : (n : ℝ) * log u ≤ n * (log 2 + L / 100) :=
    mul_le_mul_of_nonneg_left hlogu (Nat.cast_nonneg _)
  have hneg : log β ≤ 0 := by rw [hlogβ, hlog4]; linarith
  have h2 : (m : ℝ) * log β ≤ ((n : ℝ) / 8 - 1) * log β := mul_le_mul_of_nonpos_right hm8 hneg
  rw [hlogβ, hlog4] at h2
  nlinarith [mul_nonneg (sub_nonneg.2 hn20) (sub_nonneg.2 hL80)]

/-- `ℓ ≤ (w + 1)^{100}`, because `ℓ^{1/100} ≤ λ^{1/100} < w + 1`. -/
theorem ℓ_le_wStart_add_one_pow (n : ℕ) : (ℓ n : ℝ) ≤ ((wStart n : ℝ) + 1) ^ 100 := by
  have h1 : flipScale n ^ (1 / 100 : ℝ) < (wStart n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : (ℓ n : ℝ) ^ (1 / 100 : ℝ) ≤ flipScale n ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (ℓ_le_flipScale n) (by norm_num)
  have h3 : ((ℓ n : ℝ) ^ (1 / 100 : ℝ)) ^ 100 = ℓ n := by
    rw [show (1 / 100 : ℝ) = ((100 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by norm_num)
  rw [← h3]
  exact pow_le_pow_left₀ (by positivity) (h2.trans h1.le) 100

/-- `log y ≤ 2 √y` for `y > 0`. -/
theorem log_le_two_mul_sqrt {y : ℝ} (hy : 0 < y) : log y ≤ 2 * √y := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  rw [Real.log_sqrt hy.le] at h
  linarith

/-- lem::start, step 2, the sum over the `(1 + w + ℓ⁶)^n` records:
`(1 + w + ℓ⁶)^n exp(-(1/8)(δn/4)(δw/16)) ≤ exp(-n)` for large `n`, because `w / log ℓ → ∞`. -/
theorem start_step2_sum : ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ((ℓ n ^ 6 + wStart n + 1 : ℕ) : ℝ) ^ n *
      exp (-(1 / 8) * (δ * n / 4 * (δ * wStart n / 16))) ≤ exp (-(n : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_le_wStart (10 ^ 60)
  refine ⟨N, fun n hn => ?_⟩
  have hw60 : ((10 ^ 60 : ℕ) : ℝ) ≤ (wStart n : ℝ) := Nat.cast_le.2 (hN n hn)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hw60
  have hℓ := ℓ_le_wStart_add_one_pow n
  have hl0 : (0 : ℝ) ≤ ℓ n := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) < ((ℓ n ^ 6 + wStart n + 1 : ℕ) : ℝ) := by positivity
  have hXe : ((ℓ n ^ 6 + wStart n + 1 : ℕ) : ℝ) = (ℓ n : ℝ) ^ 6 + (wStart n : ℝ) + 1 := by
    push_cast
    ring
  generalize ((ℓ n ^ 6 + wStart n + 1 : ℕ) : ℝ) = X at hX0 hXe ⊢
  generalize (wStart n : ℝ) = w at hw60 hℓ hXe ⊢
  generalize (ℓ n : ℝ) = l at hℓ hXe hl0
  have hw0 : 0 ≤ w := le_trans (by positivity) hw60
  obtain ⟨y, hy⟩ : ∃ y, y = w + 1 := ⟨_, rfl⟩
  rw [← hy] at hℓ
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hXle : X ≤ 2 * y ^ 600 := by
    have h1 : l ^ 6 ≤ y ^ 600 := by
      calc l ^ 6 ≤ (y ^ 100) ^ 6 := pow_le_pow_left₀ hl0 hℓ 6
        _ = y ^ 600 := by rw [← pow_mul]
    have h2 : y ≤ y ^ 600 := le_self_pow₀ hy1 (by norm_num)
    rw [hXe]
    linarith
  have hlogX : log X ≤ log 2 + 600 * log y := by
    have h := Real.log_le_log hX0 hXle
    rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  have hlogy : log y ≤ 2 * √y := log_le_two_mul_sqrt hy0
  have ht2 : √y ^ 2 = y := Real.sq_sqrt hy0.le
  have ht30 : (10 : ℝ) ^ 30 ≤ √y := by
    rw [Real.le_sqrt (by positivity) hy0.le]
    linarith
  generalize √y = t at hlogy ht2 ht30
  have hl2 := Real.log_two_lt_d9
  have ht0 : 0 ≤ t := le_trans (by positivity) ht30
  have hwt : w = t * t - 1 := by
    rw [← sq, ht2, hy]
    ring
  have key : log X + 1 ≤ δ * δ * w / 512 := by
    have hE : δ * δ * w / 512 = (δ * δ / 512) * w := by ring
    have he : (1202 : ℝ) ≤ δ * δ / 512 * 10 ^ 30 := by
      rw [show δ = 1 / 10 ^ 10 from rfl]
      norm_num
    have hE1 : δ * δ / 512 ≤ 1 := by
      rw [show δ = 1 / 10 ^ 10 from rfl]
      norm_num
    have hE0 : 0 ≤ δ * δ / 512 := by have := δ_pos; positivity
    rw [hE]
    generalize δ * δ / 512 = E at he hE1 hE0
    have h1 : (10 : ℝ) ^ 30 * t ≤ t * t := mul_le_mul_of_nonneg_right ht30 ht0
    have h23 : 1202 * t ≤ E * (t * t) :=
      calc 1202 * t ≤ E * 10 ^ 30 * t := mul_le_mul_of_nonneg_right he ht0
        _ = E * (10 ^ 30 * t) := by ring
        _ ≤ E * (t * t) := mul_le_mul_of_nonneg_left h1 hE0
    rw [hwt, mul_sub, mul_one]
    linarith
  rw [← Real.exp_log (pow_pos hX0 n), Real.log_pow, ← exp_add]
  refine exp_le_exp.2 ?_
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h := mul_le_mul_of_nonneg_left key hn0
  have e : (n : ℝ) * log X + -(1 / 8) * (δ * n / 4 * (δ * w / 16)) =
      n * (log X + 1) - n * (δ * δ * w / 512) - n := by ring
  rw [e]
  linarith

end GraphLinear.Refine
