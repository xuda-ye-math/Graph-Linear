import GraphLinear.HEGraph.Seeds
import GraphLinear.Seeds.Asymptotics
import GraphLinear.Seeds.Types

/-!
# Explicit estimates of `seeds lem::first`, `lem::distinct` and `lem::reach`

The asymptotic steps of the three experiments of the sparse range, with explicit thresholds on
`ℓ`. The common tool is the absorption of the polynomial prefactors: `n + 1 ≤ e^b`, so
`e √(n + 1) ≤ e^(1 + b)` and `n^k ≤ e^(k b)`, while `b^(j+2) ≤ 2^((j+2)ℓ)`.

* `first_asymptotics` (`seeds lem::first`, step 4): `K = (1 + L)^(3ℓ²+2) ≤ e^(ℓ⁵)` once
  `ℓ ≥ 4(j + 4)`, so `θ ≤ e^(-2ℓ⁵)` gives `θ K ≤ 1`, `e θ K ≤ e^(-1)` and
  `e √(n+1) (eθK)^(n/K) ≤ e^(1 + b - n e^(-ℓ⁵)) ≤ e^(-b^(j+2))` once `3 b^(j+2) e^(ℓ⁵) ≤ n`.
* `distinct_asymptotics` (`seeds lem::distinct`, step 5): with `C = ⌈2D + 2⌉`, `r = ℓ²` and
  `h₀ = ⌊r/2⌋`, for `ℓ ≥ 4C + 2j + 18` the height `r - 1 - h₀` is at least `m = (j+2)ℓ + 6`,
  `2^h₀ ≥ 64 e^(Cℓ)`, and `typeBound m ≤ ½ e^(-2^m/5)` with `2^m ≥ 64 b^(j+2)`.
* `reach_asymptotics` (`seeds lem::reach`, step 4): with `C = ⌈2D + 2⌉` and `R = ℓ⁸`, for
  `ℓ ≥ 2C + j + 8` the exponent `R - 1` is at least `(j+2)ℓ + 3 + 2Cℓ⁶`, so
  `θ 2^(R-1) ≥ e^(-Cℓ⁶) 8 b^(j+2) e^(Cℓ⁶) = 8 b^(j+2)` and `(1 - θ)^(2^(R-1)) ≤ e^(-θ 2^(R-1))`.
-/

namespace GraphLinear.Seeds

open Real Scales Kernel

/-! ### Absorbing polynomial prefactors -/

/-- `2 ≤ e`. -/
theorem two_le_exp_one : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]

/-- `e^m ≤ 2^(2m)` for natural `m` (`e ≤ 4`). -/
theorem exp_natCast_le_two_pow (m : ℕ) : exp (m : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
  have h : exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  calc exp (m : ℝ) = exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 4 ^ m := pow_le_pow_left₀ (exp_pos 1).le h m
    _ = 2 ^ (2 * m) := by rw [pow_mul]; norm_num

/-- `n + 1 ≤ e^b` (from `n + 2 ≤ 2^b`). -/
theorem natCast_add_one_le_exp_b (n : ℕ) : (n : ℝ) + 1 ≤ exp (b n) := by
  have h1 : ((n + 2 : ℕ) : ℝ) ≤ ((2 ^ b n : ℕ) : ℝ) := by exact_mod_cast add_two_le_two_pow_b n
  have h2 : (2 : ℝ) ^ b n ≤ exp (b n) := by
    calc (2 : ℝ) ^ b n ≤ exp 1 ^ b n := pow_le_pow_left₀ (by norm_num) two_le_exp_one (b n)
      _ = exp (b n) := by rw [← Real.exp_nat_mul, mul_one]
  push_cast at h1
  linarith

/-- `n^k ≤ e^(k b)`. -/
theorem natCast_pow_le_exp_b (n k : ℕ) : (n : ℝ) ^ k ≤ exp (k * b n) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith [natCast_add_one_le_exp_b n]) k

/-- `e √(n + 1) ≤ e^(1 + b)`. -/
theorem exp_one_mul_sqrt_le (n : ℕ) : exp 1 * √((n : ℝ) + 1) ≤ exp (1 + b n) := by
  have h1 : √((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [exp_add]
  exact mul_le_mul_of_nonneg_left (h1.trans (natCast_add_one_le_exp_b n)) (exp_pos 1).le

/-- `b^k ≤ 2^(k ℓ)` in the reals. -/
theorem b_pow_le_two_pow (k n : ℕ) : (b n : ℝ) ^ k ≤ (2 : ℝ) ^ (k * ℓ n) := by
  exact_mod_cast b_pow_le_two_pow_ℓ k n

/-- `1 ≤ b^k` and `b ≤ b^k` for `k ≥ 1`. -/
theorem one_le_b_pow {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    1 ≤ (b n : ℝ) ^ k ∧ (b n : ℝ) ≤ (b n : ℝ) ^ k := by
  have hb : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
  exact ⟨one_le_pow₀ hb, by simpa using pow_le_pow_right₀ hb hk⟩

/-! ### `seeds lem::first` -/

/-- `(1 + L)^(3ℓ² + 2) ≤ 2^(ℓ⁵)` once `ℓ ≥ 4(j + 4)` and `L ≤ 2^((j+3)ℓ)`:
`1 + L ≤ 2^((j+3)ℓ + 1)` and `((j+3)ℓ + 1)(3ℓ² + 2) ≤ 4(j+4)ℓ³ ≤ ℓ⁵`. -/
theorem one_add_pow_le_two_pow {j l Lv : ℕ} (hl : 4 * (j + 4) ≤ l)
    (hL : Lv ≤ 2 ^ ((j + 3) * l)) : (1 + Lv) ^ (3 * l ^ 2 + 2) ≤ 2 ^ (l ^ 5) := by
  have hL' : 1 + Lv ≤ 2 ^ ((j + 3) * l + 1) := by
    have h0 : 1 ≤ 2 ^ ((j + 3) * l) := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have e1 : (j + 3) * l + 1 ≤ (j + 4) * l := by
    have : (j + 4) * l = (j + 3) * l + l := by ring
    omega
  have e2 : 3 * l ^ 2 + 2 ≤ 4 * l ^ 2 := by
    have : 4 ≤ l ^ 2 := by nlinarith
    omega
  have e3 : ((j + 3) * l + 1) * (3 * l ^ 2 + 2) ≤ l ^ 5 := by
    calc ((j + 3) * l + 1) * (3 * l ^ 2 + 2) ≤ ((j + 4) * l) * (4 * l ^ 2) := Nat.mul_le_mul e1 e2
      _ = (4 * (j + 4)) * l ^ 3 := by ring
      _ ≤ l * l ^ 3 := Nat.mul_le_mul_right _ hl
      _ = l ^ 4 := by ring
      _ ≤ l ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  calc (1 + Lv) ^ (3 * l ^ 2 + 2) ≤ (2 ^ ((j + 3) * l + 1)) ^ (3 * l ^ 2 + 2) :=
        Nat.pow_le_pow_left hL' _
    _ = 2 ^ (((j + 3) * l + 1) * (3 * l ^ 2 + 2)) := by rw [← pow_mul]
    _ ≤ 2 ^ (l ^ 5) := Nat.pow_le_pow_right (by norm_num) e3

/-- Field `FirstSteps.first_asymptotics`.
`seeds lem::first`, step 4 (asymptotics): with `K = (1 + L)^(3ℓ²+2) ≤ e^(ℓ⁵)` (for
`ℓ ≥ 4(j + 4)`) and `θ ≤ e^(-2ℓ⁵)`: `θ K ≤ e^(-ℓ⁵) ≤ 1` and `eθK ≤ e^(1-ℓ⁵) ≤ e^(-1)`, so
`e √(n+1) (eθK)^(n/K) ≤ e^(1 + b) e^(-n e^(-ℓ⁵)) ≤ exp(-b^(j+2))` once
`3 b^(j+2) e^(ℓ⁵) ≤ n` (`exists_pow_mul_exp_le`). -/
theorem first_asymptotics (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ θ : ℝ, 0 ≤ θ →
    θ ≤ exp (-2 * (ℓ n : ℝ) ^ 5) →
      θ * ((1 + L j n : ℕ) : ℝ) ^ (3 * seedRadius (ℓ n) + 2) ≤ 1 ∧
      exp 1 * √((n : ℝ) + 1) *
          (exp 1 * θ * ((1 + L j n : ℕ) : ℝ) ^ (3 * seedRadius (ℓ n) + 2)) ^
            ((n : ℝ) / ((1 + L j n : ℕ) : ℝ) ^ (3 * seedRadius (ℓ n) + 2)) ≤
        exp (-(b n : ℝ) ^ (j + 2)) := by
  obtain ⟨N₁, hN₁⟩ := exists_le_ℓ (4 * (j + 4))
  obtain ⟨N₂, hN₂⟩ := exists_pow_mul_exp_le (j + 2) 5 1 (c := 1 / 3) (by norm_num)
  refine ⟨max N₁ N₂, fun n hn θ hθ0 hθ => ?_⟩
  have hℓ := hN₁ n (le_of_max_le_left hn)
  have hbig := hN₂ n (le_of_max_le_right hn)
  set x : ℝ := (ℓ n : ℝ) with hx
  set K : ℝ := ((1 + L j n : ℕ) : ℝ) ^ (3 * seedRadius (ℓ n) + 2) with hK
  have hx2 : (2 : ℝ) ≤ x := by rw [hx]; exact_mod_cast two_le_ℓ n
  have hK1 : 1 ≤ K := one_le_pow₀ (by exact_mod_cast Nat.le_add_right 1 (L j n))
  have hKe : K ≤ exp (x ^ 5) := by
    have h1 : K ≤ ((2 ^ (ℓ n ^ 5) : ℕ) : ℝ) := by
      have := one_add_pow_le_two_pow hℓ (L_le_two_pow_ℓ j n)
      rw [hK]; unfold seedRadius; exact_mod_cast this
    have h2 : ((2 ^ (ℓ n ^ 5) : ℕ) : ℝ) ≤ exp (x ^ 5) := by
      calc ((2 ^ (ℓ n ^ 5) : ℕ) : ℝ) = (2 : ℝ) ^ (ℓ n ^ 5) := by norm_cast
        _ ≤ exp 1 ^ (ℓ n ^ 5) := pow_le_pow_left₀ (by norm_num) two_le_exp_one _
        _ = exp (x ^ 5) := by rw [← Real.exp_nat_mul, mul_one, hx, Nat.cast_pow]
    exact h1.trans h2
  have hθK : θ * K ≤ exp (-x ^ 5) := by
    calc θ * K ≤ exp (-2 * x ^ 5) * exp (x ^ 5) :=
          mul_le_mul hθ hKe (by linarith) (exp_pos _).le
      _ = exp (-x ^ 5) := by rw [← exp_add]; ring_nf
  have hx5 : (2 : ℝ) ≤ x ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hx2 5
    norm_num at this
    linarith
  refine ⟨hθK.trans (by rw [exp_le_one_iff]; linarith), ?_⟩
  have hbase0 : 0 ≤ exp 1 * θ * K := by positivity
  have hbase : exp 1 * θ * K ≤ exp (-1) := by
    calc exp 1 * θ * K = exp 1 * (θ * K) := by ring
      _ ≤ exp 1 * exp (-x ^ 5) := mul_le_mul_of_nonneg_left hθK (exp_pos 1).le
      _ = exp (1 - x ^ 5) := by rw [← exp_add]; ring_nf
      _ ≤ exp (-1) := exp_le_exp.mpr (by linarith)
  set z : ℝ := (n : ℝ) / K with hz
  have hz0 : 0 ≤ z := div_nonneg (Nat.cast_nonneg n) (by linarith)
  have hpow : (exp 1 * θ * K) ^ z ≤ exp (-z) := by
    calc (exp 1 * θ * K) ^ z ≤ exp (-1) ^ z := Real.rpow_le_rpow hbase0 hbase hz0
      _ = exp (-z) := by rw [← Real.exp_mul]; ring_nf
  have hzb : 3 * (b n : ℝ) ^ (j + 2) ≤ z := by
    have h1 : (n : ℝ) / exp (x ^ 5) ≤ z :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by linarith) hKe
    have h2 : 3 * (b n : ℝ) ^ (j + 2) ≤ (n : ℝ) / exp (x ^ 5) := by
      rw [le_div_iff₀ (exp_pos _)]
      rw [one_mul] at hbig
      linarith
    linarith
  obtain ⟨hb1, hbb⟩ := one_le_b_pow (k := j + 2) (by omega) n
  calc exp 1 * √((n : ℝ) + 1) * (exp 1 * θ * K) ^ z ≤ exp (1 + b n) * exp (-z) :=
        mul_le_mul (exp_one_mul_sqrt_le n) hpow (by positivity) (exp_pos _).le
    _ = exp (1 + b n - z) := by rw [← exp_add]; ring_nf
    _ ≤ exp (-(b n : ℝ) ^ (j + 2)) := exp_le_exp.mpr (by linarith)

/-! ### `seeds lem::distinct` -/

/-- The integer facts of `seeds lem::distinct` for `ℓ ≥ 4C + 2j + 18`: `6 + 2Cℓ ≤ ⌊ℓ²/2⌋`,
`⌊ℓ²/2⌋ + 1 ≤ ℓ²` and `(j+2)ℓ + 6 ≤ ℓ² - 1 - ⌊ℓ²/2⌋`. -/
theorem distinct_nat {j C l : ℕ} (hl : 4 * C + 2 * j + 18 ≤ l) :
    6 + 2 * (C * l) ≤ l ^ 2 / 2 ∧ l ^ 2 / 2 + 1 ≤ l ^ 2 ∧
      (j + 2) * l + 6 ≤ l ^ 2 - 1 - l ^ 2 / 2 := by
  have h1 : (4 * C + 2 * j + 18) * l ≤ l * l := Nat.mul_le_mul_right _ hl
  have h2 : (4 * C + 2 * j + 18) * l = 4 * (C * l) + 2 * ((j + 2) * l) + 14 * l := by ring
  have h3 : l ^ 2 = l * l := sq l
  have h4 : 18 ≤ l := by omega
  omega

/-- `typeBound m ≤ ½ e^(-2^m/5)`, since `4/5 ≤ e^(-1/5)`. -/
theorem typeBound_le_exp (m : ℕ) : typeBound m ≤ 1 / 2 * exp (-(2 : ℝ) ^ m / 5) := by
  unfold typeBound
  have h45 : (4 / 5 : ℝ) ≤ exp (-1 / 5) := by linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]
  have h : (4 / 5 : ℝ) ^ (2 ^ m) ≤ exp (-(2 : ℝ) ^ m / 5) := by
    calc (4 / 5 : ℝ) ^ (2 ^ m) ≤ exp (-1 / 5) ^ (2 ^ m) := pow_le_pow_left₀ (by norm_num) h45 _
      _ = exp (-(2 : ℝ) ^ m / 5) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  linarith

/-- Field `DistinctSteps.distinct_asymptotics`.
`seeds lem::distinct`, step 5 (asymptotics), with `r = ℓ²`, `h₀ = ⌊r/2⌋` and `C = ⌈2D + 2⌉`,
for `ℓ ≥ 4C + 2j + 18`: `2^h₀ e^(-(2D+2)ℓ) ≥ 2^(6 + 2Cℓ) e^(-Cℓ) ≥ 64 ≥ 50`, `h₀ + 1 ≤ r`, and
with `m = (j+2)ℓ + 6 ≤ r - 1 - h₀`:
`e √(n+1) (n² + n⁴) typeBound(r - 1 - h₀) ≤ e^(1 + b) · 2 e^(4b) · ½ e^(-2^m/5) ≤ exp(-b^(j+2))`,
since `2^m ≥ 64 b^(j+2)` (`b ≤ 2^ℓ`). -/
theorem distinct_asymptotics (j : ℕ) (D : ℝ) : ∃ N : ℕ, ∀ n ≥ N,
    50 ≤ (2 : ℝ) ^ (seedRadius (ℓ n) / 2) * exp (-(2 * D + 2) * ℓ n) ∧
    seedRadius (ℓ n) / 2 + 1 ≤ seedRadius (ℓ n) ∧
    exp 1 * √((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) ^ 4) *
        typeBound (seedRadius (ℓ n) - 1 - seedRadius (ℓ n) / 2) ≤
      exp (-(b n : ℝ) ^ (j + 2)) := by
  set C : ℕ := ⌈2 * D + 2⌉₊ with hC
  obtain ⟨N, hN⟩ := exists_le_ℓ (4 * C + 2 * j + 18)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨ha, hb', hc⟩ := distinct_nat (hN n hn)
  unfold seedRadius
  refine ⟨?_, hb', ?_⟩
  · have hCD : 2 * D + 2 ≤ (C : ℝ) := Nat.le_ceil _
    have hl0 : (0 : ℝ) ≤ ℓ n := Nat.cast_nonneg _
    have h1 : exp (-(C : ℝ) * ℓ n) ≤ exp (-(2 * D + 2) * ℓ n) := by
      have := mul_le_mul_of_nonneg_right hCD hl0
      exact exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) ^ (6 + 2 * (C * ℓ n)) ≤ (2 : ℝ) ^ (ℓ n ^ 2 / 2) :=
      pow_le_pow_right₀ (by norm_num) ha
    rw [pow_add] at h2
    have h3 : exp ((C * ℓ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * (C * ℓ n)) := exp_natCast_le_two_pow _
    have h4 : exp ((C * ℓ n : ℕ) : ℝ) * exp (-(C : ℝ) * ℓ n) = 1 := by
      rw [← exp_add, ← exp_zero]
      congr 1
      push_cast
      ring
    calc (50 : ℝ) ≤ 2 ^ 6 * (exp ((C * ℓ n : ℕ) : ℝ) * exp (-(C : ℝ) * ℓ n)) := by
          rw [h4]; norm_num
      _ = 2 ^ 6 * exp ((C * ℓ n : ℕ) : ℝ) * exp (-(C : ℝ) * ℓ n) := by ring
      _ ≤ 2 ^ 6 * 2 ^ (2 * (C * ℓ n)) * exp (-(C : ℝ) * ℓ n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) (exp_pos _).le
      _ ≤ 2 ^ (ℓ n ^ 2 / 2) * exp (-(2 * D + 2) * ℓ n) :=
          mul_le_mul h2 h1 (exp_pos _).le (by positivity)
  · set k := ℓ n ^ 2 - 1 - ℓ n ^ 2 / 2 with hk
    set m := (j + 2) * ℓ n + 6 with hm
    have htb : typeBound k ≤ 1 / 2 * exp (-(2 : ℝ) ^ m / 5) :=
      (typeBound_anti hc).trans (typeBound_le_exp m)
    have h2m : 64 * (b n : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ m := by
      have := b_pow_le_two_pow (j + 2) n
      have h64 : (2 : ℝ) ^ 6 = 64 := by norm_num
      rw [hm, pow_add (2 : ℝ), h64]
      linarith
    have hn2 : (n : ℝ) ^ 2 + (n : ℝ) ^ 4 ≤ 2 * exp (4 * b n) := by
      have h2 := natCast_pow_le_exp_b n 2
      have h4 := natCast_pow_le_exp_b n 4
      push_cast at h2 h4
      have hb0 : (0 : ℝ) ≤ b n := Nat.cast_nonneg _
      have h24 : exp (2 * b n) ≤ exp (4 * b n) := exp_le_exp.mpr (by linarith)
      linarith
    obtain ⟨hb1, hbb⟩ := one_le_b_pow (k := j + 2) (by omega) n
    have hsplit : exp (1 + 5 * b n - (2 : ℝ) ^ m / 5) =
        exp (1 + b n) * exp (4 * b n) * exp (-(2 : ℝ) ^ m / 5) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    calc exp 1 * √((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) ^ 4) * typeBound k
        ≤ exp (1 + b n) * (2 * exp (4 * b n)) * (1 / 2 * exp (-(2 : ℝ) ^ m / 5)) :=
          mul_le_mul (mul_le_mul (exp_one_mul_sqrt_le n) hn2 (by positivity) (exp_pos _).le)
            htb (typeBound_nonneg k) (by positivity)
      _ = exp (1 + 5 * b n - (2 : ℝ) ^ m / 5) := by rw [hsplit]; ring
      _ ≤ exp (-(b n : ℝ) ^ (j + 2)) := exp_le_exp.mpr (by linarith)

/-! ### `seeds lem::reach` -/

/-- The integer fact of `seeds lem::reach` for `ℓ ≥ 2C + j + 8`:
`(j+2)ℓ + 3 + 2Cℓ⁶ ≤ ℓ⁸ - 1`. -/
theorem reach_nat {j C l : ℕ} (hl : 2 * C + j + 8 ≤ l) :
    (j + 2) * l + 3 + 2 * (C * l ^ 6) ≤ l ^ 8 - 1 := by
  have h1 : (2 * C + j + 8) * l ^ 7 ≤ l * l ^ 7 := Nat.mul_le_mul_right _ hl
  have h2 : (2 * C + j + 8) * l ^ 7 = 2 * (C * l ^ 7) + (j + 2) * l ^ 7 + 6 * l ^ 7 := by ring
  have h3 : l * l ^ 7 = l ^ 8 := by ring
  have h4 : C * l ^ 6 ≤ C * l ^ 7 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have h5 : (j + 2) * l ≤ (j + 2) * l ^ 7 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) l)
  have h6 : 1 ≤ l ^ 7 := Nat.one_le_pow _ _ (by omega)
  omega

/-- Field `ReachSteps.reach_asymptotics`.
`seeds lem::reach`, step 4 (asymptotics), `R = ℓ⁸`, with `C = ⌈2D + 2⌉` and
`ℓ ≥ 2C + j + 8`: for `θ ≥ e^(-(2D+2)ℓ⁶) ≥ e^(-Cℓ⁶)`,
`θ 2^(R-1) ≥ e^(-Cℓ⁶) 2^((j+2)ℓ + 3) 4^(Cℓ⁶) ≥ 8 b^(j+2)`, and
`e √(n+1) n² (1-θ)^(2^(R-1)) ≤ e^(1 + b) e^(2b) exp(-θ 2^(R-1)) ≤ exp(-b^(j+2))`. -/
theorem reach_asymptotics (j : ℕ) (D : ℝ) : ∃ N : ℕ, ∀ n ≥ N, 1 ≤ messageRadius (ℓ n) ∧
    ∀ θ : ℝ, exp (-(2 * D + 2) * (ℓ n : ℝ) ^ 6) ≤ θ → θ ≤ 1 →
      exp 1 * √((n : ℝ) + 1) * ((n : ℝ) ^ 2 * (1 - θ) ^ (2 ^ (messageRadius (ℓ n) - 1))) ≤
        exp (-(b n : ℝ) ^ (j + 2)) := by
  set C : ℕ := ⌈2 * D + 2⌉₊ with hC
  obtain ⟨N, hN⟩ := exists_le_ℓ (2 * C + j + 8)
  refine ⟨N, fun n hn => ⟨?_, fun θ hθ hθ1 => ?_⟩⟩
  · unfold messageRadius
    exact Nat.one_le_pow _ _ (by have := two_le_ℓ n; omega)
  have hnat := reach_nat (hN n hn)
  unfold messageRadius
  set M : ℕ := 2 ^ (ℓ n ^ 8 - 1) with hM
  have hθ0 : 0 < θ := lt_of_lt_of_le (exp_pos _) hθ
  have h1 : (1 - θ) ^ M ≤ exp (-(θ * M)) := by
    calc (1 - θ) ^ M ≤ exp (-θ) ^ M :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg θ) M
      _ = exp (-(θ * M)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hCD : 2 * D + 2 ≤ (C : ℝ) := Nat.le_ceil _
  have hx6 : (0 : ℝ) ≤ (ℓ n : ℝ) ^ 6 := by positivity
  have hθC : exp (-(C : ℝ) * (ℓ n : ℝ) ^ 6) ≤ θ := by
    refine le_trans (exp_le_exp.mpr ?_) hθ
    have := mul_le_mul_of_nonneg_right hCD hx6
    linarith
  have hMb : 8 * (b n : ℝ) ^ (j + 2) * exp ((C * ℓ n ^ 6 : ℕ) : ℝ) ≤ (M : ℝ) := by
    have hb := b_pow_le_two_pow (j + 2) n
    have he := exp_natCast_le_two_pow (C * ℓ n ^ 6)
    have hp : (2 : ℝ) ^ ((j + 2) * ℓ n + 3 + 2 * (C * ℓ n ^ 6)) ≤ (2 : ℝ) ^ (ℓ n ^ 8 - 1) :=
      pow_le_pow_right₀ (by norm_num) hnat
    rw [pow_add, pow_add] at hp
    rw [hM, Nat.cast_pow, Nat.cast_ofNat]
    calc 8 * (b n : ℝ) ^ (j + 2) * exp ((C * ℓ n ^ 6 : ℕ) : ℝ)
        ≤ (8 * (2 : ℝ) ^ ((j + 2) * ℓ n)) * (2 : ℝ) ^ (2 * (C * ℓ n ^ 6)) :=
          mul_le_mul (by linarith) he (exp_pos _).le (by positivity)
      _ = (2 : ℝ) ^ ((j + 2) * ℓ n) * 2 ^ 3 * 2 ^ (2 * (C * ℓ n ^ 6)) := by ring
      _ ≤ (2 : ℝ) ^ (ℓ n ^ 8 - 1) := hp
  have hθM : 8 * (b n : ℝ) ^ (j + 2) ≤ θ * M := by
    have hE : exp (-(C : ℝ) * (ℓ n : ℝ) ^ 6) * exp ((C * ℓ n ^ 6 : ℕ) : ℝ) = 1 := by
      rw [← exp_add, ← exp_zero]
      congr 1
      push_cast
      ring
    calc 8 * (b n : ℝ) ^ (j + 2) =
          (exp (-(C : ℝ) * (ℓ n : ℝ) ^ 6) * exp ((C * ℓ n ^ 6 : ℕ) : ℝ)) *
            (8 * (b n : ℝ) ^ (j + 2)) := by rw [hE, one_mul]
      _ = exp (-(C : ℝ) * (ℓ n : ℝ) ^ 6) *
            (8 * (b n : ℝ) ^ (j + 2) * exp ((C * ℓ n ^ 6 : ℕ) : ℝ)) := by ring
      _ ≤ θ * M := mul_le_mul hθC hMb (by positivity) hθ0.le
  have hn2 : (n : ℝ) ^ 2 ≤ exp (2 * b n) := by
    have := natCast_pow_le_exp_b n 2
    push_cast at this
    exact this
  have hpow0 : 0 ≤ (1 - θ) ^ M := pow_nonneg (by linarith) M
  obtain ⟨hb1, hbb⟩ := one_le_b_pow (k := j + 2) (by omega) n
  calc exp 1 * √((n : ℝ) + 1) * ((n : ℝ) ^ 2 * (1 - θ) ^ M)
      ≤ exp (1 + b n) * (exp (2 * b n) * exp (-(θ * M))) :=
        mul_le_mul (exp_one_mul_sqrt_le n) (mul_le_mul hn2 h1 hpow0 (exp_pos _).le)
          (mul_nonneg (by positivity) hpow0) (exp_pos _).le
    _ = exp (1 + 3 * b n - θ * M) := by rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ exp (-(b n : ℝ) ^ (j + 2)) := exp_le_exp.mpr (by linarith)

end GraphLinear.Seeds
