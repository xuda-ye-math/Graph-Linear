import GraphLinear.Pairing.Simple

/-!
# The arithmetic of few centres near cycles

The explicit estimates of `pairing prop::balls` with `q = 8R + 1 = 8ℓ⁸ + 1` and
`t = ⌈exp (C₀ ℓ⁹)⌉` (`BallsArith`). They hold for every `n ≥ 1` with `C₀ = 14j + 70` and
`C₁ = 18j + 95` (`ballsArith`): `e q (3L)^q ≤ exp ((9j + 55) ℓ⁹)`, so `t! ≥ (t/e)^t` gives
`(q (3L)^q)^t / t! ≤ exp (-2 ℓ⁹ t)`; the cost of simplicity is at most `exp K` with
`K + b^(j+2) ≤ (12j + 63) 2^((2j+7)ℓ) ≤ t`; and the covering bound and `L⁴` are at most
`exp ((18j + 95) ℓ⁹)`.
-/

namespace GraphLinear.Pairing

open Finset Real Scales Kernel

/-- The cycle length `q = 8R + 1 = 2 (4R) + 1` of `pairing prop::balls`. -/
def cycleLen (ℓ : ℕ) : ℕ := 8 * messageRadius ℓ + 1

/-- The number `t = ⌈exp (C₀ ℓ⁹)⌉` of disjoint short cycles of `pairing prop::balls`. -/
noncomputable def cycleCount (C₀ : ℝ) (ℓ : ℕ) : ℕ := ⌈exp (C₀ * (ℓ : ℝ) ^ 9)⌉₊

/-- The arithmetic of `pairing prop::balls` for the exponent `j`: there are `C₀` and `C₁ > 0`
such that for `n` large `L ≥ 3`, the bound `(q (3L)^q)^t / t!` of `pairing lem::cycles` times the
cost of simplicity `simpleCost L (n L)` is at most `e^(-b^(j+2))`, and the covering bound
`(t - 1) q (1 + L)^(4R)` and `L⁴` are at most `exp (C₁ ℓ⁹)`, where `q = 8R + 1 = 8ℓ⁸ + 1` and
`t = ⌈exp (C₀ ℓ⁹)⌉`. With `L = b^(j+3) ≤ 2^((j+3)ℓ)`:
`log (q (3L)^q) ≤ log (9ℓ⁸) + (8ℓ⁸ + 1)(log 3 + (j + 3) ℓ log 2) ≤ A ℓ⁹` with `A = 9j + 37`, and
`t! ≥ (t/e)^t` gives `(q (3L)^q)^t / t! ≤ exp (t (1 + (A - C₀) ℓ⁹)) ≤ exp (-t ℓ⁹)` for
`C₀ = 9j + 39`; the logarithm `log (2 (6L² + 1)) + 12 L² log (n L)` of the cost of simplicity and
`b^(j+2) ≤ 2^((j+2) ℓ)` are at most `2^(c ℓ)` for a constant `c`, far below
`t ℓ⁹ ≥ exp (ℓ⁹)` for `n` large. Covering:
`(t - 1) q (1 + L)^(4R) ≤ exp (C₀ ℓ⁹) · 9ℓ⁸ · exp (4ℓ⁸ (j + 4) ℓ) ≤ exp ((C₀ + 4(j + 4) + 1) ℓ⁹)`
and `L⁴ ≤ 2^(4(j+3)ℓ)`, so `C₁ = 13j + 56` suffices. -/
def BallsArith (j : ℕ) : Prop := ∃ C₀ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
    3 ≤ L j n ∧
    ((cycleLen (ℓ n) : ℝ) * (3 * L j n : ℝ) ^ cycleLen (ℓ n)) ^ cycleCount C₀ (ℓ n) /
        (cycleCount C₀ (ℓ n)).factorial * simpleCost (L j n) (n * L j n) ≤
      exp (-1 * (b n : ℝ) ^ (j + 2)) ∧
    (((cycleCount C₀ (ℓ n) - 1) * cycleLen (ℓ n) * (1 + L j n) ^ (4 * messageRadius (ℓ n)) : ℕ)
        : ℝ) ≤ exp (C₁ * (ℓ n : ℝ) ^ 9) ∧
    ((L j n ^ 4 : ℕ) : ℝ) ≤ exp (C₁ * (ℓ n : ℝ) ^ 9)

/-- `2^k ≤ e^k`. -/
theorem two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ exp k := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ k ≤ exp 1 ^ k := pow_le_pow_left₀ (by norm_num) h2 k
    _ = exp k := by rw [← Real.exp_nat_mul, mul_one]

/-- `x ≤ e^x`. -/
theorem le_exp_self (x : ℝ) : x ≤ exp x := by linarith [Real.add_one_le_exp x]

/-- `Y^t / t! ≤ (e Y / t)^t` for `Y ≥ 0` and `t ≥ 1`. -/
theorem pow_div_factorial_le (Y : ℝ) (hY : 0 ≤ Y) {t : ℕ} (ht : 0 < t) :
    Y ^ t / t.factorial ≤ (exp 1 * Y / t) ^ t := by
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hf := Real.pow_div_factorial_le_exp (x := (t : ℝ)) htr.le t
  have hfac : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have htt : (0 : ℝ) < (t : ℝ) ^ t := by positivity
  rw [div_le_iff₀ hfac] at hf ⊢
  calc Y ^ t = (Y / t) ^ t * (t : ℝ) ^ t := by
        rw [div_pow, div_mul_cancel₀ _ htt.ne']
    _ ≤ (Y / t) ^ t * (exp t * t.factorial) := by gcongr
    _ = (exp 1 * Y / t) ^ t * t.factorial := by
        rw [show exp (t : ℝ) = exp 1 ^ t by rw [← Real.exp_nat_mul, mul_one]]
        ring

/-- The cost of simplicity is at most `exp (14 L² + 12 L² (b + (j + 3) ℓ))` when
`L ≤ 2^((j+3)ℓ)` and `n + 2 ≤ 2^b`. -/
theorem simpleCost_le_exp {j l Lv B n : ℕ} (hL1 : 1 ≤ Lv) (hLl : Lv ≤ 2 ^ ((j + 3) * l))
    (hn : n + 2 ≤ 2 ^ B) :
    (simpleCost Lv (n * Lv) : ℝ) ≤
      exp (14 * (Lv : ℝ) ^ 2 + 12 * (Lv : ℝ) ^ 2 * (B + (j + 3) * l)) := by
  unfold simpleCost
  push_cast
  have c1 : 2 * (6 * (Lv : ℝ) ^ 2 + 1) ≤ exp (14 * (Lv : ℝ) ^ 2) := by
    have : (1 : ℝ) ≤ Lv := by exact_mod_cast hL1
    refine le_trans ?_ (le_exp_self _)
    nlinarith
  have c2 : (n : ℝ) * Lv ≤ exp (B + (j + 3) * l) := by
    have hn' : n * Lv ≤ 2 ^ (B + (j + 3) * l) := by
      rw [pow_add]
      exact Nat.mul_le_mul (by omega) hLl
    calc (n : ℝ) * Lv ≤ (2 : ℝ) ^ (B + (j + 3) * l) := by exact_mod_cast hn'
      _ ≤ exp ((B + (j + 3) * l : ℕ) : ℝ) := two_pow_le_exp _
      _ = exp (B + (j + 3) * l) := by push_cast; ring_nf
  have c3 : ((n : ℝ) * Lv) ^ (12 * Lv ^ 2) ≤ exp (12 * (Lv : ℝ) ^ 2 * (B + (j + 3) * l)) := by
    calc ((n : ℝ) * Lv) ^ (12 * Lv ^ 2) ≤ exp (B + (j + 3) * l) ^ (12 * Lv ^ 2) :=
          pow_le_pow_left₀ (by positivity) c2 _
      _ = exp (12 * (Lv : ℝ) ^ 2 * (B + (j + 3) * l)) := by
          rw [← Real.exp_nat_mul]
          push_cast
          ring_nf
  calc 2 * (6 * (Lv : ℝ) ^ 2 + 1) * ((n : ℝ) * Lv) ^ (12 * Lv ^ 2)
      ≤ exp (14 * (Lv : ℝ) ^ 2) * exp (12 * (Lv : ℝ) ^ 2 * (B + (j + 3) * l)) :=
        mul_le_mul c1 c3 (by positivity) (by positivity)
    _ = exp (14 * (Lv : ℝ) ^ 2 + 12 * (Lv : ℝ) ^ 2 * (B + (j + 3) * l)) := by rw [← exp_add]

/-- The exponent of the cost of simplicity plus `b^(j+2)` is at most `exp ((14j + 70) ℓ⁹)` when
`L ≤ 2^((j+3)ℓ)` and `b ≤ 2^ℓ`: both are at most `(12j + 63) 2^((2j+7)ℓ)`. -/
theorem cost_exponent_le {j l Lv B : ℕ} (hl2 : 2 ≤ l) (hLl : Lv ≤ 2 ^ ((j + 3) * l))
    (hbl : B ≤ 2 ^ l) :
    14 * (Lv : ℝ) ^ 2 + 12 * (Lv : ℝ) ^ 2 * (B + (j + 3) * l) + (B : ℝ) ^ (j + 2) ≤
      exp ((14 * j + 70 : ℝ) * (l : ℝ) ^ 9) := by
  have hlpow : l ≤ 2 ^ l := (Nat.lt_two_pow_self).le
  have hQ : (Lv : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (j + 3) * l) := by
    have : (Lv : ℝ) ≤ (2 : ℝ) ^ ((j + 3) * l) := by exact_mod_cast hLl
    calc (Lv : ℝ) ^ 2 ≤ ((2 : ℝ) ^ ((j + 3) * l)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
      _ = (2 : ℝ) ^ (2 * (j + 3) * l) := by rw [← pow_mul]; congr 1; ring
  have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
  have hBP : (B : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast hbl
  have hlP : (l : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast hlpow
  have hQP : (2 : ℝ) ^ (2 * (j + 3) * l) * (2 : ℝ) ^ l = (2 : ℝ) ^ ((2 * j + 7) * l) := by
    rw [← pow_add]
    congr 1
    ring
  have hBj : (B : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ ((2 * j + 7) * l) := by
    have h1 : (B : ℝ) ^ (j + 2) ≤ ((2 : ℝ) ^ l) ^ (j + 2) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hBP _
    rw [← pow_mul] at h1
    exact h1.trans (pow_le_pow_right₀ (by norm_num) (by nlinarith))
  have hW : (12 * j + 63 : ℝ) * (2 : ℝ) ^ ((2 * j + 7) * l) ≤
      exp ((14 * j + 70 : ℝ) * (l : ℝ) ^ 9) := by
    have x2 : (2 : ℝ) ≤ l := by exact_mod_cast hl2
    have hx9 : (l : ℝ) ≤ (l : ℝ) ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    have h19 : (1 : ℝ) ≤ (l : ℝ) ^ 9 := by nlinarith
    calc (12 * j + 63 : ℝ) * (2 : ℝ) ^ ((2 * j + 7) * l)
        ≤ exp (12 * j + 63) * exp (((2 * j + 7) * l : ℕ) : ℝ) :=
          mul_le_mul (le_exp_self _) (two_pow_le_exp _) (by positivity) (by positivity)
      _ = exp (12 * j + 63 + (2 * j + 7) * l) := by rw [← exp_add]; push_cast; ring_nf
      _ ≤ exp ((14 * j + 70 : ℝ) * (l : ℝ) ^ 9) := by
          rw [exp_le_exp]
          nlinarith
  generalize (2 : ℝ) ^ (2 * (j + 3) * l) = Q at hQ hQP
  generalize (2 : ℝ) ^ l = P at hP1 hBP hlP hQP
  generalize (2 : ℝ) ^ ((2 * j + 7) * l) = W at hQP hBj hW
  have hS : (B : ℝ) + (j + 3) * l ≤ (j + 4) * P := by nlinarith
  have hS0 : 0 ≤ (B : ℝ) + (j + 3) * l := by positivity
  have hQ0 : 0 ≤ Q := le_trans (by positivity) hQ
  have a2 := mul_le_mul hQ hS hS0 hQ0
  have e : Q * ((j + 4) * P) = (j + 4) * W := by rw [← hQP]; ring
  have h14 : 14 * Q ≤ 14 * W := by rw [← hQP]; nlinarith
  rw [e] at a2
  nlinarith

/-- `e q (3L)^q ≤ exp ((9j + 55) ℓ⁹)` for `q = 8ℓ⁸ + 1` and `L ≤ 2^((j+3)ℓ)`. -/
theorem exp_mul_cycle_le {j l Lv q : ℕ} (hl2 : 2 ≤ l) (hLl : Lv ≤ 2 ^ ((j + 3) * l))
    (hqv : q = 8 * l ^ 8 + 1) :
    exp 1 * ((q : ℝ) * (3 * Lv : ℝ) ^ q) ≤ exp ((9 * j + 55) * (l : ℝ) ^ 9) := by
  have x2 : (2 : ℝ) ≤ l := by exact_mod_cast hl2
  have hx9 : (l : ℝ) ≤ (l : ℝ) ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
  have hx89 : (l : ℝ) ^ 8 ≤ (l : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h19 : (1 : ℝ) ≤ (l : ℝ) ^ 9 := by nlinarith
  have hq9 : (q : ℝ) ≤ 9 * (l : ℝ) ^ 9 := by
    rw [hqv]
    push_cast
    nlinarith
  have hlq : (l : ℝ) * q ≤ 9 * (l : ℝ) ^ 9 := by
    rw [hqv]
    push_cast
    have : (l : ℝ) ≤ (l : ℝ) ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have h3L : 3 * (Lv : ℝ) ≤ (2 : ℝ) ^ ((j + 5) * l) := by
    have : 3 * Lv ≤ 2 ^ ((j + 5) * l) := by
      calc 3 * Lv ≤ 4 * 2 ^ ((j + 3) * l) := by omega
        _ = 2 ^ ((j + 3) * l + 2) := by ring
        _ ≤ 2 ^ ((j + 5) * l) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    exact_mod_cast this
  have h1 : (3 * (Lv : ℝ)) ^ q ≤ exp (9 * (j + 5) * (l : ℝ) ^ 9) := by
    calc (3 * (Lv : ℝ)) ^ q ≤ ((2 : ℝ) ^ ((j + 5) * l)) ^ q :=
          pow_le_pow_left₀ (by positivity) h3L q
      _ = (2 : ℝ) ^ ((j + 5) * l * q) := by rw [← pow_mul]
      _ ≤ exp (((j + 5) * l * q : ℕ) : ℝ) := two_pow_le_exp _
      _ ≤ exp (9 * (j + 5) * (l : ℝ) ^ 9) := by
          rw [exp_le_exp]
          push_cast
          have : ((j : ℝ) + 5) * (l * q) ≤ ((j : ℝ) + 5) * (9 * (l : ℝ) ^ 9) :=
            mul_le_mul_of_nonneg_left hlq (by positivity)
          nlinarith
  have h2 : (q : ℝ) ≤ exp (9 * (l : ℝ) ^ 9) := hq9.trans (le_exp_self _)
  have h0 : exp 1 ≤ exp ((l : ℝ) ^ 9) := exp_le_exp.mpr h19
  calc exp 1 * ((q : ℝ) * (3 * Lv : ℝ) ^ q)
      ≤ exp ((l : ℝ) ^ 9) * (exp (9 * (l : ℝ) ^ 9) * exp (9 * (j + 5) * (l : ℝ) ^ 9)) := by
        gcongr
    _ = exp ((9 * j + 55) * (l : ℝ) ^ 9) := by
        rw [← exp_add, ← exp_add]
        congr 1
        ring

/-- `Y^t / t! ≤ exp (-2 ℓ⁹ t)` when `e Y ≤ exp ((9j + 55) ℓ⁹)` and `t ≥ exp ((14j + 70) ℓ⁹)`. -/
theorem pow_div_factorial_le_exp_neg {j l t : ℕ} {Y : ℝ} (hY0 : 0 ≤ Y)
    (hYe : exp 1 * Y ≤ exp ((9 * j + 55) * (l : ℝ) ^ 9))
    (hty : exp ((14 * j + 70 : ℝ) * (l : ℝ) ^ 9) ≤ t) :
    Y ^ t / t.factorial ≤ exp (-2 * (l : ℝ) ^ 9 * t) := by
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le (exp_pos _) hty
  have ht0 : 0 < t := by exact_mod_cast htpos
  have hl9 : (0 : ℝ) ≤ (l : ℝ) ^ 9 := by positivity
  have hratio : exp 1 * Y / t ≤ exp (-2 * (l : ℝ) ^ 9) := by
    rw [div_le_iff₀ htpos]
    have hexp : exp ((9 * j + 57) * (l : ℝ) ^ 9) ≤ exp ((14 * j + 70 : ℝ) * (l : ℝ) ^ 9) := by
      rw [exp_le_exp]
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    calc exp 1 * Y ≤ exp ((9 * j + 55) * (l : ℝ) ^ 9) := hYe
      _ = exp (-2 * (l : ℝ) ^ 9) * exp ((9 * j + 57) * (l : ℝ) ^ 9) := by
          rw [← exp_add]
          congr 1
          ring
      _ ≤ exp (-2 * (l : ℝ) ^ 9) * t :=
          mul_le_mul_of_nonneg_left (hexp.trans hty) (exp_pos _).le
  calc Y ^ t / t.factorial ≤ (exp 1 * Y / t) ^ t := pow_div_factorial_le Y hY0 ht0
    _ ≤ exp (-2 * (l : ℝ) ^ 9) ^ t := pow_le_pow_left₀ (by positivity) hratio t
    _ = exp (-2 * (l : ℝ) ^ 9 * t) := by rw [← Real.exp_nat_mul]; ring_nf

/-- The cycle bound times the cost of simplicity in `pairing prop::balls`, for abstract scales:
with `q = 8ℓ⁸ + 1`, `1 ≤ L ≤ 2^((j+3)ℓ)`, `b ≤ 2^ℓ`, `n + 2 ≤ 2^b` and
`t ≥ exp ((14j + 70) ℓ⁹)`, `(q (3L)^q)^t / t! · simpleCost L (n L) ≤ e^(-b^(j+2))`. -/
theorem cycle_cost_le {j l Lv B n q t : ℕ} (hl2 : 2 ≤ l) (hL1 : 1 ≤ Lv)
    (hLl : Lv ≤ 2 ^ ((j + 3) * l)) (hbl : B ≤ 2 ^ l) (hn : n + 2 ≤ 2 ^ B)
    (hqv : q = 8 * l ^ 8 + 1) (hty : exp ((14 * j + 70 : ℝ) * (l : ℝ) ^ 9) ≤ t) :
    ((q : ℝ) * (3 * Lv : ℝ) ^ q) ^ t / t.factorial * (simpleCost Lv (n * Lv) : ℝ) ≤
      exp (-1 * (B : ℝ) ^ (j + 2)) := by
  have hX := pow_div_factorial_le_exp_neg (by positivity) (exp_mul_cycle_le hl2 hLl hqv) hty
  have hcost := simpleCost_le_exp (j := j) (l := l) (B := B) hL1 hLl hn
  have hK := cost_exponent_le (Lv := Lv) hl2 hLl hbl
  have x2 : (2 : ℝ) ≤ l := by exact_mod_cast hl2
  have h19 : (1 : ℝ) ≤ (l : ℝ) ^ 9 := one_le_pow₀ (by linarith)
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  calc ((q : ℝ) * (3 * Lv : ℝ) ^ q) ^ t / t.factorial * (simpleCost Lv (n * Lv) : ℝ)
      ≤ exp (-2 * (l : ℝ) ^ 9 * t) *
          exp (14 * (Lv : ℝ) ^ 2 + 12 * (Lv : ℝ) ^ 2 * (B + (j + 3) * l)) :=
        mul_le_mul hX hcost (by positivity) (by positivity)
    _ = exp (14 * (Lv : ℝ) ^ 2 + 12 * (Lv : ℝ) ^ 2 * (B + (j + 3) * l) -
          2 * (l : ℝ) ^ 9 * t) := by rw [← exp_add]; ring_nf
    _ ≤ exp (-1 * (B : ℝ) ^ (j + 2)) := by
        rw [exp_le_exp]
        have : (t : ℝ) ≤ 2 * (l : ℝ) ^ 9 * t := by nlinarith
        linarith

/-- The covering bound in `pairing prop::balls`, for abstract scales: with `q = 8ℓ⁸ + 1`,
`L ≤ 2^((j+3)ℓ)` and `t < exp ((14j + 70) ℓ⁹) + 1`,
`(t - 1) q (1 + L)^(4ℓ⁸) ≤ exp ((18j + 95) ℓ⁹)`. -/
theorem cover_le {j l Lv q t : ℕ} (hl2 : 2 ≤ l) (hL1 : 1 ≤ Lv)
    (hLl : Lv ≤ 2 ^ ((j + 3) * l)) (hqv : q = 8 * l ^ 8 + 1) (ht0 : 0 < t)
    (hty' : (t : ℝ) < exp ((14 * j + 70 : ℝ) * (l : ℝ) ^ 9) + 1) :
    (((t - 1) * q * (1 + Lv) ^ (4 * l ^ 8) : ℕ) : ℝ) ≤ exp ((18 * j + 95) * (l : ℝ) ^ 9) := by
  have x2 : (2 : ℝ) ≤ l := by exact_mod_cast hl2
  have hx9 : (l : ℝ) ≤ (l : ℝ) ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
  have hx89 : (l : ℝ) ^ 8 ≤ (l : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hq9 : (q : ℝ) ≤ 9 * (l : ℝ) ^ 9 := by
    rw [hqv]
    push_cast
    nlinarith
  have e1 : ((t - 1 : ℕ) : ℝ) ≤ exp ((14 * j + 70 : ℝ) * (l : ℝ) ^ 9) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have e2 : (q : ℝ) ≤ exp (9 * (l : ℝ) ^ 9) := hq9.trans (le_exp_self _)
  have e3 : (1 + (Lv : ℝ)) ^ (4 * l ^ 8) ≤ exp (4 * (j + 4) * (l : ℝ) ^ 9) := by
    have h1 : 1 + Lv ≤ 2 ^ ((j + 4) * l) := by
      calc 1 + Lv ≤ 2 * Lv := by omega
        _ ≤ 2 * 2 ^ ((j + 3) * l) := Nat.mul_le_mul_left _ hLl
        _ = 2 ^ ((j + 3) * l + 1) := by ring
        _ ≤ 2 ^ ((j + 4) * l) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h1' : 1 + (Lv : ℝ) ≤ (2 : ℝ) ^ ((j + 4) * l) := by exact_mod_cast h1
    have h2 : (1 + (Lv : ℝ)) ^ (4 * l ^ 8) ≤ (2 : ℝ) ^ ((j + 4) * l * (4 * l ^ 8)) :=
      calc (1 + (Lv : ℝ)) ^ (4 * l ^ 8) ≤ ((2 : ℝ) ^ ((j + 4) * l)) ^ (4 * l ^ 8) :=
            pow_le_pow_left₀ (by positivity) h1' _
        _ = (2 : ℝ) ^ ((j + 4) * l * (4 * l ^ 8)) := by rw [← pow_mul]
    refine h2.trans ((two_pow_le_exp _).trans (exp_le_exp.mpr ?_))
    push_cast
    nlinarith
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  calc ((t - 1 : ℕ) : ℝ) * q * (1 + (Lv : ℝ)) ^ (4 * l ^ 8)
      ≤ exp ((14 * j + 70 : ℝ) * (l : ℝ) ^ 9) * exp (9 * (l : ℝ) ^ 9) *
          exp (4 * (j + 4) * (l : ℝ) ^ 9) := by
        gcongr
    _ = exp ((18 * j + 95) * (l : ℝ) ^ 9) := by
        rw [← exp_add, ← exp_add]
        congr 1
        ring

/-- **The arithmetic of `pairing prop::balls`**, with `C₀ = 14j + 70` and `C₁ = 18j + 95`, for
every `n ≥ 1`. -/
theorem ballsArith (j : ℕ) : BallsArith j := by
  refine ⟨14 * j + 70, 18 * j + 95, by positivity, 1, fun n hn => ?_⟩
  have hl2 : 2 ≤ ℓ n := two_le_ℓ n
  have hb2 : 2 ≤ b n := two_le_b hn
  have hLl : L j n ≤ 2 ^ ((j + 3) * ℓ n) := L_le_two_pow_ℓ j n
  have hL1 : 1 ≤ L j n := one_le_L j n
  have hy0 : (0 : ℝ) ≤ exp ((14 * j + 70 : ℝ) * (ℓ n : ℝ) ^ 9) := (exp_pos _).le
  have hty : exp ((14 * j + 70 : ℝ) * (ℓ n : ℝ) ^ 9) ≤ cycleCount (14 * j + 70) (ℓ n) :=
    Nat.le_ceil _
  have hty' : (cycleCount (14 * j + 70) (ℓ n) : ℝ) <
      exp ((14 * j + 70 : ℝ) * (ℓ n : ℝ) ^ 9) + 1 := Nat.ceil_lt_add_one hy0
  have ht0 : 0 < cycleCount (14 * j + 70) (ℓ n) := by
    have : (0 : ℝ) < cycleCount (14 * j + 70) (ℓ n) := lt_of_lt_of_le (exp_pos _) hty
    exact_mod_cast this
  refine ⟨?_, cycle_cost_le hl2 hL1 hLl (b_le_two_pow_ℓ n) (add_two_le_two_pow_b n) rfl hty,
    cover_le hl2 hL1 hLl rfl ht0 hty', ?_⟩
  · have : 2 ^ 3 ≤ L j n := by
      rw [L]
      calc 2 ^ 3 ≤ 2 ^ (j + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ b n ^ (j + 3) := Nat.pow_le_pow_left hb2 _
    omega
  · have h1 : ((L j n ^ 4 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((j + 3) * ℓ n * 4) := by
      rw [pow_mul]
      push_cast
      have h : ((L j n : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((j + 3) * ℓ n) := by exact_mod_cast hLl
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 4
    have x2 : (2 : ℝ) ≤ ℓ n := by exact_mod_cast hl2
    have hx9 : (ℓ n : ℝ) ≤ (ℓ n : ℝ) ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    refine h1.trans ((two_pow_le_exp _).trans (exp_le_exp.mpr ?_))
    push_cast
    nlinarith

end GraphLinear.Pairing
