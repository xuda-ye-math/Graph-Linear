import GraphLinear.Propagation.Internal
import GraphLinear.Propagation.Records

/-!
# The sum of lem::internal over the sizes

propagation lem::internal, step 3: in the dense range, for every size `L < a ≤ δ n` the term
`C(n, 3a) (e C(3a, 2) p / t)^t` of the union bound, with `t = ⌈k a / 24⌉` and `k = ⌊n p / 4⌋`,
is at most `e^{-a}`, so the sum over the sizes is at most `e^{-L} ≤ exp(-b^{j+2})`. This is the
field of `InternalSteps`, and with it lem::internal holds without hypotheses (`internal_bad`).

With `r = n / a ≥ 10¹⁰`: `C(n, 3a) ≤ (e n / 3a)^{3a} ≤ r^{3a}`, the base is at most
`q = 540 e / r ≤ 1`, and `t ≥ 8a` since `k ≥ 192`; so the term is at most
`(r³ q⁸)^a = ((540 e)³ q⁵)^a ≤ e^{-a}`.
-/

namespace GraphLinear.Propagation

open Finset Real Scales GraphLinear.Random GraphLinear.Refine
open scoped Classical

/-- In the dense range `k ≥ n p / 5`. -/
theorem DenseRange.kOf_ge {n : ℕ} {p : ℝ} (hp : DenseRange n p) :
    (n : ℝ) * p / 5 ≤ kOf n p := by
  have h1 := lt_kOf_add_one (n := n) p
  have h2 := hp.le_mul
  linarith

/-- In the dense range `k ≥ 192`. -/
theorem DenseRange.le_kOf {n : ℕ} {p : ℝ} (hp : DenseRange n p) : 192 ≤ kOf n p := by
  have h1 := hp.kOf_ge
  have h2 := hp.le_mul
  have h3 : (192 : ℝ) ≤ kOf n p := by linarith
  exact_mod_cast h3

/-- The base of lem::internal: with `k a ≤ 24 t`, `k ≥ n p / 5` and `C(3a, 2) ≤ 9a²/2`, the base
`e C(3a, 2) p / t` is at most `540 e a / n = 540 e / (n / a)`. -/
theorem internal_base_le {n a k t : ℕ} {p : ℝ} (hp : 0 ≤ p) (hn : 0 < n)
    (hk : (n : ℝ) * p / 5 ≤ k) (ht : k * a ≤ 24 * t) :
    exp 1 * (((3 * a).choose 2 : ℕ) : ℝ) * p / t ≤ 540 * exp 1 / ((n : ℝ) / a) := by
  rw [div_div_eq_mul_div]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · rw [Nat.cast_zero, div_zero]
    positivity
  have htR : (0 : ℝ) < t := by exact_mod_cast ht0
  rw [div_le_div_iff₀ htR hnR]
  have hC : (((3 * a).choose 2 : ℕ) : ℝ) ≤ ((3 * a : ℕ) : ℝ) ^ 2 / 2 := choose_two_le_sq_div_two
  push_cast at hC
  have ht' : (k : ℝ) * a ≤ 24 * t := by exact_mod_cast ht
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have he : 0 ≤ exp 1 := (exp_pos 1).le
  have h1 : (n : ℝ) * p * a ≤ 120 * t := by nlinarith [mul_le_mul_of_nonneg_right hk ha]
  have h2 : exp 1 * (((3 * a).choose 2 : ℕ) : ℝ) * p * n ≤ exp 1 * ((3 * a) ^ 2 / 2) * p * n := by
    have := mul_le_mul_of_nonneg_left hC he
    have hpn : 0 ≤ p * n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hpn]
  have h3 : exp 1 * ((3 * a) ^ 2 / 2) * p * n = 9 / 2 * exp 1 * a * (n * p * a) := by ring
  have h4 : 9 / 2 * exp 1 * a * (n * p * a) ≤ 9 / 2 * exp 1 * a * (120 * t) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-- lem::internal, one term: in the dense range, for `0 < a` and `10¹⁰ a ≤ n`, the term of the
union bound for the size `a` is at most `e^{-a}`. -/
theorem internal_term_le {n a : ℕ} {p : ℝ} (hp : DenseRange n p) (ha : 0 < a)
    (hδ : 10 ^ 10 * a ≤ n) :
    (n.choose (3 * a) : ℝ) *
      (exp 1 * (((3 * a).choose 2 : ℕ) : ℝ) * p / (((kOf n p * a + 23) / 24 : ℕ) : ℝ)) ^
        ((kOf n p * a + 23) / 24) ≤ exp (-(a : ℝ)) := by
  obtain ⟨hp0, hn1⟩ := hp.pos
  have hk192 := hp.le_kOf
  set k := kOf n p with hk
  set t := (k * a + 23) / 24 with htdef
  have ht : k * a ≤ 24 * t := by omega
  have ht8 : 8 * a ≤ t := by
    have : 192 * a ≤ k * a := Nat.mul_le_mul_right a hk192
    omega
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have he3 : exp 1 ≤ 3 := (exp_one_lt_d9.trans (by norm_num)).le
  have he0 : 0 < exp 1 := exp_pos 1
  set r : ℝ := (n : ℝ) / a with hr
  have hr10 : (10 : ℝ) ^ 10 ≤ r := by
    rw [hr, le_div_iff₀ haR]
    have : ((10 ^ 10 * a : ℕ) : ℝ) ≤ n := by exact_mod_cast hδ
    push_cast at this
    linarith
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr10
  -- the number of sets
  have hC : (n.choose (3 * a) : ℝ) ≤ r ^ (3 * a) := by
    have h := cast_choose_mul_pow_le n (3 * a) zero_le_one
    rw [one_pow, mul_one, mul_one] at h
    refine h.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [hr, div_le_div_iff₀ (by positivity) haR]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right he3 (show (0 : ℝ) ≤ n * a by positivity)]
  -- the base
  set q : ℝ := 540 * exp 1 / r with hq
  have hq0 : 0 ≤ q := by positivity
  have hq6 : q ≤ 1 / 10 ^ 6 := by
    rw [hq, div_le_div_iff₀ hr0 (by norm_num)]
    nlinarith
  have hβ0 : 0 ≤ exp 1 * (((3 * a).choose 2 : ℕ) : ℝ) * p / (t : ℝ) := by positivity
  have hβ : exp 1 * (((3 * a).choose 2 : ℕ) : ℝ) * p / (t : ℝ) ≤ q :=
    internal_base_le hp0.le hn1 hp.kOf_ge ht
  have hpow : (exp 1 * (((3 * a).choose 2 : ℕ) : ℝ) * p / (t : ℝ)) ^ t ≤ q ^ (8 * a) :=
    (pow_le_pow_left₀ hβ0 hβ t).trans (pow_le_pow_of_le_one hq0 (by linarith) ht8)
  -- the product
  have hqr : q * r = 540 * exp 1 := by rw [hq]; field_simp
  have hprod : r ^ 3 * q ^ 8 ≤ exp (-1) := by
    have h1 : r ^ 3 * q ^ 8 = (q * r) ^ 3 * q ^ 5 := by ring
    have h2 : (q * r) ^ 3 ≤ (1620 : ℝ) ^ 3 := by
      rw [hqr]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h3 : q ^ 5 ≤ (1 / 10 ^ 6 : ℝ) ^ 5 := pow_le_pow_left₀ hq0 hq6 5
    have h4 : (1 / 3 : ℝ) ≤ exp (-1) := by
      rw [exp_neg, one_div]
      exact inv_anti₀ he0 he3
    rw [h1]
    calc (q * r) ^ 3 * q ^ 5 ≤ (1620 : ℝ) ^ 3 * (1 / 10 ^ 6 : ℝ) ^ 5 :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
      _ ≤ 1 / 3 := by norm_num
      _ ≤ exp (-1) := h4
  calc (n.choose (3 * a) : ℝ) * (exp 1 * (((3 * a).choose 2 : ℕ) : ℝ) * p / (t : ℝ)) ^ t
      ≤ r ^ (3 * a) * q ^ (8 * a) := mul_le_mul hC hpow (by positivity) (by positivity)
    _ = (r ^ 3 * q ^ 8) ^ a := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ exp (-1) ^ a := pow_le_pow_left₀ (by positivity) hprod a
    _ = exp (-(a : ℝ)) := by rw [← exp_nat_mul]; ring_nf

/-- lem::internal, step 3 (`InternalSteps.internal_sum`), on the dense range: the sum of the
union bound over the sizes `L < a ≤ δ n` is at most `exp(-b^{j+2})`. -/
theorem internal_sum (j : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p, DenseRange n p →
    ∑ a ∈ internalSizes j n, (n.choose (3 * a) : ℝ) *
      (exp 1 * (((3 * a).choose 2 : ℕ) : ℝ) * p / (((kOf n p * a + 23) / 24 : ℕ) : ℝ)) ^
        ((kOf n p * a + 23) / 24) ≤ exp (-c * (b n : ℝ) ^ (j + 2)) := by
  refine ⟨1, one_pos, 0, fun n _ p hp => ?_⟩
  calc ∑ a ∈ internalSizes j n, (n.choose (3 * a) : ℝ) *
        (exp 1 * (((3 * a).choose 2 : ℕ) : ℝ) * p / (((kOf n p * a + 23) / 24 : ℕ) : ℝ)) ^
          ((kOf n p * a + 23) / 24)
      ≤ ∑ a ∈ internalSizes j n, exp (-(a : ℝ)) := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨ha1, hδ⟩ := mem_filter.1 ha
        exact internal_term_le hp (by have := (mem_Ioc.1 ha1).1; omega) hδ
    _ ≤ ∑ a ∈ Ioc (L j n) n, exp (-(a : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (exp_pos _).le
    _ ≤ exp (-(L j n : ℝ)) := sum_Ioc_exp_neg_le _ _
    _ ≤ exp (-1 * (b n : ℝ) ^ (j + 2)) := by
        rw [exp_le_exp, L]
        have hb : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
        have := pow_le_pow_right₀ hb (show j + 2 ≤ j + 3 by omega)
        push_cast
        linarith

/-- The step of lem::internal holds. -/
theorem internalSteps_holds : InternalSteps := ⟨internal_sum⟩

/-- lem::internal without hypotheses: in the dense range, outside a negligible event, for every
integer `L < a ≤ δ n` every set of at most `3a` vertices spans fewer than `k a / 24` edges. -/
theorem internal_bad (j : ℕ) :
    Negligible j DenseRange fun n p => prob n p (InternalBad j n p) :=
  internal internalSteps_holds j

end GraphLinear.Propagation
