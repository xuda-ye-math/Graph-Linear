import GraphLinear.Budget
import GraphLinear.Propagation.Ranges
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The series and budgets of the component costs

The calculations of components lem::aggregate and lem::residual, without graphs.

* The growth constant `F = sup_{a ≥ 1} ln f(a) / a` of `f = f A j` is finite, and
  `f(a) ≤ e^{F a}` for `a ≥ 1`.
* The series: `∑_{a=1}^M a f(a) e^{-a y/32} ≤ 4 e^{F - y/32}` once `y/32 ≥ F + ln 2`; on the
  dense range, `n ∑_{a ≤ L} a f(a) e^{-a n p/32} + (L+1) L² f(L) ≤ ε n` for large `n`
  (`aggregate_asymptotics`).
* The tails: `∑_{L < a ≤ n} n e^{-a n p/16}` and `L e^{-n p L/64}` are negligible on the dense
  range, and `(n e^{-a x/16})^t / t! ≤ e^{-a x t/64}` when `t ≥ n e^{-a x/32}` and `a x ≥ 64`.
* The budgets (model lem::budget): `L f(L + L³) ≤ ε n` and `L f(L) ≤ n` for large `n`.
-/

namespace GraphLinear.Components

open Finset Real Scales GraphLinear.Propagation

variable {n : ℕ}

/-! ### The growth constant -/

/-- The growth constant `F = sup_{a ≥ 1} ln f(a) / a` of `f = f A j`. -/
noncomputable def growthConst (A j : ℕ) : ℝ := ⨆ a : ℕ, log (f A j (a + 1)) / (a + 1)

/-- lem::aggregate, step 1 (the constant `F`): `ln f(a) ≤ F a` for `a ≥ 1`, and `F` is finite:
`ln f(a) = A ln 2 ⌈log₂(a+2)⌉^j` and `⌈log₂(a+2)⌉^j ≤ a` for large `a`, so `ln f(a) / a` is
bounded above. -/
theorem log_f_le_growthConst (A j : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    log (f A j a) ≤ growthConst A j * a := by
  have hlog : ∀ u, log (f A j u) = A * (b u : ℝ) ^ j * log 2 := by
    intro u
    rw [f]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  obtain ⟨N, hN⟩ := exists_b_pow_le j
  have hbdd : BddAbove (Set.range fun k : ℕ => log (f A j (k + 1)) / (k + 1)) := by
    refine ⟨max (A * log 2) (∑ k ∈ range N, |log (f A j (k + 1)) / (k + 1)|), ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : N ≤ k + 1
    · have h1 := hN (k + 1) hk
      push_cast at h1
      refine le_max_of_le_left ?_
      show log (f A j (k + 1) : ℝ) / ((k : ℝ) + 1) ≤ A * log 2
      rw [hlog, div_le_iff₀ (by positivity)]
      have hA : (0 : ℝ) ≤ A * log 2 := mul_nonneg (Nat.cast_nonneg A) (log_nonneg (by norm_num))
      calc (A : ℝ) * (b (k + 1) : ℝ) ^ j * log 2 = A * log 2 * (b (k + 1) : ℝ) ^ j := by ring
        _ ≤ A * log 2 * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left h1 hA
    · refine le_max_of_le_right ((le_abs_self _).trans ?_)
      exact single_le_sum (f := fun k : ℕ => |log (f A j (k + 1)) / (k + 1)|)
        (fun _ _ => abs_nonneg _) (mem_range.2 (by omega))
  have h : log (f A j (a - 1 + 1)) / (((a - 1 : ℕ) : ℝ) + 1) ≤ growthConst A j :=
    le_ciSup hbdd (a - 1)
  have e1 : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have e2 : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast e1
  rw [e1, e2, div_le_iff₀ (by exact_mod_cast ha)] at h
  exact h

/-- `f(a) ≤ e^{F a}` for `a ≥ 1`. -/
theorem f_le_exp_growthConst (A j : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    (f A j a : ℝ) ≤ exp (growthConst A j * a) := by
  rw [← exp_log (by exact_mod_cast f_pos A j a : (0 : ℝ) < f A j a)]
  exact exp_le_exp.2 (log_f_le_growthConst A j ha)

/-! ### The series -/

/-- lem::aggregate, step 2 (the differentiated geometric series): for `x ≥ ln 2`,
`∑_{a=1}^M a e^{-x a} ≤ y / (1 - y)² ≤ 4 y` with `y = e^{-x} ≤ 1/2`. -/
theorem sum_mul_exp_le {x : ℝ} (hx : log 2 ≤ x) (M : ℕ) :
    ∑ a ∈ Icc 1 M, (a : ℝ) * exp (-(x * a)) ≤ 4 * exp (-x) := by
  set y := exp (-x) with hy
  have hy0 : 0 < y := exp_pos _
  have hy1 : y ≤ 1 / 2 := by
    have : exp (-log 2) = 1 / 2 := by rw [exp_neg, exp_log two_pos]; norm_num
    rw [hy, ← this]
    exact exp_le_exp.2 (by linarith)
  have hterm : ∀ a : ℕ, (a : ℝ) * exp (-(x * a)) = a * y ^ a := by
    intro a
    rw [hy, ← exp_nat_mul]
    congr 2
    ring
  have hnorm : ‖y‖ < 1 := by
    rw [Real.norm_of_nonneg hy0.le]
    linarith
  have hsum : Summable fun a : ℕ => (a : ℝ) * y ^ a := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h2 : 1 / 4 ≤ (1 - y) ^ 2 := by nlinarith
  calc ∑ a ∈ Icc 1 M, (a : ℝ) * exp (-(x * a)) = ∑ a ∈ Icc 1 M, (a : ℝ) * y ^ a :=
        sum_congr rfl fun a _ => hterm a
    _ ≤ ∑' a : ℕ, (a : ℝ) * y ^ a := hsum.sum_le_tsum _ fun a _ => by positivity
    _ = y / (1 - y) ^ 2 := tsum_coe_mul_geometric_of_norm_lt_one hnorm
    _ ≤ 4 * y := by
        rw [div_le_iff₀ (by nlinarith)]
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * y)]

/-- lem::aggregate, the series: once `y/32 ≥ F + ln 2`,
`∑_{a=1}^M a f(a) e^{-a y/32} ≤ ∑ a e^{-(y/32 - F) a} ≤ 4 e^{F - y/32}`. -/
theorem series_le (A j M : ℕ) {y : ℝ} (hy : 32 * (growthConst A j + log 2) ≤ y) :
    ∑ a ∈ Icc 1 M, (a : ℝ) * f A j a * exp (-(a * y) / 32) ≤
      4 * exp (growthConst A j - y / 32) := by
  set x := y / 32 - growthConst A j with hx
  have hx2 : log 2 ≤ x := by rw [hx]; linarith
  calc ∑ a ∈ Icc 1 M, (a : ℝ) * f A j a * exp (-(a * y) / 32)
      ≤ ∑ a ∈ Icc 1 M, (a : ℝ) * exp (-(x * a)) := by
        refine sum_le_sum fun a ha => ?_
        have hf := f_le_exp_growthConst A j (mem_Icc.1 ha).1
        calc (a : ℝ) * f A j a * exp (-(a * y) / 32)
            ≤ (a : ℝ) * exp (growthConst A j * a) * exp (-(a * y) / 32) := by gcongr
          _ = (a : ℝ) * exp (-(x * a)) := by
              rw [mul_assoc, ← exp_add, hx]
              congr 2
              ring
    _ ≤ 4 * exp (-x) := sum_mul_exp_le hx2 M
    _ = 4 * exp (growthConst A j - y / 32) := by
        rw [hx]
        congr 2
        ring

/-- On the dense range `n p` exceeds any constant for large `n` (`n p ≥ D ℓ` and `ℓ → ∞`). -/
theorem exists_le_np (K : ℝ) : ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, DenseRange n p → K ≤ n * p := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 tendsto_ℓ ⌈K / D⌉₊)
  refine ⟨N, fun n hn p hp => ?_⟩
  have h1 : K / D ≤ ℓ n := (Nat.le_ceil _).trans (by exact_mod_cast hN n hn)
  have h2 : K ≤ D * ℓ n := by
    rw [div_le_iff₀ D_pos] at h1
    linarith
  exact h2.trans hp.1

/-- lem::aggregate, the budget term (model lem::budget): `(L+1) L² f(L) ≤ ε n` for large `n`,
since `L` and `f(L)` are subpolynomial. -/
theorem budget_aggregate (A j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ((L j n : ℝ) + 1) * L j n ^ 2 * f A j (L j n) ≤ ε * n := by
  have h1 : Subpoly fun n => (L j n : ℝ) + 1 := (subpoly_L j).add (Subpoly.const 1)
  have h2 : Subpoly fun n => (L j n : ℝ) ^ 2 :=
    (subpoly_L j).pow (fun n => Nat.cast_nonneg _) 2
  have h12 : Subpoly fun n => ((L j n : ℝ) + 1) * L j n ^ 2 :=
    h1.mul h2 fun n => by positivity
  have h : Subpoly fun n => ((L j n : ℝ) + 1) * L j n ^ 2 * f A j (L j n) :=
    h12.mul (subpoly_f_L A j j) fun n => by positivity
  obtain ⟨N, hN⟩ := h.mul_le_self (C := 1 / ε) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hε] at this
  linarith

/-- lem::aggregate, the explicit `o(n)`: for every `ε > 0`, for large `n` uniformly on the dense
range, `n ∑_{a=1}^L a f(a) e^{-a n p/32} + (L+1) L² f(L) ≤ ε n`. The series is at most
`4 e^{F - n p/32} ≤ ε/2` once `n p ≥ 32 (F + ln 2 + |ln(ε/8)|)`, and the budget term is at most
`ε n / 2`. -/
theorem aggregate_asymptotics (A j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, DenseRange n p →
      n * ∑ a ∈ Icc 1 (L j n), (a : ℝ) * f A j a * exp (-(a * (n * p)) / 32) +
        ((L j n : ℝ) + 1) * L j n ^ 2 * f A j (L j n) ≤ ε * n := by
  obtain ⟨N₁, h₁⟩ := budget_aggregate A j (half_pos hε)
  obtain ⟨N₂, h₂⟩ := exists_le_np (32 * (growthConst A j + log 2 + |log (ε / 8)|))
  refine ⟨max N₁ N₂, fun n hn p hp => ?_⟩
  have hy := h₂ n (le_of_max_le_right hn) p hp
  have hlog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have habs := neg_abs_le (log (ε / 8))
  have hs := series_le A j (L j n) (y := n * p) (by linarith [abs_nonneg (log (ε / 8))])
  have hexp : exp (growthConst A j - n * p / 32) ≤ ε / 8 := by
    calc exp (growthConst A j - n * p / 32) ≤ exp (log (ε / 8)) := exp_le_exp.2 (by linarith)
      _ = ε / 8 := exp_log (by positivity)
  have hsum1 : ∑ a ∈ Icc 1 (L j n), (a : ℝ) * f A j a * exp (-(a * (n * p)) / 32) ≤ ε / 2 := by
    linarith
  have hb := h₁ n (le_of_max_le_left hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc n * ∑ a ∈ Icc 1 (L j n), (a : ℝ) * f A j a * exp (-(a * (n * p)) / 32) +
        ((L j n : ℝ) + 1) * L j n ^ 2 * f A j (L j n)
      ≤ n * (ε / 2) + ε / 2 * n := add_le_add (mul_le_mul_of_nonneg_left hsum1 hn0) hb
    _ = ε * n := by ring

/-! ### The tails -/

/-- lem::aggregate, step 5 (orders above `L`, calculation): uniformly on the dense range,
`∑_{L < a ≤ n} n e^{-a n p/16} ≤ n² e^{-8 L}` is negligible (`n ≤ e^b`, `L = b^{j+3}`,
`n p ≥ 128`). -/
theorem large_sum_negligible (j : ℕ) : Negligible j DenseRange fun n p =>
    ∑ a ∈ Ioc (L j n) n, (n : ℝ) * exp (-(a * (n * p)) / 16) := by
  refine ⟨1, one_pos, 0, fun n _ p hp => ?_⟩
  have hx : (128 : ℝ) ≤ n * p := by linarith [hp.le_mul]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hb1 : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
  have hLeq : (L j n : ℝ) = (b n : ℝ) ^ (j + 3) := by simp [L]
  have hbL : (b n : ℝ) ≤ L j n := by rw [hLeq]; exact le_self_pow₀ hb1 (by omega)
  have hLb : (b n : ℝ) ^ (j + 2) ≤ L j n := by
    rw [hLeq]
    exact pow_le_pow_right₀ hb1 (by omega)
  have hnexp : (n : ℝ) ≤ exp (b n) := by
    have h1 : ((n + 2 : ℕ) : ℝ) ≤ ((2 ^ b n : ℕ) : ℝ) := by
      exact_mod_cast add_two_le_two_pow_b n
    have he : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have h2 : (2 : ℝ) ^ b n ≤ exp (b n) := by
      calc (2 : ℝ) ^ b n ≤ exp 1 ^ b n := pow_le_pow_left₀ (by norm_num) he _
        _ = exp (b n) := by rw [← exp_nat_mul, mul_one]
    push_cast at h1
    linarith
  have hterm : ∀ a ∈ Ioc (L j n) n,
      (n : ℝ) * exp (-(a * (n * p)) / 16) ≤ n * exp (-(8 * L j n)) := by
    intro a ha
    have haL : (L j n : ℝ) ≤ a := by exact_mod_cast (mem_Ioc.1 ha).1.le
    have h := mul_le_mul haL hx (by norm_num) (Nat.cast_nonneg a)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hn0
  have hcard : ((#(Ioc (L j n) n) : ℕ) : ℝ) ≤ n := by
    rw [Nat.card_Ioc]
    exact_mod_cast Nat.sub_le n (L j n)
  calc ∑ a ∈ Ioc (L j n) n, (n : ℝ) * exp (-(a * (n * p)) / 16)
      ≤ ∑ _a ∈ Ioc (L j n) n, (n : ℝ) * exp (-(8 * L j n)) := sum_le_sum hterm
    _ = (#(Ioc (L j n) n) : ℝ) * (n * exp (-(8 * L j n))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ n * (n * exp (-(8 * L j n))) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ exp (b n) * (exp (b n) * exp (-(8 * L j n))) := by gcongr
    _ = exp (2 * b n - 8 * L j n) := by
        rw [← exp_add, ← exp_add]
        congr 1
        ring
    _ ≤ exp (-1 * (b n : ℝ) ^ (j + 2)) := exp_le_exp.2 (by linarith)

/-- lem::aggregate, step 6 (calculation): for `t ≥ 1`, `t ≥ n e^{-a x/32}` and `a x ≥ 64`,
`(n e^{-a x/16})^t / t! ≤ (e n e^{-a x/16} / t)^t ≤ (e · e^{-a x/32})^t ≤ e^{-a x t/64}`, using
`t^t / t! ≤ e^t`. -/
theorem witness_tail_arith (n : ℕ) {a t : ℕ} {x : ℝ} (ht : 1 ≤ t) (hax : 64 ≤ a * x)
    (hcap : (n : ℝ) * exp (-(a * x) / 32) ≤ t) :
    (n * exp (-(a * x) / 16)) ^ t / t.factorial ≤ exp (-(a * x * t) / 64) := by
  set y := (a : ℝ) * x with hy
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hfact : (t : ℝ) ^ t / t.factorial ≤ exp t := pow_div_factorial_le_exp _ ht0.le t
  have hsplit : exp (-y / 16) = exp (-y / 32) * exp (-y / 32) := by
    rw [← exp_add]
    congr 1
    ring
  have hbase : (n : ℝ) * exp (-y / 16) ≤ t * exp (-y / 32) := by
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcap (exp_pos _).le
  have hn0 : (0 : ℝ) ≤ n * exp (-y / 16) := by positivity
  calc (n * exp (-y / 16)) ^ t / t.factorial
      ≤ (t * exp (-y / 32)) ^ t / t.factorial := by gcongr
    _ = (t : ℝ) ^ t / t.factorial * exp (-y / 32) ^ t := by rw [mul_pow]; ring
    _ ≤ exp t * exp (-y / 32) ^ t := by gcongr
    _ = exp (t - y * t / 32) := by
        rw [← exp_nat_mul, ← exp_add]
        congr 1
        ring
    _ ≤ exp (-(y * t) / 64) := exp_le_exp.2 (by nlinarith)

/-- lem::aggregate, step 6 (calculation): `L e^{-n p L/64}` is negligible on the dense range
(`n p ≥ 128`, so it is at most `e^{-L} ≤ e^{-b^{j+2}}`). -/
theorem small_sum_negligible (j : ℕ) : Negligible j DenseRange fun n p =>
    (L j n : ℝ) * exp (-(n * p * L j n) / 64) := by
  refine ⟨1, one_pos, 0, fun n _ p hp => ?_⟩
  have hx : (128 : ℝ) ≤ n * p := by linarith [hp.le_mul]
  have hL0 : (0 : ℝ) ≤ L j n := Nat.cast_nonneg _
  have hb1 : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
  have hLb : (b n : ℝ) ^ (j + 2) ≤ L j n := by
    have hLeq : (L j n : ℝ) = (b n : ℝ) ^ (j + 3) := by simp [L]
    rw [hLeq]
    exact pow_le_pow_right₀ hb1 (by omega)
  have hexpL : (L j n : ℝ) ≤ exp (L j n) := by linarith [add_one_le_exp (L j n : ℝ)]
  have h := mul_le_mul_of_nonneg_right hx hL0
  calc (L j n : ℝ) * exp (-(n * p * L j n) / 64) ≤ exp (L j n) * exp (-(2 * L j n)) :=
        mul_le_mul hexpL (exp_le_exp.2 (by linarith)) (exp_pos _).le (exp_pos _).le
    _ = exp (-(L j n : ℝ)) := by
        rw [← exp_add]
        congr 1
        ring
    _ ≤ exp (-1 * (b n : ℝ) ^ (j + 2)) := exp_le_exp.2 (by linarith)

/-! ### The budgets of lem::residual and thm::dense -/

/-- `L + L³ ≤ 2^{(3j+10) ℓ}` (from `L ≤ 2^{(j+3) ℓ}`). -/
theorem L_add_pow_three_le (j n : ℕ) : L j n + L j n ^ 3 ≤ 2 ^ ((3 * j + 10) * ℓ n ^ 1) := by
  have hL := L_le_two_pow_ℓ j n
  have hℓ : 1 ≤ ℓ n := (two_le_ℓ n).trans' (by norm_num)
  have h3 : L j n ^ 3 ≤ 2 ^ (3 * ((j + 3) * ℓ n)) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left hL 3
  have hLL : L j n ≤ L j n ^ 3 := Nat.le_self_pow (by norm_num) _
  have hexp : 3 * ((j + 3) * ℓ n) + 1 ≤ (3 * j + 10) * ℓ n ^ 1 := by
    rw [pow_one]
    nlinarith
  calc L j n + L j n ^ 3 ≤ 2 * 2 ^ (3 * ((j + 3) * ℓ n)) := by omega
    _ = 2 ^ (3 * ((j + 3) * ℓ n) + 1) := by ring
    _ ≤ 2 ^ ((3 * j + 10) * ℓ n ^ 1) := Nat.pow_le_pow_right (by norm_num) hexp

/-- lem::residual, the budget term (model lem::budget): `L f(L + L³) ≤ ε n` for large `n`
(`L + L³ ≤ 2^{(3j+10) ℓ}`, so `f(L + L³)` is subpolynomial). -/
theorem budget_residual (A j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (L j n : ℝ) * f A j (L j n + L j n ^ 3) ≤ ε * n := by
  have hf : Subpoly fun n => (f A j (L j n + L j n ^ 3) : ℝ) :=
    (subpoly_f A j (3 * j + 10) 1).mono 0 fun n _ => by
      exact_mod_cast f_mono A j (L_add_pow_three_le j n)
  have h : Subpoly fun n => (L j n : ℝ) * f A j (L j n + L j n ^ 3) :=
    (subpoly_L j).mul hf fun n => Nat.cast_nonneg _
  obtain ⟨N, hN⟩ := h.mul_le_self (C := 1 / ε) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hε] at this
  linarith

/-- thm::dense, the budget of the high range (model lem::budget): `L f(L) ≤ n` for large `n`. -/
theorem budget_high (A j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, L j n * f A j (L j n) ≤ n := by
  have h : Subpoly fun n => (L j n : ℝ) * f A j (L j n) :=
    (subpoly_L j).mul (subpoly_f_L A j j) fun n => Nat.cast_nonneg _
  obtain ⟨N, hN⟩ := h.mul_le_self (C := 1) zero_le_one
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [one_mul] at this
  exact_mod_cast this

end GraphLinear.Components
