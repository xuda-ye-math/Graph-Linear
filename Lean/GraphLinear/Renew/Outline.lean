import GraphLinear.Renew.Supply

/-!
# lem::renew with the exponent 2/3

For every `C` there is `N₀` such that for `N ≥ N₀`, `h ≤ C (1 + log log N)` and
`2^r' ≤ N^(1/8)` the explicit bound of lem::renew is at most `exp(-N^(2/3))` (`renew_numeric`).
This gives propagation lem::renew in its stated form (`renew_outline`).
-/

namespace GraphLinear

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

namespace Naming

open Trials Trials.Row Real

variable {n : ℕ}

/-- lem::renew, the thresholds ("since `2^r' ≤ N^(1/8)` and `s` is inverse polylogarithmic or
larger"): for every `C` there is `N₀` such that for `N ≥ N₀`, `2^r' ≤ N^(1/8)` and
`h ≤ C (1 + log log N)` the explicit bound of lem::renew is at most `exp(-N^(2/3))`. (With
`q = 24 (C + 1)` and `T = N^(1/q)`: `log N ≤ q T`, `2^r' ≤ T^(3 (C + 1))`,
`2^(k h) ≤ (4 q T)^(2 C)`.) -/
theorem renew_numeric (C : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h r' k : ℕ, (k = 1 ∨ k = 2) → 8 * r' ≤ Nat.log 2 N →
      h ≤ C * (1 + Nat.log 2 (Nat.log 2 N)) →
      ((N : ℝ) + 1) ^ (2 ^ r') * exp (-(16 / 5) * N / 2 ^ (k * h)) ≤
        exp (-(N : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 24 * (C + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = (q + 2) * (4 * q) ^ (2 * C) := ⟨_, rfl⟩
  refine ⟨max 2 (B ^ q), fun N hN h r' k hk hr' hh => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNB : B ^ q ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N ≠ 0 := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNr0 : (0 : ℝ) ≤ N := by linarith
  have hNr : (0 : ℝ) < N := by linarith
  have hq0 : 0 < q := by omega
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (N : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := ⟨_, rfl⟩
  have hTq : T ^ q = N := by
    rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul hNr0, one_div, inv_mul_cancel₀ hqr.ne',
      Real.rpow_one]
  have hT0 : 0 ≤ T := by
    rw [hTdef]
    exact Real.rpow_nonneg hNr0 _
  have hC1 : ((C : ℝ) + 1) ≠ 0 := by positivity
  have hT23 : T ^ (16 * (C + 1)) = (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul hNr0]
    congr 1
    rw [hq]
    push_cast
    field_simp
    ring
  have hB1 : 1 ≤ B := by
    rw [hB]
    exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hTB : (B : ℝ) ≤ T := by
    have h1 : ((B : ℝ)) ^ q ≤ T ^ q := by
      rw [hTq]
      exact_mod_cast hNB
    exact le_of_pow_le_pow_left₀ hq0.ne' hT0 h1
  have hT1 : (1 : ℝ) ≤ T := le_trans (by exact_mod_cast hB1) hTB
  have hTpos : 0 < T := lt_of_lt_of_le one_pos hT1
  have hlogN : Real.log N ≤ q * T := by
    rw [← hTq, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos hTpos
    have h2 : (q : ℝ) * Real.log T ≤ q * (T - 1) := mul_le_mul_of_nonneg_left h1 hqr.le
    linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 := Real.log_two_gt_d9
    linarith
  have hlog2' : Real.log 2 ≤ 1 := by
    have h1 := Real.log_two_lt_d9
    linarith
  have hL1 : 1 ≤ Nat.log 2 N := Nat.log_pos (by norm_num) hN2
  have hLT : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * (q * T) := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN0
    have h2 : Real.log ((2 : ℝ) ^ (Nat.log 2 N)) ≤ Real.log N :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
    have h4 : ((Nat.log 2 N : ℕ) : ℝ) * (1 / 2) ≤ ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 h3
    linarith
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ ((q : ℝ) + 1) * T := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * N) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hNr.ne'] at h1
    linarith
  have hlogN1' : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have ha : (2 : ℝ) ^ r' ≤ T ^ (3 * (C + 1)) := by
    have h2 : (2 : ℝ) ^ (8 * r') ≤ N := by exact_mod_cast Nat.pow_le_of_le_log hN0 hr'
    have h3 : ((2 : ℝ) ^ r') ^ 8 ≤ (T ^ (3 * (C + 1))) ^ 8 := by
      calc ((2 : ℝ) ^ r') ^ 8 = 2 ^ (8 * r') := by rw [← pow_mul, mul_comm]
        _ ≤ N := h2
        _ = T ^ q := hTq.symm
        _ = (T ^ (3 * (C + 1))) ^ 8 := by
          rw [← pow_mul, hq]
          congr 1
          ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3
  have hfirst : ((N : ℝ) + 1) ^ (2 ^ r') ≤ exp (((q : ℝ) + 1) * T ^ (3 * (C + 1) + 1)) := by
    have e : ((N : ℝ) + 1) ^ (2 ^ r') =
        exp (((2 ^ r' : ℕ) : ℝ) * Real.log ((N : ℝ) + 1)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [e]
    refine exp_le_exp.2 ?_
    push_cast
    calc (2 : ℝ) ^ r' * Real.log ((N : ℝ) + 1) ≤ T ^ (3 * (C + 1)) * (((q : ℝ) + 1) * T) :=
          mul_le_mul ha hlogN1 hlogN1' (by positivity)
      _ = ((q : ℝ) + 1) * T ^ (3 * (C + 1) + 1) := by
          rw [pow_succ]
          ring
  have hb : (2 : ℝ) ^ (k * h) ≤ (4 * (q * T)) ^ (2 * C) := by
    have h1 : k * h ≤ 2 * (C * (1 + Nat.log 2 (Nat.log 2 N))) := by
      have hk2 : k ≤ 2 := by
        rcases hk with rfl | rfl <;> norm_num
      exact Nat.mul_le_mul hk2 hh
    have h2 : 2 ^ (k * h) ≤ (2 * Nat.log 2 N) ^ (2 * C) := by
      calc 2 ^ (k * h) ≤ 2 ^ (2 * (C * (1 + Nat.log 2 (Nat.log 2 N)))) :=
            Nat.pow_le_pow_right (by norm_num) h1
        _ = (2 ^ (1 + Nat.log 2 (Nat.log 2 N))) ^ (2 * C) := by
            rw [← pow_mul]
            congr 1
            ring
        _ ≤ (2 * Nat.log 2 N) ^ (2 * C) := by
            refine Nat.pow_le_pow_left ?_ _
            rw [pow_add, pow_one]
            exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    have h3 : (2 : ℝ) ^ (k * h) ≤ (2 * ((Nat.log 2 N : ℕ) : ℝ)) ^ (2 * C) := by
      exact_mod_cast h2
    refine h3.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    linarith
  have hBcast : (B : ℝ) = ((q : ℝ) + 2) * (4 * (q : ℝ)) ^ (2 * C) := by
    rw [hB]
    push_cast
    ring
  have hmain : ((q : ℝ) + 2) * T ^ (16 * (C + 1)) ≤ 16 / 5 * N / 2 ^ (k * h) := by
    rw [le_div_iff₀ (by positivity)]
    have h6 : (B : ℝ) ≤ T ^ (6 * C + 8) := hTB.trans (le_self_pow₀ hT1 (by omega))
    calc ((q : ℝ) + 2) * T ^ (16 * (C + 1)) * 2 ^ (k * h)
        ≤ ((q : ℝ) + 2) * T ^ (16 * (C + 1)) * (4 * (q * T)) ^ (2 * C) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = T ^ (16 * (C + 1)) * T ^ (2 * C) * (B : ℝ) := by
          rw [hBcast, mul_pow, mul_pow, mul_pow]
          ring
      _ ≤ T ^ (16 * (C + 1)) * T ^ (2 * C) * T ^ (6 * C + 8) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = T ^ q := by
          rw [← pow_add, ← pow_add, hq]
          congr 1
          ring
      _ = N := hTq
      _ ≤ 16 / 5 * N := by linarith
  have hpow : T ^ (3 * (C + 1) + 1) ≤ T ^ (16 * (C + 1)) :=
    pow_le_pow_right₀ hT1 (by omega)
  have hexpo : ((q : ℝ) + 1) * T ^ (3 * (C + 1) + 1) + -(16 / 5) * N / 2 ^ (k * h) ≤
      -T ^ (16 * (C + 1)) := by
    have h7 : ((q : ℝ) + 1) * T ^ (3 * (C + 1) + 1) ≤ ((q : ℝ) + 1) * T ^ (16 * (C + 1)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have e : -(16 / 5 : ℝ) * N / 2 ^ (k * h) = -(16 / 5 * N / 2 ^ (k * h)) := by ring
    rw [e]
    linarith
  calc ((N : ℝ) + 1) ^ (2 ^ r') * exp (-(16 / 5) * N / 2 ^ (k * h))
      ≤ exp (((q : ℝ) + 1) * T ^ (3 * (C + 1) + 1)) * exp (-(16 / 5) * N / 2 ^ (k * h)) :=
        mul_le_mul_of_nonneg_right hfirst (exp_pos _).le
    _ = exp (((q : ℝ) + 1) * T ^ (3 * (C + 1) + 1) + -(16 / 5) * N / 2 ^ (k * h)) :=
        (Real.exp_add _ _).symm
    _ ≤ exp (-T ^ (16 * (C + 1))) := exp_le_exp.2 hexpo
    _ = exp (-(N : ℝ) ^ ((2 : ℝ) / 3)) := by rw [hT23]

/-- **lem::renew** (propagation lem::renew, a supply of small cells, in its stated
form): for every `C` there is `N₀` such that for all `N ≥ N₀` and every send from a batch
at `(h, r)` with `h ≤ C (1 + log log N)` (logarithms to base two, rounded down), `k ∈ {1, 2}`,
`r' = k (r - h) - 20` and `2^r' ≤ N^(1/8)` (`8 r' ≤ ⌊log N⌋`): fewer than `2 s^k N`
receivers are eligible at the cutoff `2^(-r') N` with weight at most `exp(-N^(2/3))` times the
total. The hypotheses "`h ≥ h₀`, `r ≥ h + 1`, at least `N/32` receivers" and the conditional
bounds are the fields of `Sending`. -/
theorem renew_outline (C : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (n h r : ℕ) (U : Finset (Fin n)) (S : Cells n)
      (v : (Pair n → Bool) → ℝ), Sending N h r U S v → ∀ (F : Graph n) (k r' : ℕ),
      (k = 1 ∨ k = 2) → r' + 20 = k * (r - h) → 8 * r' ≤ Nat.log 2 N →
      h ≤ C * (1 + Nat.log 2 (Nat.log 2 N)) →
      wprob v {x | 2 ^ (k * h) * #(eligibleReceivers (seen F x) S U N r') < 2 * N} ≤
        exp (-(N : ℝ) ^ ((2 : ℝ) / 3)) * ∑ x, v x := by
  obtain ⟨N₁, hN₁⟩ := renew_numeric C
  refine ⟨max (2 ^ 10) N₁, fun N hN n h r U S v hs F k r' hk hr' hcap hh => ?_⟩
  have hN10 : 2 ^ 10 ≤ N := le_trans (le_max_left _ _) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N ≠ 0 := by
    have h1 : 0 < 2 ^ 10 := by norm_num
    omega
  have hL : 10 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN10
  have hrN : 160 * 2 ^ r' ≤ N := by
    have h1 : r' + 8 ≤ Nat.log 2 N := by omega
    have h2 := Nat.pow_le_of_le_log hN0 h1
    rw [pow_add] at h2
    have h3 : (2 : ℕ) ^ 8 = 256 := by norm_num
    rw [h3] at h2
    omega
  have key := renew hs F hk hr' hrN
  refine key.trans (mul_le_mul_of_nonneg_right (hN₁ N hNN₁ h r' k hk hcap hh) ?_)
  exact Finset.sum_nonneg fun x _ => hs.bdd.1 x

end Naming

end GraphLinear
