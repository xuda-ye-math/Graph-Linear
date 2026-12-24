import GraphLinear.HEGraph.Seeds
import GraphLinear.Seeds.Asymptotics
import GraphLinear.Seeds.Poisson

/-!
# The candidate probability (`seeds lem::occupancy`, step 6)

Bounds on the Poisson tail `ρ = P(Poi(μ) ≥ s)` at the candidate threshold `s = ℓ⁵` for
`e^(-(2D+1)ℓ) ≤ μ ≤ 2Dℓ`. The tail is at least the mass at `s` and at most `μ^s/s!`
(`P(Poi(μ) ≥ s) = e^(-μ) Σ_(k ≥ 0) μ^(k+s)/(k+s)!` with `(k + s)! ≥ k! s!`), and
`μ^s/s! ≤ (eμ/s)^s` (`s! ≥ (s/e)^s`). With `s! ≤ s^s ≤ e^(ℓ⁶/2)` (`ℓ⁵ ≤ e^(ℓ/2)` for
`ℓ ≥ 46080`) the lower bound is `e^(-(2D+2)ℓ⁶)` once `ℓ⁵ ≥ 4D`; the upper bound is `e^(-2ℓ⁵)`
once `ℓ⁴ ≥ 54 D ≥ 2e³D`. Both thresholds are uniform in `μ`.
-/

namespace GraphLinear.Seeds

open Finset Real Scales Kernel

/-- The Poisson tail at `s` is at least the Poisson mass at `s`: the masses below `s + 1` sum to
at most `1` (`Real.sum_le_exp_of_nonneg`). -/
theorem poissonPMF_le_poissonTail {μ : ℝ} (hμ : 0 ≤ μ) (s : ℕ) :
    poissonPMF μ s ≤ poissonTail μ s := by
  have h1 : ∑ k ∈ range (s + 1), μ ^ k / (k.factorial : ℝ) ≤ exp μ :=
    Real.sum_le_exp_of_nonneg hμ (s + 1)
  have h2 : ∑ k ∈ range (s + 1), poissonPMF μ k =
      exp (-μ) * ∑ k ∈ range (s + 1), μ ^ k / (k.factorial : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold poissonPMF
    ring
  have h3 : exp (-μ) * ∑ k ∈ range (s + 1), μ ^ k / (k.factorial : ℝ) ≤ 1 := by
    calc exp (-μ) * ∑ k ∈ range (s + 1), μ ^ k / (k.factorial : ℝ) ≤ exp (-μ) * exp μ :=
          mul_le_mul_of_nonneg_left h1 (exp_pos _).le
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  rw [sum_range_succ] at h2
  unfold poissonTail
  linarith

/-- The Poisson tail at `s` is at most `μ^s/s!`: `P(Poi(μ) ≥ s) = e^(-μ) Σ_(k ≥ 0) μ^(k+s)/(k+s)!`
(`NormedSpace.expSeries_div_hasSum_exp`, `hasSum_nat_add_iff'`) and
`μ^(k+s)/(k+s)! ≤ (μ^s/s!) (μ^k/k!)` since `k! s! ∣ (k + s)!`. -/
theorem poissonTail_le_pow_div_factorial {μ : ℝ} (hμ : 0 ≤ μ) (s : ℕ) :
    poissonTail μ s ≤ μ ^ s / s.factorial := by
  set f : ℕ → ℝ := fun k => μ ^ k / (k.factorial : ℝ) with hf_def
  have hf : HasSum f (exp μ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp μ
  have htail : HasSum (fun k => f (k + s)) (exp μ - ∑ k ∈ range s, f k) :=
    (hasSum_nat_add_iff' s).mpr hf
  have hg : HasSum (fun k => μ ^ s / s.factorial * f k) (μ ^ s / s.factorial * exp μ) :=
    hf.mul_left _
  have hle : exp μ - ∑ k ∈ range s, f k ≤ μ ^ s / s.factorial * exp μ := by
    refine hasSum_le (fun k => ?_) htail hg
    show μ ^ (k + s) / ((k + s).factorial : ℝ) ≤ μ ^ s / s.factorial * (μ ^ k / k.factorial)
    have hfac : (k.factorial : ℝ) * s.factorial ≤ (k + s).factorial := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add k s)
    have hpos : (0 : ℝ) < k.factorial * s.factorial := by positivity
    calc μ ^ (k + s) / ((k + s).factorial : ℝ) ≤ μ ^ (k + s) / ((k.factorial : ℝ) * s.factorial) :=
          div_le_div_of_nonneg_left (pow_nonneg hμ _) hpos hfac
      _ = μ ^ s / s.factorial * (μ ^ k / k.factorial) := by ring
  have hs : ∑ k ∈ range s, poissonPMF μ k = exp (-μ) * ∑ k ∈ range s, f k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [hf_def, poissonPMF]
    ring
  have he : exp (-μ) * exp μ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  unfold poissonTail
  rw [hs]
  calc 1 - exp (-μ) * ∑ k ∈ range s, f k = exp (-μ) * (exp μ - ∑ k ∈ range s, f k) := by
        rw [mul_sub, he]
    _ ≤ exp (-μ) * (μ ^ s / s.factorial * exp μ) :=
        mul_le_mul_of_nonneg_left hle (exp_pos _).le
    _ = μ ^ s / s.factorial := by
        rw [mul_comm (μ ^ s / _) _, ← mul_assoc, he, one_mul]

/-- `μ^s/s! ≤ (eμ/s)^s` for `μ ≥ 0` and `s ≥ 1` (`s^s/s! ≤ e^s`). -/
theorem pow_div_factorial_le_pow {μ : ℝ} (hμ : 0 ≤ μ) {s : ℕ} (hs : 0 < s) :
    μ ^ s / s.factorial ≤ (exp 1 * μ / s) ^ s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hf := Real.pow_div_factorial_le_exp (x := (s : ℝ)) hs0.le s
  have hfac : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  rw [div_le_iff₀ hfac] at hf
  rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one, div_le_div_iff₀ hfac (pow_pos hs0 s)]
  calc μ ^ s * (s : ℝ) ^ s ≤ μ ^ s * (exp s * s.factorial) :=
        mul_le_mul_of_nonneg_left hf (pow_nonneg hμ s)
    _ = exp s * μ ^ s * s.factorial := by ring

/-- Field `OccupancySteps.candProb_bounds`.
`seeds lem::occupancy`, step 6 (candidate probability): for `e^(-(2D+1)ℓ) ≤ μ ≤ 2Dℓ` and
`s = ℓ⁵`, once `ℓ ≥ 46080 + ⌈54D⌉`. Lower bound: `ρ ≥ e^(-μ) μ^s / s!` with `e^(-μ) ≥ e^(-2Dℓ)`,
`μ^s ≥ e^(-(2D+1)ℓ⁶)` and `s! ≤ s^s ≤ e^(ℓ⁶/2)` (since `ℓ⁵ ≤ (ℓ/2)⁶/6! ≤ e^(ℓ/2)`), so
`ρ ≥ e^(-2Dℓ - (2D+1)ℓ⁶ - ℓ⁶/2) ≥ e^(-(2D+2)ℓ⁶)` as `4Dℓ ≤ ℓ⁶`. Upper bound:
`ρ ≤ μ^s/s! ≤ (eμ/s)^s` and `e³μ ≤ 27 · 2Dℓ ≤ ℓ⁵`, so `eμ/s ≤ e^(-2)` and `ρ ≤ e^(-2ℓ⁵)`. -/
theorem candProb_bounds {D : ℝ} (hD : 0 < D) : ∃ N : ℕ, ∀ n ≥ N, ∀ μ : ℝ,
    exp (-(2 * D + 1) * ℓ n) ≤ μ → μ ≤ 2 * D * ℓ n →
      exp (-(2 * D + 2) * (ℓ n : ℝ) ^ 6) ≤ poissonTail μ (leafThreshold (ℓ n)) ∧
        poissonTail μ (leafThreshold (ℓ n)) ≤ exp (-2 * (ℓ n : ℝ) ^ 5) := by
  obtain ⟨N, hN⟩ := exists_le_ℓ (46080 + ⌈54 * D⌉₊)
  refine ⟨N, fun n hn μ hlo hhi => ?_⟩
  have hT := hN n hn
  have hs : (leafThreshold (ℓ n) : ℝ) = (ℓ n : ℝ) ^ 5 := by
    rw [leafThreshold, Nat.cast_pow]
  set s := leafThreshold (ℓ n) with hs_def
  set x : ℝ := (ℓ n : ℝ) with hx
  have hxT : 46080 + 54 * D ≤ x := by
    have h1 : ((46080 + ⌈54 * D⌉₊ : ℕ) : ℝ) ≤ x := by rw [hx]; exact_mod_cast hT
    have h2 := Nat.le_ceil (54 * D)
    push_cast at h1
    linarith
  have hx1 : 1 ≤ x := by linarith
  have hμ0 : 0 < μ := lt_of_lt_of_le (exp_pos _) hlo
  have hx25 : x ^ 2 ≤ x ^ 5 := pow_le_pow_right₀ hx1 (by norm_num)
  have hx26 : x ^ 2 ≤ x ^ 6 := pow_le_pow_right₀ hx1 (by norm_num)
  have hDx : 54 * D * x ≤ x ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hDx0 : 0 ≤ D * x := mul_nonneg hD.le (by linarith)
  have hfac : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  constructor
  · refine le_trans ?_ (poissonPMF_le_poissonTail hμ0.le s)
    unfold poissonPMF
    have h1 : exp (-(2 * D * x)) ≤ exp (-μ) := exp_le_exp.mpr (by linarith)
    have h2 : exp (-(2 * D + 1) * x ^ 6) ≤ μ ^ s := by
      calc exp (-(2 * D + 1) * x ^ 6) = exp (-(2 * D + 1) * x) ^ s := by
            rw [← Real.exp_nat_mul, hs]
            ring_nf
        _ ≤ μ ^ s := pow_le_pow_left₀ (exp_pos _).le hlo s
    have h3 : (s.factorial : ℝ) ≤ exp (x ^ 6 / 2) := by
      have hx5 : x ^ 5 ≤ exp (x / 2) := by
        have h6 := Real.pow_div_factorial_le_exp (x := x / 2) (by linarith) 6
        have h7 : (46080 : ℝ) * x ^ 5 ≤ x * x ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) 5)
        have h8 : (x / 2) ^ 6 / ((Nat.factorial 6 : ℕ) : ℝ) = x * x ^ 5 / 46080 := by
          rw [show Nat.factorial 6 = 720 by rfl]
          push_cast
          ring
        have h9 : x ^ 5 ≤ x * x ^ 5 / 46080 := by
          rw [le_div_iff₀ (by norm_num)]
          linarith
        rw [h8] at h6
        exact h9.trans h6
      calc (s.factorial : ℝ) ≤ ((s ^ s : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow s
        _ = (x ^ 5) ^ s := by rw [Nat.cast_pow, hs]
        _ ≤ exp (x / 2) ^ s := pow_le_pow_left₀ (pow_nonneg (by linarith) 5) hx5 s
        _ = exp (x ^ 6 / 2) := by
            rw [← Real.exp_nat_mul, hs]
            ring_nf
    rw [mul_div_assoc]
    calc exp (-(2 * D + 2) * x ^ 6)
        ≤ exp (-(2 * D * x)) * (exp (-(2 * D + 1) * x ^ 6) / exp (x ^ 6 / 2)) := by
          rw [← exp_sub, ← exp_add, exp_le_exp]
          linarith
      _ ≤ exp (-μ) * (μ ^ s / s.factorial) :=
          mul_le_mul h1 (div_le_div₀ (pow_pos hμ0 s).le h2 hfac h3) (by positivity)
            (exp_pos _).le
  · refine (poissonTail_le_pow_div_factorial hμ0.le s).trans ?_
    have hs0 : 0 < s := by
      rw [hs_def]; unfold leafThreshold; exact pow_pos (by omega) 5
    have hsr : (0 : ℝ) < s := by exact_mod_cast hs0
    refine (pow_div_factorial_le_pow hμ0.le hs0).trans ?_
    have he : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he3 : exp 1 ^ 3 ≤ 27 := by
      calc exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (exp_pos 1).le he.le 3
        _ = 27 := by norm_num
    have hE : exp (-2) * exp 1 ^ 3 = exp 1 := by
      rw [← Real.exp_nat_mul, ← exp_add]
      norm_num
    have h2 : exp 1 * μ / s ≤ exp (-2) := by
      rw [div_le_iff₀ hsr, hs]
      have hm : exp 1 ^ 3 * μ ≤ 27 * (2 * D * x) := mul_le_mul he3 hhi hμ0.le (by norm_num)
      calc exp 1 * μ = exp (-2) * exp 1 ^ 3 * μ := by rw [hE]
        _ = exp (-2) * (exp 1 ^ 3 * μ) := by ring
        _ ≤ exp (-2) * x ^ 5 :=
            mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    have h0 : 0 ≤ exp 1 * μ / s := div_nonneg (mul_nonneg (exp_pos 1).le hμ0.le) hsr.le
    calc (exp 1 * μ / s) ^ s ≤ exp (-2) ^ s := pow_le_pow_left₀ h0 h2 s
      _ = exp (-2 * x ^ 5) := by
          rw [← Real.exp_nat_mul, hs]
          ring_nf

end GraphLinear.Seeds
