import GraphLinear.Budget

/-!
# The weights of disparity

`disparity def::weights`. The weights are `Scales.f a j u = 2 ^ (a * b u ^ j)` with a natural
coefficient `a`, the library form of `f_a(u) = exp (a log^j (u + 2))`. The facts used by
`lem::pool`, `lem::down` and `lem::up`, in explicit form: a larger coefficient absorbs a linear
rescaling of the argument (`f_two_mul_le`, `f_four_mul_le`, `f_mul_le`) and a polynomial factor
(`sq_le_f`); `f_a(u + v) ≤ f_a(2u) + f_a(2v)` (`f_add_le`); `f_a(u) = exp(o(u))` in the form of
a bounded series (`exists_series_le`); and `f_a(L) = n^{o(1)}` in the form of two thresholds
(`union_le`, `exists_poly_le` with `differences_le`).
-/

namespace GraphLinear.Disparity

open Finset Scales

variable {n : ℕ}

namespace Weights

/-- `b (2u) ≤ b u + 1`. -/
theorem b_two_mul_le (u : ℕ) : b (2 * u) ≤ b u + 1 := by
  refine Nat.clog_le_of_le_pow ?_
  have := add_two_le_two_pow_b u
  rw [pow_succ]
  omega

/-- `b (4u) ≤ b u + 2`. -/
theorem b_four_mul_le (u : ℕ) : b (4 * u) ≤ b u + 2 := by
  refine Nat.clog_le_of_le_pow ?_
  have := add_two_le_two_pow_b u
  rw [pow_succ, pow_succ]
  omega

/-- A larger coefficient absorbs the factor two in the argument:
`f_a(2u) ≤ f_{2^j a}(u)`. -/
theorem f_two_mul_le (A j u : ℕ) : f A j (2 * u) ≤ f (2 ^ j * A) j u := by
  unfold f
  refine Nat.pow_le_pow_right two_pos ?_
  have h1 : b (2 * u) ≤ 2 * b u := by
    have := b_two_mul_le u
    have := one_le_b u
    omega
  calc A * b (2 * u) ^ j ≤ A * (2 * b u) ^ j :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 j)
    _ = 2 ^ j * A * b u ^ j := by rw [mul_pow]; ring

/-- A larger coefficient absorbs the factor four in the argument:
`f_a(4u) ≤ f_{3^j a}(u)`. -/
theorem f_four_mul_le (A j u : ℕ) : f A j (4 * u) ≤ f (3 ^ j * A) j u := by
  unfold f
  refine Nat.pow_le_pow_right two_pos ?_
  have h1 : b (4 * u) ≤ 3 * b u := by
    have := b_four_mul_le u
    have := one_le_b u
    omega
  calc A * b (4 * u) ^ j ≤ A * (3 * b u) ^ j :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 j)
    _ = 3 ^ j * A * b u ^ j := by rw [mul_pow]; ring

/-- `b (K u) ≤ b K + b u` for `K ≥ 1`. -/
theorem b_mul_le {K : ℕ} (hK : 1 ≤ K) (u : ℕ) : b (K * u) ≤ b K + b u := by
  refine Nat.clog_le_of_le_pow ?_
  have h1 := add_two_le_two_pow_b u
  have h2 := add_two_le_two_pow_b K
  calc K * u + 2 ≤ (K + 2) * (u + 2) := by nlinarith
    _ ≤ 2 ^ b K * 2 ^ b u := Nat.mul_le_mul h2 h1
    _ = 2 ^ (b K + b u) := (pow_add 2 _ _).symm

/-- A larger coefficient absorbs every fixed linear rescaling of the argument:
`f_a(K u) ≤ f_{(b K + 1)^j a}(u)`. -/
theorem f_mul_le (A j K u : ℕ) : f A j (K * u) ≤ f ((b K + 1) ^ j * A) j u := by
  unfold f
  refine Nat.pow_le_pow_right two_pos ?_
  have h1 : b (K * u) ≤ (b K + 1) * b u := by
    have hu := one_le_b u
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · rw [zero_mul]
      nlinarith [one_le_b 0]
    · have := b_mul_le hK u
      nlinarith [one_le_b K]
  calc A * b (K * u) ^ j ≤ A * ((b K + 1) * b u) ^ j :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 j)
    _ = (b K + 1) ^ j * A * b u ^ j := by rw [mul_pow]; ring

/-- `f_a(u + v) ≤ f_a(2u) + f_a(2v)`. -/
theorem f_add_le (A j u v : ℕ) : f A j (u + v) ≤ f A j (2 * u) + f A j (2 * v) := by
  rcases le_total u v with h | h
  · exact (f_mono A j (by omega : u + v ≤ 2 * v)).trans (Nat.le_add_left _ _)
  · exact (f_mono A j (by omega : u + v ≤ 2 * u)).trans (Nat.le_add_right _ _)

/-- The coefficient two absorbs a square: `u² ≤ f_2(u)` for `j ≥ 1`. -/
theorem sq_le_f {j : ℕ} (hj : 1 ≤ j) (u : ℕ) : u ^ 2 ≤ f 2 j u :=
  (Nat.pow_le_pow_left (Nat.le_add_right u 2) 2).trans (add_two_pow_le_f 2 u hj)

/-- `u ≤ f_2(u)` for `j ≥ 1`. -/
theorem self_le_f {j : ℕ} (hj : 1 ≤ j) (u : ℕ) : u ≤ f 2 j u :=
  (Nat.le_self_pow (by norm_num) u).trans (sq_le_f hj u)

/-- `f_a(u) = exp(o(u))`: the weight is at most a constant times `2 ^ u`. -/
theorem exists_f_le_two_pow (A j : ℕ) : ∃ F₀ : ℕ, ∀ t, f A j t ≤ F₀ * 2 ^ t := by
  obtain ⟨X, hX⟩ := exists_mul_pow_le_two_pow (A : ℝ) j (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨f A j (max (2 ^ X) 2), fun t => ?_⟩
  rcases le_total t (max (2 ^ X) 2) with h | h
  · exact (f_mono A j h).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · have h1 : X ≤ b t := (lt_b_of_two_pow_le (le_of_max_le_left h)).le
    have h2 := hX (b t) h1
    have h3 := two_pow_b_lt t
    have h4 : A * b t ^ j ≤ t := by
      have : ((A * b t ^ j : ℕ) : ℝ) ≤ t := by
        push_cast
        have h5 : ((2 : ℝ) ^ (b t)) < 2 * (t + 2) := by exact_mod_cast h3
        have h6 : (2 : ℝ) ≤ t := by exact_mod_cast le_of_max_le_right h
        linarith
      exact_mod_cast this
    calc f A j t = 2 ^ (A * b t ^ j) := rfl
      _ ≤ 2 ^ t := Nat.pow_le_pow_right two_pos h4
      _ ≤ _ := Nat.le_mul_of_pos_left _ (f_pos _ _ _)

/-- **The constant `C_a` of `lem::pool`**: the series `∑_t f_a(t) ρ^{t/2}` (`ρ = 1/100`) has
bounded partial sums. -/
theorem exists_series_le (A j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, ∑ t ∈ range T, (f A j t : ℝ) * (1 / 10) ^ t ≤ C := by
  obtain ⟨F₀, hF⟩ := exists_f_le_two_pow A j
  refine ⟨2 * F₀, by positivity, fun T => ?_⟩
  calc ∑ t ∈ range T, (f A j t : ℝ) * (1 / 10) ^ t
      ≤ ∑ t ∈ range T, (F₀ : ℝ) * (1 / 2) ^ t := by
        refine sum_le_sum fun t _ => ?_
        have h1 : (f A j t : ℝ) ≤ F₀ * 2 ^ t := by exact_mod_cast hF t
        have h2 : (2 : ℝ) ^ t * (1 / 10) ^ t ≤ (1 / 2) ^ t := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) t
        calc (f A j t : ℝ) * (1 / 10) ^ t ≤ F₀ * 2 ^ t * (1 / 10) ^ t :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = F₀ * (2 ^ t * (1 / 10) ^ t) := by ring
          _ ≤ F₀ * (1 / 2) ^ t := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = F₀ * ∑ t ∈ range T, (1 / 2 : ℝ) ^ t := by rw [mul_sum]
    _ ≤ F₀ * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le T) (by positivity)
    _ = 2 * F₀ := by ring

private theorem exp_two_le : Real.exp 2 ≤ 10 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [e]
  nlinarith [Real.exp_pos 1]

private theorem four_le_exp : (4 : ℝ) ≤ Real.exp (3 / 2) := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp (3 / 2) * Real.exp (3 / 2) = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    norm_num
  by_contra hc
  rw [not_le] at hc
  nlinarith [Real.exp_pos (3 / 2), Real.exp_pos 1]

private theorem tenth_pow_le (l : ℕ) : (1 / 10 : ℝ) ^ l ≤ Real.exp (-(2 * l)) := by
  have h1 : (1 / 10 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 2) exp_two_le
  calc (1 / 10 : ℝ) ^ l ≤ Real.exp (-2) ^ l := pow_le_pow_left₀ (by norm_num) h1 l
    _ = Real.exp (-(2 * l)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

/-- The union bound of the maxima (steps D3 and U5) is small for every `n`:
`n (1 + n) ρ^{(L + 1)/2} ≤ exp (-L / 2) / 4`. -/
theorem union_le (j n : ℕ) :
    ((n : ℝ) * (1 + n)) * (1 / 10) ^ (L j n + 1) ≤ 1 / 4 * Real.exp (-(L j n : ℝ) / 2) := by
  have hbl : b n ≤ L j n := Nat.le_self_pow (by omega) _
  generalize L j n = l at hbl ⊢
  have h1 : (n : ℝ) * (1 + n) ≤ 4 ^ b n := by
    have := add_two_le_two_pow_b n
    have h2 : n * (1 + n) ≤ 4 ^ b n := by
      calc n * (1 + n) ≤ (n + 2) * (n + 2) := by nlinarith
        _ ≤ 2 ^ b n * 2 ^ b n := Nat.mul_le_mul this this
        _ = 4 ^ b n := by rw [← mul_pow]; norm_num
    exact_mod_cast h2
  have h3 : (4 : ℝ) ^ b n ≤ Real.exp (3 / 2 * l) := by
    calc (4 : ℝ) ^ b n ≤ Real.exp (3 / 2) ^ b n := pow_le_pow_left₀ (by norm_num) four_le_exp _
      _ = Real.exp (b n * (3 / 2)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (3 / 2 * l) := Real.exp_le_exp.2 (by
          have : (b n : ℝ) ≤ l := by exact_mod_cast hbl
          linarith)
  have h4 := tenth_pow_le l
  have h5 : Real.exp (3 / 2 * l) * Real.exp (-(2 * l)) = Real.exp (-(l : ℝ) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h6 : (0 : ℝ) ≤ (1 / 10) ^ l := by positivity
  have h7 : (0 : ℝ) ≤ (n : ℝ) * (1 + n) := by positivity
  calc (n : ℝ) * (1 + n) * (1 / 10) ^ (l + 1)
      = (n : ℝ) * (1 + n) * (1 / 10) ^ l * (1 / 10) := by rw [pow_succ]; ring
    _ ≤ Real.exp (3 / 2 * l) * Real.exp (-(2 * l)) * (1 / 10) := by
        refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
        exact mul_le_mul (h1.trans h3) h4 h6 (Real.exp_pos _).le
    _ = 1 / 10 * Real.exp (-(l : ℝ) / 2) := by rw [h5]; ring
    _ ≤ 1 / 4 * Real.exp (-(l : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le

/-- The bound of `model lem::differences` for an excess of `n` (steps D7 and U7) is small as
soon as `L · lip² ≤ n`. -/
theorem differences_le {n l : ℕ} {lip : ℝ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hlip : 0 < lip)
    (h : (l : ℝ) * lip ^ 2 ≤ n) :
    Real.exp (-2 * (n : ℝ) ^ 2 / (n * lip ^ 2)) ≤ 1 / 4 * Real.exp (-(l : ℝ) / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hd : (0 : ℝ) < n * lip ^ 2 := by positivity
  have h1 : 2 * (l : ℝ) ≤ 2 * (n : ℝ) ^ 2 / (n * lip ^ 2) := by
    rw [le_div_iff₀ hd]
    nlinarith
  have h2 : Real.exp (-(2 * (l : ℝ))) ≤ 1 / 4 * Real.exp (-(l : ℝ) / 2) := by
    have h3 : Real.exp (-(2 * (l : ℝ))) = Real.exp (-(3 / 2 * l)) * Real.exp (-(l : ℝ) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Real.exp_neg, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    refine inv_anti₀ (by norm_num) (four_le_exp.trans (Real.exp_le_exp.2 ?_))
    linarith
  refine le_trans (Real.exp_le_exp.2 ?_) h2
  have e : -2 * (n : ℝ) ^ 2 / (n * lip ^ 2) = -(2 * (n : ℝ) ^ 2 / (n * lip ^ 2)) := by ring
  rw [e]
  exact neg_le_neg h1

/-- `f_a(L) = n^{o(1)}` (`model lem::budget`), in the form used by steps D7 and U7: every fixed
polynomial in `L` and `f_a(L)` is eventually at most `n`. -/
theorem exists_poly_le (a j k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, C * ((L j n : ℝ) ^ k * (f a j (L j n) : ℝ) ^ k) ≤ n :=
  (((subpoly_L j).pow (fun n => by positivity) k).mul
    ((subpoly_f_L a j j).pow (fun n => by positivity) k)
    (fun n => by positivity)).mul_le_self hC

end Weights

end GraphLinear.Disparity
