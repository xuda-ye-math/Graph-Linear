import GraphLinear.Transfer.Choice
import GraphLinear.Random.Negligible

/-!
# The budget of the transfer (`model lem::budget` for `anchors prop::transfer`)

The three errors of the transfer are negligible (`budget`). With `l = b^(j+1)`,
`a = ⌊l / 3⌋ + 1`, `L = b^(j+3)` and `α = d' / n`:
* the erased marks: `(n + 1)^l 100^(4l) e^(-c₀ L) ≤ e^(-b^(j+2))` once `c₀ b ≥ 29`, since
  `n + 1 ≤ 2^b` and `100^4 ≤ 2^27` (`Budget.marks_le`);
* the collisions: `((n² + 1) 3 α^12)^a ≤ n^(-a) ≤ e^(-b^(j+2) / 12)` once `n ≥ 6 d'^12` and
  `b ≥ 4`, since `ln n ≥ (b - 2) ln 2` (`Budget.collisions_le`);
* the mask: `β k² ≥ 12 n` for `n ≥ 32 / η` (`Budget.mask_exponent_ge`), so
  `3^n e^(-β k²) ≤ e^(-10 n) ≤ e^(-b^(j+2))` once `b^(j+2) ≤ n` (`Budget.mask_le`).

The sum is at most `3 e^(-b^(j+2) / 12) ≤ e^(-b^(j+2) / 24)` once `b ≥ 48`.
-/

namespace GraphLinear

open Finset

namespace Transfer

open Real Scales

namespace Budget

/-- `2^m ≤ e^m`. -/
theorem two_pow_le_exp (m : ℕ) : (2 : ℝ) ^ m ≤ exp m := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ m ≤ exp 1 ^ m := pow_le_pow_left₀ (by norm_num) h2 m
    _ = exp m := by rw [← exp_nat_mul, mul_one]

/-- `3^n ≤ e^(2n)`. -/
theorem three_pow_le_exp (n : ℕ) : (3 : ℝ) ^ n ≤ exp (2 * n) := by
  have h3 : (3 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
  calc (3 : ℝ) ^ n ≤ exp 2 ^ n := pow_le_pow_left₀ (by norm_num) h3 n
    _ = exp (2 * n) := by rw [← exp_nat_mul, mul_comm]

/-- **The erased marks**: `(n + 1)^l 100^(4l) e^(-c₀ L) ≤ e^(-b^(j+2))` once `c₀ b ≥ 29`. -/
theorem marks_le (j : ℕ) {c₀ : ℝ} (n : ℕ) (hc : 29 ≤ c₀ * b n) :
    ((n : ℝ) + 1) ^ lCol j n * (100 : ℝ) ^ (4 * lCol j n) * exp (-c₀ * (L j n : ℝ)) ≤
      exp (-(b n : ℝ) ^ (j + 2)) := by
  have hb1 : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
  have hn2 : (n : ℝ) + 2 ≤ 2 ^ b n := by exact_mod_cast add_two_le_two_pow_b n
  have h1 : ((n : ℝ) + 1) ^ lCol j n ≤ (2 : ℝ) ^ (b n * lCol j n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : (100 : ℝ) ^ (4 * lCol j n) ≤ (2 : ℝ) ^ (27 * lCol j n) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h3 : ((n : ℝ) + 1) ^ lCol j n * (100 : ℝ) ^ (4 * lCol j n) ≤
      exp ((b n * lCol j n + 27 * lCol j n : ℕ) : ℝ) := by
    refine le_trans ?_ (two_pow_le_exp _)
    rw [pow_add]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right h3 (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  simp only [lCol, L]
  push_cast
  set B : ℝ := (b n : ℝ) with hB
  have hP : 0 ≤ B ^ (j + 1) := by positivity
  have hq : 0 ≤ c₀ * B ^ 2 - 2 * B - 27 := by nlinarith
  have e1 : B ^ (j + 3) = B ^ 2 * B ^ (j + 1) := by ring
  have e2 : B ^ (j + 2) = B * B ^ (j + 1) := by ring
  rw [e1, e2]
  nlinarith [mul_nonneg hP hq]

/-- `ln n ≥ b / 4` for `n ≥ 1` and `b n ≥ 4`. -/
theorem log_ge_b_div_four {n : ℕ} (hn : 1 ≤ n) (hb : 4 ≤ b n) :
    (b n : ℝ) / 4 ≤ log n := by
  have h := two_pow_b_sub_two_le hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h' : (2 : ℝ) ^ (b n - 2) ≤ n := by exact_mod_cast h
  have hlog := log_le_log (by positivity) h'
  rw [log_pow, Nat.cast_sub (by omega)] at hlog
  have hl2 : (1 : ℝ) / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  have hb' : (4 : ℝ) ≤ b n := by exact_mod_cast hb
  have hm : ((b n : ℝ) - 2) * (1 / 2) ≤ ((b n : ℝ) - 2) * log 2 :=
    mul_le_mul_of_nonneg_left hl2 (by linarith)
  push_cast at hlog
  linarith

/-- The base of the collision term is at most `1 / n` once `n ≥ 6 d'^12`. -/
theorem collision_base_le {n : ℕ} (hn : 1 ≤ n) (hd : 6 * dMark ^ 12 ≤ n) :
    ((n : ℝ) ^ 2 + 1) * (3 * alpha n ^ 12) ≤ 1 / n := by
  unfold alpha
  have hd' : (6 : ℝ) * (dMark : ℝ) ^ 12 ≤ n := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ dMark := Nat.cast_nonneg _
  generalize (dMark : ℝ) = d at hd' hd0 ⊢
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ hn0]
  have e : ((n : ℝ) ^ 2 + 1) * (3 * (d / n) ^ 12) * n =
      ((n : ℝ) ^ 2 + 1) * (3 * d ^ 12) * n / (n : ℝ) ^ 12 := by
    rw [div_pow]
    ring
  rw [e, div_le_one (by positivity)]
  have hA : ((n : ℝ) ^ 2 + 1) * (3 * d ^ 12) ≤ 2 * (n : ℝ) ^ 2 * (n / 2) :=
    mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
  have h4 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 12 := pow_le_pow_right₀ hn1 (by norm_num)
  have e4 : 2 * (n : ℝ) ^ 2 * (n / 2) * n = (n : ℝ) ^ 4 := by ring
  nlinarith [mul_le_mul_of_nonneg_right hA hn0.le]

/-- **The collisions**: `((n² + 1) 3 α^12)^a ≤ e^(-b^(j+2) / 12)` once `n ≥ 6 d'^12` and
`b n ≥ 4`. -/
theorem collisions_le (j : ℕ) {n : ℕ} (hn : 1 ≤ n) (hd : 6 * dMark ^ 12 ≤ n) (hb : 4 ≤ b n) :
    ((n : ℝ) ^ 2 + 1) ^ (lCol j n / 3 + 1) * (3 * alpha n ^ 12) ^ (lCol j n / 3 + 1) ≤
      exp (-(1 / 12) * (b n : ℝ) ^ (j + 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hα : (0 : ℝ) ≤ alpha n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  set a := lCol j n / 3 + 1 with ha
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) (collision_base_le hn hd) a).trans ?_
  have e : (1 / (n : ℝ)) ^ a = exp (-(a * log n)) := by
    rw [exp_neg, exp_nat_mul, exp_log hn0, one_div_pow, one_div]
  rw [e]
  refine exp_le_exp.2 ?_
  have hla : (lCol j n : ℝ) ≤ 3 * a := by
    have : lCol j n ≤ 3 * a := by omega
    exact_mod_cast this
  have hlog := log_ge_b_div_four hn hb
  have hl : (lCol j n : ℝ) = (b n : ℝ) ^ (j + 1) := by simp [lCol]
  have hB0 : (0 : ℝ) ≤ (b n : ℝ) := Nat.cast_nonneg _
  have e2 : (b n : ℝ) ^ (j + 2) = (b n : ℝ) * (b n : ℝ) ^ (j + 1) := by ring
  rw [e2, ← hl]
  have hl0 : (0 : ℝ) ≤ lCol j n := Nat.cast_nonneg _
  have h1 : (lCol j n : ℝ) / 3 * ((b n : ℝ) / 4) ≤ a * log n :=
    mul_le_mul (by linarith) hlog (by positivity) (Nat.cast_nonneg _)
  nlinarith

/-- `β k² ≥ 12 n` for `n ≥ 32 / η`. -/
theorem mask_exponent_ge {n : ℕ} (hn : 32 * Naming.etaInv ≤ n) :
    12 * (n : ℝ) ≤ beta n * (kMask n : ℝ) ^ 2 := by
  unfold beta kMask aMark
  have hE := Naming.etaInv_pos
  generalize Naming.etaInv = E at hE hn ⊢
  have hM : 0 < 16 * E := by omega
  have hk1 : 1 ≤ n / (16 * E) := (Nat.le_div_iff_mul_le hM).2 (by omega)
  have hdm := Nat.div_add_mod n (16 * E)
  have hmod := Nat.mod_lt n hM
  generalize n / (16 * E) = k at hk1 hdm ⊢
  generalize n % (16 * E) = r at hdm hmod
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hdm' : (16 : ℝ) * E * k + r = n := by exact_mod_cast hdm
  have hmod' : (r : ℝ) < 16 * E := by exact_mod_cast hmod
  have hEk : (E : ℝ) * 1 ≤ E * k := mul_le_mul_of_nonneg_left hk' (by linarith)
  have hnk : (n : ℝ) ≤ 32 * E * k := by nlinarith
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ hn0]
  nlinarith [mul_le_mul hnk hnk hn0.le (by positivity)]

/-- **The mask**: `3^n e^(-β k²) ≤ e^(-b^(j+2))` for `n ≥ 32 / η` with `b^(j+2) ≤ n`. -/
theorem mask_le (j : ℕ) {n : ℕ} (hn : 32 * Naming.etaInv ≤ n)
    (hbn : (b n : ℝ) ^ (j + 2) ≤ n) :
    (3 : ℝ) ^ n * exp (-beta n * (kMask n : ℝ) ^ 2) ≤ exp (-(b n : ℝ) ^ (j + 2)) := by
  have hm := mask_exponent_ge hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (mul_le_mul_of_nonneg_right (three_pow_le_exp n) (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  linarith

/-- `3 e^(-X / 24) ≤ 1` for `X ≥ 48`. -/
theorem three_mul_exp_le_one {X : ℝ} (h : 48 ≤ X) : 3 * exp (-(1 / 24) * X) ≤ 1 := by
  have h3 : (3 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
  have h4 : exp (-(1 / 24) * X) ≤ exp (-2) := exp_le_exp.2 (by linarith)
  have h5 : exp 2 * exp (-2) = 1 := by rw [← exp_add]; simp
  calc 3 * exp (-(1 / 24) * X) ≤ exp 2 * exp (-2) :=
        mul_le_mul h3 h4 (exp_pos _).le (exp_pos _).le
    _ = 1 := h5

end Budget

open Budget

/-- **`model lem::budget` for the transfer**: the errors of the erased marks
(`(n+1)^l 100^(4l) e^(-c₀ L)`, `l = b^(j+1)`, `L = b^(j+3)`), of the collisions
(`((n² + 1) 3 α^12)^(⌊l/3⌋+1)`) and of the mask (`3^n e^(-β k²)`) together are at most
`e^(-b^(j+2) / 24)` for all large `n`. -/
theorem budget (j : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      errRows j c₀ n + (3 : ℝ) ^ n * exp (-beta n * (kMask n : ℝ) ^ 2) ≤
        exp (-c' * (b n : ℝ) ^ (j + 2)) := by
  obtain ⟨N₁, hN₁⟩ := exists_le_mul_b 29 hc₀
  obtain ⟨N₂, hN₂⟩ := exists_b_pow_le (j + 2)
  refine ⟨1 / 24, by norm_num,
    max (max (2 ^ 48) N₁) (max N₂ (max (6 * dMark ^ 12) (32 * Naming.etaInv))), fun n hn => ?_⟩
  have h48 : 2 ^ 48 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnd : 6 * dMark ^ 12 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hnE : 32 * Naming.etaInv ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hb48 : 48 < b n := lt_b_of_two_pow_le h48
  have hone : 1 ≤ n := le_trans Nat.one_le_two_pow h48
  have t1 := marks_le j n (hN₁ n hn1)
  have t2 := collisions_le j hone hnd (le_trans (by norm_num) hb48.le)
  have t3 := mask_le j hnE (hN₂ n hn2)
  set X : ℝ := (b n : ℝ) ^ (j + 2) with hX
  have hX48 : (48 : ℝ) ≤ X := by
    have hb : (48 : ℝ) ≤ b n := by exact_mod_cast hb48.le
    have hb1 : (1 : ℝ) ≤ b n := by linarith
    calc (48 : ℝ) ≤ b n := hb
      _ = (b n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ X := pow_le_pow_right₀ hb1 (by omega)
  have hle : exp (-X) ≤ exp (-(1 / 12) * X) := exp_le_exp.2 (by linarith)
  have hsplit : exp (-(1 / 12) * X) = exp (-(1 / 24) * X) * exp (-(1 / 24) * X) := by
    rw [← exp_add]
    ring_nf
  have hsmall := three_mul_exp_le_one hX48
  have hpos := exp_pos (-(1 / 24) * X)
  unfold errRows
  calc _ ≤ exp (-X) + exp (-(1 / 12) * X) + exp (-X) := add_le_add (add_le_add t1 t2) t3
    _ ≤ 3 * exp (-(1 / 12) * X) := by linarith
    _ = 3 * exp (-(1 / 24) * X) * exp (-(1 / 24) * X) := by rw [hsplit]; ring
    _ ≤ 1 * exp (-(1 / 24) * X) := mul_le_mul_of_nonneg_right hsmall hpos.le
    _ = exp (-(1 / 24) * X) := one_mul _

end Transfer

end GraphLinear
