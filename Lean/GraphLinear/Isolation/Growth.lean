import GraphLinear.Disparity.Weights
import GraphLinear.Isolation.Parts

/-!
# Isolation: growth estimates

The estimates of `isolation lem::third` and `lem::fourth` that compare the scales `b`, `ℓ`, `L`
and the weights `f_a`: bounded differences at excess `n` (`exp_diff_le`), a union bound against
a geometric tail (`pow_tail_le`), the radius `R = 2^⌊ℓ/2⌋` of the charges of `lem::fourth`
(`radius`, of the order `√(log n)`) and the series and comparisons of step F5
(`fourth_growth_series`, `fourth_growth_big`, `fourth_growth_small`).
-/

namespace GraphLinear

open Finset

namespace Isolation

open Scales

variable {n : ℕ}

/-- The bounded differences at excess `n`: if `L h² ≤ n`, then
`exp (-2 n² / (n h²)) ≤ exp (-L/2) / 2`. -/
theorem exp_diff_le {n Lr h : ℝ} (hh : 0 < h) (hn : 0 < n) (hL : 1 ≤ Lr)
    (hle : Lr * h ^ 2 ≤ n) :
    Real.exp (-2 * n ^ 2 / (n * h ^ 2)) ≤ 1 / 2 * Real.exp (-(1 / 2) * Lr) := by
  have e : -2 * n ^ 2 / (n * h ^ 2) = -(2 * (n / h ^ 2)) := by
    field_simp
  have h1 : Lr ≤ n / h ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact hle
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have := Real.add_one_le_exp (1 : ℝ)
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num
    linarith
  calc Real.exp (-2 * n ^ 2 / (n * h ^ 2)) ≤ Real.exp (-(1 / 2) * Lr + -1) := by
        rw [e]
        exact Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-(1 / 2) * Lr) * Real.exp (-1) := Real.exp_add _ _
    _ ≤ Real.exp (-(1 / 2) * Lr) * (1 / 2) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = 1 / 2 * Real.exp (-(1 / 2) * Lr) := mul_comm _ _

/-- The union bound over `n ≤ 2^L` points against a geometric tail. -/
theorem pow_tail_le {n Lc : ℕ} (hn : n ≤ 2 ^ Lc) {x y : ℝ} (hx0 : 0 ≤ x) (hx : 2 * x ≤ 1 / 2)
    (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    (n : ℝ) * (x ^ Lc * y) ≤ 1 / 2 * Real.exp (-(1 / 2) * Lc) := by
  have h1 : (n : ℝ) ≤ 2 ^ Lc := by exact_mod_cast hn
  have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    have := Real.add_one_le_exp (-(1 / 2) : ℝ)
    linarith
  have h3 : (2 * x) ^ Lc ≤ Real.exp (-(1 / 2) * Lc) := by
    have e : Real.exp (-(1 / 2) * Lc) = Real.exp (-(1 / 2)) ^ Lc := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (hx.trans h2) _
  have h4 : (0 : ℝ) ≤ x ^ Lc := by positivity
  calc (n : ℝ) * (x ^ Lc * y) ≤ 2 ^ Lc * (x ^ Lc * y) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2 * x) ^ Lc * y := by rw [mul_pow]; ring
    _ ≤ Real.exp (-(1 / 2) * Lc) * (1 / 2) :=
        mul_le_mul h3 hy hy0 (Real.exp_pos _).le
    _ = 1 / 2 * Real.exp (-(1 / 2) * Lc) := mul_comm _ _

/-- `n ≤ 2^L`. -/
theorem le_two_pow_L (j n : ℕ) : n ≤ 2 ^ L j n := by
  have h1 := add_two_le_two_pow_b n
  have h2 : b n ≤ L j n := by
    unfold L
    exact Nat.le_self_pow (by omega) _
  have h3 : 2 ^ b n ≤ 2 ^ L j n := Nat.pow_le_pow_right two_pos h2
  omega


/-! ### The growth estimates of `lem::fourth` -/

/-- The radius `R` of the charges: `R = 2^⌊ℓ/2⌋`, of the order `√(log n)` (the paper takes
`R = ⌈√(ln (n + 2))⌉`; any `R` between a power of `log n` below one and a power above zero
serves). -/
def radius (n : ℕ) : ℕ := 2 ^ (ℓ n / 2)

theorem radius_le (j : ℕ) {n : ℕ} (hn : 1 ≤ n) : 3 * radius n + 2 ≤ 60 * L j n := by
  have h1 : radius n ≤ b n := by
    refine le_trans ?_ (two_pow_ℓ_sub_one_le_b hn)
    unfold radius
    exact Nat.pow_le_pow_right two_pos (by have := two_le_ℓ n; omega)
  have h2 : b n ≤ L j n := by
    unfold L
    exact Nat.le_self_pow (by omega) _
  have := one_le_L j n
  omega

/-- `f_A(u)^k = f_{kA}(u)`. -/
theorem f_pow (A j u k : ℕ) : f A j u ^ k = f (k * A) j u := by
  unfold f
  rw [← pow_mul]
  congr 1
  ring

/-- The series of `lem::fourth`, step F4: `∑_t (3t + 2) f_a(3t + 2) (2/3)^t < ∞`. -/
theorem fourth_growth_series (a j : ℕ) (hj : 1 ≤ j) :
    ∃ K₁ : ℝ, ∀ m, ∑ t ∈ range m,
      (((3 * t + 2) * f a j (3 * t + 2) : ℕ) : ℝ) * (2 / 3 : ℝ) ^ t ≤ K₁ := by
  obtain ⟨K₀, hK₀⟩ := Disparity.Weights.exists_f_le_two_pow (6 * (a + 1)) j
  have hK1 : (1 : ℝ) ≤ ((max K₀ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right K₀ 1
  refine ⟨80 * ((max K₀ 1 : ℕ) : ℝ), fun m => ?_⟩
  have hterm : ∀ t, (((3 * t + 2) * f a j (3 * t + 2) : ℕ) : ℝ) * (2 / 3 : ℝ) ^ t ≤
      4 * ((max K₀ 1 : ℕ) : ℝ) * (19 / 20 : ℝ) ^ t := by
    intro t
    have h1 : (3 * t + 2) * f a j (3 * t + 2) ≤ f (a + 1) j (3 * t + 2) := mul_f_le a hj _
    have h2 : f (a + 1) j (3 * t + 2) ^ 6 ≤ max K₀ 1 * 2 ^ (3 * t + 2) := by
      rw [f_pow]
      exact (hK₀ _).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    have h2' : (f (a + 1) j (3 * t + 2) : ℝ) ^ 6 ≤ ((max K₀ 1 : ℕ) : ℝ) * 2 ^ (3 * t + 2) := by
      exact_mod_cast h2
    have hu0 : (0 : ℝ) ≤ (f (a + 1) j (3 * t + 2) : ℝ) * (2 / 3 : ℝ) ^ t := by positivity
    have hv0 : (0 : ℝ) ≤ 4 * ((max K₀ 1 : ℕ) : ℝ) * (19 / 20 : ℝ) ^ t := by positivity
    have e1 : (2 : ℝ) ^ (3 * t + 2) * ((2 / 3 : ℝ) ^ 6) ^ t = 4 * (512 / 729 : ℝ) ^ t := by
      rw [pow_add, pow_mul, mul_right_comm, ← mul_pow]
      norm_num
      ring
    have h3 : ((f (a + 1) j (3 * t + 2) : ℝ) * (2 / 3 : ℝ) ^ t) ^ 6 ≤
        (4 * ((max K₀ 1 : ℕ) : ℝ) * (19 / 20 : ℝ) ^ t) ^ 6 := by
      calc ((f (a + 1) j (3 * t + 2) : ℝ) * (2 / 3 : ℝ) ^ t) ^ 6
          = (f (a + 1) j (3 * t + 2) : ℝ) ^ 6 * ((2 / 3 : ℝ) ^ 6) ^ t := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm t 6]
        _ ≤ ((max K₀ 1 : ℕ) : ℝ) * 2 ^ (3 * t + 2) * ((2 / 3 : ℝ) ^ 6) ^ t :=
            mul_le_mul_of_nonneg_right h2' (by positivity)
        _ = 4 * ((max K₀ 1 : ℕ) : ℝ) * (512 / 729 : ℝ) ^ t := by
            rw [mul_assoc, e1]
            ring
        _ ≤ 4 * ((max K₀ 1 : ℕ) : ℝ) * ((19 / 20 : ℝ) ^ 6) ^ t :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) t)
              (by positivity)
        _ ≤ (4 * ((max K₀ 1 : ℕ) : ℝ)) ^ 6 * ((19 / 20 : ℝ) ^ 6) ^ t :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by norm_num))
              (by positivity)
        _ = (4 * ((max K₀ 1 : ℕ) : ℝ) * (19 / 20 : ℝ) ^ t) ^ 6 := by
            rw [mul_pow (4 * ((max K₀ 1 : ℕ) : ℝ)) ((19 / 20 : ℝ) ^ t) 6]
            congr 1
            rw [← pow_mul, ← pow_mul, mul_comm]
    have h4 := (pow_le_pow_iff_left₀ hu0 hv0 (by norm_num : (6 : ℕ) ≠ 0)).1 h3
    refine le_trans ?_ h4
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)
  refine (sum_le_sum fun t _ => hterm t).trans ?_
  rw [← mul_sum]
  have hgeo : ∑ t ∈ range m, (19 / 20 : ℝ) ^ t ≤ 20 := by
    rw [geom_sum_eq (by norm_num : (19 / 20 : ℝ) ≠ 1), div_le_iff_of_neg (by norm_num)]
    have : (0 : ℝ) ≤ (19 / 20) ^ m := by positivity
    linarith
  calc 4 * ((max K₀ 1 : ℕ) : ℝ) * ∑ t ∈ range m, (19 / 20 : ℝ) ^ t
      ≤ 4 * ((max K₀ 1 : ℕ) : ℝ) * 20 := mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = 80 * ((max K₀ 1 : ℕ) : ℝ) := by ring

/-- `b (60 L) ≤ (j + 6) ℓ`. -/
theorem b_sixty_L_le (j n : ℕ) : b (60 * L j n) ≤ (j + 6) * ℓ n := by
  unfold b
  refine Nat.clog_le_of_le_pow ?_
  have h1 := L_le_two_pow_ℓ j n
  have h2 := one_le_L j n
  have h3 := two_le_ℓ n
  calc 60 * L j n + 2 ≤ 2 ^ 6 * 2 ^ ((j + 3) * ℓ n) := by
        have : 60 * L j n + 2 ≤ 64 * L j n := by omega
        exact this.trans (Nat.mul_le_mul_left _ h1)
    _ = 2 ^ (6 + (j + 3) * ℓ n) := by rw [pow_add]
    _ ≤ 2 ^ ((j + 6) * ℓ n) := Nat.pow_le_pow_right two_pos (by nlinarith)

/-- The cap cost `60 L f_a(60 L)` is at most `2^(C ℓ^j)` with `C = (a + 1) (j + 6)^j`. -/
theorem cap_le (a : ℕ) {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    60 * L j n * f a j (60 * L j n) ≤ 2 ^ ((a + 1) * (j + 6) ^ j * ℓ n ^ j) := by
  refine (mul_f_le a hj _).trans ?_
  unfold f
  refine Nat.pow_le_pow_right two_pos ?_
  calc (a + 1) * b (60 * L j n) ^ j ≤ (a + 1) * ((j + 6) * ℓ n) ^ j :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (b_sixty_L_le j n) j)
    _ = (a + 1) * (j + 6) ^ j * ℓ n ^ j := by rw [mul_pow]; ring

/-- `lem::fourth`, step F5 (large cells): `s f_a(s) ≤ f_{a'}(u)` for `s = 60 L` and every
`u > R/2`, for a fixed `a'` ("`log (s + 2) / log (R/2 + 2)` stays bounded"). -/
theorem fourth_growth_big (a j : ℕ) (hj : 1 ≤ j) :
    ∃ a' N₀ : ℕ, ∀ n ≥ N₀, ∀ u, radius n < 2 * u →
      60 * L j n * f a j (60 * L j n) ≤ u * f a' j u := by
  refine ⟨(a + 1) * (4 * (j + 6)) ^ j, 0, fun n _ u hu => ?_⟩
  have hℓ := two_le_ℓ n
  have hu1 : 1 ≤ u := by
    have : 0 < radius n := Nat.pow_pos two_pos
    omega
  -- `b u ≥ ℓ/2`
  have hbu : ℓ n / 2 ≤ b u := by
    have h1 : 2 ^ (ℓ n / 2 - 1) ≤ u := by
      have e : 2 ^ (ℓ n / 2) = 2 * 2 ^ (ℓ n / 2 - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      unfold radius at hu
      omega
    have := lt_b_of_two_pow_le h1
    omega
  have hb : b (60 * L j n) ≤ 4 * (j + 6) * b u := by
    refine (b_sixty_L_le j n).trans ?_
    have : ℓ n ≤ 4 * (ℓ n / 2) := by omega
    calc (j + 6) * ℓ n ≤ (j + 6) * (4 * b u) :=
          Nat.mul_le_mul_left _ (this.trans (Nat.mul_le_mul_left _ hbu))
      _ = 4 * (j + 6) * b u := by ring
  refine (mul_f_le a hj _).trans (le_trans ?_ (Nat.le_mul_of_pos_left _ hu1))
  unfold f
  refine Nat.pow_le_pow_right two_pos ?_
  calc (a + 1) * b (60 * L j n) ^ j ≤ (a + 1) * (4 * (j + 6) * b u) ^ j :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb j)
    _ = (a + 1) * (4 * (j + 6)) ^ j * b u ^ j := by rw [mul_pow]; ring

/-- `lem::fourth`, step F5 (small cells): `s f_a(s) (2/3)^R ≤ 1` for large `n` ("the expected
extra charge for small cells is `o(n)`"). -/
theorem fourth_growth_small (a j : ℕ) (hj : 1 ≤ j) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ((60 * L j n * f a j (60 * L j n) : ℕ) : ℝ) * (2 / 3 : ℝ) ^ radius n ≤ 1 := by
  obtain ⟨X, hX⟩ := exists_mul_pow_le_two_pow (((a + 1) * (j + 6) ^ j * 3 ^ j : ℕ) : ℝ) j
    (ε := 1 / 2) (by norm_num)
  refine ⟨2 ^ 2 ^ (2 * X + 2), fun n hn => ?_⟩
  have hℓ : 2 * X + 2 < ℓ n := lt_ℓ_of_le hn
  set m := ℓ n / 2 with hm
  have hmX : X ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hℓm : ℓ n ≤ 3 * m := by omega
  -- the exponent of the cap cost is at most `R/2 = 2^(m-1)`
  have hE : (a + 1) * (j + 6) ^ j * ℓ n ^ j ≤ 2 ^ (m - 1) := by
    have h1 := hX m hmX
    have e : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h2 : (((a + 1) * (j + 6) ^ j * 3 ^ j * m ^ j : ℕ) : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by
      push_cast at h1 ⊢
      linarith
    have h3 : (a + 1) * (j + 6) ^ j * 3 ^ j * m ^ j ≤ 2 ^ (m - 1) := by exact_mod_cast h2
    refine le_trans ?_ h3
    calc (a + 1) * (j + 6) ^ j * ℓ n ^ j ≤ (a + 1) * (j + 6) ^ j * (3 * m) ^ j :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓm j)
      _ = (a + 1) * (j + 6) ^ j * 3 ^ j * m ^ j := by rw [mul_pow]; ring
  have hR : radius n = 2 * 2 ^ (m - 1) := by
    unfold radius
    rw [← hm, ← pow_succ']
    congr 1
    omega
  have hcap : ((60 * L j n * f a j (60 * L j n) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 ^ (m - 1)) := by
    have := (cap_le a hj n).trans (Nat.pow_le_pow_right two_pos hE)
    exact_mod_cast this
  have hpow : (2 / 3 : ℝ) ^ radius n ≤ (1 / 2 : ℝ) ^ (2 ^ (m - 1)) := by
    rw [hR, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc ((60 * L j n * f a j (60 * L j n) : ℕ) : ℝ) * (2 / 3 : ℝ) ^ radius n
      ≤ (2 : ℝ) ^ (2 ^ (m - 1)) * (1 / 2 : ℝ) ^ (2 ^ (m - 1)) :=
        mul_le_mul hcap hpow (by positivity) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- `1 + 8 L ≤ 2^((j + 5) ℓ)`. -/
theorem one_add_eight_L_le (j n : ℕ) : 1 + 8 * L j n ≤ 2 ^ ((j + 5) * ℓ n) := by
  have h1 := L_le_two_pow_ℓ j n
  have h2 := one_le_L j n
  have h3 := two_le_ℓ n
  calc 1 + 8 * L j n ≤ 2 ^ 4 * 2 ^ ((j + 3) * ℓ n) := by
        have : 1 + 8 * L j n ≤ 16 * L j n := by omega
        exact this.trans (Nat.mul_le_mul_left _ h1)
    _ = 2 ^ (4 + (j + 3) * ℓ n) := by rw [pow_add]
    _ ≤ 2 ^ ((j + 5) * ℓ n) := Nat.pow_le_pow_right two_pos (by nlinarith)

end Isolation

end GraphLinear
