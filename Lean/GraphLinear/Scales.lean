import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log

/-!
# Scales

The parameters of `model def::scales`: the bit length `b n = ⌈log₂ (n + 2)⌉`, the scale
`ℓ n = max 2 ⌈log₂ (b n)⌉`, the estimate scale `L j n = b n ^ (j + 3)`, the constants
`δ = 10⁻¹⁰`, `γ = δ / 4`, `D = 10¹⁵`, and the natural-number form
`f A j u = 2 ^ (A * b u ^ j)` of the canonization bound `exp (A log^j (u + 2))` of
`model lem::relations`. Logarithms `log₂` are to base two.
-/

namespace GraphLinear.Scales

open Filter

/-- The bit length `b n = ⌈log₂ (n + 2)⌉`. -/
def b (n : ℕ) : ℕ := Nat.clog 2 (n + 2)

/-- The scale `ℓ n = max 2 ⌈log₂ (b n)⌉`. -/
def ℓ (n : ℕ) : ℕ := max 2 (Nat.clog 2 (b n))

/-- The estimate scale `L j n = b n ^ (j + 3)` for the exponent `j` of the canonization
bound. -/
def L (j n : ℕ) : ℕ := b n ^ (j + 3)

/-- The constant `δ = 10⁻¹⁰`. -/
noncomputable def δ : ℝ := 1 / 10 ^ 10

/-- The constant `γ = δ / 4`. -/
noncomputable def γ : ℝ := δ / 4

/-- The constant `D = 10¹⁵`. -/
noncomputable def D : ℝ := 10 ^ 15

/-- The canonization bound `f A j u = 2 ^ (A * ⌈log₂ (u + 2)⌉ ^ j)`, the natural-number form
of `exp (A log^j (u + 2))`; the two agree up to a change of the constant `A`
(`rpow_le_f` and `f_le_rpow`). -/
def f (A j u : ℕ) : ℕ := 2 ^ (A * b u ^ j)

/-! ### The bit length `b` -/

theorem one_le_b (n : ℕ) : 1 ≤ b n :=
  Nat.clog_pos one_lt_two (by omega)

theorem two_le_b {n : ℕ} (hn : 1 ≤ n) : 2 ≤ b n :=
  (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)

theorem b_mono : Monotone b := fun _ _ h => Nat.clog_mono_right 2 (by omega)

theorem add_two_le_two_pow_b (n : ℕ) : n + 2 ≤ 2 ^ b n :=
  Nat.le_pow_clog one_lt_two _

theorem two_pow_b_sub_one_lt (n : ℕ) : 2 ^ (b n - 1) < n + 2 := by
  have := Nat.pow_pred_clog_lt_self 2 (x := n + 2) (by omega)
  simpa [b, Nat.pred_eq_sub_one] using this

theorem two_pow_b_lt (n : ℕ) : 2 ^ b n < 2 * (n + 2) := by
  have h := two_pow_b_sub_one_lt n
  have h1 := one_le_b n
  calc 2 ^ b n = 2 * 2 ^ (b n - 1) := by
        rw [← pow_succ', show b n - 1 + 1 = b n by omega]
    _ < 2 * (n + 2) := by omega

/-- For `n ≥ 1`, `2 ^ (b n - 2) ≤ n`, that is `b n ≤ log₂ n + 2`. -/
theorem two_pow_b_sub_two_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ (b n - 2) ≤ n := by
  have h := two_pow_b_sub_one_lt n
  have h2 := two_le_b hn
  have : 2 ^ (b n - 1) = 2 * 2 ^ (b n - 2) := by
    rw [← pow_succ', show b n - 2 + 1 = b n - 1 by omega]
  omega

/-- `B < b n` as soon as `2 ^ B ≤ n`. -/
theorem lt_b_of_two_pow_le {B n : ℕ} (h : 2 ^ B ≤ n) : B < b n :=
  (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)

theorem tendsto_b : Tendsto b atTop atTop :=
  tendsto_atTop_atTop.2 fun B => ⟨2 ^ B, fun _ hn => (lt_b_of_two_pow_le hn).le⟩

theorem logb_add_two_le_b (n : ℕ) : Real.logb 2 (n + 2) ≤ b n := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity), Real.rpow_natCast]
  exact_mod_cast add_two_le_two_pow_b n

/-- `log₂ n ≤ b n` (with `log₂ 0 = 0`). -/
theorem logb_le_b (n : ℕ) : Real.logb 2 n ≤ b n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hn) (by linarith)).trans
      (logb_add_two_le_b n)

theorem b_lt_logb_add_one (n : ℕ) : (b n : ℝ) < Real.logb 2 (n + 2) + 1 := by
  have h1 := one_le_b n
  have h : ((b n - 1 : ℕ) : ℝ) < Real.logb 2 (n + 2) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two (by positivity), Real.rpow_natCast]
    exact_mod_cast two_pow_b_sub_one_lt n
  rw [Nat.cast_sub h1, Nat.cast_one] at h
  linarith

theorem one_le_logb_add_two (n : ℕ) : 1 ≤ Real.logb 2 (n + 2) := by
  rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- `b n ≤ 2 log₂ (n + 2)`. -/
theorem b_le_two_mul_logb (n : ℕ) : (b n : ℝ) ≤ 2 * Real.logb 2 (n + 2) := by
  linarith [b_lt_logb_add_one n, one_le_logb_add_two n]

/-! ### The scale `ℓ` and the estimate scale `L` -/

theorem two_le_ℓ (n : ℕ) : 2 ≤ ℓ n := le_max_left _ _

theorem ℓ_mono : Monotone ℓ := fun _ _ h =>
  max_le_max le_rfl (Nat.clog_mono_right 2 (b_mono h))

theorem b_le_two_pow_ℓ (n : ℕ) : b n ≤ 2 ^ ℓ n :=
  (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))

/-- For `n ≥ 1`, `2 ^ (ℓ n - 1) ≤ b n`. -/
theorem two_pow_ℓ_sub_one_le_b {n : ℕ} (hn : 1 ≤ n) : 2 ^ (ℓ n - 1) ≤ b n := by
  have h2 := two_le_b hn
  rcases le_total (Nat.clog 2 (b n)) 2 with h | h
  · rw [ℓ, max_eq_left h]
    simp [h2]
  · rw [ℓ, max_eq_right h]
    have := Nat.pow_pred_clog_lt_self 2 (x := b n) (by omega)
    rw [Nat.pred_eq_sub_one] at this
    exact this.le

/-- `B < ℓ n` as soon as `2 ^ 2 ^ B ≤ n`. -/
theorem lt_ℓ_of_le {B n : ℕ} (h : 2 ^ 2 ^ B ≤ n) : B < ℓ n :=
  lt_max_of_lt_right ((Nat.lt_clog_iff_pow_lt one_lt_two).2 (lt_b_of_two_pow_le h))

theorem tendsto_ℓ : Tendsto ℓ atTop atTop :=
  tendsto_atTop_atTop.2 fun B => ⟨2 ^ 2 ^ B, fun _ hn => (lt_ℓ_of_le hn).le⟩

theorem b_pow_le_two_pow_ℓ (k n : ℕ) : b n ^ k ≤ 2 ^ (k * ℓ n) := by
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (b_le_two_pow_ℓ n) k

theorem one_le_L (j n : ℕ) : 1 ≤ L j n := Nat.one_le_pow _ _ (one_le_b n)

theorem L_mono (j : ℕ) : Monotone (L j) := fun _ _ h => Nat.pow_le_pow_left (b_mono h) _

theorem L_le_two_pow_ℓ (j n : ℕ) : L j n ≤ 2 ^ ((j + 3) * ℓ n) := b_pow_le_two_pow_ℓ _ n

/-! ### The constants -/

theorem δ_pos : 0 < δ := by norm_num [δ]

theorem δ_lt_one : δ < 1 := by norm_num [δ]

theorem γ_pos : 0 < γ := by norm_num [γ, δ]

theorem D_pos : 0 < D := by norm_num [D]

theorem γ_mul_D : (10 : ℝ) ^ 4 ≤ γ * D := by norm_num [γ, δ, D]

/-! ### The canonization bound `f` -/

theorem f_pos (A j u : ℕ) : 0 < f A j u := Nat.two_pow_pos _

theorem one_le_f (A j u : ℕ) : 1 ≤ f A j u := f_pos A j u

theorem f_mono (A j : ℕ) : Monotone (f A j) := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (b_mono h) _))

theorem f_mono_A {A A' : ℕ} (j u : ℕ) (h : A ≤ A') : f A j u ≤ f A' j u :=
  Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ h)

theorem f_mono_j (A : ℕ) {j j' : ℕ} (u : ℕ) (h : j ≤ j') : f A j u ≤ f A j' u :=
  Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (one_le_b u) h))

theorem f_mul_f (A A' j u : ℕ) : f A j u * f A' j u = f (A + A') j u := by
  simp only [f, ← pow_add, add_mul]

theorem f_le_of_le {A j u n : ℕ} (h : u ≤ n) : f A j u ≤ 2 ^ (A * b n ^ j) := f_mono A j h

/-- For `j ≥ 1`, `(u + 2) ^ A ≤ f A j u`. -/
theorem add_two_pow_le_f (A : ℕ) {j : ℕ} (u : ℕ) (hj : 1 ≤ j) : (u + 2) ^ A ≤ f A j u := by
  calc (u + 2) ^ A ≤ (2 ^ b u) ^ A := Nat.pow_le_pow_left (add_two_le_two_pow_b u) A
    _ = 2 ^ (A * b u) := by rw [← pow_mul, mul_comm]
    _ ≤ f A j u := by
        refine Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ ?_)
        simpa using Nat.pow_le_pow_right (one_le_b u) hj

/-- For `j ≥ 1`, polynomial factors are absorbed: `(u + 2) ^ k * f A j u ≤ f (A + k) j u`. -/
theorem add_two_pow_mul_f_le (A k : ℕ) {j : ℕ} (u : ℕ) (hj : 1 ≤ j) :
    (u + 2) ^ k * f A j u ≤ f (A + k) j u := by
  rw [← f_mul_f, mul_comm]
  exact Nat.mul_le_mul_left _ (add_two_pow_le_f k u hj)

theorem f_eq_rpow (A j u : ℕ) : (f A j u : ℝ) = (2 : ℝ) ^ ((A * b u ^ j : ℕ) : ℝ) := by
  rw [Real.rpow_natCast, f, Nat.cast_pow, Nat.cast_ofNat]

/-- The lower comparison with the real form: `2 ^ (A log₂^j (u + 2)) ≤ f A j u`. -/
theorem rpow_le_f (A j u : ℕ) :
    (2 : ℝ) ^ (A * Real.logb 2 (u + 2) ^ j) ≤ f A j u := by
  have h0 : 0 ≤ Real.logb 2 (u + 2) := by linarith [one_le_logb_add_two u]
  rw [f_eq_rpow]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  push_cast
  gcongr
  exact logb_add_two_le_b u

/-- The upper comparison with the real form: `f A j u ≤ 2 ^ (A 2^j log₂^j (u + 2))`. -/
theorem f_le_rpow (A j u : ℕ) :
    (f A j u : ℝ) ≤ (2 : ℝ) ^ (A * 2 ^ j * Real.logb 2 (u + 2) ^ j) := by
  rw [f_eq_rpow]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  push_cast
  rw [mul_assoc, ← mul_pow]
  gcongr
  exact b_le_two_mul_logb u

end GraphLinear.Scales
