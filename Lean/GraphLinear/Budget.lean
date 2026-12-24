import GraphLinear.Scales
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Subpolynomial sizes

The last assertion of `model lem::budget` in explicit form. A real sequence `g` is
subpolynomial (`g n = n ^ o(1)`) if for every `ε > 0` eventually `g n ≤ n ^ ε`. Subpolynomial
sequences are closed under sums, products and powers, and are eventually below `n / C`. For
fixed `A j K c`, the canonization bound `f A j u` is subpolynomial uniformly over
`u ≤ 2 ^ (K * ℓ n ^ c)`; in particular `2 ^ (K * ℓ n ^ c)`, `b n` and `L j n` are
subpolynomial.
-/

namespace GraphLinear

open Real Scales Filter

/-- The sequence `g` is subpolynomial: for every `ε > 0`, eventually `g n ≤ n ^ ε`. -/
def Subpoly (g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, g n ≤ (n : ℝ) ^ ε

namespace Subpoly

variable {g g' : ℕ → ℝ}

/-- Constants are subpolynomial. -/
theorem const (C : ℝ) : Subpoly (fun _ => C) := by
  intro ε hε
  have h := ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop C)
  exact eventually_atTop.1 h

/-- A sequence eventually dominated by a subpolynomial one is subpolynomial. -/
theorem mono (h : Subpoly g) (N₁ : ℕ) (hle : ∀ n ≥ N₁, g' n ≤ g n) : Subpoly g' := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨max N N₁, fun n hn =>
    (hle n (le_of_max_le_right hn)).trans (hN n (le_of_max_le_left hn))⟩

theorem rpow_half_mul_rpow_half (n : ℕ) (ε : ℝ) :
    (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp
  · rw [← Real.rpow_add' (Nat.cast_nonneg n) (by simpa using hε), add_halves]

theorem mul (h : Subpoly g) (h' : Subpoly g') (h0 : ∀ n, 0 ≤ g n) :
    Subpoly (fun n => g n * g' n) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨N', hN'⟩ := h' (ε / 2) (half_pos hε)
  refine ⟨max N N', fun n hn => ?_⟩
  rw [← rpow_half_mul_rpow_half]
  calc g n * g' n ≤ g n * (n : ℝ) ^ (ε / 2) :=
        mul_le_mul_of_nonneg_left (hN' n (le_of_max_le_right hn)) (h0 n)
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right (hN n (le_of_max_le_left hn))
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem add (h : Subpoly g) (h' : Subpoly g') : Subpoly (fun n => g n + g' n) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨N', hN'⟩ := h' (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := const 2 (ε / 2) (half_pos hε)
  refine ⟨max (max N N') N₂, fun n hn => ?_⟩
  have h1 := hN n (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have h2 := hN' n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have h3 := hN₂ n (le_of_max_le_right hn)
  rw [← rpow_half_mul_rpow_half]
  nlinarith

theorem pow (h : Subpoly g) (h0 : ∀ n, 0 ≤ g n) (k : ℕ) : Subpoly (fun n => g n ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih =>
    simpa [pow_succ] using ih.mul h (fun n => pow_nonneg (h0 n) k)

/-- A subpolynomial sequence is eventually at most `n / C`, that is `C * g n ≤ n`. -/
theorem mul_le_self (h : Subpoly g) {C : ℝ} (hC : 0 ≤ C) : ∃ N : ℕ, ∀ n ≥ N, C * g n ≤ n := by
  obtain ⟨N, hN⟩ := h (1 / 2) one_half_pos
  obtain ⟨N', hN'⟩ := const C (1 / 2) one_half_pos
  refine ⟨max N N', fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have h2 := hN' n (le_of_max_le_right hn)
  have h3 := rpow_half_mul_rpow_half n 1
  rw [Real.rpow_one] at h3
  calc C * g n ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left h1 hC
    _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = n := h3

end Subpoly

/-- Exponentials beat polynomials: eventually `C * x ^ k ≤ ε * 2 ^ x`. -/
theorem exists_mul_pow_le_two_pow (C : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℕ, ∀ x ≥ X, C * (x : ℝ) ^ k ≤ ε * 2 ^ x := by
  have hpos : 0 < ε / (|C| + 1) := div_pos hε (by positivity)
  obtain ⟨X, hX⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt k one_lt_two).eventually (ge_mem_nhds hpos))
  refine ⟨X, fun x hx => ?_⟩
  have h := hX x hx
  have h2 : (0 : ℝ) < 2 ^ x := by positivity
  rw [div_le_iff₀ h2, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  have hxk : (0 : ℝ) ≤ (x : ℝ) ^ k := by positivity
  nlinarith [le_abs_self C, abs_nonneg C]

/-- `model lem::budget`: for fixed `A j K c`, the canonization bound at `2 ^ (K * ℓ n ^ c)` is
subpolynomial. -/
theorem subpoly_f (A j K c : ℕ) : Subpoly (fun n => (f A j (2 ^ (K * ℓ n ^ c)) : ℝ)) := by
  intro ε hε
  obtain ⟨X, hX⟩ := exists_mul_pow_le_two_pow ((A : ℝ) * ((K : ℝ) + 2) ^ j) (c * j)
    (show 0 < ε / 4 by positivity)
  refine ⟨max (2 ^ 2 ^ max X 3) 1, fun n hn => ?_⟩
  have hl : max X 3 < ℓ n := lt_ℓ_of_le (le_of_max_le_left hn)
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  set l := ℓ n with hl_def
  have hl1 : 1 ≤ l ^ c := Nat.one_le_pow _ _ (by omega)
  -- the bit length of `u₀ = 2 ^ (K * l ^ c)`
  have hu : b (2 ^ (K * l ^ c)) ≤ (K + 2) * l ^ c := by
    have h1 : 2 ^ (K * l ^ c) + 2 ≤ 2 ^ (K * l ^ c + 2) := by
      have := Nat.one_le_two_pow (n := K * l ^ c)
      rw [pow_add]; omega
    exact (Nat.clog_le_of_le_pow h1).trans (by nlinarith)
  have hf : f A j (2 ^ (K * l ^ c)) ≤ 2 ^ (A * (K + 2) ^ j * l ^ (c * j)) := by
    refine Nat.pow_le_pow_right two_pos ?_
    calc A * b (2 ^ (K * l ^ c)) ^ j ≤ A * ((K + 2) * l ^ c) ^ j :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu j)
      _ = A * (K + 2) ^ j * l ^ (c * j) := by rw [mul_pow, ← pow_mul]; ring
  -- the comparison of exponents
  have hb2 := two_le_b hn1
  have hlb : 2 ^ (l - 1) ≤ b n := two_pow_ℓ_sub_one_le_b hn1
  have h2l : (2 : ℝ) ^ l ≤ 2 * b n := by
    have : 2 ^ l = 2 * 2 ^ (l - 1) := by
      rw [← pow_succ', show l - 1 + 1 = l by omega]
    exact_mod_cast (show 2 ^ l ≤ 2 * b n by omega)
  have h8 : (8 : ℝ) ≤ 2 ^ l := by
    have : 2 ^ 3 ≤ 2 ^ l := Nat.pow_le_pow_right two_pos (by omega)
    exact_mod_cast (show 8 ≤ 2 ^ l by simpa using this)
  have hXl := hX l (by omega)
  have hexp : ((A * (K + 2) ^ j * l ^ (c * j) : ℕ) : ℝ) ≤ ((b n - 2 : ℕ) : ℝ) * ε := by
    push_cast
    rw [Nat.cast_sub hb2]
    push_cast
    nlinarith
  -- `2 ^ (b n - 2) ≤ n`
  have hbn : (2 : ℝ) ^ ((b n - 2 : ℕ) : ℝ) ≤ n := by
    rw [Real.rpow_natCast]
    exact_mod_cast two_pow_b_sub_two_le hn1
  calc (f A j (2 ^ (K * l ^ c)) : ℝ) ≤ ((2 ^ (A * (K + 2) ^ j * l ^ (c * j)) : ℕ) : ℝ) := by
        exact_mod_cast hf
    _ = (2 : ℝ) ^ ((A * (K + 2) ^ j * l ^ (c * j) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ (2 : ℝ) ^ (((b n - 2 : ℕ) : ℝ) * ε) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    _ = ((2 : ℝ) ^ ((b n - 2 : ℕ) : ℝ)) ^ ε := Real.rpow_mul (by norm_num) _ _
    _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hbn hε.le

/-- `model lem::budget`, uniform form: for fixed `A j K c` and `ε > 0`, eventually
`f A j u ≤ n ^ ε` for all `u ≤ 2 ^ (K * ℓ n ^ c)`. -/
theorem exists_f_le_rpow (A j K c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ u ≤ 2 ^ (K * ℓ n ^ c), (f A j u : ℝ) ≤ (n : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := subpoly_f A j K c ε hε
  refine ⟨N, fun n hn u hu => le_trans ?_ (hN n hn)⟩
  show (f A j u : ℝ) ≤ (f A j (2 ^ (K * ℓ n ^ c)) : ℝ)
  exact_mod_cast f_mono A j hu

/-- `model lem::budget` with the size bound written as `u ≤ exp (K * ℓ n ^ c)`: for fixed
`A j c`, real `K` and `ε > 0`, eventually `f A j u ≤ n ^ ε` for all such `u`. -/
theorem exists_f_le_rpow_of_le_exp (A j c : ℕ) {K ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ u : ℕ, (u : ℝ) ≤ exp (K * (ℓ n : ℝ) ^ c) →
      (f A j u : ℝ) ≤ (n : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := exists_f_le_rpow A j ⌈2 * K⌉₊ c hε
  refine ⟨N, fun n hn u hu => hN n hn u ?_⟩
  have hK' : 2 * K ≤ (⌈2 * K⌉₊ : ℝ) := Nat.le_ceil _
  have hlog : (1 : ℝ) / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  have hl : (0 : ℝ) ≤ (ℓ n : ℝ) ^ c := by positivity
  have h2 : exp (K * (ℓ n : ℝ) ^ c) ≤ ((2 ^ (⌈2 * K⌉₊ * ℓ n ^ c) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← exp_log (show (0 : ℝ) < 2 by norm_num), ← exp_nat_mul,
      exp_log (show (0 : ℝ) < 2 by norm_num), exp_le_exp]
    push_cast
    have : K ≤ (⌈2 * K⌉₊ : ℝ) * log 2 := by nlinarith
    nlinarith
  exact_mod_cast hu.trans h2

theorem subpoly_two_pow_ℓ (K c : ℕ) : Subpoly (fun n => ((2 ^ (K * ℓ n ^ c) : ℕ) : ℝ)) :=
  (subpoly_f 1 1 K c).mono 0 fun n _ => by
    have := add_two_pow_le_f 1 (2 ^ (K * ℓ n ^ c)) le_rfl
    exact_mod_cast (show 2 ^ (K * ℓ n ^ c) ≤ f 1 1 (2 ^ (K * ℓ n ^ c)) by
      simpa using (Nat.le_add_right _ 2).trans this)

theorem subpoly_b : Subpoly (fun n => (b n : ℝ)) :=
  (subpoly_two_pow_ℓ 1 1).mono 0 fun n _ => by
    exact_mod_cast (show b n ≤ 2 ^ (1 * ℓ n ^ 1) by simpa using b_le_two_pow_ℓ n)

theorem subpoly_L (j : ℕ) : Subpoly (fun n => (L j n : ℝ)) :=
  (subpoly_two_pow_ℓ (j + 3) 1).mono 0 fun n _ => by
    exact_mod_cast (show L j n ≤ 2 ^ ((j + 3) * ℓ n ^ 1) by simpa using L_le_two_pow_ℓ j n)

/-- The canonization bound at the estimate scale, `f A i (L j n)`, is subpolynomial. -/
theorem subpoly_f_L (A i j : ℕ) : Subpoly (fun n => (f A i (L j n) : ℝ)) :=
  (subpoly_f A i (j + 3) 1).mono 0 fun n _ => by
    exact_mod_cast f_mono A i (show L j n ≤ 2 ^ ((j + 3) * ℓ n ^ 1) by
      simpa using L_le_two_pow_ℓ j n)

end GraphLinear
