import GraphLinear.Scales
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Negligible bounds

A family of real numbers `q n p`, indexed by the order `n` and by a parameter `p` that ranges
over a set `R n` (which may depend on `n`), is negligible for the exponent `j`
(`model def::scales`) if there are `c > 0` and `N₀` with
`q n p ≤ exp (-c * b n ^ (j + 2))` for all `n ≥ N₀` and all `p` with `R n p`. In use, `q n p` is
the probability of an event under `G(n, p)`; nothing here depends on a probability space.

The file proves the closure properties and the explicit forms of `model lem::budget`: finitely
many and polynomially many uniformly negligible bounds may be added, a negligible bound times
`exp (K * b n ^ j)` is still negligible and in particular eventually below any `ε > 0`, and
`exp (-c * n)` is negligible.
-/

namespace GraphLinear

open Real Scales Filter

/-- The family `q` is negligible on the parameter range `R` for the exponent `j`: there are
`c > 0` and `N₀` with `q n p ≤ exp (-c * b n ^ (j + 2))` for all `n ≥ N₀` and all `p` in
`R n`. -/
def Negligible {P : Type*} (j : ℕ) (R : ℕ → P → Prop) (q : ℕ → P → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p, R n p → q n p ≤ exp (-c * (b n : ℝ) ^ (j + 2))

namespace Scales

/-- Eventually `K ≤ c * b n`, for every real `K` and every `c > 0`. -/
theorem exists_le_mul_b (K : ℝ) {c : ℝ} (hc : 0 < c) : ∃ N : ℕ, ∀ n ≥ N, K ≤ c * b n := by
  obtain ⟨B, hB⟩ := exists_nat_gt (K / c)
  refine ⟨2 ^ B, fun n hn => ?_⟩
  have h1 : (B : ℝ) ≤ b n := by exact_mod_cast (lt_b_of_two_pow_le hn).le
  have h2 : K ≤ c * B := by rw [div_lt_iff₀ hc] at hB; linarith
  nlinarith

/-- Eventually `b n ^ k ≤ n`, for every `k`. -/
theorem exists_b_pow_le (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, (b n : ℝ) ^ k ≤ n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k one_lt_two).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨B, hB⟩ := eventually_atTop.1 h
  refine ⟨max (2 ^ B) 2, fun n hn => ?_⟩
  have hbB := hB (b n) (lt_b_of_two_pow_le (le_of_max_le_left hn)).le
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hpow : (2 : ℝ) ^ b n < 2 * (n + 2) := by exact_mod_cast two_pow_b_lt n
  have hpos : (0 : ℝ) < 2 ^ b n := by positivity
  rw [div_le_iff₀ hpos] at hbB
  linarith

/-- Eventually `K * b ^ (j + 1) ≤ c * b ^ (j + 2)`, for every real `K` and every `c > 0`. -/
theorem exists_mul_pow_le (j : ℕ) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, K * (b n : ℝ) ^ (j + 1) ≤ c * (b n : ℝ) ^ (j + 2) := by
  obtain ⟨N, hN⟩ := exists_le_mul_b K hc
  refine ⟨N, fun n hn => ?_⟩
  have hb : (0 : ℝ) ≤ (b n : ℝ) ^ (j + 1) := by positivity
  calc K * (b n : ℝ) ^ (j + 1) ≤ c * b n * (b n : ℝ) ^ (j + 1) :=
        mul_le_mul_of_nonneg_right (hN n hn) hb
    _ = c * (b n : ℝ) ^ (j + 2) := by ring

/-- Eventually `exp (K * b ^ (j + 1)) * exp (-c * b ^ (j + 2)) ≤ exp (-(c / 2) * b ^ (j + 2))`. -/
theorem exists_exp_pow_succ_mul_le (j : ℕ) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, exp (K * (b n : ℝ) ^ (j + 1)) * exp (-c * (b n : ℝ) ^ (j + 2)) ≤
      exp (-(c / 2) * (b n : ℝ) ^ (j + 2)) := by
  obtain ⟨N, hN⟩ := exists_mul_pow_le j K (half_pos hc)
  refine ⟨N, fun n hn => ?_⟩
  rw [← exp_add, exp_le_exp]
  linarith [hN n hn]

/-- The explicit form of "a negligible bound times `exp (O (b ^ j))` is negligible": eventually
`exp (K * b ^ j) * exp (-c * b ^ (j + 2)) ≤ exp (-(c / 2) * b ^ (j + 2))`. -/
theorem exists_exp_mul_le (j : ℕ) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, exp (K * (b n : ℝ) ^ j) * exp (-c * (b n : ℝ) ^ (j + 2)) ≤
      exp (-(c / 2) * (b n : ℝ) ^ (j + 2)) := by
  obtain ⟨N, hN⟩ := exists_exp_pow_succ_mul_le j |K| hc
  refine ⟨N, fun n hn => le_trans ?_ (hN n hn)⟩
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [exp_le_exp]
  have h1 : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
  have hj : (b n : ℝ) ^ j ≤ (b n : ℝ) ^ (j + 1) := pow_le_pow_right₀ h1 (by omega)
  have hj0 : (0 : ℝ) ≤ (b n : ℝ) ^ j := by positivity
  nlinarith [le_abs_self K, abs_nonneg K]

/-- Polynomial factors are absorbed: eventually
`K * (n + 1) ^ k * exp (-c * b ^ (j + 2)) ≤ exp (-(c / 2) * b ^ (j + 2))`. -/
theorem exists_poly_mul_le (j : ℕ) (K : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, K * ((n : ℝ) + 1) ^ k * exp (-c * (b n : ℝ) ^ (j + 2)) ≤
      exp (-(c / 2) * (b n : ℝ) ^ (j + 2)) := by
  obtain ⟨N, hN⟩ := exists_exp_pow_succ_mul_le j (|K| + k) hc
  refine ⟨N, fun n hn => (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le).trans (hN n hn)⟩
  have h1 : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
  have hn1 : (n : ℝ) + 1 ≤ 2 ^ b n := by
    have : ((n + 2 : ℕ) : ℝ) ≤ ((2 ^ b n : ℕ) : ℝ) := by exact_mod_cast add_two_le_two_pow_b n
    push_cast at this
    linarith
  have h2e : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  calc K * ((n : ℝ) + 1) ^ k ≤ |K| * ((2 : ℝ) ^ b n) ^ k :=
        mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (by positivity) hn1 k) (by positivity)
          (abs_nonneg K)
    _ ≤ exp |K| * exp (k * b n) := by
        refine mul_le_mul ?_ ?_ (by positivity) (exp_pos _).le
        · linarith [add_one_le_exp |K|]
        · calc ((2 : ℝ) ^ b n) ^ k = (2 : ℝ) ^ (b n * k) := (pow_mul _ _ _).symm
            _ ≤ exp 1 ^ (b n * k) := pow_le_pow_left₀ (by norm_num) h2e _
            _ = exp (k * b n) := by rw [← exp_nat_mul]; push_cast; ring_nf
    _ = exp (|K| + k * b n) := by rw [exp_add]
    _ ≤ exp ((|K| + k) * (b n : ℝ) ^ (j + 1)) := by
        rw [exp_le_exp]
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hb1 : (1 : ℝ) ≤ (b n : ℝ) ^ (j + 1) := one_le_pow₀ h1
        have hb : (b n : ℝ) ≤ (b n : ℝ) ^ (j + 1) := by
          simpa using pow_le_pow_right₀ h1 (show 1 ≤ j + 1 by omega)
        nlinarith [abs_nonneg K]

end Scales

namespace Negligible

variable {P : Type*} {j : ℕ} {R : ℕ → P → Prop} {q q' : ℕ → P → ℝ}

/-- Monotonicity: a family eventually dominated by a negligible one is negligible. -/
theorem mono (h : Negligible j R q) (N₁ : ℕ) (hle : ∀ n ≥ N₁, ∀ p, R n p → q' n p ≤ q n p) :
    Negligible j R q' := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  exact ⟨c, hc, max N₀ N₁, fun n hn p hp =>
    (hle n (le_of_max_le_right hn) p hp).trans (hN n (le_of_max_le_left hn) p hp)⟩

/-- Restricting the parameter range preserves negligibility. -/
theorem mono_range {R' : ℕ → P → Prop} (h : Negligible j R q) (hR : ∀ n p, R' n p → R n p) :
    Negligible j R' q := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  exact ⟨c, hc, N₀, fun n hn p hp => hN n hn p (hR n p hp)⟩

/-- A smaller rate `c' ≤ c` is still a valid rate. -/
theorem of_le_rate {c c' : ℝ} (hc' : 0 < c') (hcc : c' ≤ c) (N₀ : ℕ)
    (hN : ∀ n ≥ N₀, ∀ p, R n p → q n p ≤ exp (-c * (b n : ℝ) ^ (j + 2))) :
    Negligible j R q := by
  refine ⟨c', hc', N₀, fun n hn p hp => (hN n hn p hp).trans ?_⟩
  rw [exp_le_exp]
  have : (0 : ℝ) ≤ (b n : ℝ) ^ (j + 2) := by positivity
  nlinarith

theorem zero : Negligible j R (fun _ _ => 0) :=
  ⟨1, one_pos, 0, fun _ _ _ _ => (exp_pos _).le⟩

/-- A negligible bound times `exp (K * b n ^ j)` is negligible (`model lem::budget`). -/
theorem exp_mul (h : Negligible j R q) (K : ℝ) :
    Negligible j R (fun n p => exp (K * (b n : ℝ) ^ j) * q n p) := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  obtain ⟨N₁, hN₁⟩ := Scales.exists_exp_mul_le j K hc
  refine ⟨c / 2, half_pos hc, max N₀ N₁, fun n hn p hp => ?_⟩
  exact (mul_le_mul_of_nonneg_left (hN n (le_of_max_le_left hn) p hp) (exp_pos _).le).trans
    (hN₁ n (le_of_max_le_right hn))

/-- A negligible bound times `K * (n + 1) ^ k` is negligible. -/
theorem poly_mul (h : Negligible j R q) (K : ℝ) (k : ℕ) (hK : 0 ≤ K) :
    Negligible j R (fun n p => K * ((n : ℝ) + 1) ^ k * q n p) := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  obtain ⟨N₁, hN₁⟩ := Scales.exists_poly_mul_le j K k hc
  refine ⟨c / 2, half_pos hc, max N₀ N₁, fun n hn p hp => ?_⟩
  exact (mul_le_mul_of_nonneg_left (hN n (le_of_max_le_left hn) p hp)
    (by positivity)).trans (hN₁ n (le_of_max_le_right hn))

/-- A negligible bound is eventually below any `ε > 0`, uniformly in the range. -/
theorem eventually_le (h : Negligible j R q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p, R n p → q n p ≤ ε := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  obtain ⟨N₁, hN₁⟩ := Scales.exists_le_mul_b (-log ε) hc
  refine ⟨max N₀ N₁, fun n hn p hp => (hN n (le_of_max_le_left hn) p hp).trans ?_⟩
  rw [← exp_log hε, exp_le_exp]
  have h1 : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
  have hb : (b n : ℝ) ≤ (b n : ℝ) ^ (j + 2) := by
    calc (b n : ℝ) = (b n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (b n : ℝ) ^ (j + 2) := pow_le_pow_right₀ h1 (by omega)
  have := hN₁ n (le_of_max_le_right hn)
  nlinarith

/-- `model lem::budget`: a negligible bound times `exp (K * b n ^ j)` is eventually below any
`ε > 0`, uniformly in the range. -/
theorem exp_mul_eventually_le (h : Negligible j R q) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p, R n p → exp (K * (b n : ℝ) ^ j) * q n p ≤ ε :=
  (h.exp_mul K).eventually_le hε

/-- For `j ≥ 3`, a negligible bound is eventually at most `exp (-(log₂ n) ^ 4) / 2`, the form
of the tail bound of the main theorem. -/
theorem eventually_le_exp_neg_logb_pow_four (h : Negligible j R q) (hj : 3 ≤ j) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p, R n p → q n p ≤ exp (-(Real.logb 2 n) ^ 4) / 2 := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  obtain ⟨N₁, hN₁⟩ := Scales.exists_le_mul_b 2 hc
  refine ⟨max (max N₀ N₁) 1, fun n hn p hp => (hN n ?_ p hp).trans ?_⟩
  · exact le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hcb := hN₁ n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have h1 : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
  have hlog0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two hn1
  have hlogb : (Real.logb 2 n) ^ 4 ≤ (b n : ℝ) ^ 4 := pow_le_pow_left₀ hlog0 (logb_le_b n) 4
  have hb4 : (1 : ℝ) ≤ (b n : ℝ) ^ 4 := one_le_pow₀ h1
  have hb5 : (b n : ℝ) * (b n : ℝ) ^ 4 ≤ (b n : ℝ) ^ (j + 2) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ h1 (by omega)
  have hc5 : 2 * (b n : ℝ) ^ 4 ≤ c * (b n : ℝ) ^ (j + 2) := by
    nlinarith
  rw [le_div_iff₀ two_pos]
  calc exp (-c * (b n : ℝ) ^ (j + 2)) * 2 = exp (-c * (b n : ℝ) ^ (j + 2) + log 2) := by
        rw [exp_add, exp_log two_pos]
    _ ≤ exp (-(Real.logb 2 n) ^ 4) := by
        rw [exp_le_exp]; nlinarith [log_two_lt_d9]

/-- The sum of two negligible families is negligible. -/
theorem add (h : Negligible j R q) (h' : Negligible j R q') :
    Negligible j R (fun n p => q n p + q' n p) := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  obtain ⟨c', hc', N₀', hN'⟩ := h'
  have hm : 0 < min c c' := lt_min hc hc'
  obtain ⟨N₁, hN₁⟩ := Scales.exists_poly_mul_le j 2 0 hm
  refine ⟨min c c' / 2, half_pos hm, max (max N₀ N₀') N₁, fun n hn p hp => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn0' : N₀' ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hB : (0 : ℝ) ≤ (b n : ℝ) ^ (j + 2) := by positivity
  have e1 : exp (-c * (b n : ℝ) ^ (j + 2)) ≤ exp (-min c c' * (b n : ℝ) ^ (j + 2)) := by
    rw [exp_le_exp]; nlinarith [min_le_left c c']
  have e2 : exp (-c' * (b n : ℝ) ^ (j + 2)) ≤ exp (-min c c' * (b n : ℝ) ^ (j + 2)) := by
    rw [exp_le_exp]; nlinarith [min_le_right c c']
  have := hN₁ n (le_of_max_le_right hn)
  simp only [pow_zero, mul_one] at this
  linarith [hN n hn0 p hp, hN' n hn0' p hp]

/-- A finite sum (over a fixed index set) of negligible families is negligible. -/
theorem finset_sum {ι : Type*} (s : Finset ι) {q : ι → ℕ → P → ℝ}
    (h : ∀ i ∈ s, Negligible j R (q i)) : Negligible j R (fun n p => ∑ i ∈ s, q i n p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : Negligible j R _)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self i s))
      (ih fun i' hi' => h i' (Finset.mem_insert_of_mem hi'))

/-- `model lem::budget`: polynomially many uniformly negligible bounds may be added. The
family `q n p i`, `i ∈ I n p`, is uniformly negligible (negligible as a family indexed by the
pairs `(p, i)`), and `I n p` has at most `K * (n + 1) ^ k` elements. -/
theorem sum {ι : Type*} {I : ℕ → P → Finset ι} {q : ℕ → P → ι → ℝ}
    (h : Negligible j (fun n (x : P × ι) => R n x.1 ∧ x.2 ∈ I n x.1) (fun n x => q n x.1 x.2))
    (K : ℝ) (k : ℕ) (hcard : ∀ n p, R n p → ((I n p).card : ℝ) ≤ K * ((n : ℝ) + 1) ^ k) :
    Negligible j R (fun n p => ∑ i ∈ I n p, q n p i) := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  obtain ⟨N₁, hN₁⟩ := Scales.exists_poly_mul_le j K k hc
  refine ⟨c / 2, half_pos hc, max N₀ N₁, fun n hn p hp => ?_⟩
  have hterm : ∀ i ∈ I n p, q n p i ≤ exp (-c * (b n : ℝ) ^ (j + 2)) := fun i hi =>
    hN n (le_of_max_le_left hn) (p, i) ⟨hp, hi⟩
  calc ∑ i ∈ I n p, q n p i ≤ (I n p).card • exp (-c * (b n : ℝ) ^ (j + 2)) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ = ((I n p).card : ℝ) * exp (-c * (b n : ℝ) ^ (j + 2)) := nsmul_eq_mul _ _
    _ ≤ K * ((n : ℝ) + 1) ^ k * exp (-c * (b n : ℝ) ^ (j + 2)) :=
        mul_le_mul_of_nonneg_right (hcard n p hp) (exp_pos _).le
    _ ≤ exp (-(c / 2) * (b n : ℝ) ^ (j + 2)) := hN₁ n (le_of_max_le_right hn)

end Negligible

/-- `exp (-c * n)` is negligible for every `c > 0`. -/
theorem negligible_exp_neg_mul {P : Type*} (j : ℕ) (R : ℕ → P → Prop) {c : ℝ} (hc : 0 < c) :
    Negligible j R (fun n _ => exp (-c * n)) := by
  obtain ⟨N, hN⟩ := Scales.exists_b_pow_le (j + 2)
  refine ⟨c, hc, N, fun n hn _ _ => ?_⟩
  rw [exp_le_exp]
  nlinarith [hN n hn]

end GraphLinear
