import GraphLinear.Isolation.Charges
import GraphLinear.Isolation.Growth
import GraphLinear.Samples.Differences
import GraphLinear.Samples.Marks

/-!
# Isolation: `lem::fourth`

`isolation lem::fourth` (probability over the fourth sample): for a matrix `B` symmetric on `V`
with all degrees at most `8 L` and a family `𝒞` of cells of `qs` with at most `1 + 8 L` points
each, except with probability `exp (-L / 2)`, `max_C λ_C ≤ 60 L` and
`∑_C λ_C f_a(λ_C) ≤ K (n + ∑_C |C| f_{a'}(|C|))` (`fourth`). The sum of the charges changes by
at most `lipF = (1 + Δ)^R s f_a(s)` with one mark (`chargeSum_lipschitz`), so bounded
differences apply at excess `n` (`prob_chargeSum_gt`, step F7); on `max_C λ_C ≤ 60 L` the actual
costs are at most the charges. The stage form `fourth_stage` states the same bound for the four
marks when the matrix, the colouring and the family are functions of the first three samples.
-/

namespace GraphLinear

open Finset

namespace Isolation

open Blocks Samples Scales

open Probe ProbeRun

variable {n : ℕ}

variable {B : Mat n} {V : Finset (Fin n)} {qs : Fin n → ℕ}

/-! ### Concentration of the charges (F7) -/

/-- The sum of the charges, as a real function of the fourth sample. -/
noncomputable def chargeSum (a j s R : ℕ) (B : Mat n) (V : Finset (Fin n)) (qs : Fin n → ℕ)
    (𝒞 : Finset (Finset (Fin n))) (M : Sample n) : ℝ :=
  ((∑ C ∈ 𝒞, charge a j s R B V qs C M : ℕ) : ℝ)

/-- `lem::fourth`, step F6: the Lipschitz constant `(1 + Δ)^R s f_a(s)` of the sum of the
charges (the paper counts `(2 + Δ)^(R + 2)` cells). -/
def lipF (a j Δ s R : ℕ) : ℕ := (1 + Δ) ^ R * (s * f a j s)

/-- The Lipschitz constant of the charges is positive. -/
theorem lipF_pos (a j Δ : ℕ) {s : ℕ} (hs : 1 ≤ s) (R : ℕ) : 0 < lipF a j Δ s R :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos hs (f_pos a j s))

/-- `lem::fourth`, step F6: one mark changes the sum of the charges by at most `lipF`. -/
theorem chargeSum_lipschitz (hB : IsSymmOn B V) {𝒞 : Finset (Finset (Fin n))}
    (h𝒞 : ∀ C ∈ 𝒞, ∃ x ∈ V, C = cellOn V qs x) {Δ : ℕ} (hΔ : ∀ x ∈ V, mdegOn B V x ≤ Δ)
    (a j : ℕ) {s R : ℕ} (hRs : 3 * R + 2 ≤ s) (M : Sample n) (v : Fin n) :
    |chargeSum a j s R B V qs 𝒞 (Function.update M v true) -
      chargeSum a j s R B V qs 𝒞 (Function.update M v false)| ≤ (lipF a j Δ s R : ℝ) := by
  have h1 := sum_charge_le_of_agree hB h𝒞 hΔ a j hRs (M := Function.update M v false)
    (M' := Function.update M v true) (v := v) fun w hw => by
      rw [Function.update_of_ne hw, Function.update_of_ne hw]
  have h2 := sum_charge_le_of_agree hB h𝒞 hΔ a j hRs (M := Function.update M v true)
    (M' := Function.update M v false) (v := v) fun w hw => by
      rw [Function.update_of_ne hw, Function.update_of_ne hw]
  have h1' : chargeSum a j s R B V qs 𝒞 (Function.update M v true) ≤
      chargeSum a j s R B V qs 𝒞 (Function.update M v false) + (lipF a j Δ s R : ℝ) := by
    unfold chargeSum lipF
    exact_mod_cast h1
  have h2' : chargeSum a j s R B V qs 𝒞 (Function.update M v false) ≤
      chargeSum a j s R B V qs 𝒞 (Function.update M v true) + (lipF a j Δ s R : ℝ) := by
    unfold chargeSum lipF
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- **`lem::fourth`, step F7 (bounded differences)**: the sum of the charges exceeds its mean
by `t` with probability at most `exp (-2 t² / (n h²))`, `h = lipF`. -/
theorem prob_chargeSum_gt (hB : IsSymmOn B V) {𝒞 : Finset (Finset (Fin n))}
    (h𝒞 : ∀ C ∈ 𝒞, ∃ x ∈ V, C = cellOn V qs x) {Δ : ℕ} (hΔ : ∀ x ∈ V, mdegOn B V x ≤ Δ)
    (a j : ℕ) {s R : ℕ} (hRs : 3 * R + 2 ≤ s) {t : ℝ} (ht : 0 < t) :
    sampleProb {M : Sample n | sampleExpect (chargeSum a j s R B V qs 𝒞) + t <
        chargeSum a j s R B V qs 𝒞 M} ≤
      Real.exp (-2 * t ^ 2 / (n * (lipF a j Δ s R : ℝ) ^ 2)) :=
  sample_differences (chargeSum a j s R B V qs 𝒞)
    (by exact_mod_cast lipF_pos a j Δ (show 1 ≤ s by omega) R)
    (fun M v => chargeSum_lipschitz hB h𝒞 hΔ a j hRs M v) ht

/-- **`lem::fourth`, step F5 (the mean of the charges)**. -/
theorem expect_chargeSum_le (hB : IsSymmOn B V) {𝒞 : Finset (Finset (Fin n))}
    (h𝒞 : ∀ C ∈ 𝒞, ∃ x ∈ V, C = cellOn V qs x) (a : ℕ) {j : ℕ} (hj : 1 ≤ j) {K₁ : ℝ}
    (hK₁ : ∀ m, ∑ t ∈ range m, (((3 * t + 2) * f a j (3 * t + 2) : ℕ) : ℝ) * (2 / 3 : ℝ) ^ t ≤
      K₁)
    {s R a' : ℕ} (ha' : 4 ^ j * a + 4 ≤ a')
    (hbig : ∀ C ∈ 𝒞, R < 2 * #C → s * f a j s ≤ #C * f a' j #C)
    (hsmall : ((s * f a j s : ℕ) : ℝ) * (2 / 3 : ℝ) ^ R ≤ 1) :
    sampleExpect (chargeSum a j s R B V qs 𝒞) ≤
      ((∑ C ∈ 𝒞, #C * f a' j #C : ℕ) : ℝ) + (K₁ + 1) * n := by
  have hK0 : 0 ≤ K₁ := by
    have := hK₁ 0
    simpa using this
  have e : chargeSum a j s R B V qs 𝒞 =
      fun M => ∑ C ∈ 𝒞, (charge a j s R B V qs C M : ℝ) := by
    funext M
    unfold chargeSum
    push_cast
    rfl
  rw [e, Disparity.sampleExpect_sum]
  have hterm : ∀ C ∈ 𝒞, sampleExpect (fun M : Sample n => (charge a j s R B V qs C M : ℝ)) ≤
      ((#C * f a' j #C : ℕ) : ℝ) + (K₁ + 1) := by
    intro C hC
    obtain ⟨x, -, rfl⟩ := h𝒞 C hC
    have := expect_charge_le hB (isUnionOn_cellOn V qs x) a hj hK₁ ha' (hbig _ hC) hsmall
    linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  push_cast
  have h𝒞n : (#𝒞 : ℝ) ≤ n := by exact_mod_cast card_cells_le h𝒞
  nlinarith


/-- The growth estimates of `lem::fourth`, step F7: for large `n`, `n (2/3)^(20 L + 1)` (the
maximum) and `exp (-2 n / h²)` (bounded differences at excess `n`, with
`h = (1 + 8 L)^R · 60 L f_a(60 L) = n^{o(1)}`) add up to at most `exp (-L / 2)`. -/
theorem fourth_growth_tail (a j : ℕ) (hj : 1 ≤ j) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (n : ℝ) * (2 / 3 : ℝ) ^ (20 * L j n + 1) +
      Real.exp (-2 * (n : ℝ) ^ 2 /
        (n * (lipF a j (8 * L j n) (60 * L j n) (radius n) : ℝ) ^ 2)) ≤
        Real.exp (-(1 / 2) * L j n) := by
  obtain ⟨C, hC⟩ : ∃ C, C = (a + 1) * (j + 6) ^ j := ⟨_, rfl⟩
  obtain ⟨X₁, hX₁⟩ := exists_mul_pow_le_two_pow ((6 * (j + 5) : ℕ) : ℝ) 1 (ε := 1 / 16)
    (by norm_num)
  obtain ⟨X₂, hX₂⟩ := exists_mul_pow_le_two_pow ((3 * (j + 3) + 2 * (C * 3 ^ j) : ℕ) : ℝ) j
    (ε := 1 / 16) (by norm_num)
  refine ⟨2 ^ 2 ^ (2 * (X₁ + X₂) + 6), fun n hn => ?_⟩
  have hℓ : 2 * (X₁ + X₂) + 6 < ℓ n := lt_ℓ_of_le hn
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨m, hm⟩ : ∃ m, m = ℓ n / 2 := ⟨_, rfl⟩
  have hm3 : 3 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hℓm : ℓ n ≤ 3 * m := by omega
  have h2m : 2 * m ≤ ℓ n := by omega
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ m := ⟨_, rfl⟩
  have hR : radius n = P := by rw [hP, hm]; rfl
  have hP8 : 8 ≤ P := by
    rw [hP]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hm3
  -- the two polynomial-against-exponential facts, in `ℕ`
  have hi : 16 * (6 * (j + 5) * m) ≤ P := by
    have h1 := hX₁ m (by omega)
    have h2 : ((16 * (6 * (j + 5) * m) : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      push_cast at h1 ⊢
      linarith
    rw [hP]
    exact_mod_cast h2
  have hii : 16 * ((3 * (j + 3) + 2 * (C * 3 ^ j)) * m ^ j) ≤ P := by
    have h1 := hX₂ m (by omega)
    have h2 : ((16 * ((3 * (j + 3) + 2 * (C * 3 ^ j)) * m ^ j) : ℕ) : ℝ) ≤
        ((2 ^ m : ℕ) : ℝ) := by
      push_cast at h1 ⊢
      linarith
    rw [hP]
    exact_mod_cast h2
  -- the exponent `E` of `L · lipF²`
  obtain ⟨T1, hT1⟩ : ∃ T, T = (j + 3) * ℓ n := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T, T = (j + 5) * ℓ n * P := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T, T = C * ℓ n ^ j := ⟨_, rfl⟩
  obtain ⟨Dm, hDm⟩ : ∃ T, T = (3 * (j + 3) + 2 * (C * 3 ^ j)) * m ^ j := ⟨_, rfl⟩
  obtain ⟨Gm, hGm⟩ : ∃ T, T = 6 * (j + 5) * m * P := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ T, T = P * P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ T, T = 2 ^ (ℓ n - 1) := ⟨_, rfl⟩
  have hmj : m ≤ m ^ j := Nat.le_self_pow (by omega) m
  have a1 : T1 + 2 * T3 ≤ Dm := by
    have h1 : (j + 3) * ℓ n ≤ 3 * (j + 3) * m ^ j := by
      calc (j + 3) * ℓ n ≤ (j + 3) * (3 * m ^ j) :=
            Nat.mul_le_mul_left _ (hℓm.trans (Nat.mul_le_mul_left _ hmj))
        _ = 3 * (j + 3) * m ^ j := by ring
    have h2 : C * ℓ n ^ j ≤ C * 3 ^ j * m ^ j := by
      calc C * ℓ n ^ j ≤ C * (3 * m) ^ j :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓm j)
        _ = C * 3 ^ j * m ^ j := by rw [mul_pow]; ring
    have e : (3 * (j + 3) + 2 * (C * 3 ^ j)) * m ^ j =
        3 * (j + 3) * m ^ j + 2 * (C * 3 ^ j * m ^ j) := by ring
    rw [hT1, hT3, hDm, e]
    omega
  have a2 : 2 * T2 ≤ Gm := by
    have h1 : (j + 5) * ℓ n * P ≤ (j + 5) * (3 * m) * P :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hℓm)
    have e : 6 * (j + 5) * m * P = 2 * ((j + 5) * (3 * m) * P) := by ring
    rw [hT2, hGm, e]
    omega
  have a3 : 16 * Dm ≤ P := by rw [hDm]; exact hii
  have a4 : 16 * Gm ≤ PP := by
    have := Nat.mul_le_mul_right P hi
    have e : 16 * (6 * (j + 5) * m * P) = 16 * (6 * (j + 5) * m) * P := by ring
    rw [hGm, hPP, e]
    exact this
  have a5 : PP ≤ 2 * Q := by
    rw [hPP, hQ, hP, ← pow_add, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (by omega)
  have a6 : 8 * P ≤ PP := by rw [hPP]; exact Nat.mul_le_mul_right P hP8
  have a7 : 64 ≤ PP := by
    rw [hPP]
    exact Nat.mul_le_mul hP8 hP8
  have hEle : T1 + 2 * (T2 + T3) + 2 ≤ Q := by omega
  -- `L · lipF² ≤ 2^E ≤ n`
  have hlip : lipF a j (8 * L j n) (60 * L j n) (radius n) ≤ 2 ^ (T2 + T3) := by
    unfold lipF
    rw [pow_add]
    refine Nat.mul_le_mul ?_ (by rw [hT3, hC]; exact cap_le a hj n)
    calc (1 + 8 * L j n) ^ radius n ≤ (2 ^ ((j + 5) * ℓ n)) ^ radius n :=
          Nat.pow_le_pow_left (one_add_eight_L_le j n) _
      _ = 2 ^ T2 := by rw [← pow_mul, hR, hT2]
  have hnat : L j n * lipF a j (8 * L j n) (60 * L j n) (radius n) ^ 2 ≤ n := by
    calc L j n * lipF a j (8 * L j n) (60 * L j n) (radius n) ^ 2
        ≤ 2 ^ T1 * (2 ^ (T2 + T3)) ^ 2 :=
          Nat.mul_le_mul (by rw [hT1]; exact L_le_two_pow_ℓ j n) (Nat.pow_le_pow_left hlip 2)
      _ = 2 ^ (T1 + 2 * (T2 + T3)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ (b n - 2) := by
          refine Nat.pow_le_pow_right two_pos ?_
          have := two_pow_ℓ_sub_one_le_b hn1
          rw [← hQ] at this
          omega
      _ ≤ n := two_pow_b_sub_two_le hn1
  have hpos : (0 : ℝ) < lipF a j (8 * L j n) (60 * L j n) (radius n) := by
    have : 0 < lipF a j (8 * L j n) (60 * L j n) (radius n) :=
      Nat.mul_pos (Nat.pow_pos (by omega))
        (Nat.mul_pos (by have := one_le_L j n; omega) (f_pos a j _))
    exact_mod_cast this
  have hle : (L j n : ℝ) * (lipF a j (8 * L j n) (60 * L j n) (radius n) : ℝ) ^ 2 ≤ n := by
    exact_mod_cast hnat
  have hL1' : (1 : ℝ) ≤ L j n := by exact_mod_cast one_le_L j n
  have hpow : (2 / 3 : ℝ) ^ (20 * L j n + 1) ≤ ((2 / 3 : ℝ) ^ 18) ^ L j n * (2 / 3 : ℝ) ^ 3 := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := one_le_L j n; omega)
  have p1 : (n : ℝ) * (2 / 3 : ℝ) ^ (20 * L j n + 1) ≤ 1 / 2 * Real.exp (-(1 / 2) * L j n) :=
    (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans
      (pow_tail_le (le_two_pow_L j n) (by positivity) (by norm_num) (by positivity)
        (by norm_num))
  have p2 := exp_diff_le hpos hn0 hL1' hle
  linarith

/-- **`isolation lem::fourth`** (probability over the fourth sample; everything else fixed).
For every `a` there are `c > 0`, `a'`, `K`, `N₀` such that for `n ≥ N₀`, every matrix `B`
symmetric on `V` with all degrees at most `8 L` and every family `𝒞` of cells of `qs` with at
most `1 + 8 L` points each: except with probability `exp (-c L)`, `max_C λ_C ≤ 60 L` and
`∑_C λ_C f_a(λ_C) ≤ K (n + ∑_C |C| f_{a'}(|C|))`. With `third_cells` at `a'` the right side is
`O_a(w)`. (Here `c = 1/2`.) -/
theorem fourth (a j : ℕ) (hj : 1 ≤ j) :
    ∃ (c : ℝ) (a' K N₀ : ℕ), 0 < c ∧ ∀ n ≥ N₀, ∀ (B : Mat n) (V : Finset (Fin n))
      (qs : Fin n → ℕ) (𝒞 : Finset (Finset (Fin n))), IsSymmOn B V →
      (∀ x ∈ V, mdegOn B V x ≤ 8 * L j n) → (∀ C ∈ 𝒞, ∃ x ∈ V, C = cellOn V qs x) →
      (∀ C ∈ 𝒞, #C ≤ 1 + 8 * L j n) →
      sampleProb {M : Sample n | (∃ C ∈ 𝒞, 60 * L j n < lam B V qs C M) ∨
        K * (n + ∑ C ∈ 𝒞, #C * f a' j #C) <
          ∑ C ∈ 𝒞, lam B V qs C M * f a j (lam B V qs C M)} ≤ Real.exp (-c * L j n) := by
  obtain ⟨K₁, hK₁⟩ := fourth_growth_series a j hj
  obtain ⟨a₁, N₁, hbig⟩ := fourth_growth_big a j hj
  obtain ⟨N₂, hsmall⟩ := fourth_growth_small a j hj
  obtain ⟨N₃, htail⟩ := fourth_growth_tail a j hj
  have hK0 : 0 ≤ K₁ := by
    have := hK₁ 0
    simpa using this
  refine ⟨1 / 2, max a₁ (4 ^ j * a + 4), ⌈K₁⌉₊ + 2, max (max N₁ N₂) (max N₃ 1), by norm_num,
    fun n hn B V qs 𝒞 hB hΔ h𝒞 hcard => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnN₃ : N₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set a' := max a₁ (4 ^ j * a + 4) with ha'
  set s := 60 * L j n with hs
  set R := radius n with hR
  have hRs : 3 * R + 2 ≤ s := radius_le j hn1
  have hbig' : ∀ C ∈ 𝒞, R < 2 * #C → s * f a j s ≤ #C * f a' j #C := fun C _ hC =>
    (hbig n hnN₁ #C hC).trans (Nat.mul_le_mul_left _ (f_mono_A j #C (le_max_left _ _)))
  have hE := expect_chargeSum_le hB h𝒞 a hj hK₁ (le_max_right a₁ (4 ^ j * a + 4)) hbig'
    (hsmall n hnN₂)
  have hsub : {M : Sample n | (∃ C ∈ 𝒞, 60 * L j n < lam B V qs C M) ∨
      (⌈K₁⌉₊ + 2) * (n + ∑ C ∈ 𝒞, #C * f a' j #C) <
        ∑ C ∈ 𝒞, lam B V qs C M * f a j (lam B V qs C M)} ⊆
      {M | ∃ C ∈ 𝒞, 60 * L j n < lam B V qs C M} ∪
        {M | sampleExpect (chargeSum a j s R B V qs 𝒞) + n < chargeSum a j s R B V qs 𝒞 M} := by
    intro M hM
    by_cases hmax : ∃ C ∈ 𝒞, 60 * L j n < lam B V qs C M
    · exact Or.inl hmax
    · refine Or.inr ?_
      have hsum : (⌈K₁⌉₊ + 2) * (n + ∑ C ∈ 𝒞, #C * f a' j #C) <
          ∑ C ∈ 𝒞, lam B V qs C M * f a j (lam B V qs C M) := hM.resolve_left hmax
      have hle : ∑ C ∈ 𝒞, lam B V qs C M * f a j (lam B V qs C M) ≤
          ∑ C ∈ 𝒞, charge a j s R B V qs C M :=
        sum_le_sum fun C hC => cost_le_charge a j R (not_lt.1 fun h => hmax ⟨C, hC, h⟩)
      have hZ : (((⌈K₁⌉₊ + 2) * (n + ∑ C ∈ 𝒞, #C * f a' j #C) : ℕ) : ℝ) <
          chargeSum a j s R B V qs 𝒞 M := by
        unfold chargeSum
        exact_mod_cast lt_of_lt_of_le hsum hle
      have hceil : K₁ ≤ (⌈K₁⌉₊ : ℝ) := Nat.le_ceil K₁
      have hS : (0 : ℝ) ≤ ((∑ C ∈ 𝒞, #C * f a' j #C : ℕ) : ℝ) := Nat.cast_nonneg _
      show sampleExpect (chargeSum a j s R B V qs 𝒞) + n < chargeSum a j s R B V qs 𝒞 M
      push_cast at hZ hE hS ⊢
      nlinarith
  refine (sampleProb_mono hsub).trans ((sampleProb_union_le _ _).trans ?_)
  refine (add_le_add (prob_lam_gt hB h𝒞 (one_le_L j n) hcard)
    (prob_chargeSum_gt hB h𝒞 hΔ a j hRs hn0)).trans ?_
  exact htail n hnN₃

/-- **`isolation lem::fourth` as a stage of the marks**: `Bof M`, `qsOf M`, `Cof M` are the
reference matrix, the colouring `Q_*` and the family of cells, functions of the marks that do
not depend on the fourth sample (number `3`); outside the bad event `Bad` the hypotheses of
`fourth` hold. Then `max_C λ_C > 60 L` or
`∑_C λ_C f_a(λ_C) > K (n + ∑_C |C| f_{a'}(|C|))` has probability at most
`Pr(Bad) + exp (-c L)`. -/
theorem fourth_stage (a j : ℕ) (hj : 1 ≤ j) :
    ∃ (c : ℝ) (a' K N₀ : ℕ), 0 < c ∧ ∀ n ≥ N₀, ∀ (Bof : Marks n → Mat n) (V : Finset (Fin n))
      (qsOf : Marks n → Fin n → ℕ) (Cof : Marks n → Finset (Finset (Fin n)))
      (Bad : Set (Marks n)) (ε : ℝ),
      (∀ (M : Marks n) (N : Sample n), Bof (Function.update M 3 N) = Bof M) →
      (∀ (M : Marks n) (N : Sample n), qsOf (Function.update M 3 N) = qsOf M) →
      (∀ (M : Marks n) (N : Sample n), Cof (Function.update M 3 N) = Cof M) →
      markProb Bad ≤ ε →
      (∀ M, M ∉ Bad → IsSymmOn (Bof M) V ∧ (∀ x ∈ V, mdegOn (Bof M) V x ≤ 8 * L j n) ∧
        (∀ C ∈ Cof M, ∃ x ∈ V, C = cellOn V (qsOf M) x) ∧
        ∀ C ∈ Cof M, #C ≤ 1 + 8 * L j n) →
      markProb {M : Marks n |
        (∃ C ∈ Cof M, 60 * L j n < lam (Bof M) V (qsOf M) C (M 3)) ∨
        K * (n + ∑ C ∈ Cof M, #C * f a' j #C) <
          ∑ C ∈ Cof M, lam (Bof M) V (qsOf M) C (M 3) *
            f a j (lam (Bof M) V (qsOf M) C (M 3))} ≤ ε + Real.exp (-c * L j n) := by
  obtain ⟨c, a', K, N₀, hc, h⟩ := fourth a j hj
  refine ⟨c, a', K, N₀, hc, fun n hn Bof V qsOf Cof Bad ε hB hq hC hBad hgood => ?_⟩
  refine markProb_le_stage 3 _ Bad (Real.exp_pos _).le hBad fun M hM => ?_
  obtain ⟨g1, g2, g3, g4⟩ := hgood M hM
  have h1 := h n hn (Bof M) V (qsOf M) (Cof M) g1 g2 g3 g4
  refine le_trans (le_of_eq ?_) h1
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, hB, hq, hC, Function.update_self]

end Isolation

end GraphLinear
