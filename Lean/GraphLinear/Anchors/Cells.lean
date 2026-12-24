import GraphLinear.Anchors.Layers

/-!
# The cell tests (`anchors lem::success`, the uniform size bounds)

If the size test passes and a cell test fails on a set `S` of `N ≥ 16` vertices, then some
`⌊N / 2^r₀⌋ + 1` vertices `T ⊆ S` have the same number `k` of neighbours in a set `Z ⊆ S` with
`|Z ∖ T| ≥ N / 32` (`exists_rows_of_not_cellsOK`, deterministic). The arithmetic of the union
bound over `Z`, `T`, `k` and the candidate sides (`cells_arith`): for `D` above a threshold of
the order `exp (24 · 2^r₀)` the sum is at most `exp (-n)`.
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- **`lem::success`, the cell tests, deterministic part**: if the size test passes and a cell test
fails on a set `S` of `N ≥ 16` vertices, then some `⌊N / 2^r₀⌋ + 1` vertices `T ⊆ S` have the
same number `k` of neighbours in a set `Z ⊆ S` with `|Z ∖ T| ≥ N / 32` (`Z = B`, or `Z = B₀`
and `T ⊆ A`). -/
theorem exists_rows_of_not_cellsOK {G : Graph n} {S : Finset (Fin n)} (hN : 16 ≤ #S)
    (hs : SizesOK G S) (hc : ¬ CellsOK G S) :
    ∃ (Z T : Finset (Fin n)) (k : ℕ), Z ⊆ S ∧ T ⊆ S ∧ k ≤ #S ∧ #T = #S / 2 ^ r₀ + 1 ∧
      #S ≤ 32 * #(Z \ T) ∧ ∀ v ∈ T, nbrCount G Z v = k := by
  have h14 : 2 ^ 14 ≤ 2 ^ r₀ := Nat.pow_le_pow_right (by norm_num) (by norm_num [r₀])
  have hq : #S / 2 ^ r₀ ≤ #S / 16384 := by
    have h := Nat.div_le_div_left (a := #S) h14 (by norm_num)
    have e : (2 : ℕ) ^ 14 = 16384 := by norm_num
    rw [e] at h
    exact h
  generalize hqd : #S / 2 ^ r₀ = q at hq ⊢
  have hs' : #S ≤ 10 * min #(sideA G S) #(sideB G S) := hs
  have hBS : sideB G S ⊆ S := Finset.filter_subset _ _
  have hAS : sideA G S ⊆ S := Finset.filter_subset _ _
  rcases not_cellsOK hc with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hlt := Nat.div_lt_of_lt_mul hk
    rw [hqd] at hlt
    have hm : q + 1 ≤ #((sideB G S).filter fun v => nbrCount G (sideB G S) v = k) := hlt
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hm
    have hTB : T ⊆ sideB G S := hT.trans (Finset.filter_subset _ _)
    have hall : ∀ v ∈ T, nbrCount G (sideB G S) v = k :=
      fun v hv => (Finset.mem_filter.1 (hT hv)).2
    refine ⟨sideB G S, T, k, hBS, hTB.trans hBS, ?_, hTc, ?_, hall⟩
    · obtain ⟨v, hv⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
      rw [← hall v hv]
      exact (Finset.card_filter_le _ _).trans (Finset.card_le_card hBS)
    · have hcard := Finset.card_sdiff_add_card_eq_card hTB
      have hmin := min_le_right #(sideA G S) #(sideB G S)
      omega
  · have hlt := Nat.div_lt_of_lt_mul hk
    rw [hqd] at hlt
    have hm : q + 1 ≤ #((sideA G S).filter fun v => nbrCount G (sideB₀ G S) v = k) := hlt
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hm
    have hTA : T ⊆ sideA G S := hT.trans (Finset.filter_subset _ _)
    have hall : ∀ v ∈ T, nbrCount G (sideB₀ G S) v = k :=
      fun v hv => (Finset.mem_filter.1 (hT hv)).2
    have hB₀B : sideB₀ G S ⊆ sideB G S := by
      intro v hv
      obtain ⟨C, hC, hvC⟩ := mem_verts.1 hv
      have h1 : v ∈ verts (cellsB G S) :=
        mem_verts.2 ⟨C, (reach_prefix _ _ _ _).subset hC, hvC⟩
      have h2 : verts (cellsB G S) = sideB G S := verts_keyCells _ _
      rwa [h2] at h1
    have hdisj : Disjoint (sideB₀ G S) T :=
      Finset.disjoint_of_subset_left hB₀B
        (Finset.disjoint_of_subset_right hTA (disjoint_sideA_sideB G S).symm)
    refine ⟨sideB₀ G S, T, k, hB₀B.trans hBS, hTA.trans hAS, ?_, hTc, ?_, hall⟩
    · obtain ⟨v, hv⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
      rw [← hall v hv]
      exact (Finset.card_filter_le _ _).trans (Finset.card_le_card (hB₀B.trans hBS))
    · rw [Finset.sdiff_eq_self_of_disjoint hdisj]
      exact card_sideB₀_ge hs

/-- The arithmetic of the cell bound for an arbitrary exponent `r` (the constant `r₀` is kept
behind a variable, so that nothing evaluates `2^r₀`). -/
theorem cells_arith_aux (r : ℕ) : ∃ D₁ : ℝ, 0 < D₁ ∧ ∀ D ≥ D₁, ∀ n N : ℕ, 1 ≤ N → n ≤ 4 * N →
    (2 : ℝ) ^ n * (((N + 1) * 4 ^ N : ℕ) * (10 / √(D / 128)) ^ (N / 2 ^ r + 1)) ≤
      Real.exp (-(n : ℝ)) := by
  refine ⟨12800 * Real.exp (24 * (2 : ℝ) ^ r), by positivity, fun D hD n N hN hn => ?_⟩
  have hR : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hm : (N : ℝ) ≤ (2 : ℝ) ^ r * ((N / 2 ^ r + 1 : ℕ) : ℝ) := by
    have h1 : N < 2 ^ r * (N / 2 ^ r + 1) := Nat.lt_mul_div_succ N (by positivity)
    have h2 : (N : ℝ) ≤ ((2 ^ r * (N / 2 ^ r + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
    rw [Nat.cast_mul, Nat.cast_pow] at h2
    exact_mod_cast h2
  generalize (2 : ℝ) ^ r = R at hD hR hm
  generalize N / 2 ^ r + 1 = m at hm ⊢
  have hsq : 10 * Real.exp (12 * R) ≤ √(D / 128) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (10 * Real.exp (12 * R)) ^ 2 = 100 * Real.exp (24 * R) := by
      have e : Real.exp (24 * R) = Real.exp (12 * R) * Real.exp (12 * R) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [e]
      ring
    rw [h1]
    linarith
  have hq0 : 0 ≤ 10 / √(D / 128) := by positivity
  have hq : 10 / √(D / 128) ≤ Real.exp (-(12 * R)) := by
    have hpos : 0 < 10 * Real.exp (12 * R) := by positivity
    calc 10 / √(D / 128) ≤ 10 / (10 * Real.exp (12 * R)) :=
          div_le_div_of_nonneg_left (by norm_num) hpos hsq
      _ = Real.exp (-(12 * R)) := by
        rw [Real.exp_neg]
        field_simp
  have hpow : (10 / √(D / 128)) ^ m ≤ Real.exp (-(12 * N)) := by
    calc (10 / √(D / 128)) ^ m ≤ Real.exp (-(12 * R)) ^ m := pow_le_pow_left₀ hq0 hq _
      _ = Real.exp ((m : ℝ) * -(12 * R)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-(12 * N)) := Real.exp_le_exp.2 (by nlinarith)
  have h128 : (2 : ℝ) ^ n * (((N + 1) * 4 ^ N : ℕ) : ℝ) ≤ Real.exp (5 * N) := by
    have h1 : (2 : ℝ) ^ n ≤ 16 ^ N := by
      calc (2 : ℝ) ^ n ≤ 2 ^ (4 * N) := pow_le_pow_right₀ (by norm_num) hn
        _ = 16 ^ N := by
          rw [pow_mul]
          norm_num
    have h2 : ((N + 1 : ℕ) : ℝ) ≤ 2 ^ N := by
      have : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
      exact_mod_cast this
    have h3 : (128 : ℝ) ≤ Real.exp 5 := by
      have h8 := Real.exp_one_gt_d9
      have h9 : Real.exp 5 = Real.exp 1 ^ 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h9]
      calc (128 : ℝ) ≤ 2.7 ^ 5 := by norm_num
        _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    calc (2 : ℝ) ^ n * (((N + 1) * 4 ^ N : ℕ) : ℝ)
        = (2 : ℝ) ^ n * (((N + 1 : ℕ) : ℝ) * 4 ^ N) := by
          push_cast
          ring
      _ ≤ 16 ^ N * (2 ^ N * 4 ^ N) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
            (by positivity)
      _ = 128 ^ N := by
          rw [← mul_pow, ← mul_pow]
          norm_num
      _ ≤ Real.exp 5 ^ N := pow_le_pow_left₀ (by norm_num) h3 N
      _ = Real.exp (5 * N) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hnN : (n : ℝ) ≤ 4 * N := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc (2 : ℝ) ^ n * ((((N + 1) * 4 ^ N : ℕ) : ℝ) * (10 / √(D / 128)) ^ m)
      = ((2 : ℝ) ^ n * (((N + 1) * 4 ^ N : ℕ) : ℝ)) * (10 / √(D / 128)) ^ m := by ring
    _ ≤ Real.exp (5 * N) * Real.exp (-(12 * N)) :=
        mul_le_mul h128 hpow (pow_nonneg hq0 _) (Real.exp_pos _).le
    _ = Real.exp (-(7 * N)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.2 (by linarith)

/-- **`lem::success`, the arithmetic of the cell bound** ("`2 (N + 1) 8^N (K / √D)^(2^(-r₀) N) ≤
exp (-10 N)` for large `D`", summed over the `2^n` candidate sides): there is `D₁` (of the order
`exp (24 · 2^r₀)`; never evaluated) such that for `D ≥ D₁` and `n / 4 ≤ N ≤ n`, `N ≥ 1`. -/
theorem cells_arith : ∃ D₁ : ℝ, 0 < D₁ ∧ ∀ D ≥ D₁, ∀ n N : ℕ, 1 ≤ N → n ≤ 4 * N →
    (2 : ℝ) ^ n * (((N + 1) * 4 ^ N : ℕ) * (10 / √(D / 128)) ^ (N / 2 ^ r₀ + 1)) ≤
      Real.exp (-(n : ℝ)) :=
  cells_arith_aux r₀

end Anchors

end GraphLinear
