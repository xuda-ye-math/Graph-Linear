import GraphLinear.Isolation.Boundary

/-!
# Isolation: the tail of the queries

`isolation lem::fourth`, steps F1 to F4. By the invariants of the exploration, among the first
`r ≥ 2|C|` queries at least `r/4` are misses (`length_trace_le`, F1), so the query lemma gives
`Pr(r_C ≥ r) ≤ (2/3)^r` (`prob_queries_ge`, F2; `2/3 ≥ 2 ρ^{1/4}` with `ρ = 1/100`). For a
family of at most `n` cells with at most `1 + 8 L` points each, `max_C λ_C ≤ 60 L` except with
probability `n (2/3)^(20 L + 1)` (`prob_lam_gt`, F3), and the mean cost of one cell is at most
`|C| f_{4^j a + 4}(|C|) + K₁` (`expect_cost_le`, F4).
-/

namespace GraphLinear

open Finset

namespace Isolation

open Blocks Samples Scales

open Probe ProbeRun

variable {n : ℕ}

variable {B : Mat n} {V : Finset (Fin n)} {qs : Fin n → ℕ}

/-! ### The cells -/

/-- A cell is a union of cells. -/
theorem isUnionOn_cellOn (V : Finset (Fin n)) (qs : Fin n → ℕ) (x : Fin n) :
    IsUnionOn V qs (cellOn V qs x) :=
  ⟨cellOn_subset V qs x, fun _ _ _ hz hyz hy =>
    mem_cellOn.2 ⟨hz, hyz.symm.trans (mem_cellOn.1 hy).2⟩⟩

/-- A family of cells of `qs` has at most `n` members. -/
theorem card_cells_le {𝒞 : Finset (Finset (Fin n))}
    (h𝒞 : ∀ C ∈ 𝒞, ∃ x ∈ V, C = cellOn V qs x) : #𝒞 ≤ n := by
  have hsub : 𝒞 ⊆ V.image (cellOn V qs) := fun C hC => by
    obtain ⟨x, hx, rfl⟩ := h𝒞 C hC
    exact mem_image_of_mem _ hx
  exact (card_le_card hsub).trans (card_image_le.trans ((card_le_univ V).trans (by simp)))

/-- Two cells of `qs` with a common point are equal ("the starting cells are disjoint"). -/
theorem cells_eq_of_mem {𝒞 : Finset (Finset (Fin n))}
    (h𝒞 : ∀ C ∈ 𝒞, ∃ x ∈ V, C = cellOn V qs x) {C C' : Finset (Fin n)} (hC : C ∈ 𝒞)
    (hC' : C' ∈ 𝒞) {z : Fin n} (hz : z ∈ C) (hz' : z ∈ C') : C = C' := by
  obtain ⟨x, -, rfl⟩ := h𝒞 C hC
  obtain ⟨x', -, rfl⟩ := h𝒞 C' hC'
  exact cellOn_congr ((mem_cellOn.1 hz).2.symm.trans (mem_cellOn.1 hz').2)

/-! ### The tail of the number of queries and the maximum (F1-F3) -/

/-- **`lem::fourth`, step F1**: among the first `r` queries of the exploration of `C`, the hits
are at most `|C|` plus the misses, so `r ≤ |C| + 2 #misses` ("for `r ≥ 2|C|` the first `r`
queries, if made, contain at least `r/4` misses"). -/
theorem length_trace_le (hB : IsSymmOn B V) {C : Finset (Fin n)} (hC : IsUnionOn V qs C)
    (M : Sample n) (r : ℕ) :
    ((explorer B V).trace M r (expStart B V qs C)).length ≤
      #C + 2 * misses ((explorer B V).trace M r (expStart B V qs C)) := by
  have h := (inv_run hB hC M r).1.hits_le
  rw [hist_run] at h
  have h2 := misses_add_hits ((explorer B V).trace M r (expStart B V qs C))
  omega

theorem queries_le (hB : IsSymmOn B V) {C : Finset (Fin n)} (hC : IsUnionOn V qs C)
    (M : Sample n) : queries B V qs C M ≤ n := by
  rw [queries_eq]
  have := length_trace_le_card (explorer_fresh hB hC) M (n + 1)
  rwa [Fintype.card_fin] at this

/-- **`lem::fourth`, step F2**: `Pr(r_C ≥ r) ≤ (2/3)^r` for `r ≥ 2|C|`. (The paper has the
base `2 ρ^{1/4} = 0.6325`; `2/3` is a rational upper bound: `(1/100)^k ≤ (1/3)^(4k)`.) -/
theorem prob_queries_ge (hB : IsSymmOn B V) {C : Finset (Fin n)} (hC : IsUnionOn V qs C)
    {r : ℕ} (hr : 2 * #C ≤ r) :
    sampleProb {M : Sample n | r ≤ queries B V qs C M} ≤ (2 / 3 : ℝ) ^ r := by
  have hsub : {M : Sample n | r ≤ queries B V qs C M} ⊆
      {M | ((explorer B V).trace M r (expStart B V qs C)).length = r ∧
        (r + 3) / 4 ≤ misses ((explorer B V).trace M r (expStart B V qs C))} := by
    intro M hM
    have hM' : r ≤ queries B V qs C M := hM
    have hq := queries_le hB hC M
    have hlr : ((explorer B V).trace M r (expStart B V qs C)).length = r := by
      refine (length_trace_eq_iff (explorer B V) M _ (show r ≤ n + 1 by omega)).2 ?_
      rw [← queries_eq]
      exact hM'
    refine ⟨hlr, ?_⟩
    have h1 := length_trace_le hB hC M r
    omega
  refine (sampleProb_mono hsub).trans ((sample_misses_le (explorer B V) _
    (explorer_fresh hB hC) r ((r + 3) / 4)).trans ?_)
  have h1 : (1 / 100 : ℝ) ^ ((r + 3) / 4) ≤ (1 / 3 : ℝ) ^ r := by
    have e : (1 / 100 : ℝ) ≤ (1 / 3) ^ 4 := by norm_num
    refine (pow_le_pow_left₀ (by norm_num) e _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc (2 : ℝ) ^ r * (1 / 100) ^ ((r + 3) / 4) ≤ 2 ^ r * (1 / 3) ^ r :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 / 3) ^ r := by rw [← mul_pow]; norm_num

/-- **`lem::fourth`, step F3 (the maximum)**: if every cell of `𝒞` has at most `1 + 8 Lc`
points, then all `λ_C ≤ 60 Lc` except with probability `n (2/3)^(20 Lc + 1)`. -/
theorem prob_lam_gt (hB : IsSymmOn B V) {𝒞 : Finset (Finset (Fin n))}
    (h𝒞 : ∀ C ∈ 𝒞, ∃ x ∈ V, C = cellOn V qs x) {Lc : ℕ} (hL : 1 ≤ Lc)
    (hcard : ∀ C ∈ 𝒞, #C ≤ 1 + 8 * Lc) :
    sampleProb {M : Sample n | ∃ C ∈ 𝒞, 60 * Lc < lam B V qs C M} ≤
      n * (2 / 3 : ℝ) ^ (20 * Lc + 1) := by
  have hsub : {M : Sample n | ∃ C ∈ 𝒞, 60 * Lc < lam B V qs C M} ⊆
      ⋃ C ∈ 𝒞, {M | 20 * Lc + 1 ≤ queries B V qs C M} := by
    intro M hM
    obtain ⟨C, hC, hlam⟩ := hM
    simp only [Set.mem_iUnion]
    refine ⟨C, hC, ?_⟩
    have := hcard C hC
    have hlam' : 60 * Lc < #C + 2 * queries B V qs C M + 2 := hlam
    show 20 * Lc + 1 ≤ queries B V qs C M
    omega
  refine (sampleProb_mono hsub).trans ((sampleProb_biUnion_le _ _).trans ?_)
  have hterm : ∀ C ∈ 𝒞, sampleProb {M : Sample n | 20 * Lc + 1 ≤ queries B V qs C M} ≤
      (2 / 3 : ℝ) ^ (20 * Lc + 1) := by
    intro C hC
    obtain ⟨x, -, rfl⟩ := h𝒞 C hC
    have := hcard _ hC
    exact prob_queries_ge hB (isUnionOn_cellOn V qs x) (by omega)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_cells_le h𝒞) (by positivity)

/-! ### The mean of one cost (F4) -/

/-- The cost `λ f_a(λ)` of a cell with `c` points whose exploration makes `r` queries. -/
def costOf (a j c r : ℕ) : ℕ := (c + 2 * r + 2) * f a j (c + 2 * r + 2)

/-- `λ_C f_a(λ_C)` is the cost of `|C|` points and `r_C` queries. -/
theorem lam_mul_f (a j : ℕ) (C : Finset (Fin n)) (M : Sample n) :
    lam B V qs C M * f a j (lam B V qs C M) = costOf a j #C (queries B V qs C M) := rfl

/-- The cost grows with the number of queries. -/
theorem costOf_mono (a j c : ℕ) : Monotone (costOf a j c) := fun r r' h => by
  unfold costOf
  exact Nat.mul_le_mul (by omega) (f_mono a j (by omega))

/-- `b (5 u + 2) ≤ 4 b u`. -/
theorem b_five_mul_le (u : ℕ) : b (5 * u + 2) ≤ 4 * b u := by
  have h1 : b (5 * u + 2) ≤ b u + 3 := by
    unfold b
    refine Nat.clog_le_of_le_pow ?_
    have := add_two_le_two_pow_b u
    unfold b at this
    rw [pow_add]
    omega
  have := one_le_b u
  omega

/-- `lem::fourth`, step F4 (few queries): `2 u (5 u + 2) f_a(5 u + 2) ≤ u f_{4^j a + 4}(u)`
("for `r_C < 2|C|` use `λ_C ≤ 5|C| + 2`"). -/
theorem cost_small_le (a : ℕ) {j : ℕ} (hj : 1 ≤ j) (u : ℕ) :
    2 * u * costOf a j u (2 * u) ≤ u * f (4 ^ j * a + 4) j u := by
  have e : u + 2 * (2 * u) + 2 = 5 * u + 2 := by ring
  unfold costOf
  rw [e]
  have h1 : f a j (5 * u + 2) ≤ f (4 ^ j * a) j u := by
    unfold f
    refine Nat.pow_le_pow_right two_pos ?_
    calc a * b (5 * u + 2) ^ j ≤ a * (4 * b u) ^ j :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (b_five_mul_le u) j)
      _ = 4 ^ j * a * b u ^ j := by rw [mul_pow]; ring
  have h2 : 2 * (5 * u + 2) ≤ (u + 2) ^ 4 := by
    have e4 : (u + 2) ^ 4 = (u + 2) ^ 2 * (u + 2) ^ 2 := by ring
    have h3 : 4 * u + 4 ≤ (u + 2) ^ 2 := by nlinarith
    have h4 : 4 * (u + 2) ^ 2 ≤ (u + 2) ^ 2 * (u + 2) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  calc 2 * u * ((5 * u + 2) * f a j (5 * u + 2))
      = u * (2 * (5 * u + 2) * f a j (5 * u + 2)) := by ring
    _ ≤ u * ((u + 2) ^ 4 * f (4 ^ j * a) j u) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1)
    _ ≤ u * f (4 ^ j * a + 4) j u :=
        Nat.mul_le_mul_left _ (add_two_pow_mul_f_le (4 ^ j * a) 4 u hj)

/-- **`lem::fourth`, step F4**: the mean cost of one cell is at most
`|C| f_{4^j a + 4}(|C|) + K₁`, where `K₁` bounds the series
`∑_t (3t + 2) f_a(3t + 2) (2/3)^t` ("for the rest sum the exponential tail"). -/
theorem expect_cost_le (hB : IsSymmOn B V) {C : Finset (Fin n)} (hC : IsUnionOn V qs C)
    (a : ℕ) {j : ℕ} (hj : 1 ≤ j) {K₁ : ℝ}
    (hK₁ : ∀ m, ∑ t ∈ range m, (((3 * t + 2) * f a j (3 * t + 2) : ℕ) : ℝ) * (2 / 3 : ℝ) ^ t ≤
      K₁) :
    sampleExpect (fun M : Sample n => (costOf a j #C (queries B V qs C M) : ℝ)) ≤
      ((#C * f (4 ^ j * a + 4) j #C : ℕ) : ℝ) + K₁ := by
  have h := Random.wexpect_comp_le_sum_tail (w := Trials.weight (fun _ : Fin n => markRate))
    (Trials.weight_nonneg isRates_markRate) (fun M => queries B V qs C M) n
    (fun M => queries_le hB hC M) (fun t => (costOf a j #C t : ℝ)) (fun t => Nat.cast_nonneg _)
  refine le_trans h ?_
  have hterm : ∀ t ∈ range (n + 1), (costOf a j #C t : ℝ) *
      sampleProb {M : Sample n | t ≤ queries B V qs C M} ≤
        (if t < 2 * #C then (costOf a j #C (2 * #C) : ℝ) else 0) +
          (((3 * t + 2) * f a j (3 * t + 2) : ℕ) : ℝ) * (2 / 3 : ℝ) ^ t := by
    intro t _
    have hpos : (0 : ℝ) ≤ (((3 * t + 2) * f a j (3 * t + 2) : ℕ) : ℝ) * (2 / 3 : ℝ) ^ t := by
      positivity
    by_cases ht : t < 2 * #C
    · rw [ite_eq_left ht]
      have h1 : (costOf a j #C t : ℝ) ≤ costOf a j #C (2 * #C) := by
        exact_mod_cast costOf_mono a j #C ht.le
      have h2 := sampleProb_le_one {M : Sample n | t ≤ queries B V qs C M}
      have h3 := sampleProb_nonneg {M : Sample n | t ≤ queries B V qs C M}
      have h4 : (0 : ℝ) ≤ costOf a j #C (2 * #C) := Nat.cast_nonneg _
      nlinarith
    · rw [ite_eq_right ht, zero_add]
      have h1 : (costOf a j #C t : ℝ) ≤ (((3 * t + 2) * f a j (3 * t + 2) : ℕ) : ℝ) := by
        have : costOf a j #C t ≤ (3 * t + 2) * f a j (3 * t + 2) := by
          unfold costOf
          exact Nat.mul_le_mul (by omega) (f_mono a j (by omega))
        exact_mod_cast this
      exact mul_le_mul h1 (prob_queries_ge hB hC (not_lt.1 ht)) (sampleProb_nonneg _)
        (Nat.cast_nonneg _)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ (hK₁ (n + 1))
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : #((range (n + 1)).filter fun t => t < 2 * #C) ≤ 2 * #C := by
    refine (card_le_card fun t ht => ?_).trans (card_range (2 * #C)).le
    exact mem_range.2 (mem_filter.1 ht).2
  have h5 : #((range (n + 1)).filter fun t => t < 2 * #C) * costOf a j #C (2 * #C) ≤
      #C * f (4 ^ j * a + 4) j #C :=
    (Nat.mul_le_mul_right _ hcard).trans (cost_small_le a hj #C)
  exact_mod_cast h5

end Isolation

end GraphLinear
