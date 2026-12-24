import GraphLinear.Refine.TwoRoundsUniform

/-!
# The degree classes of `G(n, p) - {x, y}` are small: explicit form

refinement prop::two_rounds, step 1. With `s = n p (1 - p) ≥ 1`, every degree class of
`G - {x, y}` has at most `256 n / √s` vertices except with probability `n exp(-32 n / √s)`.

The union bound over the degrees and the `t`-sets gives `n (e (n - 2) β / t)^t` with
`β = 2 / √((n - 2 - t) p (1 - p))`. Take `t = min(⌊256 n / √s⌋ + 1, ⌊(n - 2)/2⌋)`. Then
`n - 2 - t ≥ n / 4`, so `β ≤ 4 / √s`, and `√s · t ≥ 32 n`: in the first case `t > 256 n / √s`;
in the second `t ≥ n / 8` and `√s > 256`, since otherwise `256 n / √s ≥ n - 2` and the event is
empty (a class has at most `n - 2` vertices). Hence `e (n - 2) β / t ≤ e / 8 ≤ e⁻¹` and the
bound is `n e^{-t} ≤ n exp(-32 n / √s)`.

The one-sided tail of the outline (vertices of a part `S`, with the other part `S'` exposed) is
proved by the same first-moment argument, with `(e μ / s)^s` decreasing on `[μ, ∞)`.
-/

namespace GraphLinear.Refine

open Finset Real GraphLinear.Random

variable {n : ℕ} {p : ℝ}

/-- prop::two_rounds, step 1, explicit form: with `s = n p (1 - p) ≥ 1`, some degree class of
`G - {x, y}` has more than `256 n / √s` vertices with probability at most
`n exp(-32 n / √s)`. -/
theorem prob_large_bucket_le (hp0 : 0 < p) (hp1 : p < 1) (hs : 1 ≤ n * p * (1 - p))
    {x y : Fin n} (hxy : x ≠ y) :
    prob n p {G | ∃ k, 256 * n / √(n * p * (1 - p)) < #(bucket G x y k)} ≤
      n * exp (-(32 * n / √(n * p * (1 - p)))) := by
  have hq0 : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hq4 := mul_one_sub_le_quarter p
  have hs0 : 0 < (n : ℝ) * p * (1 - p) := by linarith
  have hn4R : (4 : ℝ) ≤ n := by
    have : (n : ℝ) * p * (1 - p) = n * (p * (1 - p)) := by ring
    nlinarith
  have hn4 : 4 ≤ n := by exact_mod_cast hn4R
  set σ := √(n * p * (1 - p)) with hσ
  have hσ2 : σ * σ = n * p * (1 - p) := Real.mul_self_sqrt hs0.le
  have hσ1 : 1 ≤ σ := by
    rw [hσ, Real.le_sqrt (by norm_num) hs0.le]
    linarith
  have hσ0 : 0 < σ := by linarith
  set a := 256 * (n : ℝ) / σ with ha
  have ha0 : 0 ≤ a := by positivity
  by_cases hbig : (n : ℝ) - 2 ≤ a
  · have hempty : {G : Graph n | ∃ k, a < #(bucket G x y k)} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro k
      have h1 : #(bucket G x y k) ≤ n - 2 := (card_filter_le _ _).trans (card_others hxy).le
      have h2 : ((#(bucket G x y k) : ℕ) : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega)] at h2
      push_cast at h2
      linarith
    rw [hempty, prob_empty]
    positivity
  push Not at hbig
  have hσ256 : 256 < σ := by
    have h1 : 256 * (n : ℝ) / σ < n := by linarith
    rw [div_lt_iff₀ hσ0] at h1
    nlinarith
  set t := min (⌊a⌋₊ + 1) ((n - 2) / 2) with ht
  have htle := min_le_right (⌊a⌋₊ + 1) ((n - 2) / 2)
  have ht1 : 1 ≤ t := le_min (by omega) (by omega)
  have ht3 : t + 3 ≤ n := by omega
  have ht4 : n ≤ 4 * (n - 2 - t) := by omega
  have htR : (0 : ℝ) < t := by exact_mod_cast ht1
  have hσt : 32 * (n : ℝ) ≤ σ * t := by
    rcases min_choice (⌊a⌋₊ + 1) ((n - 2) / 2) with h | h
    · rw [← ht] at h
      have h1 : a < t := by
        rw [h]
        push_cast
        exact Nat.lt_floor_add_one a
      have h2 : σ * a = 256 * n := by
        rw [ha, mul_div_cancel₀ _ hσ0.ne']
      nlinarith
    · rw [← ht] at h
      have h1 : n ≤ 8 * t := by
        rw [h]
        omega
      have h1' : (n : ℝ) ≤ 8 * t := by exact_mod_cast h1
      nlinarith
  have hsub : {G : Graph n | ∃ k, a < #(bucket G x y k)} ⊆
      {G | ∃ k, t ≤ #((others x y).filter (degOff G x y · = k))} := by
    rintro G ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : ⌊a⌋₊ < #(bucket G x y k) := (Nat.floor_lt ha0).2 hk
    have h2 : t ≤ ⌊a⌋₊ + 1 := min_le_left _ _
    exact h2.trans h1
  refine (prob_mono hp0.le hp1.le hsub).trans
    ((prob_exists_large_class_le hp0 hp1 hxy ht1 ht3).trans ?_)
  set β := 2 / √(((n - 2 - t : ℕ) : ℝ) * p * (1 - p)) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβσ : β ≤ 4 / σ := by
    have hm : (n : ℝ) * p * (1 - p) / 4 ≤ ((n - 2 - t : ℕ) : ℝ) * p * (1 - p) := by
      have h1 : (n : ℝ) ≤ 4 * ((n - 2 - t : ℕ) : ℝ) := by exact_mod_cast ht4
      have e1 : (n : ℝ) * p * (1 - p) = n * (p * (1 - p)) := by ring
      have e2 : ((n - 2 - t : ℕ) : ℝ) * p * (1 - p) = ((n - 2 - t : ℕ) : ℝ) * (p * (1 - p)) := by
        ring
      rw [e1, e2]
      nlinarith
    have hsqrt : σ / 2 ≤ √(((n - 2 - t : ℕ) : ℝ) * p * (1 - p)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith
    have hpos : 0 < √(((n - 2 - t : ℕ) : ℝ) * p * (1 - p)) := by linarith
    rw [hβ, div_le_div_iff₀ hpos hσ0]
    linarith
  have he0 := Real.exp_pos 1
  have he := Real.exp_one_lt_d9
  have hratio : exp 1 * ((n - 2 : ℕ) : ℝ) * β / t ≤ exp (-1) := by
    have hn2 : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
    have h1 : ((n - 2 : ℕ) : ℝ) * β ≤ n * (4 / σ) :=
      mul_le_mul hn2 hβσ hβ0 (Nat.cast_nonneg _)
    have h2 : (n : ℝ) * (4 / σ) ≤ t / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ hσ0 (by norm_num)]
      linarith
    have h3 : exp 1 * ((n - 2 : ℕ) : ℝ) * β / t ≤ exp 1 / 8 := by
      rw [div_le_div_iff₀ htR (by norm_num), mul_assoc]
      have := mul_le_mul_of_nonneg_left (h1.trans h2) he0.le
      nlinarith
    have h4 : exp 1 / 8 ≤ exp (-1) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by norm_num) he0]
      nlinarith
    exact h3.trans h4
  have h5 := cast_choose_mul_pow_le (n - 2) t hβ0
  have h6 : (exp 1 * ((n - 2 : ℕ) : ℝ) * β / t) ^ t ≤ (exp (-1)) ^ t :=
    pow_le_pow_left₀ (by positivity) hratio t
  have h7 : (exp (-1)) ^ t = exp (-(t : ℝ)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have h8 : exp (-(t : ℝ)) ≤ exp (-(32 * n / σ)) := by
    refine exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ hσ0]
    linarith
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  exact h5.trans (h6.trans (h7 ▸ h8))

/-- `s ↦ (e μ / s)^s` decreases on `[μ, ∞)`: for `0 < μ ≤ t ≤ m`,
`(e μ / m)^m ≤ (e μ / t)^t`. -/
theorem pow_le_rpow_of_le {μ t : ℝ} (hμ : 0 < μ) (hμt : μ ≤ t) {m : ℕ} (htm : t ≤ m) :
    (exp 1 * μ / m) ^ m ≤ (exp 1 * μ / t) ^ t := by
  have ht0 : 0 < t := lt_of_lt_of_le hμ hμt
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le ht0 htm
  have hb1 : 0 < exp 1 * μ / m := by positivity
  have hb2 : 0 < exp 1 * μ / t := by positivity
  rw [← Real.exp_log (pow_pos hb1 m), Real.log_pow, Real.rpow_def_of_pos hb2]
  refine exp_le_exp.2 ?_
  rw [Real.log_div (by positivity) hm0.ne', Real.log_div (by positivity) ht0.ne',
    Real.log_mul (exp_pos 1).ne' hμ.ne', Real.log_exp]
  have hlog : 1 - t / m ≤ log m - log t := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hm0 ht0)
    rwa [inv_div, Real.log_div hm0.ne' ht0.ne'] at this
  have hμt' : log μ ≤ log t := Real.log_le_log hμ hμt
  have h1 : (m : ℝ) * (1 - t / m) = m - t := by field_simp
  have h2 : (m : ℝ) * (1 - t / m) ≤ m * (log m - log t) := mul_le_mul_of_nonneg_left hlog hm0.le
  nlinarith [mul_nonneg (sub_nonneg.2 htm) (sub_nonneg.2 hμt')]

/-- prop::two_rounds, step 1, one side: split the vertices other than `x, y` into `S` and `S'`.
The number of vertices of `S` of degree `k` in `G - {x, y}` is at least `t ≥ μ` with probability
at most `(e μ / t)^t`, where `μ ≥ |S| β` and `β = 2 / √(|S'| p (1 - p))`. A set `T ⊆ S` of
`m = ⌈t⌉` vertices has all degrees equal to `k` with probability at most `β^m`; the union over
the `m`-subsets of `S` gives `C(|S|, m) β^m ≤ (e |S| β / m)^m ≤ (e μ / t)^t`. -/
theorem tr_side_tail {x y : Fin n} (S S' : Finset (Fin n)) (hSS' : Disjoint S S')
    (hcov : S ∪ S' = others x y) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hS' : 1 ≤ #S') (k : ℕ)
    {μ t : ℝ} (hμ : #S * (2 / √(#S' * p * (1 - p))) ≤ μ) (hμt : μ ≤ t) (ht : 0 < t) :
    prob n p {G | t ≤ #(S.filter (fun u => degOff G x y u = k))} ≤ (exp 1 * μ / t) ^ t := by
  classical
  set β := 2 / √(#S' * p * (1 - p)) with hβ
  have hq : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  have hS'R : (1 : ℝ) ≤ #S' := by exact_mod_cast hS'
  have hS'0 : (0 : ℝ) < #S' * p * (1 - p) := by
    have e : (#S' : ℝ) * p * (1 - p) = #S' * (p * (1 - p)) := by ring
    rw [e]
    positivity
  have hβ0 : 0 < β := div_pos two_pos (Real.sqrt_pos.2 hS'0)
  rcases Nat.eq_zero_or_pos #S with hS0 | hS0
  · have hμ0 : 0 ≤ μ := le_trans (by rw [hS0]; simp) hμ
    have hempty : {G : Graph n | t ≤ #(S.filter (fun u => degOff G x y u = k))} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [card_eq_zero.1 hS0, filter_empty, card_empty, Nat.cast_zero]
      exact ht
    rw [hempty, prob_empty]
    exact Real.rpow_nonneg (by positivity) _
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  set m := ⌈t⌉₊ with hm
  have htm : t ≤ m := Nat.le_ceil t
  have hsub : {G : Graph n | t ≤ #(S.filter (fun u => degOff G x y u = k))} ⊆
      ⋃ T ∈ powersetCard m S, {G | ∀ u ∈ T, degOff G x y u = k} := by
    intro G hG
    have hG' : m ≤ #(S.filter (fun u => degOff G x y u = k)) := Nat.ceil_le.2 hG
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hG'
    simp only [Set.mem_iUnion, mem_powersetCard]
    exact ⟨T, ⟨hTsub.trans (filter_subset _ _), hTcard⟩,
      fun u hu => (mem_filter.1 (hTsub hu)).2⟩
  refine (prob_mono h0.le h1.le hsub).trans ((prob_biUnion_le h0.le h1.le _ _).trans ?_)
  have hterm : ∀ T ∈ powersetCard m S,
      prob n p {G | ∀ u ∈ T, degOff G x y u = k} ≤ β ^ m := by
    intro T hT
    obtain ⟨hTS, hTm⟩ := mem_powersetCard.1 hT
    have hTo : T ⊆ others x y := hTS.trans (hcov ▸ subset_union_left)
    have hS'sub : S' ⊆ others x y \ T := by
      intro u hu
      rw [mem_sdiff]
      exact ⟨hcov ▸ mem_union_right _ hu,
        fun huT => Finset.disjoint_left.1 hSS' (hTS huT) hu⟩
    have hcard : #S' ≤ #(others x y \ T) := card_le_card hS'sub
    refine (prob_forall_degOff_eq_le h0 h1 hTo (hS'.trans hcard) k).trans ?_
    rw [hTm]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    refine div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hS'0)
      (Real.sqrt_le_sqrt ?_)
    have hc : (#S' : ℝ) ≤ #(others x y \ T) := by exact_mod_cast hcard
    have e1 : (#S' : ℝ) * p * (1 - p) = #S' * (p * (1 - p)) := by ring
    have e2 : (#(others x y \ T) : ℝ) * p * (1 - p) = #(others x y \ T) * (p * (1 - p)) := by
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hc hq.le
  calc ∑ T ∈ powersetCard m S, prob n p {G | ∀ u ∈ T, degOff G x y u = k}
      ≤ ∑ _T ∈ powersetCard m S, β ^ m := sum_le_sum hterm
    _ = ((#S).choose m : ℝ) * β ^ m := by rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ (exp 1 * #S * β / m) ^ m := cast_choose_mul_pow_le _ _ hβ0.le
    _ ≤ (exp 1 * μ / m) ^ m := by
        refine pow_le_pow_left₀ (by positivity) ?_ m
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hμ (exp_pos 1).le
    _ ≤ (exp 1 * μ / t) ^ t := pow_le_rpow_of_le hμ0 hμt htm

/-- Field `TwoRoundsSteps.classSizes`: with `s = n p (1 - p) ≥ 1`, every degree class of
`G - {x, y}` has at most `C₂ n / √s` vertices except with probability `C n exp(-c n / √s)`;
here `C₂ = 256`, `C = 1` and `c = 32`. -/
theorem tr_classSizes : ∃ C₂ C c : ℝ, 1 ≤ C₂ ∧ 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (p : ℝ), 0 < p →
    p < 1 → 1 ≤ n * p * (1 - p) → ∀ x y : Fin n, x ≠ y →
      prob n p {G | ∃ k, C₂ * n / √(n * p * (1 - p)) < #(bucket G x y k)} ≤
        C * n * exp (-(c * n / √(n * p * (1 - p)))) := by
  refine ⟨256, 1, 32, by norm_num, one_pos, by norm_num, fun n p hp0 hp1 hs x y hxy => ?_⟩
  rw [one_mul]
  exact prob_large_bucket_le hp0 hp1 hs hxy

end GraphLinear.Refine
