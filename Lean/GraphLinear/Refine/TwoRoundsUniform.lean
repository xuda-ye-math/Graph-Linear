import GraphLinear.Random.Negligible
import GraphLinear.Refine.TwoRounds

/-!
# Two rounds of refinement at every edge probability

refinement prop::two_rounds in one explicit form valid for every `n` and every `p ∈ [0, 1]`: with
`s = n p (1 - p)`, the colouring after two full rounds is not discrete with probability at most
`C n³ exp(-c √s)`. For one pair `x ≠ y` and `s ≥ 1`:

* Step 1 (class sizes): every degree class of `G - {x, y}` has at most `C₂ n / √s` vertices
  except with probability `C n exp(-c n / √s)`.
* Step 2: equal second-round colours force, for every degree class of `G - {x, y}`, as many
  neighbours of `x` as of `y` in it (`classSum_degOff_eq_zero`); conditionally on `G - {x, y}`
  these equalities concern disjoint blocks, and the atom bound gives
  `exp(-min(a_k p (1 - p), 1) / 8)` for the class of size `a_k`.
* Step 3: classes of size at most `C₂ n / √s` give `∑ min(a_k p(1-p), 1) ≥ (n - 2) p (1-p) /
  (C₂ √s) ≥ √s / (2 C₂)`.

The union over the pairs gives the bound; for `s < 1` it is at least one. The form for
`n p ≥ 1`, `p ≤ 3/4` follows with `1 - p ≥ 1/4`. Steps 1 and 2 are the fields of
`TwoRoundsSteps`.
-/

namespace GraphLinear.Refine

open Finset Real GraphLinear.Random

variable {n : ℕ}

/-- The degree class of `k` in `G - {x, y}`: the vertices other than `x, y` of degree `k` in
`G - {x, y}`. -/
noncomputable def bucket (G : Graph n) (x y : Fin n) (k : ℕ) : Finset (Fin n) :=
  (others x y).filter (degOff G x y · = k)

/-- The pairs that avoid `x` and `y`; they expose `G - {x, y}`. -/
def avoidBlock (x y : Fin n) : Graph n := SimpleGraph.fromEdgeSet {e | x ∉ e ∧ y ∉ e}

theorem avoidBlock_adj {x y u w : Fin n} (hu : u ∈ others x y) (hw : w ∈ others x y)
    (huw : u ≠ w) : (avoidBlock x y).Adj u w := by
  rw [mem_others] at hu hw
  rw [avoidBlock, SimpleGraph.fromEdgeSet_adj]
  refine ⟨⟨?_, ?_⟩, huw⟩ <;> rw [Sym2.mem_iff] <;> push Not
  · exact ⟨hu.1.symm, hw.1.symm⟩
  · exact ⟨hu.2.symm, hw.2.symm⟩

/-- The degree classes of `G - {x, y}` are determined by the pairs avoiding `x` and `y`. -/
theorem determinedBy_bucket (x y : Fin n) (k : ℕ) :
    DeterminedBy (avoidBlock x y) (fun G => bucket G x y k) := by
  intro G H hGH
  have h : ∀ u ∈ others x y, degOff G x y u = degOff H x y u := fun u hu =>
    determinedBy_nbrCount (L := avoidBlock x y) (S := others x y) (u := u)
      (fun _ hw huw => avoidBlock_adj hu hw huw) id G H hGH
  exact filter_congr fun u hu => by rw [h u hu]

/-- The degree classes partition the `n - 2` vertices other than `x, y`. -/
theorem sum_card_bucket (G : Graph n) {x y : Fin n} (hxy : x ≠ y) :
    ∑ k ∈ range n, #(bucket G x y k) = n - 2 := by
  classical
  rw [← card_others hxy]
  symm
  refine card_eq_sum_card_fiberwise fun u _ => ?_
  rw [mem_coe, mem_range]
  have h1 : degOff G x y u ≤ #(others x y) := card_filter_le _ _
  have h2 : #(others x y) < n := by
    rw [card_others hxy]
    have := x.pos
    omega
  omega

/-- prop::two_rounds, step 3 (total separation, arithmetic): if `n - 2` points are split into
classes of sizes `a_k ≤ C₂ n / √s` with `s = n p (1 - p) ≥ 1` and `C₂ ≥ 1`, then
`∑_k min(a_k p (1 - p), 1) ≥ (n - 2) p (1 - p) / (C₂ √s)`. -/
theorem tr_separation {p C₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hC : 1 ≤ C₂)
    (hs : 1 ≤ n * p * (1 - p)) (a : ℕ → ℕ) (K : ℕ) (hsum : ∑ k ∈ range K, a k = n - 2)
    (ha : ∀ k, a k ≤ C₂ * n / √(n * p * (1 - p))) :
    (n - 2 : ℝ) * p * (1 - p) / (C₂ * √(n * p * (1 - p))) ≤
      ∑ k ∈ range K, min (a k * p * (1 - p)) 1 := by
  set s := (n : ℝ) * p * (1 - p) with hs_def
  have hq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hsqrt : 0 < √s := sqrt_pos.2 (by linarith)
  have hsq : √s * √s = s := mul_self_sqrt (by linarith)
  have hsqrt1 : 1 ≤ √s := by
    rw [show (1 : ℝ) = √1 by simp]
    exact sqrt_le_sqrt hs
  have hM : 1 ≤ C₂ * √s := by nlinarith
  have hM0 : 0 < C₂ * √s := by linarith
  have hmax : C₂ * n / √s * (p * (1 - p)) = C₂ * √s := by
    have e1 : C₂ * n / √s * (p * (1 - p)) = C₂ * s / √s := by
      rw [hs_def]
      ring
    rw [e1, div_eq_iff hsqrt.ne', mul_assoc, hsq]
  have hterm : ∀ k, (a k : ℝ) * p * (1 - p) / (C₂ * √s) ≤ min ((a k : ℝ) * p * (1 - p)) 1 := by
    intro k
    have h0 : 0 ≤ (a k : ℝ) * p * (1 - p) := by
      rw [mul_assoc]
      exact mul_nonneg (Nat.cast_nonneg _) hq.le
    refine le_min (div_le_self h0 hM) ?_
    rw [div_le_one hM0, mul_assoc, ← hmax]
    exact mul_le_mul_of_nonneg_right (ha k) hq.le
  have hcast : (n : ℝ) - 2 ≤ ((n - 2 : ℕ) : ℝ) := by
    rcases le_or_gt 2 n with h | h
    · rw [Nat.cast_sub h]
      simp
    · have : (n : ℝ) < 2 := by exact_mod_cast h
      have : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  calc (n - 2 : ℝ) * p * (1 - p) / (C₂ * √s)
      ≤ ((n - 2 : ℕ) : ℝ) * p * (1 - p) / (C₂ * √s) := by
        refine div_le_div_of_nonneg_right ?_ hM0.le
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hcast hq.le
    _ = ∑ k ∈ range K, (a k : ℝ) * p * (1 - p) / (C₂ * √s) := by
        rw [← hsum, Nat.cast_sum, sum_mul, sum_mul, sum_div]
    _ ≤ ∑ k ∈ range K, min ((a k : ℝ) * p * (1 - p)) 1 := sum_le_sum fun k _ => hterm k

/-- The steps of prop::two_rounds taken as hypotheses by the bounds below. -/
structure TwoRoundsSteps : Prop where
  /-- Step 1 (class sizes): with `s = n p (1 - p) ≥ 1`, every degree class of `G - {x, y}` has
  at most `C₂ n / √s` vertices except with probability `C n exp(-c n / √s)`. -/
  classSizes : ∃ C₂ C c : ℝ, 1 ≤ C₂ ∧ 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (p : ℝ), 0 < p → p < 1 →
    1 ≤ n * p * (1 - p) → ∀ x y : Fin n, x ≠ y →
      prob n p {G | ∃ k, C₂ * n / √(n * p * (1 - p)) < #(bucket G x y k)} ≤
        C * n * exp (-(c * n / √(n * p * (1 - p))))
  /-- Step 2 (independent classes): conditionally on `G - {x, y}`, the class equalities concern
  the disjoint blocks `{xu, yu : u ∈ bucket k}`, and the atom bound with parameter `p` bounds
  each by `exp(-min(a_k p (1 - p), 1) / 8)` with `a_k = |bucket k|`. -/
  conditional : ∀ {n : ℕ} {x y : Fin n}, x ≠ y → ∀ {p : ℝ}, 0 < p → p < 1 →
    ∀ (E : Set (Graph n)), DeterminedBy (avoidBlock x y) (· ∈ E) →
      prob n p {G | G ∈ E ∧ ∀ k, classSum G x y (degOff G x y) k = 0} ≤
        expect n p (fun G => E.indicator 1 G *
          exp (-(1 / 8) * ∑ k ∈ range n, min (#(bucket G x y k) * p * (1 - p)) 1))

/-- The class event of a pair is determined by the pairs avoiding it. -/
theorem determinedBy_smallClasses (x y : Fin n) (B : ℝ) :
    DeterminedBy (avoidBlock x y) (· ∈ {G : Graph n | ∀ k, (#(bucket G x y k) : ℝ) ≤ B}) := by
  intro G H hGH
  have h : ∀ k, bucket G x y k = bucket H x y k := fun k => determinedBy_bucket x y k G H hGH
  simp only [Set.mem_ofPred_eq, h]

/-- `p (1 - p) ≤ 1/4`. -/
theorem mul_one_sub_le_quarter (p : ℝ) : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]

namespace TwoRoundsSteps

variable (hT : TwoRoundsSteps)
include hT

/-- prop::two_rounds, one pair (steps 1–3): `Pr(c₂(x) = c₂(y)) ≤ C n exp(-c √(n p (1 - p)))`,
using `n / √s ≥ √s` and `(n - 2) / n ≥ 1/2`. -/
theorem tr_pair : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (p : ℝ), 0 < p → p < 1 →
    1 ≤ n * p * (1 - p) → ∀ x y : Fin n, x ≠ y →
    prob n p {G | rounds G 2 x = rounds G 2 y} ≤
      C * n * exp (-(c * √(n * p * (1 - p)))) := by
  obtain ⟨C₂, C, c, hC₂, hC, hc, hcls⟩ := hT.classSizes
  refine ⟨C + 1, min c (1 / (16 * C₂)), by linarith, lt_min hc (by positivity),
    fun n p hp0 hp1 hs x y hxy => ?_⟩
  set s := (n : ℝ) * p * (1 - p) with hs_def
  set c' := min c (1 / (16 * C₂)) with hc'_def
  have hq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hq4 := mul_one_sub_le_quarter p
  have hn4 : (4 : ℝ) ≤ n := by
    have : s ≤ n / 4 := by rw [hs_def, mul_assoc]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hsqrt : 0 < √s := sqrt_pos.2 (by linarith)
  have hsq : √s * √s = s := mul_self_sqrt (by linarith)
  have hsn : s ≤ n := by rw [hs_def, mul_assoc]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  set B := C₂ * n / √s with hB
  set E : Set (Graph n) := {G | ∀ k, (#(bucket G x y k) : ℝ) ≤ B} with hE
  have hsub : {G : Graph n | rounds G 2 x = rounds G 2 y} ⊆
      {G | ∃ k, C₂ * n / √(n * p * (1 - p)) < #(bucket G x y k)} ∪
        {G | G ∈ E ∧ ∀ k, classSum G x y (degOff G x y) k = 0} := by
    intro G hG
    by_cases hbig : ∃ k, C₂ * n / √(n * p * (1 - p)) < #(bucket G x y k)
    · exact Or.inl hbig
    · push Not at hbig
      exact Or.inr ⟨hbig, fun k => classSum_degOff_eq_zero hxy hG k⟩
  have hcond := hT.conditional hxy hp0 hp1 E (determinedBy_smallClasses x y B)
  have hsep : ∀ G, E.indicator 1 G *
      exp (-(1 / 8) * ∑ k ∈ range n, min (#(bucket G x y k) * p * (1 - p)) 1) ≤
      exp (-(√s / (16 * C₂))) := by
    intro G
    by_cases hG : G ∈ E
    · rw [Set.indicator_of_mem hG, Pi.one_apply, one_mul]
      refine exp_le_exp.2 ?_
      have h1 := tr_separation hp0 hp1 hC₂ hs (fun k => #(bucket G x y k)) n
        (sum_card_bucket G hxy) (fun k => hG k)
      have h2 : √s / (2 * C₂) ≤ (n - 2 : ℝ) * p * (1 - p) / (C₂ * √s) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have e : (n - 2 : ℝ) * p * (1 - p) = s - 2 * (p * (1 - p)) := by rw [hs_def]; ring
        rw [e]
        have hs2 : 2 * (p * (1 - p)) ≤ s / 2 := by
          rw [hs_def, mul_assoc]
          nlinarith
        nlinarith [mul_pos hsqrt (by linarith : (0 : ℝ) < C₂)]
      have h3 : √s / (16 * C₂) = (1 / 8) * (√s / (2 * C₂)) := by ring
      rw [h3]
      nlinarith
    · rw [Set.indicator_of_notMem hG, zero_mul]
      exact (exp_pos _).le
  have hcls' := hcls n p hp0 hp1 hs x y hxy
  have hA : C * n * exp (-(c * n / √s)) ≤ C * n * exp (-(c' * √s)) := by
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have h1 : √s ≤ n / √s := by
      rw [le_div_iff₀ hsqrt, hsq]
      exact hsn
    have h2 : c' * √s ≤ c * √s := mul_le_mul_of_nonneg_right (min_le_left _ _) hsqrt.le
    have h3 : c * √s ≤ c * (n / √s) := mul_le_mul_of_nonneg_left h1 hc.le
    have h4 : c * (n / √s) = c * n / √s := by ring
    linarith
  have hBnd : exp (-(√s / (16 * C₂))) ≤ n * exp (-(c' * √s)) := by
    have h1 : exp (-(√s / (16 * C₂))) ≤ exp (-(c' * √s)) := by
      refine exp_le_exp.2 ?_
      have : c' * √s ≤ (1 / (16 * C₂)) * √s :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hsqrt.le
      have e : √s / (16 * C₂) = (1 / (16 * C₂)) * √s := by ring
      linarith
    nlinarith [exp_pos (-(c' * √s))]
  calc prob n p {G | rounds G 2 x = rounds G 2 y}
      ≤ prob n p ({G | ∃ k, C₂ * n / √(n * p * (1 - p)) < #(bucket G x y k)} ∪
          {G | G ∈ E ∧ ∀ k, classSum G x y (degOff G x y) k = 0}) :=
        prob_mono hp0.le hp1.le hsub
    _ ≤ _ := prob_union_le hp0.le hp1.le _ _
    _ ≤ C * n * exp (-(c * n / √s)) + exp (-(√s / (16 * C₂))) :=
        add_le_add hcls' (hcond.trans (expect_le_of_le hp0.le hp1.le hsep))
    _ ≤ C * n * exp (-(c' * √s)) + n * exp (-(c' * √s)) := add_le_add hA hBnd
    _ = (C + 1) * n * exp (-(c' * √s)) := by ring

/-- prop::two_rounds, explicit form for every `n` and every `p ∈ [0, 1]`: the probability that
two full rounds leave a repeated colour is at most `C n³ exp(-c √(n p (1 - p)))` (a union over
the pairs; for `n p (1 - p) ≤ 1` the bound is at least one since `C ≥ e^c`). -/
theorem two_rounds : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
    prob n p {G : Graph n | ¬ IsDiscrete (rounds G 2)} ≤
      C * n ^ 3 * exp (-(c * √(n * p * (1 - p)))) := by
  obtain ⟨C₀, c, hC₀, hc, hpair⟩ := hT.tr_pair
  refine ⟨C₀ + exp c, c, by positivity, hc, fun n p hp0 hp1 => ?_⟩
  set s := (n : ℝ) * p * (1 - p) with hs_def
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : {G : Graph 0 | ¬ IsDiscrete (rounds G 2)} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro a
      exact a.elim0
    rw [h0, prob_empty]
    simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hs1 : s ≤ 1
  · have hsqrt : √s ≤ 1 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact sqrt_le_sqrt hs1
    have hb : 1 ≤ (C₀ + exp c) * n ^ 3 * exp (-(c * √s)) := by
      have h1 : 1 ≤ exp c * exp (-(c * √s)) := by
        rw [← exp_add]
        exact one_le_exp (by nlinarith)
      have h2 : (1 : ℝ) ≤ n ^ 3 := one_le_pow₀ hn1
      have h3 : 0 ≤ C₀ * n ^ 3 * exp (-(c * √s)) := by positivity
      nlinarith [exp_pos (-(c * √s)), exp_pos c]
    exact (prob_le_one hp0 hp1 _).trans hb
  · push Not at hs1
    have hp0' : 0 < p := by
      by_contra h
      have hp : p = 0 := by linarith
      rw [hs_def, hp] at hs1
      norm_num at hs1
    have hp1' : p < 1 := by
      by_contra h
      have hp : p = 1 := by linarith
      rw [hs_def, hp] at hs1
      norm_num at hs1
    set S := (univ : Finset (Fin n × Fin n)).filter (fun xy => xy.1 ≠ xy.2)
    have hsub : {G : Graph n | ¬ IsDiscrete (rounds G 2)} ⊆
        ⋃ xy ∈ S, {G | rounds G 2 xy.1 = rounds G 2 xy.2} := by
      intro G hG
      obtain ⟨x, y, hxy, h⟩ := not_isDiscrete_iff.1 hG
      simp only [Set.mem_iUnion]
      exact ⟨(x, y), mem_filter.2 ⟨mem_univ _, hxy⟩, h⟩
    calc prob n p {G : Graph n | ¬ IsDiscrete (rounds G 2)}
        ≤ prob n p (⋃ xy ∈ S, {G | rounds G 2 xy.1 = rounds G 2 xy.2}) :=
          prob_mono hp0 hp1 hsub
      _ ≤ ∑ xy ∈ S, prob n p {G | rounds G 2 xy.1 = rounds G 2 xy.2} :=
          prob_biUnion_le hp0 hp1 _ _
      _ ≤ ∑ _xy ∈ S, C₀ * n * exp (-(c * √s)) :=
          sum_le_sum fun xy hxy => hpair n p hp0' hp1' hs1.le xy.1 xy.2 (mem_filter.1 hxy).2
      _ ≤ ∑ _xy : Fin n × Fin n, C₀ * n * exp (-(c * √s)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = n ^ 2 * (C₀ * n * exp (-(c * √s))) := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (C₀ + exp c) * n ^ 3 * exp (-(c * √s)) := by
          have h3 : 0 ≤ n ^ 3 * exp (-(c * √s)) := by positivity
          nlinarith [exp_pos c]

/-- prop::two_rounds for `n p ≥ 1` and `p ≤ 3/4`: the probability is
at most `C n³ exp(-c √(n p))` (from `two_rounds` with `1 - p ≥ 1/4`). -/
theorem two_rounds_np : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (p : ℝ), 1 ≤ n * p →
    p ≤ 3 / 4 →
    prob n p {G : Graph n | ¬ IsDiscrete (rounds G 2)} ≤ C * n ^ 3 * exp (-(c * √(n * p))) := by
  obtain ⟨C, c, hC, hc, h⟩ := hT.two_rounds
  refine ⟨C, c / 2, hC, by positivity, fun n p hnp hp => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp0 : 0 ≤ p := by
    by_contra h0
    push Not at h0
    nlinarith
  refine (h n p hp0 (by linarith)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
  have h1 : n * p / 4 ≤ n * p * (1 - p) := by nlinarith
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
  have h2 : √(n * p) / 2 ≤ √(n * p * (1 - p)) := by
    rw [← h4, ← Real.sqrt_div (by positivity)]
    exact sqrt_le_sqrt h1
  have := mul_le_mul_of_nonneg_left h2 hc.le
  linarith

end TwoRoundsSteps

/-- prop::two_rounds at a fixed `p ∈ (0, 1)`: the failure probability absorbs any worst-case
cost of the form `exp(K b^j)`. -/
theorem two_rounds_absorb (p : ℝ) (h0 : 0 < p) (h1 : p < 1) (K : ℝ) (j : ℕ) : ∃ N₀ : ℕ,
    ∀ n ≥ N₀, exp (K * (Scales.b n : ℝ) ^ j) *
      prob n p {G : Graph n | ¬ IsDiscrete (rounds G 2)} ≤ 1 := by
  obtain ⟨c, hc, N₁, h₁⟩ := exists_prob_not_isDiscrete_rounds_two_le h0 h1
  obtain ⟨N₂, h₂⟩ := Scales.exists_b_pow_le (2 * (j + 1))
  obtain ⟨N₃, h₃⟩ := Scales.exists_le_mul_b K hc
  refine ⟨max (max N₁ N₂) N₃, fun n hn => ?_⟩
  set B := (Scales.b n : ℝ)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hK := h₃ n (by omega)
  have hbn := h₂ n (by omega)
  have hsq : B ^ (j + 1) ≤ √n := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ B ^ (j + 1))]
    refine sqrt_le_sqrt ?_
    rw [← pow_mul, mul_comm]
    exact hbn
  have hexp : K * B ^ j ≤ c * √n := by
    calc K * B ^ j ≤ c * B * B ^ j := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = c * B ^ (j + 1) := by ring
      _ ≤ c * √n := mul_le_mul_of_nonneg_left hsq hc.le
  calc exp (K * B ^ j) * prob n p {G : Graph n | ¬ IsDiscrete (rounds G 2)}
      ≤ exp (K * B ^ j) * exp (-(c * √n)) :=
        mul_le_mul_of_nonneg_left (h₁ n (by omega)) (exp_pos _).le
    _ = exp (K * B ^ j - c * √n) := by rw [← exp_add, ← sub_eq_add_neg]
    _ ≤ exp 0 := exp_le_exp.2 (by linarith)
    _ = 1 := exp_zero

end GraphLinear.Refine
