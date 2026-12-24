import GraphLinear.Disparity.Defs

/-!
# Comparing supports through a sample

`disparity lem::pool`. Fixed sets `S x ⊆ Fin n` (`x` in an index type `κ`), a fixed candidate
relation `cand` that compares only sets of equal size (`hsize`), and one sample `M` in which
every point is missed independently with probability `ρ = 1/100`. The pooled count `Z_x`
(`pooled`) is `2 |S_x|` if `S_x` has no sampled point, and otherwise the largest `|S_x △ S_y|`
over the candidates `y` of `x` with the same sampled intersection. It bounds `|S_x △ S_y|` for
every such candidate (`card_symmDiff_le_pooled`); its tail is
`Pr(Z_x ≥ t) ≤ 1[2|S_x| ≥ t] ρ^{|S_x|} + k_x ρ^t ≤ (1 + √k_x) ρ^{t/2}` (`pool_tail`,
`pool_tail_sqrt`), its maximum is controlled by the union bound (`pool_max`), and
`E f_a(Z_x) ≤ C_a (1 + √k_x)` (`pool_expect`).
-/

namespace GraphLinear.Disparity

open Finset Blocks Samples Scales

variable {n : ℕ}

variable {κ : Type*} [Fintype κ]

/-- `lem::pool`: the pooled count `Z_x`. -/
def pooled (S : κ → Finset (Fin n)) (cand : κ → κ → Prop) [DecidableRel cand] (M : Sample n)
    (x : κ) : ℕ :=
  if hit M (S x) = ∅ then 2 * #(S x)
  else (univ.filter fun y => cand x y ∧ hit M (S y) = hit M (S x)).sup
    fun y => #(symmDiff (S x) (S y))

private theorem card_symmDiff_le_add (A B : Finset (Fin n)) : #(symmDiff A B) ≤ #A + #B :=
  (card_le_card (symmDiff_le_sup (a := A) (b := B))).trans (card_union_le A B)

/-- **`lem::pool`, the deterministic part**: `Z_x` bounds `|S_x △ S_y|` for every candidate
`y` with the same sampled intersection ("in the empty case the assigned value bounds the
difference even for disjoint sets"). -/
theorem card_symmDiff_le_pooled {S : κ → Finset (Fin n)} {cand : κ → κ → Prop}
    [DecidableRel cand] (hsize : ∀ x y, cand x y → #(S y) = #(S x)) (M : Sample n) {x y : κ}
    (hc : cand x y) (hM : hit M (S y) = hit M (S x)) :
    #(symmDiff (S x) (S y)) ≤ pooled S cand M x := by
  unfold pooled
  split_ifs with h0
  · have := card_symmDiff_le_add (S x) (S y)
    have := hsize x y hc
    omega
  · exact le_sup (f := fun y => #(symmDiff (S x) (S y))) (mem_filter.2 ⟨mem_univ _, hc, hM⟩)

/-- The pooled count is at most `2 |S_x|`. -/
theorem pooled_le {S : κ → Finset (Fin n)} {cand : κ → κ → Prop} [DecidableRel cand]
    (hsize : ∀ x y, cand x y → #(S y) = #(S x)) (M : Sample n) (x : κ) :
    pooled S cand M x ≤ 2 * #(S x) := by
  unfold pooled
  split_ifs with h0
  · exact le_rfl
  · refine Finset.sup_le fun y hy => ?_
    have := card_symmDiff_le_add (S x) (S y)
    have := hsize x y (mem_filter.1 hy).2.1
    omega

/-- A set of `k` points is missed entirely with probability `ρ^k`, `ρ = 1/100`. -/
theorem sampleProb_miss (A : Finset (Fin n)) :
    sampleProb {M : Sample n | ∀ v ∈ A, M v = false} = (1 / 100) ^ #A := by
  have h := Trials.prob_biInter_of_disjoint (fun _ : Fin n => markRate) A
    (fun v => ({v} : Set (Fin n))) (fun u _ v _ huv => Set.disjoint_singleton.2 huv)
    (fun v => {M : Sample n | M v = false})
    (fun v _ x y hxy => by
      show (x v = false) = (y v = false)
      rw [hxy v (Set.mem_singleton v)])
  have e : {M : Sample n | ∀ v ∈ A, M v = false} = ⋂ v ∈ A, {M : Sample n | M v = false} := by
    ext M
    simp
  unfold sampleProb
  rw [e, h]
  have h1 : ∀ v, Trials.prob (fun _ : Fin n => markRate) {M : Sample n | M v = false} =
      1 / 100 := by
    intro v
    have e2 : {M : Sample n | M v = false} = {M : Sample n | M v = true}ᶜ := by
      ext M
      simp
    rw [e2, Trials.prob_compl, Trials.prob_coord]
    unfold markRate
    norm_num
  rw [prod_congr rfl fun v _ => h1 v, prod_const]

/-- **`lem::pool`, the tail**: `Pr(Z_x ≥ t) ≤ 1[2|S_x| ≥ t] ρ^{|S_x|} + k_x ρ^t` for `t ≥ 1`,
where `k_x` bounds the number of candidates meeting `S_x`. ("When the intersection is
nonempty, any matching candidate must meet `S_x`, and its entire symmetric difference must be
missed.") -/
theorem pool_tail (S : κ → Finset (Fin n)) (cand : κ → κ → Prop) [DecidableRel cand] (x : κ)
    (k : ℕ) (hk : #(univ.filter fun y => cand x y ∧ (S x ∩ S y).Nonempty) ≤ k) {t : ℕ}
    (ht : 1 ≤ t) :
    sampleProb {M | t ≤ pooled S cand M x} ≤
      (if t ≤ 2 * #(S x) then (1 / 100 : ℝ) ^ #(S x) else 0) + k * (1 / 100 : ℝ) ^ t := by
  classical
  set Y := univ.filter fun y => cand x y ∧ (S x ∩ S y).Nonempty ∧
    t ≤ #(symmDiff (S x) (S y)) with hY
  have hsub : {M : Sample n | t ≤ pooled S cand M x} ⊆
      {M | t ≤ 2 * #(S x) ∧ ∀ v ∈ S x, M v = false} ∪
        ⋃ y ∈ Y, {M | ∀ v ∈ symmDiff (S x) (S y), M v = false} := by
    intro M hM
    change t ≤ pooled S cand M x at hM
    unfold pooled at hM
    by_cases h0 : hit M (S x) = ∅
    · left
      rw [ite_eq_left h0] at hM
      refine ⟨hM, fun v hv => ?_⟩
      by_contra hc
      have : v ∈ hit M (S x) := mem_filter.2 ⟨hv, by simpa using hc⟩
      rw [h0] at this
      exact absurd this (notMem_empty v)
    · right
      rw [ite_eq_right h0] at hM
      obtain ⟨y, hy, hty⟩ := (Finset.le_sup_iff (by rw [Nat.bot_eq_zero]; omega : (⊥ : ℕ) < t)).1 hM
      rw [mem_filter] at hy
      obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 h0
      have hvx : v ∈ S x := (mem_filter.1 hv).1
      have hvy : v ∈ S y := by
        rw [← hy.2.2] at hv
        exact (mem_filter.1 hv).1
      refine Set.mem_iUnion₂.2 ⟨y, mem_filter.2 ⟨mem_univ _, hy.2.1,
        ⟨v, mem_inter.2 ⟨hvx, hvy⟩⟩, hty⟩, fun u hu => ?_⟩
      by_contra hc
      have hMu : M u = true := by simpa using hc
      rcases mem_symmDiff.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : u ∈ hit M (S x) := mem_filter.2 ⟨h1, hMu⟩
        rw [← hy.2.2] at this
        exact h2 (mem_filter.1 this).1
      · have : u ∈ hit M (S y) := mem_filter.2 ⟨h1, hMu⟩
        rw [hy.2.2] at this
        exact h2 (mem_filter.1 this).1
  refine (sampleProb_mono hsub).trans ((sampleProb_union_le _ _).trans (add_le_add ?_ ?_))
  · by_cases h : t ≤ 2 * #(S x)
    · rw [ite_eq_left h]
      exact (sampleProb_mono (show {M : Sample n | t ≤ 2 * #(S x) ∧ ∀ v ∈ S x, M v = false} ⊆
        {M | ∀ v ∈ S x, M v = false} from fun M hM => hM.2)).trans (sampleProb_miss (S x)).le
    · rw [ite_eq_right h]
      have e : {M : Sample n | t ≤ 2 * #(S x) ∧ ∀ v ∈ S x, M v = false} = ∅ := by
        ext M
        simp [h]
      rw [e]
      unfold sampleProb Trials.prob
      rw [Random.wprob_empty]
  · refine (sampleProb_biUnion_le Y _).trans ?_
    calc ∑ y ∈ Y, sampleProb {M : Sample n | ∀ v ∈ symmDiff (S x) (S y), M v = false}
        ≤ ∑ y ∈ Y, (1 / 100 : ℝ) ^ t := sum_le_sum fun y hy => by
          rw [sampleProb_miss]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.1 hy).2.2.2
      _ = #Y * (1 / 100 : ℝ) ^ t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ k * (1 / 100 : ℝ) ^ t := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : #Y ≤ k := (card_le_card fun y hy => by
            rw [mem_filter] at hy ⊢
            exact ⟨hy.1, hy.2.1, hy.2.2.1⟩).trans hk
          exact_mod_cast h1

/-- `√k ≤ k` for a natural number `k`. -/
theorem sqrt_natCast_le (k : ℕ) : Real.sqrt k ≤ k := by
  rw [Real.sqrt_le_iff]
  refine ⟨Nat.cast_nonneg k, ?_⟩
  have : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  exact_mod_cast this

/-- **`lem::pool`, the tail in the form that is summed**:
`Pr(Z_x ≥ t) ≤ ρ^{t/2} + min(1, k_x ρ^t) ≤ (1 + √k_x) ρ^{t/2}`. -/
theorem pool_tail_sqrt (S : κ → Finset (Fin n)) (cand : κ → κ → Prop) [DecidableRel cand]
    (x : κ) (k : ℕ) (hk : #(univ.filter fun y => cand x y ∧ (S x ∩ S y).Nonempty) ≤ k) {t : ℕ}
    (ht : 1 ≤ t) :
    sampleProb {M | t ≤ pooled S cand M x} ≤ (1 + Real.sqrt k) * (1 / 10 : ℝ) ^ t := by
  have h := pool_tail S cand x k hk ht
  have hs : (0 : ℝ) ≤ Real.sqrt k := Real.sqrt_nonneg _
  have h10 : (1 / 100 : ℝ) ^ t = (1 / 10) ^ t * (1 / 10) ^ t := by
    rw [← mul_pow]
    norm_num
  have hp : (0 : ℝ) < (10 : ℝ) ^ t := by positivity
  have hq : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ t := by positivity
  by_cases hbig : Real.sqrt k ≤ 10 ^ t
  · refine h.trans ?_
    have h1 : (if t ≤ 2 * #(S x) then (1 / 100 : ℝ) ^ #(S x) else 0) ≤ (1 / 10 : ℝ) ^ t := by
      split_ifs with h2
      · have e : (1 / 100 : ℝ) ^ #(S x) = (1 / 10) ^ (2 * #(S x)) := by
          rw [pow_mul]
          norm_num
        rw [e]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
      · exact hq
    have h2 : (k : ℝ) * (1 / 100) ^ t ≤ Real.sqrt k * (1 / 10) ^ t := by
      have hk' : (k : ℝ) = Real.sqrt k * Real.sqrt k :=
        (Real.mul_self_sqrt (Nat.cast_nonneg k)).symm
      have h3 : Real.sqrt k * (1 / 10 : ℝ) ^ t ≤ 1 := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one hp]
        exact hbig
      have e : (k : ℝ) * (1 / 100) ^ t =
          Real.sqrt k * (1 / 10) ^ t * (Real.sqrt k * (1 / 10) ^ t) := by
        rw [h10]
        nth_rewrite 1 [hk']
        ring
      rw [e]
      calc Real.sqrt k * (1 / 10) ^ t * (Real.sqrt k * (1 / 10) ^ t)
          ≤ Real.sqrt k * (1 / 10) ^ t * 1 :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg hs hq)
        _ = _ := mul_one _
    linarith
  · rw [not_le] at hbig
    refine (sampleProb_le_one _).trans ?_
    have h1 : 1 ≤ Real.sqrt k * (1 / 10 : ℝ) ^ t := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hp]
      linarith
    nlinarith

/-- **The maximum** (steps D3 and U5): `Pr(max_{x ∈ X} Z_x > ℓ) ≤ |X| (1 + |κ|) ρ^{(ℓ+1)/2}`
(the trivial bound `k_x ≤ |κ|` suffices here). -/
theorem pool_max (S : κ → Finset (Fin n)) (cand : κ → κ → Prop) [DecidableRel cand]
    (X : Finset κ) (ℓ : ℕ) :
    sampleProb {M | ¬ ∀ x ∈ X, pooled S cand M x ≤ ℓ} ≤
      (#X : ℝ) * (1 + Fintype.card κ) * (1 / 10 : ℝ) ^ (ℓ + 1) := by
  have hsub : {M : Sample n | ¬ ∀ x ∈ X, pooled S cand M x ≤ ℓ} ⊆
      ⋃ x ∈ X, {M | ℓ + 1 ≤ pooled S cand M x} := by
    intro M hM
    change ¬ ∀ x ∈ X, pooled S cand M x ≤ ℓ at hM
    simp only [not_forall, not_le] at hM
    obtain ⟨x, hx, h⟩ := hM
    exact Set.mem_iUnion₂.2 ⟨x, hx, h⟩
  refine (sampleProb_mono hsub).trans ((sampleProb_biUnion_le X _).trans ?_)
  have h1 : ∀ x ∈ X, sampleProb {M : Sample n | ℓ + 1 ≤ pooled S cand M x} ≤
      (1 + (Fintype.card κ : ℝ)) * (1 / 10 : ℝ) ^ (ℓ + 1) := by
    intro x _
    refine (pool_tail_sqrt S cand x (Fintype.card κ) (card_le_univ _) (by omega)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [sqrt_natCast_le (Fintype.card κ)]
  calc ∑ x ∈ X, sampleProb {M : Sample n | ℓ + 1 ≤ pooled S cand M x}
      ≤ ∑ _x ∈ X, (1 + (Fintype.card κ : ℝ)) * (1 / 10 : ℝ) ^ (ℓ + 1) := sum_le_sum h1
    _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        ring

/-- **`lem::pool`, the expectation**: `E f_a(Z_x) ≤ C_a (1 + √k_x)`, where `C_a` bounds the
partial sums of `∑_t f_a(t) ρ^{t/2}` (`Weights.exists_series_le`). ("Sum against `f_a(t)` at
positive integers and include the cost at zero.") -/
theorem pool_expect {A j : ℕ} {C : ℝ}
    (hC : ∀ T : ℕ, ∑ t ∈ range T, (f A j t : ℝ) * (1 / 10) ^ t ≤ C)
    {S : κ → Finset (Fin n)} {cand : κ → κ → Prop} [DecidableRel cand]
    (hsize : ∀ x y, cand x y → #(S y) = #(S x)) (x : κ) (k : ℕ)
    (hk : #(univ.filter fun y => cand x y ∧ (S x ∩ S y).Nonempty) ≤ k) :
    sampleExpect (fun M => (f A j (pooled S cand M x) : ℝ)) ≤ C * (1 + Real.sqrt k) := by
  have h := Random.wexpect_comp_le_sum_tail (w := Trials.weight (fun _ : Fin n => markRate))
    (fun M => Trials.weight_nonneg isRates_markRate M) (fun M => pooled S cand M x)
    (2 * #(S x)) (fun M => pooled_le hsize M x) (fun t => (f A j t : ℝ))
    (fun t => Nat.cast_nonneg _)
  refine h.trans ?_
  have hs : (0 : ℝ) ≤ Real.sqrt k := Real.sqrt_nonneg _
  calc ∑ t ∈ range (2 * #(S x) + 1), (f A j t : ℝ) *
        Random.wprob (Trials.weight (fun _ : Fin n => markRate)) {M | t ≤ pooled S cand M x}
      ≤ ∑ t ∈ range (2 * #(S x) + 1), (f A j t : ℝ) *
          ((1 + Real.sqrt k) * (1 / 10 : ℝ) ^ t) := by
        refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · refine (sampleProb_le_one _).trans ?_
          rw [pow_zero, mul_one]
          linarith
        · exact pool_tail_sqrt S cand x k hk ht
    _ = (1 + Real.sqrt k) * ∑ t ∈ range (2 * #(S x) + 1), (f A j t : ℝ) * (1 / 10 : ℝ) ^ t := by
        rw [mul_sum]
        exact sum_congr rfl fun t _ => by ring
    _ ≤ (1 + Real.sqrt k) * C := mul_le_mul_of_nonneg_left (hC _) (by linarith)
    _ = C * (1 + Real.sqrt k) := mul_comm _ _

end GraphLinear.Disparity
