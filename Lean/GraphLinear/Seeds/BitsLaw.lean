import GraphLinear.Seeds.CountsLaw

/-!
# Threshold bits of the attachment counts (`seeds lem::occupancy`, step 2)

Events of the threshold bits `t ≤ d₁(x)` of the attachment counts on the kernel vertices have
conditional probability at most the Stirling ratio `N! e^N / N^N` (`N = |I|`) times their
probability for independent bits of probability `θ = P(Poi(μ) ≥ t)`. It suffices to bound the
probability of one bit vector `τ`: partition the attachment maps by their count vectors
`y ≤ N` on the core, bound the mass of each count vector by the Stirling ratio times the product
of the Poisson masses (`condProb_counts_le_poisson`), and sum the product coordinatewise. On a
kernel vertex the truncated sum of the Poisson masses with the prescribed bit is at most `θ`
or `1 - θ`; on the other core vertices it is at most `1`.
-/

namespace GraphLinear.Seeds

open Finset Decomp Kernel
open scoped Classical

variable {n : ℕ}

/-- The conditional law of a set is the sum over the values `y ∈ Y` of a function `φ` of the
attachment map, when `φ` maps the allowed maps into `Y`. -/
theorem condProb_eq_sum_fibre {β : Type*} (p : ℝ) (r : Graph n)
    (S : Set (Fin n → Option (Fin n))) (φ : (Fin n → Option (Fin n)) → β) (Y : Finset β)
    (hY : ∀ f ∈ attachments r, φ f ∈ Y) :
    condProb p r S = ∑ y ∈ Y, condProb p r (S ∩ {f | φ f = y}) := by
  unfold condProb
  rw [sum_comm]
  refine sum_congr rfl fun f hf => ?_
  rw [sum_eq_single (φ f)]
  · by_cases h : f ∈ S <;> simp [Set.indicator, h]
  · intro y _ hy
    have : f ∉ S ∩ {f | φ f = y} := fun h => hy h.2.symm
    rw [Set.indicator_of_notMem this]
  · intro h
    exact absurd (hY f hf) h

theorem condProb_empty (p : ℝ) (r : Graph n) : condProb p r ∅ = 0 := by
  simp [condProb]

/-- Partial sums of the Poisson masses are at most one. -/
theorem sum_range_poissonPMF_le_one {μ : ℝ} (hμ : 0 ≤ μ) (M : ℕ) :
    ∑ k ∈ range M, poissonPMF μ k ≤ 1 := by
  have := (poissonTail_mem_Icc hμ M).1
  unfold poissonTail at this
  linarith

/-- A truncated upper Poisson tail is at most the tail. -/
theorem sum_range_ite_le_poissonTail {μ : ℝ} (hμ : 0 ≤ μ) (t M : ℕ) :
    ∑ k ∈ range M, (if t ≤ k then poissonPMF μ k else 0) ≤ poissonTail μ t := by
  have hle : ∑ k ∈ range M, (if t ≤ k then poissonPMF μ k else 0) ≤
      ∑ k ∈ range (max M t), (if t ≤ k then poissonPMF μ k else 0) := by
    refine sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _)) fun k _ _ => ?_
    split_ifs
    · exact poissonPMF_nonneg hμ k
    · exact le_rfl
  have hsplit := sum_filter_add_sum_filter_not (range (max M t)) (fun k => t ≤ k) (poissonPMF μ)
  have hlow : (range (max M t)).filter (fun k => ¬ t ≤ k) = range t := by
    ext k
    simp only [mem_filter, mem_range, not_le]
    omega
  rw [hlow, sum_filter] at hsplit
  have h1 := sum_range_poissonPMF_le_one hμ (max M t)
  unfold poissonTail
  linarith

/-- A truncated lower Poisson sum is at most one minus the tail. -/
theorem sum_range_ite_le_one_sub_poissonTail {μ : ℝ} (hμ : 0 ≤ μ) (t M : ℕ) :
    ∑ k ∈ range M, (if t ≤ k then 0 else poissonPMF μ k) ≤ 1 - poissonTail μ t := by
  rw [poissonTail, sub_sub_cancel]
  calc ∑ k ∈ range M, (if t ≤ k then 0 else poissonPMF μ k)
      = ∑ k ∈ (range M).filter (fun k => ¬ t ≤ k), poissonPMF μ k := by
        rw [sum_filter]
        exact sum_congr rfl fun k _ => by split_ifs <;> simp_all
    _ ≤ ∑ k ∈ range t, poissonPMF μ k := by
        refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ =>
          poissonPMF_nonneg hμ k
        simp only [mem_filter, mem_range, not_le] at hk
        exact mem_range.mpr hk.2

/-- `seeds lem::occupancy`, step 2 for one bit vector: the threshold bits of the counts on the
kernel vertices equal `τ` with conditional probability at most the Stirling ratio times
`∏_x θ^(τ x) (1 - θ)^(1 - τ x)`, `θ = P(Poi(μ) ≥ t)`. -/
theorem condProb_bits_eq_le (r : Graph n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (t : ℕ)
    (τ : KVert r → Bool) :
    condProb p r {f | (fun x : KVert r => bitsOf t (countsOf f) x.1) = τ} ≤
      stirlingRatio #(isoSet r) * ∏ x, (if τ x then poissonTail (leafMean p r) t
        else 1 - poissonTail (leafMean p r) t) := by
  set N := #(isoSet r)
  set C := core r
  set μ := leafMean p r
  set θ := poissonTail μ t
  have hμ : 0 ≤ μ := leafMean_nonneg hp0 hp1
  set Yv : Fin n → Finset ℕ := fun v => if v ∈ C then range (N + 1) else {0} with hYv
  have hY : ∀ f ∈ attachments r, countsOf f ∈ Fintype.piFinset Yv := by
    intro f hf
    rw [attachments_eq_attachMaps] at hf
    refine Fintype.mem_piFinset.mpr fun v => ?_
    by_cases hv : v ∈ C
    · simp only [Yv, hv, ite_true, mem_range]
      exact Nat.lt_succ_of_le (countsOf_le_card hf v)
    · simp only [Yv, hv, ite_false, mem_singleton]
      exact countsOf_eq_zero hf hv
  set ok : Fin n → ℕ → Prop := fun v k => ∀ x : KVert r, x.1 = v → decide (t ≤ k) = τ x
    with hok
  set g : Fin n → ℕ → ℝ := fun v k => if v ∈ C then (if ok v k then poissonPMF μ k else 0)
    else 1 with hg
  have hg0 : ∀ v k, 0 ≤ g v k := fun v k => by
    simp only [g]
    split_ifs
    · exact poissonPMF_nonneg hμ k
    · exact le_rfl
    · exact zero_le_one
  -- partition by the count vector on the core
  have hstep1 : condProb p r {f | (fun x : KVert r => bitsOf t (countsOf f) x.1) = τ} =
      ∑ y ∈ Fintype.piFinset Yv, (if (fun x : KVert r => bitsOf t y x.1) = τ then
        condProb p r {f | ∀ v ∈ C, countsOf f v = y v} else 0) := by
    rw [condProb_eq_sum_fibre p r _ countsOf _ hY]
    refine sum_congr rfl fun y hy => ?_
    split_ifs with h
    · refine condProb_congr fun f hf => ?_
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨-, rfl⟩
        exact fun v _ => rfl
      · intro hcnt
        have hfy : countsOf f = y := by
          funext v
          by_cases hv : v ∈ C
          · exact hcnt v hv
          · rw [attachments_eq_attachMaps] at hf
            rw [countsOf_eq_zero hf hv]
            have := Fintype.mem_piFinset.mp hy v
            simp only [Yv, hv, ite_false, mem_singleton] at this
            exact this.symm
        subst hfy
        exact ⟨h, rfl⟩
    · rw [← condProb_empty p r]
      refine condProb_congr fun f _ => ?_
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro h1 rfl
      exact h h1
  -- bound by the product of the coordinate weights
  have hstep2 : ∀ y ∈ Fintype.piFinset Yv, (if (fun x : KVert r => bitsOf t y x.1) = τ then
      condProb p r {f | ∀ v ∈ C, countsOf f v = y v} else 0) ≤
        stirlingRatio N * ∏ v, g v (y v) := by
    intro y _
    by_cases h : (fun x : KVert r => bitsOf t y x.1) = τ
    · rw [ite_eq_left h]
      have hok' : ∀ v ∈ C, ok v (y v) := fun v _ x hx => by
        subst hx
        exact congrFun h x
      have hprod : ∏ v, g v (y v) = ∏ v ∈ C, poissonPMF μ (y v) := by
        simp only [g]
        rw [prod_ite_mem, univ_inter, prod_ite_zero, ite_eq_left hok']
      rw [hprod]
      exact condProb_counts_le_poisson r hp0 hp1 y
    · rw [ite_eq_right h]
      exact mul_nonneg (stirlingRatio_nonneg _) (prod_nonneg fun v _ => hg0 v (y v))
  -- the coordinate sums
  set ρ : Fin n → ℝ := fun v => if h : ∃ x : KVert r, x.1 = v then
    (if τ h.choose then θ else 1 - θ) else 1 with hρ
  have hcoord : ∀ v, ∑ k ∈ Yv v, g v k ≤ ρ v := by
    intro v
    by_cases hv : v ∈ C
    · simp only [Yv, g, hv, ite_true]
      by_cases hx : ∃ x : KVert r, x.1 = v
      · simp only [ρ, dite_eq_left hx]
        have hx0 := hx.choose_spec
        have hokv : ∀ k, ok v k ↔ decide (t ≤ k) = τ hx.choose := fun k => by
          constructor
          · intro h
            exact h _ hx0
          · intro h x hxv
            rw [show x = hx.choose from Subtype.ext (hxv.trans hx0.symm)]
            exact h
        cases hτ : τ hx.choose
        · simp only [Bool.false_eq_true, ite_false]
          refine le_of_eq_of_le (sum_congr rfl fun k _ => ?_)
            (sum_range_ite_le_one_sub_poissonTail hμ t (N + 1))
          by_cases htk : t ≤ k
          · have : ¬ ok v k := by rw [hokv, hτ]; simp [htk]
            simp [this, htk]
          · have : ok v k := by rw [hokv, hτ]; simp [htk]
            simp [this, htk]
        · simp only [ite_true]
          refine le_of_eq_of_le (sum_congr rfl fun k _ => ?_)
            (sum_range_ite_le_poissonTail hμ t (N + 1))
          by_cases htk : t ≤ k
          · have : ok v k := by rw [hokv, hτ]; simp [htk]
            simp [this, htk]
          · have : ¬ ok v k := by rw [hokv, hτ]; simp [htk]
            simp [this, htk]
      · simp only [ρ, dite_eq_right hx]
        have hokv : ∀ k, ok v k := fun k x hxv => absurd ⟨x, hxv⟩ hx
        simp only [hokv, ite_true]
        exact sum_range_poissonPMF_le_one hμ (N + 1)
    · have hx : ¬ ∃ x : KVert r, x.1 = v := fun ⟨x, hxv⟩ => hv (hxv ▸ kVert_mem_core r x)
      simp only [Yv, g, ρ, hv, ite_false, sum_singleton, dite_eq_right hx, le_refl]
  have hρprod : ∏ v, ρ v = ∏ x : KVert r, (if τ x then θ else 1 - θ) := by
    rw [← prod_subset (subset_univ ((univ : Finset (KVert r)).image Subtype.val)) ?_]
    · rw [prod_image Subtype.val_injective.injOn]
      refine prod_congr rfl fun x _ => ?_
      have h : ∃ x' : KVert r, x'.1 = x.1 := ⟨x, rfl⟩
      simp only [ρ, dite_eq_left h]
      rw [show h.choose = x from Subtype.ext h.choose_spec]
    · intro v _ hv
      have : ¬ ∃ x : KVert r, x.1 = v := fun ⟨x, hx⟩ =>
        hv (mem_image.mpr ⟨x, mem_univ _, hx⟩)
      simp only [ρ, dite_eq_right this]
  rw [hstep1, ← hρprod]
  calc ∑ y ∈ Fintype.piFinset Yv, (if (fun x : KVert r => bitsOf t y x.1) = τ then
        condProb p r {f | ∀ v ∈ C, countsOf f v = y v} else 0)
      ≤ ∑ y ∈ Fintype.piFinset Yv, stirlingRatio N * ∏ v, g v (y v) := sum_le_sum hstep2
    _ = stirlingRatio N * ∏ v, ∑ k ∈ Yv v, g v k := by rw [← mul_sum, prod_univ_sum]
    _ ≤ stirlingRatio N * ∏ v, ρ v :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun v _ => sum_nonneg fun k _ => hg0 v k)
          fun v _ => hcoord v) (stirlingRatio_nonneg _)

/-- `seeds lem::occupancy`, step 2 (summation over count vectors): for every set `A` of bit
vectors on the kernel vertices and every threshold `t`, the probability that the threshold bits
of the counts lie in `A` is at most the Stirling ratio times the probability of `A` for
independent bits of probability `P(Poi(μ) ≥ t)`. -/
theorem condProb_bits_le_ratio {n : ℕ} (r : Graph n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (t : ℕ) (A : Set (KVert r → Bool)) :
    condProb p r {f | (fun x : KVert r => bitsOf t (countsOf f) x.1) ∈ A} ≤
      stirlingRatio #(isoSet r) * bernProd (poissonTail (leafMean p r) t) A := by
  rw [condProb_eq_sum_fibre p r _ (fun f (x : KVert r) => bitsOf t (countsOf f) x.1) univ
    fun _ _ => mem_univ _]
  unfold bernProd
  rw [mul_sum]
  refine sum_le_sum fun τ _ => ?_
  by_cases hτ : τ ∈ A
  · rw [Set.indicator_of_mem hτ]
    refine le_of_eq_of_le (condProb_congr fun f _ => ?_) (condProb_bits_eq_le r hp0 hp1 t τ)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [h]; exact hτ, h⟩
  · rw [Set.indicator_of_notMem hτ, mul_zero, ← condProb_empty p r]
    refine le_of_eq (condProb_congr fun f _ => ?_)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro h1 h2
    exact hτ (h2 ▸ h1)

end GraphLinear.Seeds
