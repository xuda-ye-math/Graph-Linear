import GraphLinear.Refine.Records
import GraphLinear.Refine.Select

/-!
# The initial size test

refinement lem::start: uniformly over templates `T`, under the flip law at rate `q = λ / n`, the
colouring after two full rounds passes the size test at the start scale `ℓ⁶` except with
probability `exp(-cn)`. With `w = ⌊λ^{1/100}⌋`, the proof splits on whether half of the vertices
lie in degree cells larger than `n / w`.

* Step 1: if so, record the fewer than `w` big degree cells and take `⌊n/8⌋` derived pairs of
  vertices of equal degree; for one record these equalities hold with probability at most
  `(4 / √λ)^⌊n/8⌋`, and the sum over the `(1 + w)ⁿ` records is at most `exp(-n)`.
* Step 2: otherwise, small degree cells are accumulated into column groups, and a failed test
  leaves at least `δn/4` derived pairs in large second-round cells outside the groups; a pair
  has equal numbers of neighbours in every group; for one record all these equalities hold with
  probability at most `exp(-(#pairs)(#groups)/8)`, and the sum over the `(1 + w + ℓ⁶)ⁿ`
  records is at most `exp(-n)`.

The deterministic extraction of the records, the bound for one record and the sums over the
records are the fields of `StartSteps`; the union bounds are proved here.
-/

namespace GraphLinear.Refine

open Finset Real Scales GraphLinear.Random

variable {n : ℕ}

/-- `w = ⌊λ^{1/100}⌋`. -/
noncomputable def wStart (n : ℕ) : ℕ := ⌊flipScale n ^ (1 / 100 : ℝ)⌋₊

/-- For sufficiently large `n`: `ℓ⁶ ≤ n`, so the start scale is `ℓ⁶`. -/
theorem startScale_eq : ∃ N₀ : ℕ, ∀ n ≥ N₀, startScale n = ℓ n ^ 6 := by
  obtain ⟨N, hN⟩ := exists_b_pow_le 6
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 : (ℓ n : ℝ) ^ 6 ≤ (b n : ℝ) ^ 6 := by
    have : (ℓ n : ℝ) ≤ b n := by exact_mod_cast ℓ_le_b (by omega)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 6
  have h2 : ℓ n ^ 6 ≤ n := by exact_mod_cast h1.trans (hN n (by omega))
  exact min_eq_right h2

/-- The flip scale is at least `1`. -/
theorem one_le_flipScale (n : ℕ) : 1 ≤ flipScale n := by
  have h := two_le_ℓ n
  have h' : (2 : ℝ) ≤ ℓ n := by exact_mod_cast h
  rw [flipScale, show D = 10 ^ 15 from rfl]
  nlinarith

/-- For sufficiently large `n`: `1 ≤ w ≤ λ` and `4w ≤ n`. -/
theorem wStart_bounds : ∃ N₀ : ℕ, ∀ n ≥ N₀,
    1 ≤ wStart n ∧ (wStart n : ℝ) ≤ flipScale n ∧ 4 * wStart n ≤ n := by
  obtain ⟨N, hN⟩ := flipRate_bounds
  refine ⟨max N 1, fun n hn => ?_⟩
  have hlam := one_le_flipScale n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : 1 ≤ flipScale n ^ (1 / 100 : ℝ) := Real.one_le_rpow hlam (by norm_num)
  have h2 : flipScale n ^ (1 / 100 : ℝ) ≤ flipScale n := by
    calc flipScale n ^ (1 / 100 : ℝ) ≤ flipScale n ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlam (by norm_num)
      _ = flipScale n := Real.rpow_one _
  have hw : (wStart n : ℝ) ≤ flipScale n ^ (1 / 100 : ℝ) :=
    Nat.floor_le (by positivity)
  have hq := (hN n (by omega)).2
  have h3 : 4 * flipScale n ≤ n := by
    rw [flipRate, div_le_iff₀ hn0] at hq
    linarith
  refine ⟨Nat.le_floor (by exact_mod_cast h1), hw.trans h2, ?_⟩
  have : (4 * wStart n : ℝ) ≤ n := by linarith
  exact_mod_cast this

/-- The case of lem::start step 1: at least half of the vertices lie in degree cells of size
greater than `n / w`. -/
def StartDegBad (G : Graph n) : Prop :=
  n ≤ 2 * #(univ.filter (fun v => n < wStart n * #(cellAt (rounds G 1) v)))

/-- lem::start, step 2, outside the groups (deterministic): a failed first size test leaves more
than `3δn/4` vertices in second-round cells larger than `n / ℓ⁶` outside groups of total size at
most `δn/4`; the second-round cells avoid the groups when the groups are unions of degree cells,
because the second round refines the first. -/
theorem start_step2_outside {G : Graph n} {gs : List (Finset (Fin n))}
    (hgs : ∀ g ∈ gs, IsUnionOfCells (rounds G 1) g) (hW : (#(groupUnion gs) : ℝ) ≤ δ * n / 4)
    (hT : ¬ SizeTest (rounds G 2) (ℓ n ^ 6)) :
    3 * δ * n / 4 <
        #(univ.filter (fun v => v ∉ groupUnion gs ∧ n < ℓ n ^ 6 * #(cellAt (rounds G 2) v))) ∧
      IsUnionOfCells (rounds G 2) (groupUnion gs) := by
  refine ⟨?_, fun v w hvw => ?_⟩
  · have h1 := bigCellMass_le_add (rounds G 2) (ℓ n ^ 6) (groupUnion gs)
    have h2 := lt_bigCellMass_of_not_sizeTest hT
    have h1' : (bigCellMass (rounds G 2) (ℓ n ^ 6) : ℝ) ≤
        #(univ.filter (fun v => v ∉ groupUnion gs ∧ n < ℓ n ^ 6 * #(cellAt (rounds G 2) v))) +
          #(groupUnion gs) := by
      exact_mod_cast h1
    linarith
  · have h1 := (rounds_two_refines G) v w hvw
    rw [mem_groupUnion, mem_groupUnion]
    exact ⟨fun ⟨g, hg, hv⟩ => ⟨g, hg, (hgs g hg v w h1).1 hv⟩,
      fun ⟨g, hg, hw⟩ => ⟨g, hg, (hgs g hg v w h1).2 hw⟩⟩

/-- The steps of lem::start taken as hypotheses by the union bounds below. -/
structure StartSteps : Prop where
  /-- Step 1, the record (deterministic): the degree cells larger than `n / w` (fewer than `w`
  of them) are recorded with indices in `[w]`; when they hold half of the vertices and
  `n ≥ 4w`, the derived pairs number at least `⌊n/8⌋`, and both vertices of a pair have the
  same degree. -/
  step1_extract : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ G : Graph n, StartDegBad G →
    ∃ r : Fin n → Option (Fin (wStart n) ⊕ Fin 0),
      n / 8 ≤ (recPairs r).length ∧ ∀ xy ∈ recPairs r, deg G xy.1 = deg G xy.2
  /-- Step 1, one record: `k` vertex-disjoint pairs with `4k ≤ n` all have equal degrees with
  probability at most `(4 / √(nθ))^k` under every flip law (exposure of the pairs outside the
  pair blocks to `V \ R`, the block factorization and the atom bound for each block). -/
  step1_record : ∀ {n : ℕ} (T : Graph n) (prs : List (Fin n × Fin n)), IsPairing prs →
    4 * prs.length ≤ n → ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 / 2 →
      flipProb T θ {G | ∀ xy ∈ prs, deg G xy.1 = deg G xy.2} ≤ (4 / √(n * θ)) ^ prs.length
  /-- Step 1, the sum over the `(1 + w)^n` records: `(1 + w)^n (4 / √λ)^⌊n/8⌋ ≤ exp(-n)` for
  large `n`, because `w ≤ λ^{1/100}` and `1/100 < 1/16`. -/
  step1_sum : ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ((wStart n + 1 : ℕ) : ℝ) ^ n * (4 / √(flipScale n)) ^ (n / 8) ≤ exp (-(n : ℝ))
  /-- Step 2, the record (deterministic): the large second-round cells outside the column
  groups (at most `ℓ⁶` of them) and the groups (at most `w`) are recorded; the derived pairs
  number at least `δn/4`, there are at least `δw/16` groups, each of size at least `n / w`,
  and the two vertices of a pair have equal numbers of neighbours in every group. -/
  step2_extract : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ G : Graph n, ¬ StartDegBad G →
    ¬ SizeTest (rounds G 2) (ℓ n ^ 6) →
    ∃ r : Fin n → Option (Fin (ℓ n ^ 6) ⊕ Fin (wStart n)),
      δ * n / 4 ≤ (recPairs r).length ∧ δ * wStart n / 16 ≤ (recGroups r).length ∧
      (∀ g ∈ recGroups r, n ≤ wStart n * #g) ∧
      ∀ xy ∈ recPairs r, ∀ g ∈ recGroups r, nbrCount G g xy.1 = nbrCount G g xy.2
  /-- Step 2, one record: for vertex-disjoint pairs outside disjoint groups with
  `2|g|θ ≥ 1`, all the pair–group count equalities hold with probability at most
  `exp(-(#pairs)(#groups)/8)` (the pair blocks `{xu, yu : u ∈ g}` are pairwise disjoint and
  the atom bound gives `exp(-1/8)` for each). -/
  step2_record : ∀ {n : ℕ} (T : Graph n) (prs : List (Fin n × Fin n)), IsPairing prs →
    ∀ (gs : List (Finset (Fin n))), IsGrouping gs → Disjoint (endpoints prs) (groupUnion gs) →
    ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 / 2 → (∀ g ∈ gs, 1 ≤ 2 * #g * θ) →
      flipProb T θ {G | ∀ xy ∈ prs, ∀ g ∈ gs, nbrCount G g xy.1 = nbrCount G g xy.2} ≤
        exp (-(1 / 8) * (prs.length * gs.length))
  /-- Step 2, the sum over the `(1 + w + ℓ⁶)^n` records:
  `(1 + w + ℓ⁶)^n exp(-(1/8)(δn/4)(δw/16)) ≤ exp(-n)` for large `n`, because
  `w / log ℓ → ∞`. -/
  step2_sum : ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ((ℓ n ^ 6 + wStart n + 1 : ℕ) : ℝ) ^ n *
      exp (-(1 / 8) * (δ * n / 4 * (δ * wStart n / 16))) ≤ exp (-(n : ℝ))

namespace StartSteps

variable (hS : StartSteps)
include hS

/-- lem::start, step 1 (the first `⌊n/8⌋` derived pairs of each record, a union bound over the
records, the bound for one record with `nθ = λ`, and the sum over the records). -/
theorem start_step1 : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ T : Graph n,
    flipProb T (flipRate n) {G | StartDegBad G} ≤ exp (-(n : ℝ)) := by
  obtain ⟨N₁, h₁⟩ := hS.step1_extract
  obtain ⟨N₂, h₂⟩ := hS.step1_sum
  obtain ⟨N₃, h₃⟩ := flipRate_bounds
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun n hn T => ?_⟩
  obtain ⟨hq0, hq1⟩ := h₃ n (by omega)
  have hq1' : flipRate n ≤ 1 := by linarith
  have hsub : {G : Graph n | StartDegBad G} ⊆
      ⋃ (r : Fin n → Option (Fin (wStart n) ⊕ Fin 0)) (_ : n / 8 ≤ (recPairs r).length),
        {G | ∀ xy ∈ (recPairs r).take (n / 8), deg G xy.1 = deg G xy.2} := by
    intro G hG
    obtain ⟨r, hr, hdeg⟩ := h₁ n (by omega) G hG
    simp only [Set.mem_iUnion]
    exact ⟨r, hr, fun xy hxy => hdeg xy (List.mem_of_mem_take hxy)⟩
  have hterm : ∀ r : Fin n → Option (Fin (wStart n) ⊕ Fin 0),
      flipProb T (flipRate n) (⋃ (_ : n / 8 ≤ (recPairs r).length),
        {G | ∀ xy ∈ (recPairs r).take (n / 8), deg G xy.1 = deg G xy.2}) ≤
        (4 / √(flipScale n)) ^ (n / 8) := by
    intro r
    by_cases hr : n / 8 ≤ (recPairs r).length
    · refine (flipProb_mono hq0.le hq1' (Set.iUnion_subset fun _ => subset_rfl)).trans ?_
      have hlen : ((recPairs r).take (n / 8)).length = n / 8 := by
        rw [List.length_take, min_eq_left hr]
      have h := hS.step1_record T _ ((isPairing_recPairs r).take (n / 8))
        (by rw [hlen]; omega) hq0 (by linarith)
      rwa [hlen, mul_flipRate (by omega)] at h
    · rw [Set.iUnion_eq_empty.2 fun h => absurd h hr, flipProb_empty]
      positivity
  calc flipProb T (flipRate n) {G | StartDegBad G}
      ≤ flipProb T (flipRate n)
          (⋃ (r : Fin n → Option (Fin (wStart n) ⊕ Fin 0)) (_ : n / 8 ≤ (recPairs r).length),
            {G | ∀ xy ∈ (recPairs r).take (n / 8), deg G xy.1 = deg G xy.2}) :=
        flipProb_mono hq0.le hq1' hsub
    _ ≤ _ := flipProb_iUnion_le hq0.le hq1' _
    _ ≤ ∑ _r : Fin n → Option (Fin (wStart n) ⊕ Fin 0), (4 / √(flipScale n)) ^ (n / 8) :=
        Finset.sum_le_sum fun r _ => hterm r
    _ = ((wStart n + 1 : ℕ) : ℝ) ^ n * (4 / √(flipScale n)) ^ (n / 8) := by
        rw [Finset.sum_const, Finset.card_univ, card_record, nsmul_eq_mul, Nat.cast_pow]
    _ ≤ exp (-(n : ℝ)) := h₂ n (by omega)

/-- lem::start, step 2 (a union bound over the records of the extraction, the bound for one
record where `2|g|q ≥ 2λ/w ≥ 1`, and the sum over the records). -/
theorem start_step2 : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ T : Graph n,
    flipProb T (flipRate n) {G | ¬ StartDegBad G ∧ ¬ SizeTest (rounds G 2) (ℓ n ^ 6)} ≤
      exp (-(n : ℝ)) := by
  obtain ⟨N₁, h₁⟩ := hS.step2_extract
  obtain ⟨N₂, h₂⟩ := hS.step2_sum
  obtain ⟨N₃, h₃⟩ := flipRate_bounds
  obtain ⟨N₄, h₄⟩ := wStart_bounds
  refine ⟨max (max N₁ N₂) (max (max N₃ N₄) 1), fun n hn T => ?_⟩
  obtain ⟨hq0, hq1⟩ := h₃ n (by omega)
  obtain ⟨hw1, hwl, -⟩ := h₄ n (by omega)
  have hq1' : flipRate n ≤ 1 := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set R := fun r : Fin n → Option (Fin (ℓ n ^ 6) ⊕ Fin (wStart n)) =>
    δ * n / 4 ≤ (recPairs r).length ∧ δ * wStart n / 16 ≤ (recGroups r).length ∧
      ∀ g ∈ recGroups r, n ≤ wStart n * #g with hR
  have hsub : {G : Graph n | ¬ StartDegBad G ∧ ¬ SizeTest (rounds G 2) (ℓ n ^ 6)} ⊆
      ⋃ (r : Fin n → Option (Fin (ℓ n ^ 6) ⊕ Fin (wStart n))) (_ : R r),
        {G | ∀ xy ∈ recPairs r, ∀ g ∈ recGroups r, nbrCount G g xy.1 = nbrCount G g xy.2} := by
    intro G hG
    obtain ⟨r, hr1, hr2, hr3, hr4⟩ := h₁ n (by omega) G hG.1 hG.2
    simp only [Set.mem_iUnion]
    exact ⟨r, ⟨hr1, hr2, hr3⟩, hr4⟩
  have hterm : ∀ r : Fin n → Option (Fin (ℓ n ^ 6) ⊕ Fin (wStart n)),
      flipProb T (flipRate n) (⋃ (_ : R r),
        {G | ∀ xy ∈ recPairs r, ∀ g ∈ recGroups r, nbrCount G g xy.1 = nbrCount G g xy.2}) ≤
        exp (-(1 / 8) * (δ * n / 4 * (δ * wStart n / 16))) := by
    intro r
    by_cases hr : R r
    · refine (flipProb_mono hq0.le hq1' (Set.iUnion_subset fun _ => subset_rfl)).trans ?_
      obtain ⟨hr1, hr2, hr3⟩ := hr
      have hbig : ∀ g ∈ recGroups r, 1 ≤ 2 * #g * flipRate n := by
        intro g hg
        have h1 : (n : ℝ) ≤ wStart n * #g := by exact_mod_cast hr3 g hg
        have h2 : (n : ℝ) ≤ 2 * #g * flipScale n := by
          have : (wStart n : ℝ) * #g ≤ flipScale n * #g :=
            mul_le_mul_of_nonneg_right hwl (Nat.cast_nonneg _)
          have hl : 0 ≤ flipScale n * #g := le_trans (by positivity) this
          nlinarith
        rw [flipRate, mul_div_assoc', le_div_iff₀ hn0]
        linarith
      refine (hS.step2_record T _ (isPairing_recPairs r) _ (isGrouping_recGroups r)
        (disjoint_endpoints_groupUnion r) hq0 (by linarith) hbig).trans ?_
      refine exp_le_exp.2 ?_
      have hδ : 0 ≤ δ * n / 4 := by have := δ_pos; positivity
      have := mul_le_mul hr1 hr2 (by have := δ_pos; positivity) (Nat.cast_nonneg _)
      linarith
    · rw [Set.iUnion_eq_empty.2 fun h => absurd h hr, flipProb_empty]
      exact (exp_pos _).le
  calc flipProb T (flipRate n) {G | ¬ StartDegBad G ∧ ¬ SizeTest (rounds G 2) (ℓ n ^ 6)}
      ≤ flipProb T (flipRate n)
          (⋃ (r : Fin n → Option (Fin (ℓ n ^ 6) ⊕ Fin (wStart n))) (_ : R r),
            {G | ∀ xy ∈ recPairs r, ∀ g ∈ recGroups r,
              nbrCount G g xy.1 = nbrCount G g xy.2}) :=
        flipProb_mono hq0.le hq1' hsub
    _ ≤ _ := flipProb_iUnion_le hq0.le hq1' _
    _ ≤ ∑ _r : Fin n → Option (Fin (ℓ n ^ 6) ⊕ Fin (wStart n)),
          exp (-(1 / 8) * (δ * n / 4 * (δ * wStart n / 16))) :=
        Finset.sum_le_sum fun r _ => hterm r
    _ = ((ℓ n ^ 6 + wStart n + 1 : ℕ) : ℝ) ^ n *
          exp (-(1 / 8) * (δ * n / 4 * (δ * wStart n / 16))) := by
        rw [Finset.sum_const, Finset.card_univ, card_record, nsmul_eq_mul, Nat.cast_pow]
    _ ≤ exp (-(n : ℝ)) := h₂ n (by omega)

/-- lem::start: uniformly over templates, the two full rounds pass the size test at the start
scale except with probability `exp(-cn)`. -/
theorem start : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ T : Graph n,
    flipProb T (flipRate n) {G | ¬ SizeTest (rounds G 2) (startScale n)} ≤ exp (-c * n) := by
  obtain ⟨N₁, h₁⟩ := hS.start_step1
  obtain ⟨N₂, h₂⟩ := hS.start_step2
  obtain ⟨N₃, h₃⟩ := startScale_eq
  obtain ⟨N₄, h₄⟩ := flipRate_bounds
  obtain ⟨c, hc, N₅, h₅⟩ := exp_add_exp_le (c₁ := 1) (c₂ := 1) one_pos one_pos
  refine ⟨c, hc, max (max (max N₁ N₂) (max N₃ N₄)) N₅, fun n hn T => ?_⟩
  obtain ⟨hq0, hq1⟩ := h₄ n (by omega)
  have hsub : {G : Graph n | ¬ SizeTest (rounds G 2) (startScale n)} ⊆
      {G | StartDegBad G} ∪ {G | ¬ StartDegBad G ∧ ¬ SizeTest (rounds G 2) (ℓ n ^ 6)} := by
    intro G hG
    rw [Set.mem_ofPred_eq, h₃ n (by omega)] at hG
    by_cases hd : StartDegBad G
    · exact Or.inl hd
    · exact Or.inr ⟨hd, hG⟩
  calc flipProb T (flipRate n) {G | ¬ SizeTest (rounds G 2) (startScale n)}
      ≤ flipProb T (flipRate n) ({G | StartDegBad G} ∪
          {G | ¬ StartDegBad G ∧ ¬ SizeTest (rounds G 2) (ℓ n ^ 6)}) :=
        flipProb_mono hq0.le (by linarith) hsub
    _ ≤ _ := flipProb_union_le hq0.le (by linarith) _ _
    _ ≤ exp (-1 * n) + exp (-1 * n) := by
        rw [neg_one_mul]
        exact add_le_add (h₁ n (by omega) T) (h₂ n (by omega) T)
    _ ≤ exp (-c * n) := h₅ n (by omega)

end StartSteps

end GraphLinear.Refine
