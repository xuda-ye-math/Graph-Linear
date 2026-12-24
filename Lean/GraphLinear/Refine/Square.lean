import GraphLinear.Refine.Cost
import GraphLinear.Refine.Rectangles

/-!
# Each squaring succeeds

refinement lem::square: uniformly over templates `T`, under the flip law at rate `q`, outside an
event of probability `exp(-cn)`, for every scale `ℓ⁶ ≤ z < n`, every colouring `c` and every
union `A` of `c`-cells of size at most `n / z` with `n / ℓ ≤ |A| ≤ 2n / ℓ`, refinement by `A`
passes the size test at `z' = min(n, z²)`. The quantification over all colourings and all such
`A` covers the adaptively produced ones.

* Step 1: simultaneously for all disjoint `P, W` with `|P| ≥ γ n` and `|W| ≥ n / (2ℓ)`, at least
  `q |P| |W| / 2` pairs across them are flipped, except with probability `3ⁿ exp(-γ D n / 16)`.
* Step 2: a failed squaring yields a record (the large new cells outside `A`, at most `z'`, and
  column groups of whole selected cells, at most `z`) satisfying the hypotheses of
  lem::rectangles, whose joint event then holds; there are at most `z^{3n}` records.
* Step 3: the sum over the scales and the records is at most `exp(-n)`.

The deterministic extraction of the record is the field of `SquareSteps`.
-/

namespace GraphLinear.Refine

open Finset Real Scales GraphLinear.Random
open scoped symmDiff

variable {n : ℕ}

/-- The bad event of lem::square: for some scale `ℓ⁶ ≤ z < n`, some colouring `c` and some union
`A` of `c`-cells, each of size at most `n / z`, with `n / ℓ ≤ |A| ≤ 2n / ℓ`, refinement by `A`
fails the size test at `z' = min(n, z²)`. -/
def SquareBad (G : Graph n) : Prop :=
  ∃ z : ℕ, ℓ n ^ 6 ≤ z ∧ z < n ∧ ∃ (c : Fin n → ℕ) (A : Finset (Fin n)),
    IsUnionOfCells c A ∧ (∀ v ∈ A, z * #(cellAt c v) ≤ n) ∧ n ≤ ℓ n * #A ∧ ℓ n * #A ≤ 2 * n ∧
    ¬ SizeTest (refineBy G c A) (min n (z ^ 2))

/-- The failure of the simultaneous flip bound of lem::square step 1: some disjoint `P, W` with
`|P| ≥ γ n` and `|W| ≥ n / (2ℓ)` have fewer than `q |P| |W| / 2` flips across them. -/
def FewCrossFlips (T G : Graph n) : Prop :=
  ∃ P W : Finset (Fin n), Disjoint P W ∧ γ * n ≤ #P ∧ n ≤ 2 * ℓ n * #W ∧
    (crossFlips T G P W : ℝ) < flipRate n * #P * #W / 2

/-- The records of lem::square at scale `z` that satisfy the hypotheses of lem::rectangles. -/
def GoodRecord (z : ℕ) (r : Fin n → Option (Fin (min n (z ^ 2)) ⊕ Fin z)) : Prop :=
  γ * n ≤ #(endpoints (recPairs r)) ∧ n ≤ 2 * ℓ n * #(groupUnion (recGroups r)) ∧
    ∀ g ∈ recGroups r, n ≤ z * #g ∧ z * #g ≤ 2 * n

/-- lem::square, step 1: there are `3^n` ordered pairs of disjoint vertex sets. -/
theorem card_disjoint_pairs :
    #((univ : Finset (Finset (Fin n) × Finset (Fin n))).filter (fun PW => Disjoint PW.1 PW.2)) =
      3 ^ n := by
  classical
  have h3 : #(univ : Finset (Fin n → Fin 3)) = 3 ^ n := by simp
  rw [← h3]
  refine card_nbij' (fun PW v => if v ∈ PW.1 then 0 else if v ∈ PW.2 then 1 else 2)
    (fun f => (univ.filter (f · = 0), univ.filter (f · = 1))) (fun _ _ => mem_univ _)
    (fun f _ => ?_) (fun PW hPW => ?_) (fun f _ => ?_)
  · rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, Finset.disjoint_left.2 fun v hv hv' => ?_⟩
    rw [mem_filter] at hv hv'
    exact absurd (hv.2.symm.trans hv'.2) (by decide)
  · rw [mem_coe, mem_filter] at hPW
    have hd := hPW.2
    ext v
    · simp only [mem_filter, mem_univ, true_and]
      split_ifs with h1 h2 <;> simp [h1]
    · simp only [mem_filter, mem_univ, true_and]
      split_ifs with h1 h2
      · simp [Finset.disjoint_left.1 hd h1]
      · simp [h2]
      · simp [h2]
  · funext v
    simp only [mem_filter, mem_univ, true_and]
    split_ifs with h1 h2
    · exact h1.symm
    · exact h2.symm
    · revert h1 h2
      generalize f v = i
      fin_cases i <;> simp

/-- The flips across admissible sets are many in expectation:
`q |P| |W| ≥ (λ / n)(γ n)(n / (2ℓ)) = γ D n / 2`. -/
theorem half_mul_le_flipRate_mul {n : ℕ} (hn : 1 ≤ n) {P W : ℕ} (hP : γ * n ≤ P)
    (hW : n ≤ 2 * ℓ n * W) : γ * D * n / 2 ≤ flipRate n * P * W := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hW' : (n : ℝ) ≤ 2 * ℓ n * W := by exact_mod_cast hW
  have hγ := γ_pos
  have hDp := D_pos
  have e0 : flipRate n * P * W * n = D * ℓ n * P * W := by
    rw [flipRate, flipScale]
    field_simp
  have e1 : D * ℓ n * (γ * n) * W ≤ D * ℓ n * P * W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) (by positivity)
  have e2 : γ * D * n / 2 * n ≤ D * ℓ n * (γ * n) * W := by
    nlinarith [mul_le_mul_of_nonneg_left hW' (by positivity : (0 : ℝ) ≤ γ * D * n / 2)]
  have e3 : γ * D * n / 2 * n ≤ flipRate n * P * W * n := by linarith
  exact le_of_mul_le_mul_right e3 hn0

open Classical in
/-- The edges of `F` across `P` and `W` are the pairs `s(u, w)` with `(u, w) ∈ P × W` adjacent in
`F`. -/
theorem edgeSet_inf_crossBlock (F : Graph n) {P W : Finset (Fin n)} :
    (F ⊓ crossBlock P W).edgeSet =
      ↑(((P ×ˢ W).filter (fun uw => F.Adj uw.1 uw.2)).image fun uw => s(uw.1, uw.2)) := by
  ext e
  simp only [SimpleGraph.edgeSet_inf, crossBlock, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, coe_image, coe_filter, Set.mem_image,
    mem_product]
  constructor
  · rintro ⟨hF, ⟨u, hu, w, hw, rfl⟩, -⟩
    exact ⟨(u, w), ⟨⟨hu, hw⟩, hF⟩, rfl⟩
  · rintro ⟨⟨u, w⟩, ⟨⟨hu, hw⟩, hF⟩, rfl⟩
    exact ⟨hF, ⟨u, hu, w, hw, rfl⟩, fun hd => F.edgeSet_subset_compl_diagSet hF hd⟩

open Classical in
/-- For disjoint `P` and `W`, the edges of `F` across them are counted by the pairs of `P × W`
adjacent in `F`. -/
theorem ncard_edgeSet_inf_crossBlock (F : Graph n) {P W : Finset (Fin n)} (hPW : Disjoint P W) :
    (F ⊓ crossBlock P W).edgeSet.ncard = #((P ×ˢ W).filter (fun uw => F.Adj uw.1 uw.2)) := by
  rw [edgeSet_inf_crossBlock, Set.ncard_coe_finset]
  refine card_image_of_injOn fun a ha b hb h => ?_
  simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at ha hb
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact Prod.ext h1 h2
  · exact absurd hb.1.2 (Finset.disjoint_left.1 hPW (h1 ▸ ha.1.1))

/-- lem::square, step 1, one pair of sets: for disjoint `P` and `W` the cross flips are binomial
with mean `θ |P| |W|`, and the lower tail on the block `P × W` gives `exp(-θ |P| |W| / 8)`
(`1 - log 2 ≥ 1/4`). -/
theorem flipProb_crossFlips_lt (T : Graph n) {P W : Finset (Fin n)} (hPW : Disjoint P W)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    flipProb T θ {G | (crossFlips T G P W : ℝ) < θ * #P * #W / 2} ≤
      exp (-(θ * #P * #W / 8)) := by
  classical
  have hK : (crossBlock P W).edgeSet.ncard = #P * #W := by
    rw [← top_inf_eq (crossBlock P W), ncard_edgeSet_inf_crossBlock ⊤ hPW, ← card_product]
    congr 1
    ext uw
    simp only [mem_filter, and_iff_left_iff_imp]
    intro huw
    rw [mem_product] at huw
    exact (SimpleGraph.top_adj _ _).2 fun h => Finset.disjoint_left.1 hPW huw.1 (h ▸ huw.2)
  have hcf : ∀ F : Graph n,
      crossFlips T (T ∆ F) P W = (F ⊓ crossBlock P W).edgeSet.ncard := by
    intro F
    rw [ncard_edgeSet_inf_crossBlock F hPW, crossFlips]
    congr 1
    refine filter_congr fun uw _ => ?_
    rw [symmDiff_adj]
    tauto
  have hsub : {F : Graph n | T ∆ F ∈ {G | (crossFlips T G P W : ℝ) < θ * #P * #W / 2}} ⊆
      {F | ((F ⊓ crossBlock P W).edgeSet.ncard : ℝ) ≤
        θ * (crossBlock P W).edgeSet.ncard / 2} := by
    intro F hF
    simp only [Set.mem_ofPred_eq] at hF ⊢
    rw [hcf] at hF
    rw [hK]
    push_cast
    linarith
  refine (prob_mono h0 h1 hsub).trans
    ((prob_ncard_inf_le_exp h0 h1 _ _).trans (exp_le_exp.2 ?_))
  rw [hK]
  push_cast
  have hl := Real.log_two_lt_d9
  have hx : 0 ≤ θ * (#P : ℝ) * #W := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hl.le hx]

/-- lem::square, step 2a (deterministic): if `|A| ≤ 2n/ℓ < δn/2` and refinement by the union of
cells `A` fails the size test at `z'`, more than `δn/2` vertices lie outside `A` in new cells
larger than `n / z'`; each new cell lies inside `A` or outside `A`. -/
theorem square_outside {G : Graph n} {c : Fin n → ℕ} {A : Finset (Fin n)}
    (hA : IsUnionOfCells c A) {z' : ℕ} (hA2 : ℓ n * #A ≤ 2 * n) (hℓ : 4 < δ * ℓ n)
    (hT : ¬ SizeTest (refineBy G c A) z') :
    δ * n / 2 < #(univ.filter (fun v => v ∉ A ∧ n < z' * #(cellAt (refineBy G c A) v))) ∧
      IsUnionOfCells (refineBy G c A) A := by
  refine ⟨?_, isUnionOfCells_refineBy hA A⟩
  have h1 := bigCellMass_le_add (refineBy G c A) z' A
  have h2 := lt_bigCellMass_of_not_sizeTest hT
  have h1' : (bigCellMass (refineBy G c A) z' : ℝ) ≤
      #(univ.filter (fun v => v ∉ A ∧ n < z' * #(cellAt (refineBy G c A) v))) + #A := by
    exact_mod_cast h1
  have hA' : (ℓ n : ℝ) * #A ≤ 2 * n := by exact_mod_cast hA2
  have hδ := δ_pos
  have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  have h3 : 2 * (#A : ℝ) ≤ δ * n := by
    nlinarith [mul_le_mul_of_nonneg_left hA' hδ.le, mul_nonneg (sub_nonneg.2 hℓ.le) hA0]
  linarith

/-- lem::square, step 2, the count of records: `(1 + z + z')^n ≤ z^{3n} = exp(3 n log z)`. -/
theorem card_record_square {z : ℕ} (hz : 2 ≤ z) :
    ((min n (z ^ 2) + z + 1 : ℕ) : ℝ) ^ n ≤ exp (3 * n * log z) := by
  have hz' : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have h1 : min n (z ^ 2) + z + 1 ≤ z ^ 3 := by
    have h2 := Nat.min_le_right n (z ^ 2)
    have h3 : 2 * z ^ 2 ≤ z ^ 3 := by
      calc 2 * z ^ 2 ≤ z * z ^ 2 := Nat.mul_le_mul_right _ hz
        _ = z ^ 3 := by ring
    nlinarith
  have h4 : ((min n (z ^ 2) + z + 1 : ℕ) : ℝ) ≤ (z : ℝ) ^ 3 := by exact_mod_cast h1
  calc ((min n (z ^ 2) + z + 1 : ℕ) : ℝ) ^ n ≤ ((z : ℝ) ^ 3) ^ n :=
        pow_le_pow_left₀ (by positivity) h4 n
    _ = exp (3 * n * log z) := by
        rw [← pow_mul, ← Real.exp_log (show (0 : ℝ) < (z : ℝ) ^ (3 * n) by positivity),
          Real.log_pow]
        push_cast
        ring_nf

/-- lem::square, step 3, the sum over scales and records:
`∑_{ℓ⁶ ≤ z < n} exp(3 n log z) exp(-γ D n log z / 32) ≤ exp(-n)`, since `γ D / 32 ≥ 312 > 3`
and `log z ≥ 4`: every term is at most `exp(-2n)`. -/
theorem square_sum : ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∑ z ∈ Finset.Ico (ℓ n ^ 6) n, exp (3 * n * log z) * exp (-(γ * D * n * log z / 32)) ≤
      exp (-(n : ℝ)) := by
  refine ⟨0, fun n _ => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hγD := γ_mul_D
  have hterm : ∀ z ∈ Finset.Ico (ℓ n ^ 6) n,
      exp (3 * n * log z) * exp (-(γ * D * n * log z / 32)) ≤ exp (-(2 * n : ℝ)) := by
    intro z hz
    have hlog := four_le_log (Finset.mem_Ico.1 hz).1
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have h1 : (0 : ℝ) ≤ n * log z := mul_nonneg hn0 (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 hγD) h1, mul_le_mul_of_nonneg_left hlog hn0]
  calc _ ≤ ∑ _z ∈ Finset.Ico (ℓ n ^ 6) n, exp (-(2 * n : ℝ)) := Finset.sum_le_sum hterm
    _ = (n - ℓ n ^ 6 : ℕ) * exp (-(2 * n : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ n * exp (-(2 * n : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        exact_mod_cast Nat.sub_le _ _
    _ ≤ exp n * exp (-(2 * n : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        linarith [add_one_le_exp (n : ℝ)]
    _ = exp (-(n : ℝ)) := by rw [← exp_add]; ring_nf

open Classical in
/-- lem::square, step 1 (`q |P| |W| ≥ γ D n / 2` for the admissible sizes, a union over the
`3ⁿ` ordered pairs of disjoint sets): the simultaneous flip bound fails with probability at
most `3^n exp(-γ D n / 16)`. -/
theorem square_step1 : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ T : Graph n,
    flipProb T (flipRate n) {G | FewCrossFlips T G} ≤ 3 ^ n * exp (-(γ * D * n / 16)) := by
  obtain ⟨N, hN⟩ := flipRate_bounds
  refine ⟨max N 1, fun n hn T => ?_⟩
  obtain ⟨hq0, hq1⟩ := hN n (by omega)
  have hq1' : flipRate n ≤ 1 := by linarith
  set S := (univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
    (fun PW => Disjoint PW.1 PW.2 ∧ γ * n ≤ #PW.1 ∧ n ≤ 2 * ℓ n * #PW.2) with hSdef
  have hsub : {G | FewCrossFlips T G} ⊆ ⋃ PW ∈ S,
      {G | (crossFlips T G PW.1 PW.2 : ℝ) < flipRate n * #PW.1 * #PW.2 / 2} := by
    intro G hG
    obtain ⟨P, W, hd, hP, hW, hlt⟩ := hG
    simp only [Set.mem_iUnion]
    exact ⟨(P, W), mem_filter.2 ⟨mem_univ _, hd, hP, hW⟩, hlt⟩
  have hterm : ∀ PW ∈ S, flipProb T (flipRate n)
      {G | (crossFlips T G PW.1 PW.2 : ℝ) < flipRate n * #PW.1 * #PW.2 / 2} ≤
      exp (-(γ * D * n / 16)) := by
    intro PW hPW
    obtain ⟨-, hd, hP, hW⟩ := mem_filter.1 hPW
    refine (flipProb_crossFlips_lt T hd hq0.le hq1').trans (exp_le_exp.2 ?_)
    have := half_mul_le_flipRate_mul (by omega) hP hW
    linarith
  have hS3 : S ⊆ (univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
      (fun PW => Disjoint PW.1 PW.2) :=
    monotone_filter_right _ fun _ _ h => h.1
  calc flipProb T (flipRate n) {G | FewCrossFlips T G}
      ≤ flipProb T (flipRate n) (⋃ PW ∈ S,
          {G | (crossFlips T G PW.1 PW.2 : ℝ) < flipRate n * #PW.1 * #PW.2 / 2}) :=
        flipProb_mono hq0.le hq1' hsub
    _ ≤ ∑ PW ∈ S, flipProb T (flipRate n)
          {G | (crossFlips T G PW.1 PW.2 : ℝ) < flipRate n * #PW.1 * #PW.2 / 2} :=
        flipProb_biUnion_le hq0.le hq1' _ _
    _ ≤ ∑ _PW ∈ S, exp (-(γ * D * n / 16)) := sum_le_sum hterm
    _ ≤ ∑ _PW ∈ (univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
          (fun PW => Disjoint PW.1 PW.2), exp (-(γ * D * n / 16)) :=
        sum_le_sum_of_subset_of_nonneg hS3 fun _ _ _ => (exp_pos _).le
    _ = 3 ^ n * exp (-(γ * D * n / 16)) := by
        rw [sum_const, card_disjoint_pairs, nsmul_eq_mul]
        push_cast
        ring

/-- The step of lem::square taken as a hypothesis by the covering below. -/
structure SquareSteps : Prop where
  /-- Step 2, the record (deterministic): the large new cells outside `A` (at most `z'` of
  them) and the column groups (at most `z`) form a good record; the derived pairs have at least
  `γ n` endpoints, and the two vertices of a pair have equal counts into every group (the
  groups being unions of old cells inside `A`). Neither the old partition nor the whole
  selection is recorded. -/
  extract : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G : Graph n) (z : ℕ), ℓ n ^ 6 ≤ z → z < n →
    ∀ (c : Fin n → ℕ) (A : Finset (Fin n)), IsUnionOfCells c A →
    (∀ v ∈ A, z * #(cellAt c v) ≤ n) → n ≤ ℓ n * #A → ℓ n * #A ≤ 2 * n →
    ¬ SizeTest (refineBy G c A) (min n (z ^ 2)) →
    ∃ r : Fin n → Option (Fin (min n (z ^ 2)) ⊕ Fin z), GoodRecord z r ∧
      ∀ xy ∈ recPairs r, ∀ g ∈ recGroups r, nbrCount G g xy.1 = nbrCount G g xy.2

namespace SquareSteps

variable (hS : SquareSteps)
include hS

/-- lem::square, the covering (deterministic): for large `n`, outside the failure of the
simultaneous flip bound, a bad squaring yields a good record whose rectangle event holds. -/
theorem square_cover : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ T : Graph n,
    {G : Graph n | SquareBad G} ⊆ {G | FewCrossFlips T G} ∪
      ⋃ z ∈ Finset.Ico (ℓ n ^ 6) n,
        ⋃ (r : Fin n → Option (Fin (min n (z ^ 2)) ⊕ Fin z)) (_ : GoodRecord z r),
          RectEvent T (recPairs r) (recGroups r) := by
  obtain ⟨N, hN⟩ := hS.extract
  refine ⟨N, fun n hn T G hG => ?_⟩
  obtain ⟨z, hz6, hzn, c, A, hU, hsmall, hA1, hA2, hbad⟩ := hG
  obtain ⟨r, hgood, heq⟩ := hN n hn G z hz6 hzn c A hU hsmall hA1 hA2 hbad
  by_cases hfew : FewCrossFlips T G
  · exact Or.inl hfew
  · right
    simp only [Set.mem_iUnion]
    refine ⟨z, Finset.mem_Ico.2 ⟨hz6, hzn⟩, r, hgood, heq, ?_⟩
    by_contra hlt
    push Not at hlt
    exact hfew ⟨_, _, disjoint_endpoints_groupUnion r, hgood.1, hgood.2.1, hlt⟩

/-- lem::square: uniformly over templates, outside an event of probability `exp(-cn)`, every
squaring from every scale `ℓ⁶ ≤ z < n` succeeds for every colouring and every admissible
union of its cells. -/
theorem square (hR : RectSteps) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ T : Graph n,
    flipProb T (flipRate n) {G | SquareBad G} ≤ exp (-c * n) := by
  obtain ⟨N₁, h₁⟩ := square_step1
  obtain ⟨N₂, h₂⟩ := hS.square_cover
  obtain ⟨N₃, h₃⟩ := hR.rectangles
  obtain ⟨N₄, h₄⟩ := square_sum
  obtain ⟨N₅, h₅⟩ := flipRate_bounds
  obtain ⟨c, hc, N₆, h₆⟩ := exp_add_exp_le (c₁ := 1) (c₂ := 1) one_pos one_pos
  refine ⟨c, hc, max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆), fun n hn T => ?_⟩
  obtain ⟨hq0, hq1⟩ := h₅ n (by omega)
  have hq1' : flipRate n ≤ 1 := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hfew : 3 ^ n * exp (-(γ * D * n / 16)) ≤ exp (-(n : ℝ)) := by
    have hγD := γ_mul_D
    have hlog3 : log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    rw [← Real.exp_log (show (0 : ℝ) < 3 by norm_num), ← Real.exp_nat_mul, ← exp_add]
    refine exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hlog3 hn0, mul_le_mul_of_nonneg_right hγD hn0]
  have hrec : ∀ z ∈ Finset.Ico (ℓ n ^ 6) n,
      flipProb T (flipRate n) (⋃ (r : Fin n → Option (Fin (min n (z ^ 2)) ⊕ Fin z))
          (_ : GoodRecord z r), RectEvent T (recPairs r) (recGroups r)) ≤
        exp (3 * n * log z) * exp (-(γ * D * n * log z / 32)) := by
    intro z hzI
    obtain ⟨hz, hzn⟩ := Finset.mem_Ico.1 hzI
    have hz2 : 2 ≤ z :=
      calc 2 ≤ ℓ n := two_le_ℓ n
        _ ≤ ℓ n ^ 6 := Nat.le_self_pow (by norm_num) _
        _ ≤ z := hz
    refine (flipProb_iUnion_le hq0.le hq1' _).trans ?_
    have hterm : ∀ r : Fin n → Option (Fin (min n (z ^ 2)) ⊕ Fin z),
        flipProb T (flipRate n) (⋃ (_ : GoodRecord z r), RectEvent T (recPairs r) (recGroups r))
          ≤ exp (-(γ * D * n * log z / 32)) := by
      intro r
      by_cases hg : GoodRecord z r
      · refine (flipProb_mono hq0.le hq1' (Set.iUnion_subset fun _ => subset_rfl)).trans ?_
        exact h₃ n (by omega) T z hz hzn _ _ (isPairing_recPairs r) (isGrouping_recGroups r)
          (disjoint_endpoints_groupUnion r) hg.1 hg.2.1 hg.2.2
      · rw [Set.iUnion_eq_empty.2 fun h => absurd h hg, flipProb_empty]
        exact (exp_pos _).le
    refine (Finset.sum_le_sum fun r _ => hterm r).trans ?_
    rw [Finset.sum_const, Finset.card_univ, card_record, nsmul_eq_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (card_record_square hz2) (exp_pos _).le
  calc flipProb T (flipRate n) {G | SquareBad G}
      ≤ flipProb T (flipRate n) ({G | FewCrossFlips T G} ∪
          ⋃ z ∈ Finset.Ico (ℓ n ^ 6) n,
            ⋃ (r : Fin n → Option (Fin (min n (z ^ 2)) ⊕ Fin z)) (_ : GoodRecord z r),
              RectEvent T (recPairs r) (recGroups r)) :=
        flipProb_mono hq0.le hq1' (h₂ n (by omega) T)
    _ ≤ _ := flipProb_union_le hq0.le hq1' _ _
    _ ≤ 3 ^ n * exp (-(γ * D * n / 16)) + ∑ z ∈ Finset.Ico (ℓ n ^ 6) n,
          exp (3 * n * log z) * exp (-(γ * D * n * log z / 32)) :=
        add_le_add (h₁ n (by omega) T)
          ((flipProb_biUnion_le hq0.le hq1' _ _).trans (Finset.sum_le_sum hrec))
    _ ≤ exp (-1 * n) + exp (-1 * n) := by
        rw [neg_one_mul]
        exact add_le_add hfew (h₄ n (by omega))
    _ ≤ exp (-c * n) := h₆ n (by omega)

end SquareSteps

end GraphLinear.Refine
