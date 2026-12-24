import GraphLinear.Random.BlockCount
import GraphLinear.Refine.PairTest
import GraphLinear.Refine.Rectangles

/-!
# The exponential moment of the flips on the rectangles

refinement lem::rectangles, the product over the rectangles. Under the flip law at rate `θ`, the
number `Z` of flips on the rectangle `{x, y} × g` is the number of edges of `F ∼ G(n, θ)` in the
pair block of `(x, y)` and `g`, so `Z ∼ Bin(2|g|, θ)`. With `v = 2|g| θ e^t` and
`C(2|g|, i) θ^i e^{ti} ≤ v^i / i!`:

* if the template counts of `x` and `y` in `g` agree, the value `Z = 1` makes the counts differ,
  so `E[e^{tZ} 1_{counts agree}] ≤ e^v - v`;
* otherwise the value `Z = 0` keeps the template counts, so the bound is `e^v - 1`.

Both are at most `e^{2v²}` for `v ≤ 1/2`. The rectangles partition the pairs across the
endpoints `P` and the groups `W`, their pair blocks are disjoint, and the product of the factors
`e^{2v²} ≤ e^{κ |g| θ}` is `exp(κ θ |P| |W| / 2)`. Hence `RectSteps` holds (`rectSteps`).
-/

namespace GraphLinear.Refine

open Finset Real GraphLinear.Random
open scoped symmDiff

variable {n : ℕ}

/-- The flips on a rectangle are the edges of the flip graph in the pair block. -/
theorem rectFlips_symmDiff (T F : Graph n) {x y : Fin n} (hxy : x ≠ y) {g : Finset (Fin n)}
    (hx : x ∉ g) : rectFlips T (T ∆ F) x y g = (F ⊓ pairStarBlock x y g).edgeSet.ncard := by
  classical
  have hd : Disjoint (F ⊓ starBlock x g) (F ⊓ starBlock y g) :=
    (disjoint_starBlock hxy hx).mono inf_le_right inf_le_right
  rw [pairStarBlock, inf_sup_left, ncard_edgeSet_sup hd, ncard_edgeSet_inf_starBlock,
    ncard_edgeSet_inf_starBlock, rectFlips, nbrCount, nbrCount]
  congr 1 <;> congr 1 <;> exact filter_congr fun u _ => by rw [symmDiff_adj]; tauto

/-- The binomial sum without the term `j₀`, weighted by `e^{tj}`, is at most `e^v - v^{j₀}/j₀!`
with `v = m θ e^t`. -/
theorem sum_binom_exp_ne_le (m j₀ : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (t : ℝ) :
    ∑ j ∈ range (m + 1), (m.choose j : ℝ) * θ ^ j * (1 - θ) ^ (m - j) *
        (exp (t * j) * (if j = j₀ then 0 else 1)) ≤
      exp (m * θ * exp t) - (m * θ * exp t) ^ j₀ / j₀.factorial := by
  set v := (m : ℝ) * θ * exp t with hv
  have hv0 : 0 ≤ v := by positivity
  have hterm : ∀ j, (m.choose j : ℝ) * θ ^ j * (1 - θ) ^ (m - j) *
      (exp (t * j) * (if j = j₀ then 0 else 1)) ≤
        (if j = j₀ then 0 else v ^ j / j.factorial) := by
    intro j
    by_cases hj : j = j₀
    · simp [hj]
    · simp only [hj, ↓reduceIte, mul_one]
      have hc : (m.choose j : ℝ) ≤ (m : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j m
      have h1θ : (1 - θ) ^ (m - j) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have he : exp (t * j) = exp t ^ j := by rw [mul_comm, Real.exp_nat_mul]
      have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
      rw [he, hv, mul_pow, mul_pow]
      calc (m.choose j : ℝ) * θ ^ j * (1 - θ) ^ (m - j) * exp t ^ j
          ≤ (m : ℝ) ^ j / j.factorial * θ ^ j * 1 * exp t ^ j := by gcongr
        _ = (m : ℝ) ^ j * θ ^ j * exp t ^ j / j.factorial := by ring
  have hsplit : ∀ j, v ^ j / j.factorial =
      (if j = j₀ then 0 else v ^ j / j.factorial) + (if j = j₀ then v ^ j / j.factorial else 0) :=
    fun j => by split_ifs <;> simp
  have hsum : ∑ j ∈ range (m + 1 + j₀), v ^ j / (j.factorial : ℝ) =
      ∑ j ∈ range (m + 1 + j₀), (if j = j₀ then 0 else v ^ j / j.factorial) +
        v ^ j₀ / j₀.factorial := by
    rw [sum_congr rfl fun j _ => hsplit j, sum_add_distrib, sum_ite_eq']
    simp only [mem_range, show j₀ < m + 1 + j₀ by omega, ↓reduceIte]
  have hexp := Real.sum_le_exp_of_nonneg hv0 (m + 1 + j₀)
  calc ∑ j ∈ range (m + 1), (m.choose j : ℝ) * θ ^ j * (1 - θ) ^ (m - j) *
        (exp (t * j) * (if j = j₀ then 0 else 1))
      ≤ ∑ j ∈ range (m + 1), (if j = j₀ then 0 else v ^ j / j.factorial) :=
        sum_le_sum fun j _ => hterm j
    _ ≤ ∑ j ∈ range (m + 1 + j₀), (if j = j₀ then 0 else v ^ j / j.factorial) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun j _ _ => by split_ifs <;> positivity
    _ ≤ exp v - v ^ j₀ / j₀.factorial := by linarith

open Classical in
/-- One rectangle: if the value `j₀` of the flips on the rectangle forces different counts,
then `E[e^{tZ} 1_{counts agree}] ≤ e^v - v^{j₀}/j₀!` with `v = 2|g| θ e^t`. -/
theorem flipExpect_rect_le (T : Graph n) {x y : Fin n} (hxy : x ≠ y) {g : Finset (Fin n)}
    (hx : x ∉ g) (hy : y ∉ g) (j₀ : ℕ)
    (hj₀ : ∀ G : Graph n, rectFlips T G x y g = j₀ → nbrCount G g x ≠ nbrCount G g y)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (t : ℝ) :
    flipExpect T θ (fun G => exp (t * rectFlips T G x y g) *
        (if nbrCount G g x = nbrCount G g y then 1 else 0)) ≤
      exp (2 * #g * θ * exp t) - (2 * #g * θ * exp t) ^ j₀ / j₀.factorial := by
  have hK := ncard_edgeSet_pairBlock hxy hx hy
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, ∀ j, h j = exp (t * j) * (if j = j₀ then 0 else 1) :=
    ⟨fun j => exp (t * j) * (if j = j₀ then 0 else 1), fun _ => rfl⟩
  rw [flipExpect]
  calc expect n θ (fun F => exp (t * rectFlips T (T ∆ F) x y g) *
        (if nbrCount (T ∆ F) g x = nbrCount (T ∆ F) g y then 1 else 0))
      ≤ expect n θ (fun F => h (F ⊓ pairStarBlock x y g).edgeSet.ncard) := by
        refine expect_mono h0 h1 fun F => ?_
        rw [hh, ← rectFlips_symmDiff T F hxy hx]
        by_cases hj : rectFlips T (T ∆ F) x y g = j₀
        · simp [hj, hj₀ _ hj]
        · simp only [hj, ↓reduceIte, mul_one]
          have hi : (if nbrCount (T ∆ F) g x = nbrCount (T ∆ F) g y then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
          have hi0 : 0 ≤ (if nbrCount (T ∆ F) g x = nbrCount (T ∆ F) g y then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          nlinarith [exp_pos (t * rectFlips T (T ∆ F) x y g)]
    _ = ∑ j ∈ range (2 * #g + 1), ((2 * #g).choose j : ℝ) * θ ^ j * (1 - θ) ^ (2 * #g - j) *
          (exp (t * j) * (if j = j₀ then 0 else 1)) := by
        rw [expect_comp_ncard_inf, hK]
        exact sum_congr rfl fun j _ => by rw [hh]
    _ ≤ exp ((2 * #g : ℕ) * θ * exp t) - ((2 * #g : ℕ) * θ * exp t) ^ j₀ / j₀.factorial :=
        sum_binom_exp_ne_le (2 * #g) j₀ h0 h1 t
    _ = exp (2 * #g * θ * exp t) - (2 * #g * θ * exp t) ^ j₀ / j₀.factorial := by push_cast; rfl

open Classical in
/-- lem::rectangles, one rectangle, template counts equal: the term `i = 1` is absent on the
equality event, so `E[e^{tZ} 1_E] ≤ e^v - v` with `v = 2|g| θ e^t`. -/
theorem rect_mgf_agree (T : Graph n) {x y : Fin n} (hxy : x ≠ y) {g : Finset (Fin n)}
    (hx : x ∉ g) (hy : y ∉ g) (hT : nbrCount T g x = nbrCount T g y) {θ t : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) (_ht : 0 ≤ t) :
    flipExpect T θ (fun G => exp (t * rectFlips T G x y g) *
        (if nbrCount G g x = nbrCount G g y then 1 else 0)) ≤
      exp (2 * #g * θ * exp t) - 2 * #g * θ * exp t := by
  have := flipExpect_rect_le T hxy hx hy 1 (fun G hG => rect_one_flip hT hG) h0 h1 t
  simpa using this

open Classical in
/-- lem::rectangles, one rectangle, template counts different: the term `i = 0` is absent on
the equality event, so `E[e^{tZ} 1_E] ≤ e^v - 1`. -/
theorem rect_mgf_differ (T : Graph n) {x y : Fin n} (hxy : x ≠ y) {g : Finset (Fin n)}
    (hx : x ∉ g) (hy : y ∉ g) (hT : nbrCount T g x ≠ nbrCount T g y) {θ t : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) (_ht : 0 ≤ t) :
    flipExpect T θ (fun G => exp (t * rectFlips T G x y g) *
        (if nbrCount G g x = nbrCount G g y then 1 else 0)) ≤
      exp (2 * #g * θ * exp t) - 1 := by
  have := flipExpect_rect_le T hxy hx hy 0 (fun G hG h => by
    obtain ⟨h1, h2⟩ := rect_no_flip hG
    exact hT (h1 ▸ h2 ▸ h)) h0 h1 t
  simpa using this

open Classical in
/-- lem::rectangles, one rectangle: `E[e^{tZ} 1_E] ≤ e^{2v²}` once `v = 2|g| θ e^t ≤ 1/2`. -/
theorem rect_mgf_le (T : Graph n) {x y : Fin n} (hxy : x ≠ y) {g : Finset (Fin n)}
    (hx : x ∉ g) (hy : y ∉ g) {θ t : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (ht : 0 ≤ t)
    (hv : 2 * #g * θ * exp t ≤ 1 / 2) :
    flipExpect T θ (fun G => exp (t * rectFlips T G x y g) *
        (if nbrCount G g x = nbrCount G g y then 1 else 0)) ≤
      exp (2 * (2 * #g * θ * exp t) ^ 2) := by
  have hv0 : 0 ≤ 2 * #g * θ * exp t := by positivity
  obtain ⟨hA, hB⟩ := exp_sub_le_exp_two_mul_sq hv0 hv
  by_cases hT : nbrCount T g x = nbrCount T g y
  · exact (rect_mgf_agree T hxy hx hy hT h0 h1 ht).trans hA
  · exact (rect_mgf_differ T hxy hx hy hT h0 h1 ht).trans hB

open Classical in
/-- The factor of one rectangle is determined by its pair block. -/
theorem determinedBy_rectFactor (T : Graph n) {x y : Fin n} (hxy : x ≠ y) {g : Finset (Fin n)}
    (hx : x ∉ g) (hy : y ∉ g) (t : ℝ) :
    DeterminedBy (pairStarBlock x y g) (fun F => exp (t * rectFlips T (T ∆ F) x y g) *
      (if nbrCount (T ∆ F) g x = nbrCount (T ∆ F) g y then 1 else 0)) := by
  have hE : DeterminedBy (pairStarBlock x y g) (fun F => exp (t * rectFlips T (T ∆ F) x y g)) := by
    have h := determinedBy_comp_inf (pairStarBlock x y g)
      (fun B : Graph n => exp (t * (B.edgeSet.ncard : ℝ)))
    intro F F' hF
    have := h F F' hF
    simp only at this
    beta_reduce
    rw [rectFlips_symmDiff T F hxy hx, rectFlips_symmDiff T F' hxy hx]
    exact this
  have hX : DeterminedBy (pairStarBlock x y g) (fun F => id (nbrCount (T ∆ F) g x)) :=
    determinedBy_symmDiff (determinedBy_nbrCount (fun w hw _ =>
      le_sup_left (α := Graph n) (starBlock_adj_of_mem hx hw)) id) T
  have hY : DeterminedBy (pairStarBlock x y g) (fun F => id (nbrCount (T ∆ F) g y)) :=
    determinedBy_symmDiff (determinedBy_nbrCount (fun w hw _ =>
      le_sup_right (α := Graph n) (starBlock_adj_of_mem hy hw)) id) T
  refine hE.mul fun F F' hF => ?_
  have e₁ := hX F F' hF
  have e₂ := hY F F' hF
  simp only [id] at e₁ e₂
  simp only [e₁, e₂]

/-- lem::rectangles, the product over the disjoint rectangles: if `2v² ≤ κ |g| θ` for every
group, then `E[e^{t · crossFlips} 1_{all equalities}] ≤ exp(κ θ |P| |W| / 2)`. -/
theorem rect_product : ∀ {n : ℕ} (T : Graph n) {prs : List (Fin n × Fin n)}, IsPairing prs →
    ∀ {gs : List (Finset (Fin n))}, IsGrouping gs → Disjoint (endpoints prs) (groupUnion gs) →
    ∀ {θ t κ : ℝ}, 0 ≤ θ → θ ≤ 1 → 0 ≤ t → (∀ g ∈ gs, 2 * #g * θ * exp t ≤ 1 / 2) →
    (∀ g ∈ gs, 2 * (2 * #g * θ * exp t) ^ 2 ≤ κ * (#g * θ)) →
      flipExpect T θ (fun G => exp (t * crossFlips T G (endpoints prs) (groupUnion gs)) *
        (if ∀ xy ∈ prs, ∀ g ∈ gs, nbrCount G g xy.1 = nbrCount G g xy.2 then 1 else 0)) ≤
      exp (κ * θ * #(endpoints prs) * #(groupUnion gs) / 2) := by
  intro n T prs hprs gs hgs hdisj θ t κ h0 h1 ht hv hκ
  classical
  have hxg : ∀ (i : Fin prs.length) (j : Fin gs.length), prs[i].1 ∉ gs[j] := fun i j h =>
    Finset.disjoint_left.1 hdisj (fst_mem_endpoints i) (getElem_subset_groupUnion j h)
  have hyg : ∀ (i : Fin prs.length) (j : Fin gs.length), prs[i].2 ∉ gs[j] := fun i j h =>
    Finset.disjoint_left.1 hdisj (snd_mem_endpoints i) (getElem_subset_groupUnion j h)
  have hexp : ∀ G : Graph n, exp (t * crossFlips T G (endpoints prs) (groupUnion gs)) =
      ∏ ij : Fin prs.length × Fin gs.length,
        exp (t * rectFlips T G prs[ij.1].1 prs[ij.1].2 gs[ij.2]) := by
    intro G
    rw [crossFlips_eq_sum_rectFlips T G hprs hgs, Fintype.prod_prod_type]
    simp only [← Fin.sum_univ_fun_getElem, Nat.cast_sum, mul_sum, Real.exp_sum]
    rfl
  have hind : ∀ G : Graph n,
      (if ∀ xy ∈ prs, ∀ g ∈ gs, nbrCount G g xy.1 = nbrCount G g xy.2 then (1 : ℝ) else 0) =
        ∏ ij : Fin prs.length × Fin gs.length,
          (if nbrCount G gs[ij.2] prs[ij.1].1 = nbrCount G gs[ij.2] prs[ij.1].2 then 1 else 0) := by
    intro G
    rw [prod_boole]
    have hiff : (∀ xy ∈ prs, ∀ g ∈ gs, nbrCount G g xy.1 = nbrCount G g xy.2) ↔
        ∀ ij ∈ (univ : Finset (Fin prs.length × Fin gs.length)),
          nbrCount G gs[ij.2] prs[ij.1].1 = nbrCount G gs[ij.2] prs[ij.1].2 := by
      simp only [forall_mem_iff_fin, mem_univ, true_implies, Prod.forall]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.1 h₁) h₂
    · exact absurd (hiff.2 h₂) h₁
    · rfl
  have hQ : ((univ : Finset (Fin prs.length × Fin gs.length)) :
      Set (Fin prs.length × Fin gs.length)).PairwiseDisjoint
      (fun ij => pairStarBlock prs[ij.1].1 prs[ij.1].2 gs[ij.2]) := by
    rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ hij
    by_cases hi : i = i'
    · subst hi
      have hj : j ≠ j' := fun h => hij (by rw [h])
      exact disjoint_pairStarBlock (fun _ => hgs.disjoint_of_ne hj) (hxg i j') (hyg i j')
    · exact disjoint_pairStarBlock (fun h => absurd h (hprs.no_common hi)) (hxg i j')
        (hyg i j')
  have hfac : ∀ ij : Fin prs.length × Fin gs.length,
      expect n θ (fun F => exp (t * rectFlips T (T ∆ F) prs[ij.1].1 prs[ij.1].2 gs[ij.2]) *
        (if nbrCount (T ∆ F) gs[ij.2] prs[ij.1].1 = nbrCount (T ∆ F) gs[ij.2] prs[ij.1].2
          then 1 else 0)) ≤ exp (κ * (#gs[ij.2] * θ)) := by
    intro ij
    have hg := List.getElem_mem (l := gs) ij.2.2
    exact (rect_mgf_le T (hprs.ne ij.1) (hxg ij.1 ij.2) (hyg ij.1 ij.2) h0 h1 ht
      (hv _ hg)).trans (exp_le_exp.2 (hκ _ hg))
  have hS : ∑ ij : Fin prs.length × Fin gs.length, κ * ((#gs[ij.2] : ℝ) * θ) =
      κ * θ * #(endpoints prs) * #(groupUnion gs) / 2 := by
    have h2 := two_mul_sum_card_groups hprs hgs
    rw [← Fin.sum_univ_fun_getElem] at h2
    have h2' : (2 : ℝ) * (prs.length * ∑ j : Fin gs.length, (#gs[j] : ℝ)) =
        #(endpoints prs) * #(groupUnion gs) := by exact_mod_cast h2
    have h3 : ∑ j : Fin gs.length, κ * ((#gs[j] : ℝ) * θ) =
        κ * θ * ∑ j : Fin gs.length, (#gs[j] : ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have h4 : ∑ ij : Fin prs.length × Fin gs.length, κ * ((#gs[ij.2] : ℝ) * θ) =
        ∑ _i : Fin prs.length, ∑ j : Fin gs.length, κ * ((#gs[j] : ℝ) * θ) :=
      Fintype.sum_prod_type _
    rw [h4, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, h3]
    linear_combination (κ * θ / 2) * h2'
  rw [flipExpect]
  calc expect n θ (fun F => exp (t * crossFlips T (T ∆ F) (endpoints prs) (groupUnion gs)) *
        (if ∀ xy ∈ prs, ∀ g ∈ gs, nbrCount (T ∆ F) g xy.1 = nbrCount (T ∆ F) g xy.2
          then 1 else 0))
      = expect n θ (fun F => ∏ ij : Fin prs.length × Fin gs.length,
          exp (t * rectFlips T (T ∆ F) prs[ij.1].1 prs[ij.1].2 gs[ij.2]) *
            (if nbrCount (T ∆ F) gs[ij.2] prs[ij.1].1 = nbrCount (T ∆ F) gs[ij.2] prs[ij.1].2
              then 1 else 0)) := by
        refine expect_congr fun F => ?_
        rw [hexp, hind, prod_mul_distrib]
    _ = ∏ ij : Fin prs.length × Fin gs.length,
          expect n θ (fun F => exp (t * rectFlips T (T ∆ F) prs[ij.1].1 prs[ij.1].2 gs[ij.2]) *
            (if nbrCount (T ∆ F) gs[ij.2] prs[ij.1].1 = nbrCount (T ∆ F) gs[ij.2] prs[ij.1].2
              then 1 else 0)) :=
        expect_prod_of_disjoint univ _ hQ _ fun ij _ =>
          determinedBy_rectFactor T (hprs.ne ij.1) (hxg ij.1 ij.2) (hyg ij.1 ij.2) t
    _ ≤ ∏ ij : Fin prs.length × Fin gs.length, exp (κ * (#gs[ij.2] * θ)) :=
        prod_le_prod₀ (fun ij _ => expect_nonneg h0 h1 fun F => by
          split_ifs <;> simp [(exp_pos _).le]) fun ij _ => hfac ij
    _ = exp (κ * θ * #(endpoints prs) * #(groupUnion gs) / 2) := by
        rw [← Real.exp_sum, hS]

/-- The step of lem::rectangles holds. -/
theorem rectSteps : RectSteps := ⟨rect_product⟩

end GraphLinear.Refine
