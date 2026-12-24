import GraphLinear.Anchors.AbsorbFair
import GraphLinear.Anchors.RowLaw

/-!
# The conditional law of the auxiliary bits inside a side (`anchors lem::success`, S7)

Summing out the fair bits of the anchor graph (the absorption) and the rows leaves the weight
`innerWeight` of the auxiliary bits inside `W` as a constant times the product weight times the
probability of the row constraints (`innerWeight_eq`). Changing one auxiliary bit inside `W`
changes at most two row requirements (`condExpect_rows_flip`), so the auxiliary bits inside `W`
have the one-bit conditional bounds `[α / 4, 4 α]` (`condBdd_rows`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- **`lem::success`, step S7, after the absorption**: summing out the fair bits of `H` and
the rows, the inner weight is the constant of the absorption times the product weight of the
bits outside the rows times the probability, over the rows alone, of the parity constraints
outside `τ`. -/
theorem innerWeight_eq (α β : ℝ) (pe : Sym2 (Fin n) → ℝ) {S W L' τ : Finset (Fin n)}
    {H : Graph n} (hanc : Anchor S W L' τ H) (A : Finset (Fin n)) (y : Bits n) :
    innerWeight α β pe S A W L' H y =
      absorbConst H τ S A * (MaskEv H).indicator 1 y *
        (∏ z ∈ (layerPos Layer.aux (crossBlock W L'))ᶜ,
          if y z then rates α β pe z else 1 - rates α β pe z) *
        condExpect (rates α β pe) (layerPos Layer.aux (crossBlock W L'))
          ((ExtEv S A τ).indicator 1) y := by
  have hdisj : Disjoint (layerPos Layer.aux (crossBlock W L')) (layerPos Layer.fair H) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    have h3 : Layer.aux = Layer.fair := (mem_layerPos.1 h1).1.symm.trans (mem_layerPos.1 h2).1
    cases h3
  have hmΦ : DetBy (↑(layerPos Layer.fair H) : Set (Layer × Pair n))ᶜ
      ((MaskEv H).indicator (1 : Bits n → ℝ)) :=
    maskEv_detBy H fun z hz hm => by
      have h3 : Layer.fair = Layer.mask := (mem_layerPos.1 hz).1.symm.trans hm
      cases h3
  have hmQ : DetBy (↑(layerPos Layer.aux (crossBlock W L')) : Set (Layer × Pair n))ᶜ
      (fun y' => absorbConst H τ S A * (MaskEv H).indicator (1 : Bits n → ℝ) y') := by
    have h0 : DetBy (↑(layerPos Layer.aux (crossBlock W L')) : Set (Layer × Pair n))ᶜ
        ((MaskEv H).indicator (1 : Bits n → ℝ)) :=
      maskEv_detBy H fun z hz hm => by
        have h3 : Layer.aux = Layer.mask := (mem_layerPos.1 hz).1.symm.trans hm
        cases h3
    intro x x' h
    show absorbConst H τ S A * _ = absorbConst H τ S A * _
    rw [h0 x x' h]
  -- the fair bits are summed out by the absorption
  have hfair : ∀ y' : Bits n, fibreSum (layerPos Layer.fair H) (parWeight α β pe S A H) y' =
      (Trials.weight (rates α β pe) y' * (ExtEv S A τ).indicator 1 y') *
        (absorbConst H τ S A * (MaskEv H).indicator 1 y') := by
    intro y'
    have e : parWeight α β pe S A H = fun y'' => Trials.weight (rates α β pe) y'' *
        (ParEv S A).indicator 1 y'' * (MaskEv H).indicator 1 y'' := by
      funext y''
      unfold parWeight
      rw [Set.inter_indicator_one]
      simp only [Pi.mul_apply]
      ring
    rw [e]
    by_cases hy' : y' ∈ MaskEv H
    · rw [absorb_weight α β pe hanc.conn hanc.subτ A hmΦ y' hy']
      ring
    · rw [fibreSum_mul_of_detBy _ hmΦ, Set.indicator_of_notMem hy']
      ring
  unfold innerWeight rowPos
  rw [fibreSum_union hdisj]
  have e2 : fibreSum (layerPos Layer.fair H) (parWeight α β pe S A H) = fun y' =>
      (Trials.weight (rates α β pe) y' * (ExtEv S A τ).indicator 1 y') *
        (absorbConst H τ S A * (MaskEv H).indicator 1 y') := funext hfair
  rw [e2, fibreSum_mul_of_detBy _ hmQ, fibreSum_weight_mul]
  ring

/-- **`lem::success`, step S7, "changing one auxiliary bit affects two row requirements"**:
the probability of the constraints over the rows changes by a factor in `[1/4, 4]` when one
auxiliary bit inside `W` is changed. -/
theorem condExpect_rows_flip (α β : ℝ) (pe : Sym2 (Fin n) → ℝ) {S W L' τ : Finset (Fin n)}
    {H : Graph n} (hanc : Anchor S W L' τ H) (A : Finset (Fin n)) (hα : 0 ≤ 1 - 2 * α)
    (hb : (1 - 2 * α) ^ #L' ≤ 1 / 3) {z : Layer × Pair n}
    (hz : z ∈ layerPos Layer.aux (crossBlock W W)) (y : Bits n) :
    condExpect (rates α β pe) (layerPos Layer.aux (crossBlock W L'))
        ((ExtEv S A τ).indicator 1) (Function.update y z true) ≤
      4 * condExpect (rates α β pe) (layerPos Layer.aux (crossBlock W L'))
        ((ExtEv S A τ).indicator 1) (Function.update y z false) ∧
    condExpect (rates α β pe) (layerPos Layer.aux (crossBlock W L'))
        ((ExtEv S A τ).indicator 1) (Function.update y z false) ≤
      4 * condExpect (rates α β pe) (layerPos Layer.aux (crossBlock W L'))
        ((ExtEv S A τ).indicator 1) (Function.update y z true) := by
  have hzW : ∀ u ∈ z.2.1, u ∈ W := mem_of_mem_crossBlock_self (mem_layerPos.1 hz).2
  -- away from the pair of `z` the graphs do not change
  have hadj : ∀ (b : Bool) (u v : Fin n), u ∉ z.2.1 →
      ((graphOf (Trials.erase (layerPos Layer.aux (crossBlock W L'))
          (Function.update y z b))).Adj u v ↔
        (graphOf (Trials.erase (layerPos Layer.aux (crossBlock W L')) y)).Adj u v) ∧
      ((graphOf (Function.update y z b)).Adj u v ↔ (graphOf y).Adj u v) := by
    intro b u v hu
    have hne : ∀ (l : Layer) (e : Pair n), e.1 = s(u, v) → (l, e) ≠ z := by
      intro l e he hz'
      apply hu
      rw [← hz']
      show u ∈ e.1
      rw [he]
      exact Sym2.mem_mk_left u v
    constructor
    · refine graphOf_adj_congr fun l e he => ?_
      show (Function.update y z b (l, e) &&
          decide ((l, e) ∉ layerPos Layer.aux (crossBlock W L'))) =
        (y (l, e) && decide ((l, e) ∉ layerPos Layer.aux (crossBlock W L')))
      rw [Function.update_of_ne (hne l e he)]
    · exact graphOf_adj_congr fun l e he => Function.update_of_ne (hne l e he) _ _
  -- the constraints away from `τ ∪ W` do not change
  have hExt : ∀ b : Bool, (ExtEv S A (τ ∪ W)).indicator (1 : Bits n → ℝ)
      (Function.update y z b) = (ExtEv S A (τ ∪ W)).indicator 1 y := by
    intro b
    have hiff : Function.update y z b ∈ ExtEv S A (τ ∪ W) ↔ y ∈ ExtEv S A (τ ∪ W) := by
      refine forall₂_congr fun v hv => ?_
      have hvW : v ∉ z.2.1 := fun h' =>
        (Finset.mem_sdiff.1 hv).2 (Finset.mem_union_right _ (hzW v h'))
      rw [nbrCount_congr_adj fun u _ => (hadj b v u hvW).2]
    by_cases hm : y ∈ ExtEv S A (τ ∪ W)
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.2 hm)]
      rfl
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem fun h' => hm (hiff.1 h')]
  -- at most two rows change their requirement
  have hcard : #(W.filter fun x => x ∈ z.2.1) ≤ 2 := by
    obtain ⟨a, b, hab⟩ : ∃ a b, z.2.1 = s(a, b) :=
      Sym2.ind (fun a b => ⟨a, b, rfl⟩) z.2.1
    refine (Finset.card_le_card (t := {a, b}) fun x hx => ?_).trans Finset.card_le_two
    have hx' := (Finset.mem_filter.1 hx).2
    rw [hab, Sym2.mem_iff] at hx'
    simpa using hx'
  have htwo : ∏ x ∈ W, (if x ∈ z.2.1 then (2 : ℝ) else 1) ≤ 4 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    calc (2 : ℝ) ^ #(W.filter fun x => x ∈ z.2.1) ≤ 2 ^ 2 :=
          pow_le_pow_right₀ (by norm_num) hcard
      _ = 4 := by norm_num
  have hrow : ∀ b b' : Bool,
      ∏ x ∈ W, rowProb α #L' (Even (nbrCount (graphOf (Trials.erase
          (layerPos Layer.aux (crossBlock W L')) (Function.update y z b))) S x) ↔ x ∈ A) ≤
        4 * ∏ x ∈ W, rowProb α #L' (Even (nbrCount (graphOf (Trials.erase
          (layerPos Layer.aux (crossBlock W L')) (Function.update y z b'))) S x) ↔ x ∈ A) := by
    intro b b'
    have hpos : ∀ (b'' : Bool) (x : Fin n), 0 ≤ rowProb α #L' (Even (nbrCount (graphOf
        (Trials.erase (layerPos Layer.aux (crossBlock W L')) (Function.update y z b''))) S x) ↔
          x ∈ A) := fun b'' x => le_trans (by norm_num) (rowProb_bounds hα hb _).1
    have hterm : ∀ x ∈ W, rowProb α #L' (Even (nbrCount (graphOf (Trials.erase
          (layerPos Layer.aux (crossBlock W L')) (Function.update y z b))) S x) ↔ x ∈ A) ≤
        (if x ∈ z.2.1 then (2 : ℝ) else 1) * rowProb α #L' (Even (nbrCount (graphOf
          (Trials.erase (layerPos Layer.aux (crossBlock W L')) (Function.update y z b'))) S x) ↔
            x ∈ A) := by
      intro x _
      by_cases hxz : x ∈ z.2.1
      · rw [ite_eq_left hxz]
        have h1 := rowProb_bounds hα hb (Even (nbrCount (graphOf (Trials.erase
          (layerPos Layer.aux (crossBlock W L')) (Function.update y z b))) S x) ↔ x ∈ A)
        have h2 := rowProb_bounds hα hb (Even (nbrCount (graphOf (Trials.erase
          (layerPos Layer.aux (crossBlock W L')) (Function.update y z b'))) S x) ↔ x ∈ A)
        linarith [h1.2, h2.1]
      · rw [ite_eq_right hxz, one_mul]
        refine le_of_eq (rowProb_congr α #L' ?_)
        rw [nbrCount_congr_adj fun u _ => (hadj b x u hxz).1,
          nbrCount_congr_adj fun u _ => (hadj b' x u hxz).1]
    calc _ ≤ ∏ x ∈ W, (if x ∈ z.2.1 then (2 : ℝ) else 1) * rowProb α #L' (Even (nbrCount
          (graphOf (Trials.erase (layerPos Layer.aux (crossBlock W L'))
            (Function.update y z b'))) S x) ↔ x ∈ A) :=
          Finset.prod_le_prod₀ (fun x _ => hpos b x) hterm
      _ = (∏ x ∈ W, (if x ∈ z.2.1 then (2 : ℝ) else 1)) * ∏ x ∈ W, rowProb α #L' (Even
          (nbrCount (graphOf (Trials.erase (layerPos Layer.aux (crossBlock W L'))
            (Function.update y z b'))) S x) ↔ x ∈ A) := Finset.prod_mul_distrib
      _ ≤ _ := mul_le_mul_of_nonneg_right htwo (Finset.prod_nonneg fun x _ => hpos b' x)
  have hE0 : 0 ≤ (ExtEv S A (τ ∪ W)).indicator (1 : Bits n → ℝ) y := indicator_one_nonneg _ _
  rw [condExpect_rows α β pe hanc A, condExpect_rows α β pe hanc A, hExt, hExt]
  constructor
  · calc _ ≤ (ExtEv S A (τ ∪ W)).indicator (1 : Bits n → ℝ) y * (4 * _) :=
          mul_le_mul_of_nonneg_left (hrow true false) hE0
      _ = _ := by ring
  · calc _ ≤ (ExtEv S A (τ ∪ W)).indicator (1 : Bits n → ℝ) y * (4 * _) :=
          mul_le_mul_of_nonneg_left (hrow false true) hE0
      _ = _ := by ring

/-- **`lem::success`, step S7, the conditional law**. Conditionally on the internal parities of the
side and on everything else that is fixed, the auxiliary bits inside `W` are a reservoir: their
weight `innerWeight` has the one-bit conditional bounds `[α / 4, 4 α]` ("its conditional odds are
multiplied by a factor in `[1/4, 4]`, so its conditional probability is in `[d / (4 N), 4 d / N]`",
`α = d / N`). -/
theorem condBdd_rows {α β : ℝ} {pe : Sym2 (Fin n) → ℝ} (hθ : IsRates (rates α β pe))
    {S W L' τ : Finset (Fin n)} {H : Graph n} (hanc : Anchor S W L' τ H) (A : Finset (Fin n))
    (hα0 : 0 ≤ α) (hα : 0 ≤ 1 - 2 * α) (hb : (1 - 2 * α) ^ #L' ≤ 1 / 3) :
    CondBdd (↑(layerPos Layer.aux (crossBlock W W)) : Set (Layer × Pair n))
      (innerWeight α β pe S A W L' H) (α / 4) (4 * α) := by
  have hθα : ∀ z : Layer × Pair n, z.1 = Layer.aux → rates α β pe z = α := by
    rintro ⟨l, e⟩ hl
    have hl' : l = Layer.aux := hl
    subst hl'
    rfl
  refine ⟨fun y => ?_, fun z hz y => ?_⟩
  · unfold innerWeight fibreSum
    refine Finset.sum_nonneg fun y' _ => ?_
    split_ifs
    · exact mul_nonneg (weight_nonneg hθ _) (indicator_one_nonneg _ _)
    · exact le_rfl
  · have hzaux : z.1 = Layer.aux := (mem_layerPos.1 hz).1
    have hzQ : z ∈ (layerPos Layer.aux (crossBlock W L'))ᶜ := by
      rw [Finset.mem_compl]
      intro hzq
      obtain ⟨u, hu, huL⟩ := exists_mem_of_mem_crossBlock (mem_layerPos.1 hzq).2
      exact Finset.disjoint_left.1 (Finset.disjoint_of_subset_right hanc.subL hanc.disj)
        (mem_of_mem_crossBlock_self (mem_layerPos.1 hz).2 u hu) huL
    have hM : ∀ b : Bool, (MaskEv H).indicator (1 : Bits n → ℝ) (Function.update y z b) =
        (MaskEv H).indicator 1 y := by
      intro b
      refine (maskEv_detBy H (s := {z}) fun z' hz' hm => ?_).update (by simp) y b
      rw [Finset.mem_singleton.1 hz', hzaux] at hm
      cases hm
    have hB : ∀ b : Bool, (∏ z' ∈ (layerPos Layer.aux (crossBlock W L'))ᶜ,
        if Function.update y z b z' then rates α β pe z' else 1 - rates α β pe z') =
        (if b then α else 1 - α) *
          ∏ z' ∈ ((layerPos Layer.aux (crossBlock W L'))ᶜ).erase z,
            if y z' then rates α β pe z' else 1 - rates α β pe z' := by
      intro b
      rw [← Finset.mul_prod_erase _ _ hzQ, Function.update_self, hθα z hzaux]
      congr 1
      refine Finset.prod_congr rfl fun z' hz' => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hz')]
    obtain ⟨h10, h01⟩ := condExpect_rows_flip α β pe hanc A hα hb hz y
    rw [innerWeight_eq α β pe hanc A, innerWeight_eq α β pe hanc A, hM, hM, hB, hB]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    generalize condExpect (rates α β pe) (layerPos Layer.aux (crossBlock W L'))
      ((ExtEv S A τ).indicator 1) (Function.update y z true) = c1 at h10 h01 ⊢
    generalize condExpect (rates α β pe) (layerPos Layer.aux (crossBlock W L'))
      ((ExtEv S A τ).indicator 1) (Function.update y z false) = c0 at h10 h01 ⊢
    have hR : 0 ≤ ∏ z' ∈ ((layerPos Layer.aux (crossBlock W L'))ᶜ).erase z,
        if y z' then rates α β pe z' else 1 - rates α β pe z' := by
      refine Finset.prod_nonneg fun z' _ => ?_
      split_ifs
      · exact (hθ z').1
      · exact sub_nonneg.2 (hθ z').2
    generalize (∏ z' ∈ ((layerPos Layer.aux (crossBlock W L'))ᶜ).erase z,
        if y z' then rates α β pe z' else 1 - rates α β pe z') = R at hR ⊢
    have hC := absorbConst_nonneg H τ S A
    have hMi : 0 ≤ (MaskEv H).indicator (1 : Bits n → ℝ) y := indicator_one_nonneg _ _
    generalize absorbConst H τ S A = C at hC ⊢
    generalize (MaskEv H).indicator (1 : Bits n → ℝ) y = M at hMi ⊢
    have hc1 : 0 ≤ c1 := by linarith
    have hc0 : 0 ≤ c0 := by linarith
    have h1α : 0 ≤ 1 - α := by linarith
    have hK : 0 ≤ C * M * R * α := mul_nonneg (mul_nonneg (mul_nonneg hC hMi) hR) hα0
    have hbr : 1 / 4 * ((1 - α) * c0 + α * c1) ≤ c1 := by
      nlinarith [mul_le_mul_of_nonneg_left h01 h1α, mul_nonneg hα0 hc1]
    have hbr2 : c1 ≤ 4 * ((1 - α) * c0 + α * c1) := by
      nlinarith [mul_le_mul_of_nonneg_left h10 h1α, mul_nonneg hα0 hc1]
    constructor
    · calc α / 4 * (C * M * ((1 - α) * R) * c0 + C * M * (α * R) * c1)
          = C * M * R * α * (1 / 4 * ((1 - α) * c0 + α * c1)) := by ring
        _ ≤ C * M * R * α * c1 := mul_le_mul_of_nonneg_left hbr hK
        _ = C * M * (α * R) * c1 := by ring
    · calc C * M * (α * R) * c1 = C * M * R * α * c1 := by ring
        _ ≤ C * M * R * α * (4 * ((1 - α) * c0 + α * c1)) := mul_le_mul_of_nonneg_left hbr2 hK
        _ = 4 * α * (C * M * ((1 - α) * R) * c0 + C * M * (α * R) * c1) := by ring

end Anchors

end GraphLinear
