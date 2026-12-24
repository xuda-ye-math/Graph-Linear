import GraphLinear.Disparity.Down

/-!
# Higher-degree coordinates: the deterministic part

`disparity lem::up`, steps U2, U3 and U8. On the lower-degree coordinates (`lowMat`) the
majority behaviour of each cell of `Q₀` is removed: `R_xy = J_xy ⊕ maj_{u ∈ Q₀(x)} J_uy` for
`d_y < d_x` and `0` elsewhere (`upR`, `upR_apply`). Its rows have at most `2 Z_x` ones (step U2,
`mdegOn_upR_le`). For `y, y'` of equal `Q₀⁺` colour the columns `I_y = {x : R_xy = 1}`
(`upCol`) have equal lengths and differ exactly in the discrepancy of `y, y'` on the
higher-degree coordinates; for equal `Q₁` colour they also have the same sampled part (step U3).
The columns are compared through the second sample (`Yu`, `lem::pool` again), and
`z_y ≤ Z_y + Y_y` (step U8, `rowGap_le`).
-/

namespace GraphLinear.Disparity

open Finset Blocks Samples Scales

variable {n : ℕ}

/-- The lower-degree coordinates of `J`: `J_xy` for `d_y < d_x`, and zero elsewhere. -/
noncomputable def lowMat (J : Graph n) (act : Finset (Fin n)) : Mat n := fun x y =>
  adjMat J x y && decide (dg J act y < dg J act x)

/-- `lem::up`: the matrix `R_xy = J_xy ⊕ maj_{u ∈ Q₀(x)} J_uy` for `d_y < d_x`, and zero
elsewhere (`upR_apply`). It is the first change of `Thin` applied to the lower-degree
coordinates, with the cells of `Q₀`. -/
noncomputable def upR (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) : Mat n :=
  thinR (lowMat J act) act (Q₀ J act M₁)

/-- `lem::up`: the column `I_y = {x : R_xy = 1}`. -/
noncomputable def upCol (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) (y : Fin n) :
    Finset (Fin n) :=
  colOn (upR J act M₁) act y

/-- The candidates of `lem::up`: active points with columns of equal length. -/
def cand₁ (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) (y y' : Fin n) : Prop :=
  y' ∈ act ∧ #(upCol J act M₁ y') = #(upCol J act M₁ y)

/-- The candidate relation of `lem::up` is decidable. -/
noncomputable instance cand₁.decidableRel (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) :
    DecidableRel (cand₁ J act M₁) := fun x y => by
  unfold cand₁
  infer_instance

/-- `lem::up`: the pooled count `Y_y` of the column `I_y` under the second sample. -/
noncomputable def Yu (J : Graph n) (act : Finset (Fin n)) (M₁ M₂ : Sample n) (y : Fin n) : ℕ :=
  pooled (upCol J act M₁) (cand₁ J act M₁) M₂ y

/-- The candidates of `lem::up` have columns of equal length. -/
theorem cand₁_size (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) :
    ∀ y y', cand₁ J act M₁ y y' → #(upCol J act M₁ y') = #(upCol J act M₁ y) :=
  fun _ _ h => h.2

/-- The columns lie in the active set. -/
theorem upCol_subset (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) (y : Fin n) :
    upCol J act M₁ y ⊆ act := filter_subset _ _

/-- Membership in a column `I_y`. -/
theorem mem_upCol {J : Graph n} {act : Finset (Fin n)} {M₁ : Sample n} {x y : Fin n} :
    x ∈ upCol J act M₁ y ↔ x ∈ act ∧ upR J act M₁ x y = true := mem_colOn

/-- Points of equal `Q₀` colour have equal degrees. -/
theorem dg_eq_of_Q₀ (J : Graph n) {act : Finset (Fin n)} (M₁ : Sample n) {x y : Fin n}
    (hx : x ∈ act) (hy : y ∈ act) (h : Q₀ J act M₁ x = Q₀ J act M₁ y) :
    dg J act x = dg J act y := ((Q₀_eq_iff J M₁ hx hy).1 h).1

/-- The entries of `R` in the form of the outline. -/
theorem upR_apply (J : Graph n) {act : Finset (Fin n)} (M₁ : Sample n) {x : Fin n}
    (hx : x ∈ act) (y : Fin n) :
    upR J act M₁ x y = if dg J act y < dg J act x then
      xor (adjMat J x y) (maj (cellOn act (Q₀ J act M₁) x) fun u => adjMat J u y)
      else false := by
  have hcell : ∀ u ∈ cellOn act (Q₀ J act M₁) x, dg J act u = dg J act x := fun u hu => by
    rw [mem_cellOn] at hu
    exact dg_eq_of_Q₀ J M₁ hu.1 hx hu.2
  unfold upR thinR
  by_cases h : dg J act y < dg J act x
  · rw [ite_eq_left h]
    have h1 : lowMat J act x y = adjMat J x y := by
      unfold lowMat
      simp [h]
    have h2 : maj (cellOn act (Q₀ J act M₁) x) (fun z => lowMat J act z y) =
        maj (cellOn act (Q₀ J act M₁) x) (fun u => adjMat J u y) :=
      maj_congr fun u hu => by
        unfold lowMat
        rw [hcell u hu]
        simp [h]
    rw [h1, h2]
  · rw [ite_eq_right h]
    have h1 : lowMat J act x y = false := by
      unfold lowMat
      simp [h]
    have h2 : maj (cellOn act (Q₀ J act M₁) x) (fun z => lowMat J act z y) = false :=
      maj_of_const ⟨x, self_mem_cellOn _ hx⟩ fun u hu => by
        unfold lowMat
        rw [hcell u hu]
        simp [h]
    rw [h1, h2]
    rfl

/-- `R_xy = 0` unless `d_y < d_x`. -/
theorem upR_of_not_lt (J : Graph n) {act : Finset (Fin n)} (M₁ : Sample n) {x : Fin n}
    (hx : x ∈ act) {y : Fin n} (h : ¬ dg J act y < dg J act x) : upR J act M₁ x y = false := by
  rw [upR_apply J M₁ hx y, ite_eq_right h]

/-- **`lem::up`, step U2**: "the row lengths `a_x` are at most `2 Z_x` by the averaging
argument of `lem::thin` on the lower-degree coordinates". -/
theorem mdegOn_upR_le (J : Graph n) {act : Finset (Fin n)} (M₁ : Sample n) {x : Fin n}
    (hx : x ∈ act) : mdegOn (upR J act M₁) act x ≤ 2 * Zd J act M₁ x := by
  refine (mdegOn_thinR_le (lowMat J act) (Q₀ J act M₁) hx).trans (Nat.mul_le_mul_left 2 ?_)
  unfold rowDiffOn
  refine Finset.sup_le fun y hy => ?_
  rw [mem_cellOn] at hy
  have hq : Q₀ J act M₁ x = Q₀ J act M₁ y := hy.2.symm
  have hd := dg_eq_of_Q₀ J M₁ hx hy.1 hq
  refine le_trans (card_le_card ?_) (card_symmDiff_low_le J M₁ hx hy.1 hq)
  have key : ∀ z, rowOn (lowMat J act) act z =
      (low J act z).filter fun v => dg J act v < dg J act z := by
    intro z
    ext v
    simp only [mem_rowOn, lowMat, mem_filter, mem_low, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, ha, hlt⟩
      exact ⟨⟨⟨hv, ha⟩, hlt.le⟩, hlt⟩
    · rintro ⟨⟨⟨hv, ha⟩, _⟩, hlt⟩
      exact ⟨hv, ha, hlt⟩
  rw [key, key, ← hd]
  intro v hv
  rw [mem_symmDiff] at hv ⊢
  simp only [mem_filter] at hv
  rcases hv with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl ⟨h1, fun h4 => h3 ⟨h4, h2⟩⟩
  · exact Or.inr ⟨h1, fun h4 => h3 ⟨h4, h2⟩⟩

/-- **`lem::up`, step U3, the majority bits**: "if `y, y'` have the same `Q₁` colour, they have
equal counts into each higher-degree `Q₀` cell; hence the majority bits used for the two
columns agree" (already for equal colours of `Q₀⁺`). -/
theorem maj_cell_eq (J : Graph n) {act : Finset (Fin n)} (M₁ : Sample n) {x y y' : Fin n}
    (hx : x ∈ act) (hy : y ∈ act) (hy' : y' ∈ act)
    (h : round (adjMat J) act (Q₀ J act M₁) y = round (adjMat J) act (Q₀ J act M₁) y') :
    maj (cellOn act (Q₀ J act M₁) x) (fun u => adjMat J u y) =
      maj (cellOn act (Q₀ J act M₁) x) (fun u => adjMat J u y') := by
  have hb := thinR_blockChange₂ (adjMat_isSymmOn J act) (Q₀ J act M₁) x hx x hx y hy y' hy'
    rfl h
  unfold thinR at hb
  have key : ∀ a m a' m' : Bool, xor a (xor a m) = xor a' (xor a' m') → m = m' := by decide
  exact key _ _ _ _ hb

/-- Points of equal `Q₀⁺` colour have equal degrees. -/
theorem dg_eq_of_round (J : Graph n) {act : Finset (Fin n)} (M₁ : Sample n) {y y' : Fin n}
    (hy : y ∈ act) (hy' : y' ∈ act)
    (h : round (adjMat J) act (Q₀ J act M₁) y = round (adjMat J) act (Q₀ J act M₁) y') :
    dg J act y = dg J act y' :=
  dg_eq_of_Q₀ J M₁ hy hy' (round_refinesOn _ _ _ y hy y' hy' h)

/-- **`lem::up`, step U3, the discrepancy**: for columns of equal `Q₀⁺` colour and a row of
higher degree, `R_xy ⊕ R_xy' = J_xy ⊕ J_xy'`. -/
theorem upR_xor (J : Graph n) {act : Finset (Fin n)} (M₁ : Sample n) {x y y' : Fin n}
    (hx : x ∈ act) (hy : y ∈ act) (hy' : y' ∈ act)
    (h : round (adjMat J) act (Q₀ J act M₁) y = round (adjMat J) act (Q₀ J act M₁) y')
    (hlt : dg J act y < dg J act x) :
    xor (upR J act M₁ x y) (upR J act M₁ x y') = xor (adjMat J x y) (adjMat J x y') := by
  have hd := dg_eq_of_round J M₁ hy hy' h
  have hlt' : dg J act y' < dg J act x := by
    rw [← hd]
    exact hlt
  rw [upR_apply J M₁ hx y, upR_apply J M₁ hx y', ite_eq_left hlt, ite_eq_left hlt',
    maj_cell_eq J M₁ hx hy hy' h]
  have key : ∀ a a' m : Bool, xor (xor a m) (xor a' m) = xor a a' := by decide
  exact key _ _ _

/-- **`lem::up`, step U3, equal lengths**: columns of equal `Q₀⁺` colour have equally many
ones in `R` (`h_y = h_{y'}`): on every higher-degree cell of `Q₀` the two columns have equal
counts and the same majority bit. -/
theorem card_upCol_eq (J : Graph n) {act : Finset (Fin n)} (M₁ : Sample n) {y y' : Fin n}
    (hy : y ∈ act) (hy' : y' ∈ act)
    (h : round (adjMat J) act (Q₀ J act M₁) y = round (adjMat J) act (Q₀ J act M₁) y') :
    #(upCol J act M₁ y) = #(upCol J act M₁ y') := by
  have hd := dg_eq_of_round J M₁ hy hy' h
  unfold upCol colOn
  rw [card_eq_sum_card_fiberwise (f := Q₀ J act M₁) (t := act.image (Q₀ J act M₁))
      (fun x hx => mem_coe.2 (mem_image_of_mem _ (mem_filter.1 (mem_coe.1 hx)).1)),
    card_eq_sum_card_fiberwise (f := Q₀ J act M₁) (t := act.image (Q₀ J act M₁))
      (fun x hx => mem_coe.2 (mem_image_of_mem _ (mem_filter.1 (mem_coe.1 hx)).1))]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hq
  have hfib : ∀ w, ((act.filter fun x => upR J act M₁ x w = true).filter
      fun x => Q₀ J act M₁ x = Q₀ J act M₁ x₀) =
        (cellOn act (Q₀ J act M₁) x₀).filter fun x => upR J act M₁ x w = true := by
    intro w
    unfold cellOn
    rw [filter_filter, filter_filter]
    exact filter_congr fun x _ => and_comm
  rw [hfib, hfib]
  by_cases hlt : dg J act y < dg J act x₀
  · have hval : ∀ w, dg J act w < dg J act x₀ →
        ((cellOn act (Q₀ J act M₁) x₀).filter fun x => upR J act M₁ x w = true) =
          (cellOn act (Q₀ J act M₁) x₀).filter fun x => xor (adjMat J x w)
            (maj (cellOn act (Q₀ J act M₁) x₀) fun u => adjMat J u w) = true := by
      intro w hw
      refine filter_congr fun x hx => ?_
      rw [mem_cellOn] at hx
      have hdx : dg J act x = dg J act x₀ := dg_eq_of_Q₀ J M₁ hx.1 hx₀ hx.2
      rw [upR_apply J M₁ hx.1 w, hdx, ite_eq_left hw, cellOn_congr hx.2]
    have hcnt : ∀ w ∈ act,
        #((cellOn act (Q₀ J act M₁) x₀).filter fun x => adjMat J x w = true) =
          #((rowOn (adjMat J) act w).filter (Q₀ J act M₁ · = Q₀ J act M₁ x₀)) := by
      intro w hw
      rw [rowOn_filter_eq]
      congr 1
      exact filter_congr fun x hx => by rw [adjMat_isSymm J x w]
    rw [hval y hlt, hval y' (by rw [← hd]; exact hlt), card_filter_xor_const,
      card_filter_xor_const, ← maj_cell_eq J M₁ hx₀ hy hy' h, hcnt y hy, hcnt y' hy',
      card_rowOn_cell_eq (adjMat J) (Q₀ J act M₁) hy hy' h]
  · have hval : ∀ w, ¬ dg J act w < dg J act x₀ →
        ((cellOn act (Q₀ J act M₁) x₀).filter fun x => upR J act M₁ x w = true) = ∅ := by
      intro w hw
      refine filter_eq_empty_iff.2 fun x hx => ?_
      rw [mem_cellOn] at hx
      have hdx : dg J act x = dg J act x₀ := dg_eq_of_Q₀ J M₁ hx.1 hx₀ hx.2
      rw [upR_of_not_lt J M₁ hx.1 (by rw [hdx]; exact hw)]
      simp
    rw [hval y hlt, hval y' (by rw [← hd]; exact hlt)]

/-- **`lem::up`, step U3, the sampled intersections**: columns of equal `Q₁` colour have the
same sampled part ("the original adjacency to `M₂` agrees, so `I_y ∩ M₂ = I_{y'} ∩ M₂`"). -/
theorem hit_upCol_eq (J : Graph n) {act : Finset (Fin n)} (M₁ M₂ : Sample n) {y y' : Fin n}
    (hy : y ∈ act) (hy' : y' ∈ act) (h : Q₁ J act M₁ M₂ y = Q₁ J act M₁ M₂ y') :
    hit M₂ (upCol J act M₁ y) = hit M₂ (upCol J act M₁ y') := by
  obtain ⟨hr, _, hh⟩ := (Q₁_eq_iff J M₁ M₂ hy hy').1 h
  have hd := dg_eq_of_round J M₁ hy hy' hr
  have hadj : ∀ x ∈ act, M₂ x = true → adjMat J x y = adjMat J x y' := by
    intro x hx hM
    have h1 : x ∈ hit M₂ (rowOn (adjMat J) act y) ↔ x ∈ hit M₂ (rowOn (adjMat J) act y') := by
      rw [hh]
    unfold hit at h1
    simp only [mem_filter, mem_rowOn, hx, hM, true_and, and_true] at h1
    rw [adjMat_isSymm J x y, adjMat_isSymm J x y']
    exact Bool.eq_iff_iff.2 h1
  have key : ∀ x ∈ act, M₂ x = true → upR J act M₁ x y = upR J act M₁ x y' := by
    intro x hx hM
    by_cases hlt : dg J act y < dg J act x
    · have h2 := upR_xor J M₁ hx hy hy' hr hlt
      rw [hadj x hx hM] at h2
      have k : ∀ p q : Bool, xor p q = xor (adjMat J x y') (adjMat J x y') → p = q := by
        intro p q
        cases p <;> cases q <;> simp
      exact k _ _ h2
    · rw [upR_of_not_lt J M₁ hx hlt, upR_of_not_lt J M₁ hx (by rw [← hd]; exact hlt)]
  ext x
  unfold hit
  simp only [mem_filter, mem_upCol]
  constructor
  · rintro ⟨⟨hx, hR⟩, hM⟩
    exact ⟨⟨hx, by rw [← key x hx hM]; exact hR⟩, hM⟩
  · rintro ⟨⟨hx, hR⟩, hM⟩
    exact ⟨⟨hx, by rw [key x hx hM]; exact hR⟩, hM⟩

/-- **`lem::up`, step U8, the two parts of a row difference**: for `y, y'` of equal `Q₀⁺`
colour, `N(y) △ N(y')` lies in `(S_y △ S_{y'}) ∪ (I_y △ I_{y'})` ("`I_y △ I_{y'}` is exactly
their discrepancy on higher-degree coordinates"). -/
theorem symmDiff_rowOn_subset (J : Graph n) {act : Finset (Fin n)} (M₁ : Sample n)
    {y y' : Fin n} (hy : y ∈ act) (hy' : y' ∈ act)
    (h : round (adjMat J) act (Q₀ J act M₁) y = round (adjMat J) act (Q₀ J act M₁) y') :
    symmDiff (rowOn (adjMat J) act y) (rowOn (adjMat J) act y') ⊆
      symmDiff (low J act y) (low J act y') ∪
        symmDiff (upCol J act M₁ y) (upCol J act M₁ y') := by
  have hd := dg_eq_of_round J M₁ hy hy' h
  intro v hv
  have hva : v ∈ act := by
    rcases mem_symmDiff.1 hv with h1 | h1
    · exact (mem_rowOn.1 h1.1).1
    · exact (mem_rowOn.1 h1.1).1
  by_cases hlt : dg J act y < dg J act v
  · refine mem_union_right _ ?_
    have h2 := upR_xor J M₁ hva hy hy' h hlt
    rw [adjMat_isSymm J v y, adjMat_isSymm J v y'] at h2
    rw [mem_symmDiff] at hv ⊢
    simp only [mem_rowOn, mem_upCol, hva, true_and] at hv ⊢
    revert hv h2
    cases adjMat J y v <;> cases adjMat J y' v <;> cases upR J act M₁ v y <;>
      cases upR J act M₁ v y' <;> simp
  · refine mem_union_left _ ?_
    have hle : dg J act v ≤ dg J act y := not_lt.1 hlt
    have hle' : dg J act v ≤ dg J act y' := by
      rw [← hd]
      exact hle
    rw [mem_symmDiff] at hv ⊢
    simp only [mem_low, hle, hle', and_true]
    exact hv

/-- **`lem::up`, step U8**: `z_y ≤ Z_y + Y_y`. -/
theorem rowGap_le (J : Graph n) {act : Finset (Fin n)} (M₁ M₂ : Sample n) {y : Fin n}
    (hy : y ∈ act) : rowGap J act M₁ M₂ y ≤ Zd J act M₁ y + Yu J act M₁ M₂ y := by
  unfold rowGap rowDiffOn
  refine Finset.sup_le fun y' hy' => ?_
  rw [mem_cellOn] at hy'
  have hQ : Q₁ J act M₁ M₂ y = Q₁ J act M₁ M₂ y' := hy'.2.symm
  have hr := Q₁_refinesOn_round J act M₁ M₂ y hy y' hy'.1 hQ
  have h0 := round_refinesOn _ _ _ y hy y' hy'.1 hr
  have h1 := card_symmDiff_low_le J M₁ hy hy'.1 h0
  have h2 : #(symmDiff (upCol J act M₁ y) (upCol J act M₁ y')) ≤ Yu J act M₁ M₂ y :=
    card_symmDiff_le_pooled (cand₁_size J act M₁) M₂
      ⟨hy'.1, (card_upCol_eq J M₁ hy hy'.1 hr).symm⟩ (hit_upCol_eq J M₁ M₂ hy hy'.1 hQ).symm
  calc #(symmDiff (rowOn (adjMat J) act y) (rowOn (adjMat J) act y'))
      ≤ #(symmDiff (low J act y) (low J act y') ∪
          symmDiff (upCol J act M₁ y) (upCol J act M₁ y')) :=
        card_le_card (symmDiff_rowOn_subset J M₁ hy hy'.1 hr)
    _ ≤ _ := (card_union_le _ _).trans (add_le_add h1 h2)

end GraphLinear.Disparity
