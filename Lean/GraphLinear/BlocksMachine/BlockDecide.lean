import GraphLinear.BlocksMachine.BlockBucket

/-!
# The output of one bucket on the machine

`decide_wp`: at a bucket of `k` pairs of the row `x` in the cell `a` of size `s`, the program
`decideB b` writes an output `Wb` of the bucket (`BOut`) after the written prefix: for `b`, the
copy of the bucket when `2 k < s` and otherwise the stamps and the listing of the cell; for
`¬ b`, nothing when `k = s` and otherwise the copy. The listed cell has at most `2 k` points, so
the cost is at most `29 k + 11` (refinement lem::thin: "when changing a block enumerate its
positions, at most twice its current weight"). The stamps stay at most the mark `j₀ + 1`.
-/

namespace GraphLinear.BlocksMachine.BlockRun

open Finset Blocks Structured Routines Machine

variable {w v e D nO S' D' u : ℕ} {q : Fin u → ℕ} {P : List (ℕ × ℕ)} {O CL : List ℕ}
  {en : ℕ → ℕ} {σ : HState}

/-- **The output of one bucket.** -/
theorem decide_wp {b : Bool} {M : Mat u} {ρ : HState} {j₀ kk a : ℕ} {xF : Fin u}
    {st : ℕ → ℕ} {W : List (ℕ × ℕ)}
    (hC : Ctx v e D q P O CL en σ) (hL : Lay v e D nO S' D') (hf : Fr (SW v nO) (SB e S' D') σ ρ)
    (hP : PairsOf M P) (ha : a < u) (hJ : ρ.var (v + 80) = j₀)
    (hm : ρ.var (v + 83) = j₀ + 1) (hx : ρ.var (v + 85) = xF.val) (hav : ρ.var (v + 86) = a)
    (hk : ρ.var (v + 93) = kk) (hs : ρ.var (v + 94) = (cellL q a).length)
    (hjk : j₀ + kk ≤ P.length) (hk1 : 1 ≤ kk)
    (hBk : ∀ i, i ∈ bkt O j₀ kk ↔ i < P.length ∧ rowK P i = xF ∧ colK q P i = a)
    (hnd : (bkt O j₀ kk).Nodup) (ho : Out nO S' D' W ρ)
    (hroom : ∀ Wb, BOut b M q xF a Wb →
      (W ++ Wb).length ≤ (σ.arr S').length ∧ (W ++ Wb).length ≤ (σ.arr D').length)
    (hst : ρ.arr (e + 11) = tab u st) (hstj : ∀ z, st z ≤ j₀)
    (hw : W.length + 2 * P.length + 2 * u + 1 < 2 ^ w) (hcl : CL.length = u) :
    WP w (decideB b v e D nO S' D') (fun c ρ' => ∃ Wb st', c ≤ 29 * kk + 11 ∧
      BOut b M q xF a Wb ∧ Out nO S' D' (W ++ Wb) ρ' ∧ ρ'.arr (e + 11) = tab u st' ∧
      (∀ z, st' z ≤ j₀ + 1) ∧ Fr (SW v nO) (SB e S' D') σ ρ' ∧
      (∀ y, ¬ win v 95 106 y → y ≠ nO → ρ'.var y = ρ.var y)) ρ := by
  have hC' := hC.of_fr hL hf
  have hn : ∀ i, 40 ≤ i → i < 200 → v + i ≠ nO := fun i h1 h2 e =>
    hL.n (by rw [← e]; simp only [win]; omega)
  have hlb : (bkt O j₀ kk).length = kk := length_bkt (by rw [hC.oLen]; omega)
  have hkc : kk = #(rowCell M q xF a) := by rw [← hlb]; exact length_bucket hP hnd hBk
  have hsc : (cellL q a).length = #(cellF q a) := length_cellL_eq a
  have hS'e : S' ≠ e + 11 := fun h => by have := hL.s'; omega
  have hD'e : D' ≠ e + 11 := fun h => by have := hL.d'; omega
  have hrow : ∀ i ∈ bkt O j₀ kk, (pr P i).1 = xF := fun i hi => ((hBk i).1 hi).2.1
  have hcol : ∀ i < P.length, (pr P i).2 < u := fun i hi => (hP.lt (pr_mem hi)).2
  -- the copy, from any state with the data of the bucket
  have copy : ∀ ρ₁ : HState, Fr (SW v nO) (SB e S' D') σ ρ₁ →
      (∀ y, ¬ win v 95 106 y → y ≠ nO → ρ₁.var y = ρ.var y) →
      (∀ A, A ≠ S' → A ≠ D' → ρ₁.arr A = ρ.arr A) → Out nO S' D' W ρ₁ →
      (∀ y : Fin u, q y = a → blockMat b M q xF y = M xF y) →
      WP w (copyLoop v e D nO S' D') (fun c ρ' => ∃ Wb st', c ≤ 9 * kk + 3 ∧
        BOut b M q xF a Wb ∧ Out nO S' D' (W ++ Wb) ρ' ∧ ρ'.arr (e + 11) = tab u st' ∧
        (∀ z, st' z ≤ j₀ + 1) ∧ Fr (SW v nO) (SB e S' D') σ ρ' ∧
        (∀ y, ¬ win v 95 106 y → y ≠ nO → ρ'.var y = ρ.var y)) ρ₁ := by
    intro ρ₁ hf₁ hv₁ ha₁ ho₁ hcp
    have hB := bout_copy hP hnd hBk hcp
    have hr := hroom _ hB
    simp only [List.length_append, List.length_map, hlb] at hr
    refine (copyLoop_wp (w := w) hC hL hf₁ (by rw [hv₁ _ (by simp only [win]; omega)
      (hn 80 (by omega) (by omega)), hJ]) (by rw [hv₁ _ (by simp only [win]; omega)
      (hn 93 (by omega) (by omega)), hk]) (by rw [hv₁ _ (by simp only [win]; omega)
      (hn 85 (by omega) (by omega)), hx]) hjk hrow ho₁ hr.1 hr.2 (by omega)).mono
      fun c ρ' ⟨hc, ho', hf', hv', ha'⟩ => ⟨_, st, hc, hB, ho', ?_, fun z => by
        have := hstj z; omega, hf', fun y hy hy' => ?_⟩
    · rw [ha' _ (Ne.symm hS'e) (Ne.symm hD'e), ha₁ _ (Ne.symm hS'e) (Ne.symm hD'e), hst]
    · rw [hv' y (by simp only [win] at hy ⊢; omega) hy', hv₁ y hy hy']
  cases b with
  | false =>
    unfold decideB
    wp_simp [hk, hs]
    refine ⟨by split_ifs <;> omega, ?_⟩
    by_cases hks : kk = (cellL q a).length
    · simp only [hks, ↓reduceIte, one_ne_zero]
      refine ⟨[], st, by omega, bout_none (clear_none (by rw [← hkc, ← hsc, hks])),
        by simpa using ho.setVar (hn 96 (by omega) (by omega)) _, by simpa using hst,
        fun z => by have := hstj z; omega, fr_setVar hf (by simp only [win]; omega) _,
        fun y hy _ => ?_⟩
      simp only [win] at hy
      rw [ite_eq_right (by omega)]
    · simp only [hks, ↓reduceIte]
      refine (copy _ (fr_setVar hf (by simp only [win]; omega) _) (fun y hy _ => ?_)
        (fun A _ _ => by simp) (ho.setVar (hn 96 (by omega) (by omega)) _)
        (clear_copy (by rw [← hkc, ← hsc]; exact hks))).mono
        fun c ρ' ⟨Wb, st', hc, h1, h2, h3, h4, h5, h6⟩ =>
          ⟨Wb, st', by omega, h1, h2, h3, h4, h5, h6⟩
      simp only [win] at hy
      rw [HState.setVar_apply, ite_eq_right (by omega)]
  | true =>
    unfold decideB
    wp_simp [hk, hs]
    refine ⟨by omega, by split_ifs <;> omega, ?_⟩
    by_cases hks : kk + kk < (cellL q a).length
    · simp only [hks, ↓reduceIte, one_ne_zero]
      refine (copy _ (fr_setVar (fr_setVar hf (by simp only [win]; omega) _)
        (by simp only [win]; omega) _) (fun y hy _ => ?_) (fun A _ _ => by simp)
        ((ho.setVar (hn 95 (by omega) (by omega)) _).setVar (hn 96 (by omega) (by omega)) _)
        (maj_copy (by rw [← hkc, ← hsc]; omega))).mono
        fun c ρ' ⟨Wb, st', hc, h1, h2, h3, h4, h5, h6⟩ =>
          ⟨Wb, st', by omega, h1, h2, h3, h4, h5, h6⟩
      simp only [win] at hy
      simp only [HState.setVar_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [hks, ↓reduceIte]
      unfold complement
      have hcell := hC.cell a ha
      have hs1 : 0 < (cellL q a).length := by
        have := card_le_card (rowCell_subset M q xF a)
        omega
      have hen := (hcell.2 0 hs1).1
      wp_simp [hav, hs, hC'.ens, length_tab, getD_tab _ ha]
      refine ⟨ha, by omega, ?_⟩
      set ρ₁ := (((ρ.setVar (v + 95) (kk + kk)).setVar (v + 96) 0).setVar (v + 97) (en a)).setVar
        (v + 98) (en a - (cellL q a).length) with hρ₁
      have hf₁ : Fr (SW v nO) (SB e S' D') σ ρ₁ :=
        fr_setVar (fr_setVar (fr_setVar (fr_setVar hf (by simp only [win]; omega) _)
          (by simp only [win]; omega) _) (by simp only [win]; omega) _)
          (by simp only [win]; omega) _
      have hv₁ : ∀ y, ¬ win v 95 99 y → ρ₁.var y = ρ.var y := fun y hy => by
        simp only [win] at hy
        simp only [hρ₁, HState.setVar_apply]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
      have ho₁ : Out nO S' D' W ρ₁ :=
        (((ho.setVar (hn 95 (by omega) (by omega)) _).setVar (hn 96 (by omega) (by omega)) _).setVar
          (hn 97 (by omega) (by omega)) _).setVar (hn 98 (by omega) (by omega)) _
      have hst₁ : ρ₁.arr (e + 11) = tab u st := by simp [hρ₁, hst]
      refine (stampLoop_wp (w := w) hC hL hf₁ (by rw [hv₁ _ (by simp only [win]; omega), hJ])
        (by rw [hv₁ _ (by simp only [win]; omega), hk])
        (by rw [hv₁ _ (by simp only [win]; omega), hm]) hjk hcol hst₁ (by omega)).mono
        fun c₁ ρ₂ ⟨hc₁, hst₂, hf₂, hv₂, ha₂⟩ => ?_
      set st' := fun z => if z ∈ (bkt O j₀ kk).map (fun i => (pr P i).2) then j₀ + 1
        else st z with hst'
      have hstm : ∀ z ∈ cellL q a, st' z = j₀ + 1 ↔ (xF.val, z) ∈ P := fun z hz => by
        obtain ⟨y, hy, rfl⟩ := mem_cellL.1 hz
        have hmem := mem_bucketCols hBk y.val
        simp only [hst']
        split_ifs with h
        · exact ⟨fun _ => (hmem.1 h).1, fun _ => rfl⟩
        · refine ⟨fun e => absurd e (by have := hstj y.val; omega), fun h' => absurd ?_ h⟩
          exact hmem.2 ⟨h', by rw [natCol_val]; exact hy⟩
      have hB := bout_comp (mk := j₀ + 1) hP hstm (maj_comp (by rw [← hkc, ← hsc]; omega))
      have hr := hroom _ hB
      have hv12 : ∀ y, ¬ win v 95 106 y → ρ₂.var y = ρ.var y := fun y hy => by
        rw [hv₂ y (by simp only [win] at hy ⊢; omega), hv₁ y (by simp only [win] at hy ⊢; omega)]
      have ho₂ : Out nO S' D' W ρ₂ :=
        ⟨by rw [hv₂ _ (fun h => hL.n (by simp only [win] at h ⊢; omega))]; exact ho₁.n,
          by rw [ha₂ _ (by omega)]; exact ho₁.s, by rw [ha₂ _ (by omega)]; exact ho₁.d⟩
      have hsl : (cellL q a).length ≤ 2 * kk := by omega
      refine (listLoop_wp (w := w) hC hL hf₂ ha (by rw [hv12 _ (by simp only [win]; omega), hs])
        (by rw [hv₂ _ (by simp only [win]; omega)]; simp [hρ₁])
        (by rw [hv12 _ (by simp only [win]; omega), hx])
        (by rw [hv12 _ (by simp only [win]; omega), hm]) hst₂ ho₂ hr.1 hr.2
        (by omega)).mono fun c₂ ρ₃ ⟨hc₂, ho₃, hf₃, hv₃, ha₃⟩ =>
          ⟨_, st', by omega, hB, ho₃, ?_, fun z => ?_, hf₃, fun y hy hy' => ?_⟩
      · rw [ha₃ _ (Ne.symm hS'e) (Ne.symm hD'e), hst₂]
      · simp only [hst']
        split_ifs
        · exact le_rfl
        · have := hstj z; omega
      · rw [hv₃ y (by simp only [win] at hy ⊢; omega) hy', hv12 y hy]

end GraphLinear.BlocksMachine.BlockRun
