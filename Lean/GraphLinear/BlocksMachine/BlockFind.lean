import GraphLinear.BlocksMachine.BlockLoops

/-!
# The end of a bucket in the scan of a block change

From the position `j₀` of the sorted pair indices `O`, `runEnd` advances the position `p` while
the pair `O[p]` has the row and the cell of the pair `O[j₀]`: it stops at the end `j₁` of the
maximal run of equal keys (`runEnd_wp`), in at most `10 (j₁ - j₀)` operations. `guardTest_wp`
is one test: `p` is below the count and the key of `O[p]` is the key of the bucket.
-/

namespace GraphLinear.BlocksMachine.BlockRun

open Finset Blocks Structured Routines Machine

variable {w v e D nO S' D' u : ℕ} {q : Fin u → ℕ} {P : List (ℕ × ℕ)} {O CL : List ℕ}
  {en : ℕ → ℕ} {σ : HState}

/-- **One test** of the position `j`. -/
theorem guardTest_wp {M : Mat u} {ρ : HState} {j i₀ : ℕ}
    (hC : Ctx v e D q P O CL en σ) (hL : Lay v e D nO S' D') (hf : Fr (SW v nO) (SB e S' D') σ ρ)
    (hq : ∀ x, q x < u) (hP : PairsOf M P) (hp : ρ.var (v + 87) = j) (hi₀ : i₀ < P.length)
    (hx : ρ.var (v + 85) = rowK P i₀) (ha : ρ.var (v + 86) = colK q P i₀)
    (hw : 1 < 2 ^ w) :
    WP w (guardTest v e) (fun c ρ' => c ≤ 8 ∧
      ρ'.var (v + 88) = (if j < P.length ∧ ckey q P (O[j]?.getD 0) = ckey q P i₀ then 1 else 0) ∧
      Fr (SW v nO) (SB e S' D') σ ρ' ∧ (∀ y, ¬ win v 88 93 y → ρ'.var y = ρ.var y) ∧
      ρ'.arr = ρ.arr) ρ := by
  have hC' := hC.of_fr hL hf
  unfold guardTest keyTest
  by_cases hj : j < P.length
  · have hjO : j < O.length := by rw [hC.oLen]; exact hj
    have hiN := lt_of_mem_O hC hjO
    have he := ckey_eq_iff (colK_lt hq hP hiN) (colK_lt hq hP hi₀)
    wp_simp [hp, hC'.n, hj, hC'.o, getD_eq hjO, hC'.ks, hC'.kq, getD_tab _ hiN, hx, ha,
      length_tab]
    refine ⟨hw, hjO, hiN, by split_ifs <;> omega, hiN, by split_ifs <;> omega,
      by split_ifs <;> omega, le_rfl, ?_, ?_, ?_⟩
    · by_cases h1 : rowK P O[j] = rowK P i₀ <;> by_cases h2 : colK q P O[j] = colK q P i₀ <;>
        simp [h1, h2, he]
    · exact fr_setVar (fr_setVar (fr_setVar (fr_setVar (fr_setVar (fr_setVar (fr_setVar hf
        (by simp only [win]; omega) _) (by simp only [win]; omega) _) (by simp only [win]; omega) _)
        (by simp only [win]; omega) _) (by simp only [win]; omega) _) (by simp only [win]; omega) _)
        (by simp only [win]; omega) _
    · intro y hy
      simp only [win] at hy
      split_ifs <;> omega
  · wp_simp [hp, hC'.n, hj]
    refine ⟨by omega, by simp, fr_setVar hf (by simp only [win]; omega) _, ?_⟩
    · intro y hy
      simp only [win] at hy
      split_ifs <;> omega

/-- **The end of the bucket** from the position `j₀`: the position `j₁` in `v + 87` ends the
maximal run of the key of `O[j₀]`. -/
theorem runEnd_wp {M : Mat u} {ρ : HState} {j₀ : ℕ}
    (hC : Ctx v e D q P O CL en σ) (hL : Lay v e D nO S' D') (hf : Fr (SW v nO) (SB e S' D') σ ρ)
    (hq : ∀ x, q x < u) (hP : PairsOf M P) (hJ : ρ.var (v + 80) = j₀) (hj₀ : j₀ < P.length)
    (hx : ρ.var (v + 85) = rowK P (O[j₀]?.getD 0)) (ha : ρ.var (v + 86) = colK q P (O[j₀]?.getD 0))
    (hw : P.length + 1 < 2 ^ w) :
    WP w (runEnd v e) (fun c ρ' => ∃ j₁, j₀ < j₁ ∧ j₁ ≤ P.length ∧ c ≤ 10 * (j₁ - j₀) ∧
      ρ'.var (v + 87) = j₁ ∧
      (∀ t, j₀ ≤ t → t < j₁ → ckey q P (O[t]?.getD 0) = ckey q P (O[j₀]?.getD 0)) ∧
      (j₁ = P.length ∨ ckey q P (O[j₁]?.getD 0) ≠ ckey q P (O[j₀]?.getD 0)) ∧
      Fr (SW v nO) (SB e S' D') σ ρ' ∧ (∀ y, ¬ win v 87 93 y → ρ'.var y = ρ.var y) ∧
      ρ'.arr = ρ.arr) ρ := by
  have hC0 := hC.of_fr hL hf
  have hjO : j₀ < O.length := by rw [hC.oLen]; exact hj₀
  have hi₀ : O[j₀]?.getD 0 < P.length := by rw [getD_eq hjO]; exact lt_of_mem_O hC hjO
  set c₀ := ckey q P (O[j₀]?.getD 0) with hc₀
  unfold runEnd
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, hJ, hC0.one]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  have hf1 := fr_setVar hf (x := v + 87) (by simp only [win]; omega) (j₀ + 1)
  refine (guardTest_wp (j := j₀ + 1) hC hL hf1 hq hP (by simp) hi₀ (by simp [hx])
    (by simp [ha]) (by omega)).mono fun c₁ ρ₁ ⟨hc₁, hg₁, hf₁, hv₁, ha₁⟩ => ?_
  refine wp_loop (fun k ρ' => ∃ j, ρ'.var (v + 87) = j ∧ j₀ < j ∧ j ≤ P.length ∧
      (∀ t, j₀ ≤ t → t < j → ckey q P (O[t]?.getD 0) = c₀) ∧
      ρ'.var (v + 88) = (if j < P.length ∧ ckey q P (O[j]?.getD 0) = c₀ then 1 else 0) ∧
      1 + c₁ + k + 1 ≤ 10 * (j - j₀) ∧ Fr (SW v nO) (SB e S' D') σ ρ' ∧
      (∀ y, ¬ win v 87 93 y → ρ'.var y = ρ.var y) ∧ ρ'.arr = ρ.arr)
    (fun ρ' => P.length - ρ'.var (v + 87)) ?_ ?_ ?_
  · rintro k ρ' ⟨j, hp, hj0, hjN, hrun, hg, hk, hf', hv', ha'⟩ hne
    have hjc : j < P.length ∧ ckey q P (O[j]?.getD 0) = c₀ := by
      by_contra h
      rw [hg, ite_eq_right h] at hne
      exact hne rfl
    have hC' := hC.of_fr hL hf'
    rw [wp_seq, wp_alu]
    simp only [AluOp.eval, hp, hC'.one]
    refine ⟨by omega, ?_⟩
    have hx' : ρ'.var (v + 85) = rowK P (O[j₀]?.getD 0) := by
      rw [hv' _ (by simp only [win]; omega), hx]
    have ha8 : ρ'.var (v + 86) = colK q P (O[j₀]?.getD 0) := by
      rw [hv' _ (by simp only [win]; omega), ha]
    refine (guardTest_wp (j := j + 1) hC hL (fr_setVar hf' (x := v + 87)
      (by simp only [win]; omega) (j + 1)) hq hP (by simp) hi₀ (by simp [hx'])
      (by simp [ha8]) (by omega)).mono fun c₂ ρ₂ ⟨hc₂, hg₂, hf₂, hv₂, ha₂⟩ => ?_
    have hp₂ : ρ₂.var (v + 87) = j + 1 := by rw [hv₂ _ (by simp only [win]; omega)]; simp
    refine ⟨⟨j + 1, hp₂, by omega, hjc.1, fun t h1 h2 => ?_, hg₂, by omega, hf₂,
      fun y hy => ?_, ?_⟩, ?_⟩
    · rcases (show t < j ∨ t = j by omega) with h | h
      · exact hrun t h1 h
      · rw [h]; exact hjc.2
    · rw [hv₂ y (by simp only [win] at hy ⊢; omega)]
      simp only [HState.setVar_apply]
      rw [ite_eq_right (by simp only [win] at hy; omega)]
      exact hv' y hy
    · rw [ha₂]
      simp only [HState.setVar_arr]
      exact ha'
    · have := hjc.1; omega
  · rintro k ρ' ⟨j, hp, hj0, hjN, hrun, hg, hk, hf', hv', ha'⟩ hz
    have hend : j = P.length ∨ ckey q P (O[j]?.getD 0) ≠ c₀ := by
      by_contra h
      rw [hg, ite_eq_left (by omega)] at hz
      exact one_ne_zero hz
    exact ⟨j, hj0, hjN, by omega, hp, hrun, hend, hf', hv', ha'⟩
  · refine ⟨j₀ + 1, by rw [hv₁ _ (by simp only [win]; omega)]; simp, by omega, by omega,
      fun t h1 h2 => by rw [show t = j₀ by omega], hg₁, by omega, hf₁, fun y hy => ?_, ?_⟩
    · rw [hv₁ y (by simp only [win] at hy ⊢; omega)]
      simp only [HState.setVar_apply]
      rw [ite_eq_right (by simp only [win] at hy; omega)]
    · rw [ha₁]
      simp

end GraphLinear.BlocksMachine.BlockRun
