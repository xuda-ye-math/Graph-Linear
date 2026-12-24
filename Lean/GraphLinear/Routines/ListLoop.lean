import GraphLinear.Routines.ListPosition

/-!
# All positions of the list ranking

`rankPhase` initializes the loop state (start `0`, position `0`, rank bound `N + 1`) and runs
`posStep` while the block of the current position is nonempty. Starting with all ranks `0`, it
ends with the rank of every whole list among the lists of its length,
`R[i] = rk ls (len ls i) i`, in at most `98 L + 7 N + 13` operations (`rankPhase_wp`): every
step pays for itself out of the potential `98 (L - S) + 7 c`, `S` the start of the block and
`c` the rank bound.
-/

namespace GraphLinear.Routines

open Structured

variable {w : ℕ}

/-- The prefixes of length `0` all have rank `0`. -/
theorem rk_zero (ls : List (List ℕ)) (i : ℕ) : rk ls 0 i = 0 := by
  simp [rk, rankBy, Rank.rankIn]

theorem start_zero (ls : List (List ℕ)) (M : ℕ) : start ls M 0 = 0 := rfl

/-- Initialize the loop state. -/
def loopInit (t nv lv : ℕ) : Stmt :=
  .seq (.const (t + 18) 1) <| .seq (.const (t + 12) 0) <| .seq (.const (t + 13) 0) <|
    .seq (.alu .add (t + 14) nv (t + 18)) (.alu .lt (t + 17) (t + 12) lv)

/-- All positions. -/
def rankPhase (t nv lv a E : ℕ) : Stmt :=
  .seq (loopInit t nv lv) (.loop (t + 17) (posStep t lv a E))

theorem rankPhase_wp {t nv lv a E M : ℕ} {ls : List (List ℕ)} (hM : ∀ l ∈ ls, ∀ x ∈ l, x < M)
    (hw : ls.flatten.length + ls.length + M + 2 < 2 ^ w) (hnv : nv < t ∨ t + 18 < nv)
    (hlv : lv < t ∨ t + 18 < lv) (hE : E < a + 8 ∨ a + 13 < E) {σ : HState}
    (hl₁₁ : a + 11 ∉ σ.live) (hl₁₂ : a + 12 ∉ σ.live) (hl₁₃ : a + 13 ∉ σ.live)
    (hcap : σ.used + 3 * ls.length + 2 < 2 ^ w) (h0 : σ.var nv = ls.length)
    (h1 : σ.var lv = ls.flatten.length) (hsrt : σ.arr (a + 7) = sorted ls M)
    (hends : σ.arr (a + 6) = tab ls.flatten.length fun c => start ls M (c + 1))
    (hlst : σ.arr a = tab ls.flatten.length (lstOf ls))
    (hent : σ.arr E = tab ls.flatten.length (valOf ls))
    (hR : σ.arr (a + 8) = tab ls.length fun _ => 0) (hX : (σ.arr (a + 9)).length = ls.length)
    (hR' : (σ.arr (a + 10)).length = ls.length) :
    WP w (rankPhase t nv lv a E) (fun k σ' =>
      k ≤ 98 * ls.flatten.length + 7 * ls.length + 13 ∧
      σ'.arr (a + 8) = tab ls.length (fun i => rk ls (len ls i) i) ∧ σ'.var (t + 18) = 1 ∧
      Keeps (LoopVars t) (LoopArrs a) σ σ' ∧ σ'.live = σ.live ∧ σ'.used = σ.used) σ := by
  have hM' := lt_of_mem_family hM
  have n18 : nv ≠ t + 18 := by omega
  have n12 : nv ≠ t + 12 := by omega
  have n13 : nv ≠ t + 13 := by omega
  have l12 : lv ≠ t + 12 := by omega
  have l13 : lv ≠ t + 13 := by omega
  have l14 : lv ≠ t + 14 := by omega
  have l18 : lv ≠ t + 18 := by omega
  wp_simp [rankPhase, loopInit, h0, h1, n12, n13, n18, l12, l13, l14, l18]
  refine ⟨by omega, by omega, by split_ifs <;> omega, ?_⟩
  set σ₁ := ((((σ.setVar (t + 18) 1).setVar (t + 12) 0).setVar (t + 13) 0).setVar (t + 14)
    (ls.length + 1)).setVar (t + 17) (if 0 < ls.flatten.length then 1 else 0) with hσ₁
  have K₁ : Keeps (LoopVars t) (LoopArrs a) σ σ₁ :=
    ((((((Keeps.refl σ).setVar (show LoopVars t (t + 18) from ⟨by omega, by omega⟩) _).setVar
      (show LoopVars t (t + 12) from ⟨by omega, by omega⟩) _).setVar
      (show LoopVars t (t + 13) from ⟨by omega, by omega⟩) _).setVar
      (show LoopVars t (t + 14) from ⟨by omega, by omega⟩) _).setVar
      (show LoopVars t (t + 17) from ⟨by omega, by omega⟩) _)
  have hA₀ : AtPos t lv a E M ls σ₁ σ₁ 0 := by
    refine ⟨by simp [hσ₁, start_zero], by simp [hσ₁], by simp [hσ₁, cnt_zero],
      by simp [hσ₁, start_zero], by simp [hσ₁], ?_, by simp [hσ₁, hsrt], by simp [hσ₁, hends],
      by simp [hσ₁, hlst], by simp [hσ₁, hent], ?_, by simp [hσ₁, hX], by simp [hσ₁, hR'],
      by simp [start_zero], Keeps.refl _, rfl, rfl⟩
    · rw [K₁.var _ (by unfold LoopVars; omega), h1]
    · simp only [hσ₁, HState.setVar_arr, hR, Nat.zero_min, rk_zero]
  refine (wp_loop_potential (fun τ => ∃ p, AtPos t lv a E M ls σ₁ τ p)
    (fun τ => 98 * (ls.flatten.length - τ.var (t + 12)) + 7 * τ.var (t + 14))
    (fun τ ⟨p, hA⟩ hf => ?_) ⟨0, hA₀⟩).mono fun k τ ⟨⟨p, hA⟩, hf, hk⟩ => ?_
  · refine (posStep_wp hM hw hlv hE (by simpa [hσ₁] using hl₁₁) (by simpa [hσ₁] using hl₁₂)
      (by simpa [hσ₁] using hl₁₃) (by simpa [hσ₁] using hcap) hA hf).mono
      fun k τ' ⟨hk, hA'⟩ => ⟨⟨p + 1, hA'⟩, ?_⟩
    have hlt : start ls M p < ls.flatten.length := by
      have := hA.vflag; split_ifs at this with h
      · exact h
      · exact absurd this hf
    have hn1 : 1 ≤ (act ls p).length :=
      List.length_pos_iff.2 ((start_lt_iff hM' p).1 hlt)
    have hsucc := start_succ hM' p
    have hle := start_le hM' (p + 1)
    rw [hA'.vS, hA'.vprev, hA.vS, hA.vprev, cnt_succ, hk]
    omega
  · have hge : ls.flatten.length ≤ start ls M p := by
      have := hA.vflag; split_ifs at this with h
      · omega
      · omega
    have hpos : ∀ i < ls.length, len ls i ≤ p := fun i hi => len_le_of_start hM' hge hi
    refine ⟨?_, ?_, hA.vone, K₁.trans hA.keeps, by rw [hA.live]; simp [hσ₁],
      by rw [hA.used]; simp [hσ₁]⟩
    · have h₀ : σ₁.var (t + 12) = 0 := by simp [hσ₁]
      have h₁ : σ₁.var (t + 14) = ls.length + 1 := by simp [hσ₁]
      rw [h₀, h₁] at hk
      omega
    · rw [hA.aRk]
      exact tab_congr fun i hi => by rw [Nat.min_eq_right (hpos i hi)]

end GraphLinear.Routines
