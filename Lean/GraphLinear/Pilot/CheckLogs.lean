import GraphLinear.Pilot.Contracts

/-!
# The check of the logs on the word RAM

`checkLogs aG tH aH k` compares the check logs of `G` (array `aG + 10`) and `H` (array
`aH + 10`), both of `2 n + 1` words, position by position with the flag `tH + 43`; it rejects
when they differ and otherwise runs `k`.

* `cmpLogLoop_wp`: the comparison loop over `N` positions clears the flag exactly when the two
  arrays of length `N` differ, in `8 N + 3` operations, changing only the variables
  `tH + 40, …, tH + 46`;
* `checkLogs_runs`: the contract `CheckLogsSpec`, with the cost `16 n + 17 ≤ 20 (n + 1)` when it
  rejects and `16 n + 15` before the continuation otherwise.
-/

namespace GraphLinear.Pilot

open Machine Structured

variable {w : ℕ}

/-- Two lists of length `N` are equal iff their entries below `N` are. -/
theorem eq_iff_getD_eq {L M : List ℕ} {N : ℕ} (hL : L.length = N) (hM : M.length = N) :
    L = M ↔ ∀ j < N, L[j]?.getD 0 = M[j]?.getD 0 :=
  ⟨fun h _ _ => by rw [h], fun h => (eq_tab hL).trans ((tab_congr h).trans (eq_tab hM).symm)⟩

/-- **The comparison loop.** With `N` in `tH + 44`, the flag `1` in `tH + 43` and two arrays of
length `N` in `aG + 10` and `aH + 10`, the loop `cmpOne aG tH aH` over the positions leaves `0`
in the flag iff the arrays differ, in `8 N + 3` operations, changing only the variables
`tH + 40, …, tH + 46`. -/
theorem cmpLogLoop_wp {aG tH aH N : ℕ} {σ : HState} (hN : σ.var (tH + 44) = N)
    (h1 : σ.var (tH + 4) = 1) (h43 : σ.var (tH + 43) = 1) (hG : (σ.arr (aG + 10)).length = N)
    (hH : (σ.arr (aH + 10)).length = N) (hw : N + 1 < 2 ^ w) :
    WP w (forLoop (tH + 40) (tH + 44) (tH + 41) (tH + 4) (cmpOne aG tH aH)) (fun k τ =>
      k ≤ 8 * N + 3 ∧ (τ.var (tH + 43) = 0 ↔ σ.arr (aG + 10) ≠ σ.arr (aH + 10)) ∧
      Ext (win tH 40 47) (fun _ => False) [] 0 σ τ ∧ τ.inp = σ.inp) σ := by
  have hloop : WP w (forLoop (tH + 40) (tH + 44) (tH + 41) (tH + 4) (cmpOne aG tH aH))
      (fun k τ => k ≤ 8 * N + 3 ∧ τ.var (tH + 43) =
        if ∀ j < N, (σ.arr (aG + 10))[j]?.getD 0 = (σ.arr (aH + 10))[j]?.getD 0 then 1
        else 0) σ := by
    refine forLoop_wp_const N (fun k ρ => ρ.arr (aG + 10) = σ.arr (aG + 10) ∧
        ρ.arr (aH + 10) = σ.arr (aH + 10) ∧ ρ.var (tH + 43) =
          if ∀ j < k, (σ.arr (aG + 10))[j]?.getD 0 = (σ.arr (aH + 10))[j]?.getD 0 then 1
          else 0) 5
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [cmpOne, Stmt.Assigns]) (by simp [cmpOne, Stmt.Assigns])
      (by simp [cmpOne, Stmt.Assigns]) hN h1 hw
      (fun k ρ v ⟨h₁, h₂, h₃⟩ => ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃⟩)
      (fun k ρ v ⟨h₁, h₂, h₃⟩ => ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃⟩)
      ⟨rfl, rfl, by simpa using h43⟩ (fun k ρ hk ⟨hG', hH', h43'⟩ hi hlim hone => ?_)
      (fun c' ρ hc' ⟨_, _, h43'⟩ _ _ _ _ => ⟨by omega, h43'⟩)
    wp_simp [cmpOne, hi, hG', hH', h43']
    refine ⟨by omega, by omega, by split_ifs <;> omega, ?_⟩
    set L := σ.arr (aG + 10)
    set M := σ.arr (aH + 10)
    by_cases hc : L[k]?.getD 0 = M[k]?.getD 0
    · have he : (∀ j < k + 1, L[j]?.getD 0 = M[j]?.getD 0) ↔ ∀ j < k, L[j]?.getD 0 = M[j]?.getD 0 :=
        ⟨fun h j hj => h j (by omega), fun h j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact h j hj
          · exact hc⟩
      simp only [he]
      simp [hc]
    · have hn' : ¬ ∀ j < k + 1, L[j]?.getD 0 = M[j]?.getD 0 := fun h => hc (h k (by omega))
      simp only [hn', hc, ↓reduceIte]
      simp
  refine (hloop.frame'.used_frame fun B _ => by simp [forLoop, cmpOne, Stmt.Pushes]).mono
    fun k τ ⟨⟨⟨hk, h43'⟩, hf⟩, hu⟩ => ⟨hk, ?_, ?_, hf.inp (by simp [forLoop, cmpOne,
      Stmt.Reads])⟩
  · rw [h43', Ne, eq_iff_getD_eq hG hH]
    split_ifs with h
    · exact ⟨fun h' => by simp at h', fun h' => absurd h h'⟩
    · exact ⟨fun _ => h, fun _ => rfl⟩
  exact
    { var := fun x hx => hf.var x (by
        simp only [win] at hx; simp [forLoop, cmpOne, Stmt.Assigns]; omega)
      arr := fun B _ => hf.arr B (by simp [forLoop, cmpOne, Stmt.Writes])
      live := by rw [hf.live]; rfl
      used := hu
      out := hf.out (by simp [forLoop, cmpOne, Stmt.Prints])
      tape := (hf.tape (by simp [forLoop, cmpOne, Stmt.Moves])).1
      head := (hf.tape (by simp [forLoop, cmpOne, Stmt.Moves])).2 }

/-- **The check of the logs** (`CheckLogsSpec`). -/
theorem checkLogs_runs (w aG tH aH n : ℕ) :
    Runs w (checkLogs aG tH aH)
      (fun σ => σ.var tH = n ∧ σ.var (tH + 4) = 1 ∧ (σ.arr (aG + 10)).length = 2 * n + 1 ∧
        (σ.arr (aH + 10)).length = 2 * n + 1 ∧ 4 * (n + 1) < 2 ^ w)
      (fun σ => σ.arr (aG + 10) ≠ σ.arr (aH + 10))
      (fun σ τ => τ.inp = σ.inp ∧ Ext (win tH 40 60) (fun _ => False) [] 0 σ τ)
      (fun _ => 20 * (n + 1)) := by
  rintro k Q σ hQ ⟨hn, h1, hG, hH, hw⟩ hex hk
  rw [checkLogs]
  wp_simp [hn, h1]
  refine ⟨by omega, by omega, by omega, ?_⟩
  set σ₁ := ((σ.setVar (tH + 43) 1).setVar (tH + 44) (n + n)).setVar (tH + 44) (n + n + 1)
    with hσ₁
  have v₁ : ∀ x, ¬ win tH 40 60 x → σ₁.var x = σ.var x := fun x hx => by
    simp only [win] at hx
    simp [hσ₁, show x ≠ tH + 43 by omega, show x ≠ tH + 44 by omega]
  refine (cmpLogLoop_wp (N := 2 * n + 1) (by simp [hσ₁]; omega)
    (by rw [v₁ _ (by simp [win])]; exact h1) (by simp [hσ₁]) (by simpa [hσ₁] using hG)
    (by simpa [hσ₁] using hH) (by omega)).mono fun c τ ⟨hc, hflag, e, i⟩ => ?_
  simp only [hσ₁, HState.setVar_arr] at hflag
  by_cases hd : σ.arr (aG + 10) = σ.arr (aH + 10)
  · -- equal logs: run the continuation
    have h0 : τ.var (tH + 43) ≠ 0 := fun h => hflag.1 h hd
    simp only [h0, ↓reduceIte]
    have e' : Ext (win tH 40 60) (fun _ => False) [] 0 σ τ :=
      { var := fun x hx => by
          rw [e.var x (by simp only [win] at hx ⊢; omega), v₁ x hx]
        arr := fun B _ => by rw [e.arr B not_false]; simp [hσ₁]
        live := by rw [e.live]; simp [hσ₁]
        used := by rw [e.used]; simp [hσ₁]
        out := by rw [e.out]; simp [hσ₁]
        tape := by rw [e.tape]; simp [hσ₁]
        head := by rw [e.head]; simp [hσ₁] }
    refine (hk (fun h => h hd) τ ⟨by rw [i]; simp [hσ₁], e'⟩).mono
      fun c' τ' h => hQ _ _ _ (by beta_reduce; omega) h
  · -- different logs: reject
    have h0 : τ.var (tH + 43) = 0 := hflag.2 hd
    simp only [h0, ↓reduceIte]
    refine wp_reject_of (Q := fun k o => Q (1 + (1 + (1 + (c + (k + 1))))) o) ?_
    refine hQ _ (20 * (n + 1)) _ (by omega) ?_
    rw [e.out]
    simpa [hσ₁] using hex hd

theorem checkLogs_spec : CheckLogsSpec := checkLogs_runs

end GraphLinear.Pilot
