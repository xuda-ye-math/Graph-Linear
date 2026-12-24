import GraphLinear.Dense.Code
import Mathlib.Tactic.IntervalCases

/-!
# The allocation of the block and the checks of the dense branch

`denseAlloc_runs`: the allocation of the fourteen arrays of the block costs `13 n + b + 17`
operations and uses `13 n + b + 3` cells. `chkFlag_wp`, `chkSize_wp`: the checks of the flag
and of a size against the compared data cost one and two operations.
-/

namespace GraphLinear.Dense

open Machine Structured

variable {w : ℕ}

/-- The allocation costs `13 n + B + 17` operations and uses `13 n + B + 3` cells, where
`B = b n`. -/
theorem denseAlloc_runs (t v d n B : ℕ) :
    Runs w (denseAlloc t v d)
      (fun σ => σ.var t = n ∧ σ.var (v + 2) = B + 1 ∧ σ.var (v + 3) = n + 1 ∧
        (∀ i, i < 14 → d + i ∉ σ.live) ∧ σ.used + (13 * n + B + 3) < 2 ^ w)
      (fun _ => False)
      (fun σ τ => (∀ i, i < 13 → i ≠ 7 → i ≠ 8 → (τ.arr (d + i)).length = n) ∧
        (τ.arr (d + 7)).length = B + 1 ∧ (τ.arr (d + 8)).length = n + 1 ∧
        (τ.arr (d + 13)).length = n + 1 ∧ τ.inp = σ.inp ∧
        Ext (fun _ => False) (fun A => d ≤ A ∧ A < d + 14) (blockArrays d) (13 * n + B + 3) σ τ)
      (fun _ => 13 * n + B + 17) := by
  rintro k Q σ hQ ⟨hn, hb1, hn1, hl, hcap⟩ - hk
  have hk' := hk not_false
  rw [denseAlloc_eq]
  have hnd : ((blockSizes t v d).map Prod.fst).Nodup := by simp [blockSizes]
  have hlv : ∀ p ∈ blockSizes t v d, p.1 ∉ σ.live := by
    intro p hp
    simp only [blockSizes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · exact hl 0 (by omega)
    · exact hl 1 (by omega)
    · exact hl 2 (by omega)
    · exact hl 3 (by omega)
    · exact hl 4 (by omega)
    · exact hl 5 (by omega)
    · exact hl 6 (by omega)
    · exact hl 7 (by omega)
    · exact hl 8 (by omega)
    · exact hl 9 (by omega)
    · exact hl 10 (by omega)
    · exact hl 11 (by omega)
    · exact hl 12 (by omega)
    · exact hl 13 (by omega)
  have hsum : ((blockSizes t v d).map fun p => σ.var p.2).sum = 13 * n + B + 3 := by
    simp only [blockSizes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hn, hb1,
      hn1]
    omega
  have hsum1 : ((blockSizes t v d).map fun p => σ.var p.2 + 1).sum = 13 * n + B + 17 := by
    simp only [blockSizes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hn, hb1,
      hn1]
    omega
  have hlen : ∀ p ∈ blockSizes t v d,
      ((allocs σ (blockSizes t v d)).arr p.1).length = σ.var p.2 :=
    allocs_length _ σ hnd
  refine wp_scopes _ σ Q hnd hlv (by rw [hsum]; exact hcap) ?_
  rw [hsum1]
  refine (hk' (allocs σ (blockSizes t v d)) ⟨fun i h1 h2 h3 => ?_, ?_, ?_, ?_, allocs_inp _ _,
    ?_⟩).mono fun c τ h => hQ _ _ _ (Nat.le_of_eq (Nat.add_comm _ _)) h
  · interval_cases i <;>
      first
      | omega
      | exact (hlen (_, t) (by simp [blockSizes])).trans hn
  · exact (hlen (d + 7, v + 2) (by simp [blockSizes])).trans hb1
  · exact (hlen (d + 8, v + 3) (by simp [blockSizes])).trans hn1
  · exact (hlen (d + 13, v + 3) (by simp [blockSizes])).trans hn1
  · exact
      { var := fun x _ => by rw [allocs_var]
        arr := fun A hA => allocs_arr_of_not_mem _ _ _ (by
          simp only [blockSizes, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
            or_false]
          omega)
        live := by rw [allocs_live]; rfl
        used := by rw [allocs_used _ _ hnd hlv, hsum]
        out := allocs_out _ _
        tape := allocs_tape _ _
        head := allocs_head _ _ }

/-- The check of the flag costs one operation. -/
theorem chkFlag_wp {v vref : ℕ} {Q : ℕ → HState → Prop} {σ : HState} (hw : 1 < 2 ^ w)
    (hQ : Q 1 (σ.setVar (v + 5) (if σ.var (v + 4) = σ.var (vref + 4) then 1 else 0))) :
    WP w (chkFlag v vref) Q σ := by
  rw [chkFlag, wp_alu]
  simp only [Machine.AluOp.eval]
  exact ⟨by split_ifs <;> omega, hQ⟩

/-- The check of a size costs two operations. -/
theorem chkSize_wp {v dref r : ℕ} {Q : ℕ → HState → Prop} {σ : HState} (hw : 1 < 2 ^ w)
    (hr : (σ.arr (dref + 7))[σ.var (v + 8)]? = some r)
    (hQ : Q 2 ((σ.setVar (v + 14) r).setVar (v + 5) (if r = σ.var (v + 7) then 1 else 0))) :
    WP w (chkSize v dref) Q σ := by
  have hlt : σ.var (v + 8) < (σ.arr (dref + 7)).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hr
    exact absurd hr (by simp)
  rw [chkSize, wp_seq, wp_load, hr, Option.getD_some, wp_alu]
  simp only [Machine.AluOp.eval, HState.setVar_var, Function.update_self,
    Function.update_of_ne (show v + 7 ≠ v + 14 by omega)]
  exact ⟨hlt, by split_ifs <;> omega, hQ⟩

end GraphLinear.Dense
