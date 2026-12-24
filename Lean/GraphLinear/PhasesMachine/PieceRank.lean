import GraphLinear.PhasesMachine.PieceSel
import GraphLinear.BlocksMachine.RoundLists

/-!
# Dense ranks copied into a colour array

`rankCopy v nv kv KEY RK IN C OUT COL` takes the dense ranks of the `N` keys `KEY[i]` below `K`
(`N` in `nv`, `K` in `kv`) by `Routines.denseRankProg` (variables `v + 1300, …, v + 1311`) and
copies them into the first `N` cells of `COL` by `BlocksMachine.copyPre` (count in `v + 1200`,
variables `v + 1240, …, v + 1243`); the scratch arrays `RK`, `IN`, `C`, `OUT` are dead and empty
before and after. Cost at most `46 N + 7 K + 32` (`rankCopy_wp`). The phases use it for the
colours of the local instance (records lem::pieces) and for the colours of the survivors
(components def::phases step 3).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Machine

/-- The dense ranks of the keys in `KEY`, copied into `COL`. -/
def rankCopy (v nv kv KEY RK IN C OUT COL : ℕ) : Stmt :=
  denseRankProg (v + 1300) nv kv KEY RK IN C OUT
    (.seq (.alu .mul (v + 1200) nv (v + 204)) (copyPre (v + 1200) RK COL))

open RoundRun RoundSteps in
/-- **Dense ranks copied into a colour array.** With the `N` keys `key i < K` in the exact array
`KEY`, the dense ranks `rankBy key (List.range N)` become a prefix of `COL`, in at most
`46 N + 7 K + 32` operations. -/
theorem rankCopy_wp {w v nv kv KEY RK IN C OUT COL N K : ℕ} {key : ℕ → ℕ} {ρ : HState}
    (hN : ρ.var nv = N) (hK : ρ.var kv = K) (h1 : ρ.var (v + 204) = 1)
    (hkey : ∀ i < N, key i < K) (hKEY : ρ.arr KEY = tab N key)
    (hCOL : N ≤ (ρ.arr COL).length) (hd : [RK, IN, C, OUT].Nodup)
    (hKe : KEY ∉ [RK, IN, C, OUT]) (hCe : COL ∉ [RK, IN, C, OUT])
    (hl : ∀ A ∈ [RK, IN, C, OUT], A ∉ ρ.live ∧ ρ.arr A = [])
    (hnv : nv < v + 1300 ∨ v + 1311 < nv) (hkv : kv < v + 1300 ∨ v + 1311 < kv)
    (hcap : ρ.used + 3 * N + K < 2 ^ w) (hw : N + K + 1 < 2 ^ w) :
    WP w (rankCopy v nv kv KEY RK IN C OUT COL) (fun k τ => k ≤ 46 * N + 7 * K + 32 ∧
      tab N (rankBy key (List.range N)) <+: τ.arr COL ∧
      Fr (win v 1200 1400) (fun B => B = COL ∨ B = RK ∨ B = IN ∨ B = C ∨ B = OUT) ρ τ) ρ := by
  have hCR : COL ≠ RK := fun h => hCe (by simp [h])
  refine (WP.dead_nil (Q := fun k τ => k ≤ 46 * N + 7 * K + 32 ∧
      tab N (rankBy key (List.range N)) <+: τ.arr COL ∧
      Keeps (win v 1200 1400) (fun B => B = COL ∨ B = RK ∨ B = IN ∨ B = C ∨ B = OUT) ρ τ ∧
      τ.live = ρ.live ∧ (τ.arr COL).length = (ρ.arr COL).length) ?_).mono
    fun k τ ⟨⟨hk, hp, K', hL, hlen⟩, hD⟩ => ⟨hk, hp, fr_of_keeps K' hL (fun B hB => ?_)
      (fun x hx => hx) fun B hB => hB⟩
  swap
  · rcases hB with rfl | hB
    · exact hlen
    · have h0 : ρ.arr B = [] ∧ B ∉ ρ.live := by
        rcases hB with rfl | rfl | rfl | rfl
        all_goals exact ⟨(hl _ (by simp)).2, (hl _ (by simp)).1⟩
      rw [hD B h0.2 h0.1, h0.1]
  refine denseRankProg_wp (m := N) (N := N) (K := K) (key := key)
    (fun i hi => ⟨hi, hkey i hi⟩) hw (by omega) (by omega) hd hKe hcap
    (fun A hA => (hl A hA).1) hN hK hKEY fun τ hτ => ?_
  have tN : τ.var nv = N := by rw [hτ.keeps.var nv (by unfold ScanVars; omega), hN]
  have t1 : τ.var (v + 204) = 1 := by rw [hτ.keeps.var _ (by unfold ScanVars; omega), h1]
  have tC : τ.arr COL = ρ.arr COL := hτ.keeps.arr COL (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hCe
    tauto)
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, tN, t1, Nat.mul_one]
  refine ⟨by omega, ?_⟩
  refine (copyPre_spec w (v + 1200) RK COL N (tab N (rankBy key (List.range N)))
    (τ.setVar (v + 1200) N) (by simp) (by simp) (by simp [hτ.rk])
    (by simp only [HState.setVar_arr]; rw [tC]; omega) (Ne.symm hCR)
    (by omega)).mono fun c τ' ⟨hc, hp, f⟩ => ?_
  have k1 : Keeps (win v 1200 1400) (fun B => B = COL ∨ B = RK ∨ B = IN ∨ B = C ∨ B = OUT)
      ρ τ :=
    hτ.keeps.mono (fun x hx => by unfold ScanVars at hx; simp only [win]; omega)
      fun B hB => Or.inr (by tauto)
  have k2 : Keeps (win v 1200 1400) (fun B => B = COL ∨ B = RK ∨ B = IN ∨ B = C ∨ B = OUT)
      τ τ' :=
    fr_toKeeps ((Fr.setVar (W := win v 1200 1400)
      (B := fun B => B = COL ∨ B = RK ∨ B = IN ∨ B = C ∨ B = OUT) τ
      (x := v + 1200) (by simp only [win]; omega) N).trans
      (f.mono (fun x hx => by simp only [win] at hx ⊢; omega) fun B hB => Or.inl hB))
  refine ⟨?_, by simpa [hCR] using hp, (k1.trans k2).free (Or.inr (Or.inl rfl)),
    by simp [f.live, hτ.live], ?_⟩
  · omega
  · simp only [HState.free_arr, hCR, ↓reduceIte]
    rw [f.len]
    simp [tC]

end GraphLinear.PhasesMachine
