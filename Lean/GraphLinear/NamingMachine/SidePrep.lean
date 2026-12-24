import GraphLinear.NamingMachine.SideBody
import GraphLinear.NamingMachine.SideCut

/-!
# The preparation of a side on the word RAM

anchors def::sides, the preparation of a side `S = V_i`, `N = |S|` (`sidePrepImpl`): the
constants, the cutoff `⌊N / 2^r₀⌋` of the cell tests (`cutPass`), the scopes of the lists of `A`
and `B`, and the passes (`SidePrep.body`). **The contract** `sidePrepImpl_spec` holds: at most
`300 (N + D + 1)` operations for the degree sum `D` of the side, the flag of the size and cell
tests of def::sides, the marks of the naming only on `S`, and on success the state `⟨W, P⟩` of
the naming procedure.
-/

namespace GraphLinear.NamingMachine

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open SideLists SideClass SideBridge SideSplit SideRows SideB SideA SideLinks SideRead SideCut
  SideRank SideMarks
open Naming (sideOf sideSet r₀)
open scoped Classical

/-- **The preparation of a side**: the constants `0`, `32`, `10`, the cutoff, the lists of `A`
and `B` (`N` cells each), and the passes. -/
def sidePrepImpl (t a v d : ℕ) : Stmt :=
  .seq (.const (v + 41) 0) <| .seq (.const (v + 44) 32) <| .seq (.const (v + 46) 10) <|
  .seq (cutPass t v) <|
  .scope (d + 30) (v + 20) <| .scope (d + 31) (v + 20) <| SidePrep.body t a v d

namespace SidePrep

variable {w n : ℕ}

/-- Freeing an array outside `d + 21, …, d + 26` keeps the values of the passes. -/
theorem BodyOut.free {v d i : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} {τ : HState}
    {B : ℕ} (h : BodyOut v d n X es i τ) (hB : B < d + 21 ∨ d + 26 < B) :
    BodyOut v d n X es i (τ.free B) := by
  have e : ∀ j, 21 ≤ j → j ≤ 26 → (τ.free B).arr (d + j) = τ.arr (d + j) := fun j h1 h2 => by
    simp [HState.free_arr, show d + j ≠ B by omega]
  exact ⟨h.flag, by rw [e 21 le_rfl (by norm_num)]; exact h.mB,
    by rw [e 22 (by norm_num) (by norm_num)]; exact h.mB0,
    by rw [e 23 (by norm_num) (by norm_num)]; exact h.um, h.nu, h.nq,
    by rw [e 25 (by norm_num) (by norm_num)]; exact h.qv,
    by rw [e 26 (by norm_num) le_rfl]; exact h.qo⟩

theorem prep_core {t a v d r i : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} {σ : HState}
    (hi : i < 2) (hI : Ins w t a v d n X es r σ) (hcl : Clean d n σ)
    (h20 : σ.var (v + 20) = #(sideSet X i)) (h21 : σ.var (v + 21) = sideStart X i)
    (hQV : (σ.arr (d + 25)).length = #(sideSet X i))
    (hQO : (σ.arr (d + 26)).length = #(sideSet X i) + 1) :
    WP w (sidePrepImpl t a v d) (fun c τ =>
      c ≤ 300 * (#(sideSet X i) + ∑ x ∈ sideSet X i, deg X x + 1) ∧
      BodyOut v d n X es i τ ∧ τ.arr (d + 24) = σ.arr (d + 24)) σ := by
  obtain ⟨hs1, hs2⟩ := hI.sep
  have hW := hI.words
  have hcap := hI.cap
  set N := #(sideSet X i) with hNdef
  have hNn : N ≤ n := Naming.sideSet_subset_card X i
  have hwn : 32 * n + 2 < 2 ^ w := by
    have := hW.2.1; nlinarith
  have h10 : 10 ^ 10 < 2 ^ w := hW.1
  have hr0 : r₀ < 2 ^ w := lt_of_le_of_lt (by norm_num [r₀]) h10
  have hw2 : 2 * es.length + 2 < 2 ^ w := by omega
  rw [sidePrepImpl]
  wp_simp
  have htv0 : ∀ j, j < 200 → (t = v + j ↔ False) := fun j hj => iff_false_intro (by omega)
  refine ⟨by omega, by omega, ?_⟩
  refine (cutPass_wp (N := N) hs1 (by simp [htv0, hI.rows.var_one]) (by simp [h20])
    (by omega) hr0).mono fun c₁ τ₁ ⟨hc₁, h40, hf₁⟩ => ?_
  have hv₁ : ∀ x, ¬ (x = v + 40 ∨ v + 110 ≤ x ∧ x < v + 120) →
      τ₁.var x = (((σ.setVar (v + 41) 0).setVar (v + 44) 32).setVar (v + 46) 10).var x :=
    hf₁.ext.var
  have ha₁ : ∀ B, τ₁.arr B = σ.arr B := fun B => hf₁.ext.arr B id
  have hl₁ : τ₁.live = σ.live := hf₁.ext.live
  have hu₁ : τ₁.used = σ.used := by rw [hf₁.ext.used]; rfl
  have e20 : τ₁.var (v + 20) = N := by rw [hv₁ _ (by omega)]; simp [h20]
  have hd30 : d + 30 ∉ σ.live := hI.scratch 30 le_rfl (by norm_num)
  have hd31 : d + 31 ∉ σ.live := hI.scratch 31 (by norm_num) (by norm_num)
  rw [e20, hl₁]
  refine ⟨hd30, by rw [hu₁]; omega, by simp [hd31], ?_, ?_⟩
  · rw [HState.used_alloc _ (by rw [hl₁]; exact hd30), hu₁]; omega
  set ρ := (τ₁.alloc (d + 30) N).alloc (d + 31) N with hρ
  have hvρ : ∀ x, ¬ (x = v + 40 ∨ v + 110 ≤ x ∧ x < v + 120) → ρ.var x =
      (((σ.setVar (v + 41) 0).setVar (v + 44) 32).setVar (v + 46) 10).var x := fun x hx => by
    rw [hρ, HState.alloc_var, HState.alloc_var]; exact hv₁ x hx
  have haρ : ∀ B, B ≠ d + 30 → B ≠ d + 31 → ρ.arr B = σ.arr B := fun B h1 h2 => by
    simp [hρ, h1, h2, ha₁]
  have hlρ : ρ.live = (d + 31) :: (d + 30) :: σ.live := by simp [hρ, hl₁]
  have huρ : ρ.used = σ.used + N + N := by
    rw [hρ, HState.used_alloc _ (by simp [hl₁, hd31]),
      HState.used_alloc _ (by rw [hl₁]; exact hd30), hu₁]
  have hrowsρ : HasRows t a n (Incidence.vals es) ρ :=
    hI.rows.congr (by rw [hvρ _ (by omega)]; simp [htv0]) (by rw [hvρ _ (by omega)]; simp [htv0])
      (by rw [hvρ _ (by omega)]; simp [htv0]) (haρ _ (by omega) (by omega))
      (haρ _ (by omega) (by omega)) (haρ _ (by omega) (by omega))
  refine (body_wp hi hI.edges hrowsρ ⟨hs1, hs2⟩
    (by rw [haρ _ (by omega) (by omega)]; exact hI.side)
    (by rw [haρ _ (by omega) (by omega)]; exact hI.vs)
    (by rw [hvρ _ (by omega)]; simpa using h20) (by rw [hvρ _ (by omega)]; simp [h21])
    (by simpa [hρ] using h40) (by rw [hvρ _ (by omega)]; simp)
    (by rw [hvρ _ (by omega)]; simp) (by rw [hvρ _ (by omega)]; simp)
    (fun j h1 h2 => by
      rw [haρ _ (by omega) (by omega), hcl j h1 (by omega), replicate_eq_tab])
    (by rw [haρ _ (by omega) (by omega)]; exact hQV)
    (by rw [haρ _ (by omega) (by omega)]; exact hQO)
    (by simp [hρ, replicate_eq_tab]; rfl) (by simp [hρ, replicate_eq_tab]; rfl)
    (fun j h1 h2 => by
      refine ⟨?_, by rw [haρ _ (by omega) (by omega)]; exact hI.dead j (by omega) (by omega)⟩
      rw [hlρ]; simp only [List.mem_cons, not_or]
      exact ⟨by omega, by omega, hI.scratch j (by omega) (by omega)⟩)
    hw2 hwn (by rw [huρ]; omega)).mono fun c₂ ρ₂ ⟨hc₂, hB, hf₂⟩ => ?_
  refine ⟨by omega, (hB.free (by omega)).free (by omega), ?_⟩
  rw [hf₂.ext.arr _ (by omega), haρ _ (by omega) (by omega)]

theorem mem_listA_of_mem_restA {i : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} {x : Fin n}
    (h : x ∈ (restA X es i).flatten) : x ∈ listA X es i := by
  obtain ⟨c, hc, hx⟩ := List.mem_flatten.1 h
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
  exact (List.mem_filter.1 hx).1

end SidePrep

/-- **The contract of the preparation of a side.** -/
theorem sidePrepImpl_spec : SidePrepSpec sidePrepImpl := by
  intro w t a v d n r i X es σ hi hI hcl h20 h21 _ hQV hQO
  refine (SideRows.wp_frm (SidePrep.prep_core hi hI hcl h20 h21 hQV hQO)
    (V := fun x => x = v + 4 ∨ x = v + 24 ∨ x = v + 25 ∨ v + 40 ≤ x ∧ x < v + 200)
    (As := fun B => d + 21 ≤ B ∧ B ≤ d + 26 ∨ d + 30 ≤ B ∧ B < d + 100)
    (fun x h => by
      simp only [sidePrepImpl, SidePrep.body, SidePrep.flag, cutPass, cutLoop, splitPass,
        splitRound, rowCnt, cntInner, forLoop, bBlock, aBlock, rankBlock, bCont, aCont, keyPass,
        keyRound, sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, markLoop,
        markRound, wLoop, wRound, Stmt.Assigns, or_false, false_or] at h
      obtain ⟨hs1, -⟩ := hI.sep
      omega)
    (fun B h => by
      simp only [sidePrepImpl, SidePrep.body, SidePrep.flag, cutPass, cutLoop, splitPass,
        splitRound, rowCnt, cntInner, forLoop, bBlock, aBlock, rankBlock, bCont, aCont, keyPass,
        keyRound, sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, markLoop,
        markRound, wLoop, wRound, Stmt.Writes, or_false, false_or] at h
      omega)
    (fun B h => by
      simp only [sidePrepImpl, SidePrep.body, SidePrep.flag, cutPass, cutLoop, splitPass,
        splitRound, rowCnt, cntInner, forLoop, bBlock, aBlock, rankBlock, bCont, aCont, keyPass,
        keyRound, sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, markLoop,
        markRound, wLoop, wRound, scopesArr, or_false, false_or] at h
      have h' : d + 30 ≤ B ∧ B < d + 100 := by omega
      obtain ⟨j, rfl⟩ : ∃ j, B = d + j := ⟨B - d, by omega⟩
      exact ⟨hI.scratch j (by omega) (by omega), hI.dead j (by omega) (by omega)⟩)
    (fun B => by simp [sidePrepImpl, SidePrep.body, SidePrep.flag, cutPass, cutLoop, splitPass,
        splitRound, rowCnt, cntInner, forLoop, bBlock, aBlock, rankBlock, bCont, aCont, keyPass,
        keyRound, sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, markLoop,
        markRound, wLoop, wRound, Stmt.Pushes])
    (by simp [sidePrepImpl, SidePrep.body, SidePrep.flag, cutPass, cutLoop, splitPass,
        splitRound, rowCnt, cntInner, forLoop, bBlock, aBlock, rankBlock, bCont, aCont, keyPass,
        keyRound, sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, markLoop,
        markRound, wLoop, wRound, Stmt.Reads])
    (by simp [sidePrepImpl, SidePrep.body, SidePrep.flag, cutPass, cutLoop, splitPass,
        splitRound, rowCnt, cntInner, forLoop, bBlock, aBlock, rankBlock, bCont, aCont, keyPass,
        keyRound, sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, markLoop,
        markRound, wLoop, wRound, Stmt.Prints])
    (by simp [sidePrepImpl, SidePrep.body, SidePrep.flag, cutPass, cutLoop, splitPass,
        splitRound, rowCnt, cntInner, forLoop, bBlock, aBlock, rankBlock, bCont, aCont, keyPass,
        keyRound, sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, markLoop,
        markRound, wLoop, wRound, Stmt.Moves])).mono fun c τ ⟨⟨hc, hB, h24⟩, hf⟩ => ?_
  have hes := hI.edges
  refine ⟨hc, ?_, ⟨fun j h1 h2 => ?_, by rw [h24]; exact hcl 24 (by norm_num) le_rfl⟩,
    fun hok => ⟨restA X es i, ?_⟩, hf⟩
  · rw [hB.flag]
    exact if_congr (by rw [sizesOK_iff hes, cellsOK_iff hes]) rfl rfl
  · rcases (by omega : j = 21 ∨ j = 22 ∨ j = 23) with rfl | rfl | rfl
    · rw [hB.mB]; exact marksOf_off fun x hx => mem_sideSet_of_mem_listB hx
    · rw [hB.mB0]; exact marksOf_off fun x hx => mem_sideSet_of_mem_listB (listB₀_sub hx)
    · rw [hB.um]
      exact marksOf_off fun x hx => mem_sideSet_of_mem_listA (SidePrep.mem_listA_of_mem_restA hx)
  · exact ⟨by rw [hB.um, marksOf_eq_ofFn, toFinset_restA hes],
      by rw [hB.nu, length_restA hes], wf_restA, toCells_restA hes, hB.nq, hB.qv, hB.qo⟩

end GraphLinear.NamingMachine
