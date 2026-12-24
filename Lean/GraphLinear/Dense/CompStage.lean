import GraphLinear.Dense.CompColours
import GraphLinear.Dense.CompHist
import GraphLinear.Dense.Contracts

/-!
# The stage of the components meets its contract

`compStage t a v d` sets the constants `v + 20 := 0`, `v + 21 := 1`, `v + 22 := n`, computes
the global colours `Residual.sigRank` of the remaining vertices into the array `d + 10`
(`colStage_wp`), finds the components of the graph induced on the remaining vertices
(`search_wp`) and writes the table of their order histogram into the array `d + 8`
(`histProg_wp`). `compStage_spec`: it meets the contract `CompStageSpec` of the dense branch
(records prop::residual, step 1), in at most `331 n + 484 m + 320 ≤ 800 (n + m + 1)`
operations.
-/

namespace GraphLinear.Dense

open Finset Input Structured Routines Machine _root_.GraphLinear.Dense.Comp
open scoped Classical

/-- The stage of the components: the constants, the global colours, the search for the
components and the table of their histogram. -/
def compStage (t a v d : ℕ) : Stmt :=
  .seq (.const (v + 20) 0) <| .seq (.const (v + 21) 1) <| .seq (.alu .add (v + 22) t (v + 20)) <|
  .seq (colStage a v d) <| .seq (search a v d) (histProg v d)

/-- **The stage of the components meets its contract.** -/
theorem compStage_spec : CompStageSpec compStage := by
  intro w M t a v d n X es I σ hes hnd hcol hE hN
  have hcap := hE.cap
  have hvl : (Incidence.vals es).length = es.length := by simp [Incidence.vals]
  rw [hvl] at hcap
  obtain ⟨hs1, hs2⟩ := hE.sep
  have hR := hE.rows
  have hn : σ.var t = n := hR.var_n
  have hw : 2 * es.length + n + 1 < 2 ^ w := by have := Nat.zero_le (n * n); omega
  set V : ℕ → Prop := fun y => y = v + 9 ∨ win v 20 200 y with hV
  set As : ℕ → Prop := fun B => B = d + 8 ∨ B = d + 10 ∨ B = d + 12 ∨ B = d + 13 ∨
    (d + 20 ≤ B ∧ B < d + 100) with hAs
  rw [compStage, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.setVar_apply, show t ≠ v + 21 by omega,
    show t ≠ v + 20 by omega, show v + 20 ≠ v + 21 by omega, ↓reduceIte, hn, Nat.add_zero]
  refine ⟨by omega, ?_⟩
  set σ₁ := ((σ.setVar (v + 20) 0).setVar (v + 21) 1).setVar (v + 22) n with hσ₁
  have K₁ : Keeps V As σ σ₁ :=
    (((Keeps.refl σ).setVar (by simp only [hV, win]; omega) _).setVar
      (by simp only [hV, win]; omega) _).setVar (by simp only [hV, win]; omega) _
  have v₁ : ∀ y, y < v + 20 ∨ v + 22 < y → σ₁.var y = σ.var y := fun y hy => by
    simp only [hσ₁, HState.setVar_apply]; split_ifs <;> omega
  have a₁ : ∀ B, σ₁.arr B = σ.arr B := fun B => by simp [hσ₁]
  have hN₁ : Named v d I σ₁ := ⟨by rw [v₁ _ (by omega)]; exact hN.nn,
    by rw [a₁]; exact hN.names, by rw [a₁]; exact hN.marks,
    fun x hx => by rw [a₁]; exact hN.cols x hx⟩
  have hR₁ : Pilot.HasRows t a n (Incidence.vals es) σ₁ :=
    hR.congr (v₁ _ (by omega)) (v₁ _ (by omega)) (v₁ _ (by omega)) (a₁ _) (a₁ _) (a₁ _)
  -- the global colours
  rw [wp_seq]
  refine ((colStage_wp (t := t) hes hnd hcol hR₁ hs2 (by simp [hσ₁]) (by simp [hσ₁])
    (by simp [hσ₁]) hN₁ (by rw [a₁]; exact hE.len 0 (by omega) (by omega) (by omega))
    (by rw [a₁]; exact hE.len 10 (by omega) (by omega) (by omega))
    (fun i h₁ h₂ => ⟨by simp only [hσ₁, HState.setVar_live]; exact hE.scratch i h₁ h₂,
      by rw [a₁]; exact hE.dead i h₁ h₂⟩)
    (by simp only [hσ₁, HState.used_setVar]; omega)).dead_nil).mono
    fun c₁ σ₂ ⟨⟨hc₁, hsr, h10l, K₂, hL₂, hU₂⟩, hdn₂⟩ => ?_
  have K₂' : Keeps V As σ σ₂ := K₁.trans (K₂.mono
    (fun y h => by simp only [hV, win] at h ⊢; omega) (fun B h => by simp only [hAs]; omega))
  have a₂ : ∀ B, ¬ (B = d + 10 ∨ d + 20 ≤ B ∧ B < d + 100) → σ₂.arr B = σ.arr B :=
    fun B hB => (K₂.arr B hB).trans (a₁ B)
  have v₂ : ∀ y, y < v + 23 → σ₂.var y = σ₁.var y := fun y hy =>
    K₂.var y (by simp only [win]; omega)
  have h4 : σ₂.arr (d + 4) = σ.arr (d + 4) := a₂ _ (by omega)
  -- the components
  rw [wp_seq]
  refine (search_wp (X := X) (I := I) hes
    ((rowsAt_of_hasRows hes hR).of_eq (a₂ _ (by omega)) (a₂ _ (by omega)))
    (by rw [v₂ _ (by omega)]; simp [hσ₁]) (by rw [v₂ _ (by omega)]; simp [hσ₁])
    (by rw [v₂ _ (by omega)]; simp [hσ₁]) (by rw [h4, hN.marks]; simp)
    (fun z => by rw [h4, hN.marks]; exact ofFn_marks_getD z)
    (by rw [a₂ _ (by omega)]; exact hE.len 12 (by omega) (by omega) (by omega))
    (by rw [a₂ _ (by omega)]; exact hE.lenOff)
    (by rw [hL₂]; simp only [hσ₁, HState.setVar_live]; exact hE.scratch 20 le_rfl (by omega))
    (by rw [hU₂]; simp only [hσ₁, HState.used_setVar]; omega) hw hs2).mono
    fun c₂ σ₃ ⟨hc₂, ⟨Ts, hF, h9, h12t, h13t⟩, h12l, h13l, h20, K₃, hL₃, hU₃⟩ => ?_
  have hFnd : (Ts.flatten.map Fin.val).Nodup := hF.nodup.map Fin.val_injective
  have hFlt : ∀ z ∈ Ts.flatten.map Fin.val, z < n := fun z hz => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact y.2
  have hFn := length_le_of_nodup hFnd hFlt
  rw [List.length_map] at hFn
  have hTs : Ts.length ≤ Ts.flatten.length := length_le_length_flatten fun T hT => hF.ne_nil hT
  have K₃' : Keeps V As σ σ₃ := K₂'.trans (K₃.mono
    (fun y h => by simp only [hV, win] at h ⊢; omega) (fun B h => by simp only [hAs]; omega))
  have v₃ : ∀ y, y < v + 20 → y ≠ v + 9 → σ₃.var y = σ.var y := fun y h₁ h₂ =>
    K₃'.var y (by simp only [hV, win]; omega)
  have h8 : σ₃.arr (d + 8) = σ.arr (d + 8) := by
    rw [K₃.arr _ (by omega), a₂ _ (by omega)]
  -- the table of the histogram
  rw [hU₂] at hU₃
  refine ((histProg_wp (v := v) (d := d) (n := n) (ls := Ts.map fun T => T.map (·.val))
    (k := Ts.length) (by simp)
    (by rw [← List.map_flatten, List.length_map]; exact hFn) (by omega)
    (by rw [K₃.var _ (by simp only [win]; omega), v₂ _ (by omega)]; simp [hσ₁])
    (by rw [K₃.var _ (by simp only [win]; omega), v₂ _ (by omega)]; simp [hσ₁])
    (by rw [v₃ _ (by omega) (by omega)]; exact hE.vn1) h9
    (by rw [h8]; exact hE.lenHist) (by simpa using h13t) (by omega)
    (by have := Nat.zero_le (n * n); omega)).used_frame
    (by simp [histProg, histBody, forLoop, Stmt.Pushes])).mono
    fun c₃ τ ⟨⟨hc₃, h8τ, hf₃⟩, hU₄⟩ => ?_
  have K₄ : Keeps (win v 42 46) (· = d + 8) σ₃ τ := hf₃.keeps
    (fun y h => by simp [histProg, histBody, forLoop, Stmt.Assigns] at h; simp only [win]; omega)
    (fun B h => by simp [histProg, histBody, forLoop, Stmt.Writes] at h; exact h)
    (by simp [histProg, histBody, forLoop, Stmt.Reads])
    (by simp [histProg, histBody, forLoop, Stmt.Prints])
    (by simp [histProg, histBody, forLoop, Stmt.Moves])
  have KK : Keeps V As σ τ := K₃'.trans (K₄.mono
    (fun y h => by simp only [hV, win] at h ⊢; omega) (fun B h => by simp only [hAs]; omega))
  have a₄ : ∀ B, B ≠ d + 8 → τ.arr B = σ₃.arr B := fun B hB => K₄.arr B hB
  obtain ⟨f1, f2, f3⟩ := found_final hF
  refine ⟨by omega, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨Ts, f1, f2, f3, ?_, ?_, ?_⟩, ?_⟩,
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, KK.inp, fun B => ?_⟩⟩
  · rw [KK.var _ (by simp only [hV, win]; omega)]; exact hN.nn
  · rw [KK.arr _ (by simp only [hAs]; omega)]; exact hN.names
  · rw [KK.arr _ (by simp only [hAs]; omega)]; exact hN.marks
  · intro x hx; rw [KK.arr _ (by simp only [hAs]; omega)]; exact hN.cols x hx
  · intro x hx; rw [a₄ _ (by omega), K₃.arr _ (by omega)]; exact hsr x hx
  · rw [K₄.var _ (by simp only [win]; omega)]; exact h9
  · rw [a₄ _ (by omega)]; exact h12t
  · rw [a₄ _ (by omega)]; exact h13t
  · rw [h8τ, histogram_eq hF]
    refine tab_congr fun i _ => ?_
    rw [Multiset.coe_count, List.map_map]
    congr 1
    exact List.map_congr_left fun T _ => by simp
  · intro y hy; exact KK.var y (by simp only [hV, win] at hy ⊢; omega)
  · intro B hB; exact KK.arr B (by simp only [hAs] at hB ⊢; omega)
  · rw [hf₃.live, hL₃, hL₂]; rfl
  · rw [hU₄, hU₃]; simp [hσ₁]
  · exact KK.out
  · exact KK.tape
  · exact KK.head
  · by_cases hB : As B
    · simp only [hAs] at hB
      rcases hB with rfl | rfl | rfl | rfl | ⟨hB1, hB2⟩
      · rw [h8τ, length_tab, hE.lenHist]
      · rw [a₄ _ (by omega), K₃.arr _ (by omega), h10l]
        exact (hE.len 10 (by omega) (by omega) (by omega)).symm
      · rw [a₄ _ (by omega), h12l]; exact (hE.len 12 (by omega) (by omega) (by omega)).symm
      · rw [a₄ _ (by omega), h13l, hE.lenOff]
      · obtain ⟨i, rfl⟩ : ∃ i, B = d + i := ⟨B - d, by omega⟩
        rw [hE.dead i (by omega) (by omega), a₄ _ (by omega)]
        by_cases e : i = 20
        · subst e; rw [h20]
        · have hl : d + i ∉ σ₁.live := by
            simp only [hσ₁, HState.setVar_live]; exact hE.scratch i (by omega) (by omega)
          rw [K₃.arr _ (by omega), hdn₂ _ hl (by rw [a₁]; exact hE.dead i (by omega) (by omega))]
    · rw [KK.arr B hB]

end GraphLinear.Dense
