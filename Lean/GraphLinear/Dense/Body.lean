import GraphLinear.Dense.Final

/-!
# The stages of the dense branch on the allocated block

`denseBody_wp`: from the contracts of the stage routines, in either mode, the stages end with
`ok = 0` exactly when the run differs from the compared data, and otherwise with the result of
the branch; they cost at most `refCostK 15000` against the compared data.
-/

namespace GraphLinear.Dense

open Finset Scales Input Structured Refine Propagation Pilot Routines
open scoped Classical

variable {w M t a v d vref dref : ℕ}

/-- **The stages of the branch.** From the environment, in either mode, the stages end with
`ok = 0` exactly when the run differs from the compared data `R`, and otherwise with the result
of the branch; they cost at most `refCostK 15000` against `R`. -/
theorem denseBody_wp {Pr : Procs} (hC : Contracts Pr) {n : ℕ} {X : Graph n}
    {es : List (Fin n × Fin n)} {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ}
    {loc : ℕ → ℕ → Stmt} {R : RefData} {σ : HState} (hL : LocalSpec w n C Fl M loc)
    (hes : IsEdgeList X es) (hW : Words w n)
    (hE : Env w M t a v d n (Incidence.vals es) σ) (hM : RefMode v d vref dref X R σ) :
    WP w (Pr.denseBody loc t a v d vref dref) (fun cost τ =>
      cost ≤ refCostK 15000 (compCost Fl) R n es.length ∧ Fr 4 True v d σ τ ∧
      (Differ X R → τ.var (v + 5) = 0) ∧
      (¬ Differ X R → τ.var (v + 5) = 1 ∧ BranchOut v d C X τ)) σ := by
  have h1w : 1 < 2 ^ w := by have := hE.cap; omega
  have hnl : n ≤ n * ℓ n := Nat.le_mul_of_pos_right n (by have := two_le_ℓ n; omega)
  rw [Procs.denseBody, wp_seq]
  refine (hC.selectPhase w M t a v d n X es _ hes hW hE).mono fun c₁ σ₁ ⟨hc₁, hS, hf₁⟩ => ?_
  have hM₁ := hM.of_fr hf₁
  have hflag := hM₁.flag hS
  rw [wp_seq]
  refine chkFlag_wp h1w ?_
  rw [hS.flag, hflag]
  set σ₂ := σ₁.setVar (v + 5)
    (if (if (selection X).isSome then 1 else 0) = (if R.flag then 1 else 0) then 1 else 0)
    with hσ₂
  have hok : σ₂.var (v + 5) = if (selection X).isSome = R.flag then 1 else 0 := by
    simp only [hσ₂, HState.setVar_var, Function.update_self]
    cases (selection X).isSome <;> cases R.flag <;> simp
  have h4 : σ₂.var (v + 4) = if (selection X).isSome then 1 else 0 := by
    simp only [hσ₂, HState.setVar_var, Function.update_of_ne (show v + 4 ≠ v + 5 by omega)]
    exact hS.flag
  have hf₂ : Fr 4 True v d σ σ₂ :=
    (hf₁.mono le_rfl (fun h => h.elim)).trans
      (Fr.of_ext (ext_setVar _ _ _) (by rintro x rfl; simp only [win]; omega)
        (fun B hB => hB.elim) rfl (fun B => rfl))
  by_cases hflags : (selection X).isSome = R.flag
  · have hok' : σ₂.var (v + 5) = 1 := by rw [hok]; simp [hflags]
    refine wp_ite_of_ne (by rw [hok']; exact one_ne_zero) ?_
    rcases Option.eq_none_or_eq_some (selection X) with hsel | ⟨c, hsel⟩
    · have h4' : σ₂.var (v + 4) = 0 := by rw [h4, hsel]; rfl
      refine wp_ite_of_eq h4' ?_
      rw [wp_skip]
      have hD : ¬ Differ X R := by
        rintro (h | ⟨c, hc, -⟩)
        · exact h hflags
        · rw [hsel] at hc
          exact absurd hc (by simp)
      exact ⟨le_refCostK (by omega), hf₂, fun h => absurd h hD,
        fun _ => ⟨hok', h4, fun c hc => by rw [hsel] at hc; exact absurd hc (by simp)⟩⟩
    · have h4' : σ₂.var (v + 4) ≠ 0 := by rw [h4, hsel]; simp
      have hfl : R.flag = true := by rw [← hflags, hsel]; rfl
      refine wp_ite_of_ne h4' ?_
      have hc := selection_lt hsel
      have hE₂ := hE.of_fr hf₂ le_rfl
      have hM₂ := hM.of_fr hf₂
      rw [wp_seq]
      refine (hC.initProp w M t a v d n X _ c _ hc hE₂ (hS.col c hsel)).mono
        fun c₃ σ₃ ⟨hc₃, hP₃, hf₃⟩ => ?_
      have hE₃ := hE₂.of_fr hf₃ (by omega)
      have hM₃ := hM₂.of_fr hf₃
      rw [wp_seq]
      refine (propLoop_wp hC.propStep hes c hc R.size hE₃ hP₃ (hM₃.sizeRef hsel hfl)).mono
        fun c₄ σ₄ ⟨hc₄, hf₄, hres⟩ => ?_
      have hE₄ := hE₃.of_fr hf₄ (by omega)
      have hM₄ := hM₃.of_fr hf₄
      have hf₀₄ : Fr 4 True v d σ σ₄ :=
        (hf₂.trans (hf₃.mono (by omega) (fun h => h.elim))).trans (hf₄.mono (by omega) id)
      rcases hres with ⟨hok₄, hag, hP₄, hlog⟩ | ⟨hok₄, k, hk, hne⟩
      · refine wp_ite_of_ne (by rw [hok₄]; exact one_ne_zero) ?_
        refine (finalPart_wp hC hL hes hsel hfl hE₄ hM₄ hP₄ hlog hag).mono
          fun c₅ σ₅ ⟨hc₅, hf₅, hD₅, hN₅⟩ => ?_
        refine ⟨?_, hf₀₄.trans (hf₅.mono (by omega) id), hD₅, fun h => ?_⟩
        · rw [refCostK_of_flag hfl]
          omega
        · obtain ⟨h5, hπ, hl5, hh5⟩ := hN₅ h
          refine ⟨h5, ?_, fun c' hc' => ?_⟩
          · rw [hf₅.ext.var _ (by simp only [win]; omega),
              hf₄.ext.var _ (by simp only [win]; omega),
              hf₃.ext.var _ (by simp only [win]; omega)]
            exact h4
          · obtain rfl : c = c' := Option.some.inj (hsel.symm.trans hc')
            exact ⟨hπ, hl5, hh5⟩
      · refine wp_ite_of_eq hok₄ ?_
        rw [wp_skip]
        refine ⟨?_, hf₀₄, fun _ => hok₄,
          fun h => absurd (Or.inr ⟨c, hsel, Or.inl ⟨k, hk.le, hne⟩⟩) h⟩
        rw [refCostK_of_flag hfl]
        omega
  · have hok' : σ₂.var (v + 5) = 0 := by rw [hok]; simp [hflags]
    refine wp_ite_of_eq hok' ?_
    rw [wp_skip]
    exact ⟨le_refCostK (by omega), hf₂, fun _ => hok', fun h => absurd (Or.inl hflags) h⟩

end GraphLinear.Dense
