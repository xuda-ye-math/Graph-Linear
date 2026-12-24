import GraphLinear.Dense.Invariants
import GraphLinear.Dense.PropStepCopy

/-!
# One propagation step on the word RAM: the last stage and the frame

* `finishStep`: copy the kept list and the new colours into the arrays `d + 5`, `d + 6` of the
  active vertices and update the numbers of names and of active vertices and the step counter
  (`finishStep_wp`, at most `10 N + 9` operations);
* `Good`: the state after a step, up to the scratch arrays: the next state of the propagation
  phase, the frame of a stage and the lengths of the arrays `d + 3, …, d + 6`; it is kept when a
  scratch array is released (`Good.free`) and gives the frame `Fr 6 False` of the contract of a
  step once the scratch arrays are empty (`Good.fr`).
-/

namespace GraphLinear.Dense.PropStep

open Machine Structured Routines Propagation

variable {w n : ℕ}

/-! ### The last stage -/

/-- Copy the kept list (`d + 24`) and the new colours (`d + 60`) into the arrays `d + 5`, `d + 6`
and update the numbers `v + 7` of active vertices and `v + 6` of names and the step counter
`v + 8`. -/
def finishStep (t v d : ℕ) : Stmt :=
  .seq (cpLoop t (v + 115) (v + 116) (v + 117) (v + 44) (d + 24) (d + 5)) <|
  .seq (cpLoop t (v + 115) (v + 116) (v + 117) (v + 44) (d + 60) (d + 6)) <|
  .seq (.alu .mul (v + 7) (v + 44) (t + 4)) <|
  .seq (.alu .add (v + 6) (v + 6) (v + 43)) (.alu .add (v + 8) (v + 8) (t + 4))

/-- **The last stage**: at most `10 N + 9` operations. -/
theorem finishStep_wp {t v d N : ℕ} {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hN : σ.var (v + 44) = N) (h1 : σ.var (t + 4) = 1) (h5 : N ≤ (σ.arr (d + 5)).length)
    (h6 : N ≤ (σ.arr (d + 6)).length) (h24 : N ≤ (σ.arr (d + 24)).length)
    (h60 : N ≤ (σ.arr (d + 60)).length) (hw : N + 1 < 2 ^ w)
    (hw6 : σ.var (v + 6) + σ.var (v + 43) < 2 ^ w) (hw8 : σ.var (v + 8) + 1 < 2 ^ w) :
    WP w (finishStep t v d) (fun c τ => c ≤ 10 * N + 9 ∧
      τ.arr (d + 5) = tab (σ.arr (d + 5)).length (fun q =>
        if q < N then (σ.arr (d + 24))[q]?.getD 0 else (σ.arr (d + 5))[q]?.getD 0) ∧
      τ.arr (d + 6) = tab (σ.arr (d + 6)).length (fun q =>
        if q < N then (σ.arr (d + 60))[q]?.getD 0 else (σ.arr (d + 6))[q]?.getD 0) ∧
      τ.var (v + 7) = N ∧ τ.var (v + 6) = σ.var (v + 6) + σ.var (v + 43) ∧
      τ.var (v + 8) = σ.var (v + 8) + 1 ∧
      Keeps (fun x => x = v + 6 ∨ x = v + 7 ∨ x = v + 8 ∨ win v 115 118 x)
        (fun B => B = d + 5 ∨ B = d + 6) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  rw [finishStep, wp_seq]
  refine (cpLoop_wp (N := N) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hN h1 h24 h5 hw).mono
    fun c₁ σ₁ ⟨hc₁, h5₁, K₁, hL₁, hU₁⟩ => ?_
  have v₁ : ∀ x, x ≠ v + 115 → x ≠ v + 116 → x ≠ v + 117 → σ₁.var x = σ.var x :=
    fun x a b e => K₁.var x (by omega)
  rw [wp_seq]
  refine (cpLoop_wp (N := N) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by rw [v₁ _ (by omega) (by omega) (by omega), hN])
    (by rw [v₁ _ (by omega) (by omega) (by omega), h1])
    (by rw [K₁.arr _ (by omega)]; exact h60) (by rw [K₁.arr _ (by omega)]; exact h6) hw).mono
    fun c₂ σ₂ ⟨hc₂, h6₂, K₂, hL₂, hU₂⟩ => ?_
  have v₂ : ∀ x, x ≠ v + 115 → x ≠ v + 116 → x ≠ v + 117 → σ₂.var x = σ.var x :=
    fun x a b e => by rw [K₂.var x (by omega), v₁ x a b e]
  have e44 := v₂ (v + 44) (by omega) (by omega) (by omega)
  have e4 := v₂ (t + 4) (by omega) (by omega) (by omega)
  have e6 := v₂ (v + 6) (by omega) (by omega) (by omega)
  have e43 := v₂ (v + 43) (by omega) (by omega) (by omega)
  have e8 := v₂ (v + 8) (by omega) (by omega) (by omega)
  have t7 : t + 4 ≠ v + 7 := by omega
  have t6 : t + 4 ≠ v + 6 := by omega
  wp_simp [e44, e4, e6, e43, e8, hN, h1, t7, t6]
  refine ⟨by omega, hw6, hw8, by omega, ?_, ?_, by omega, ?_, hL₂.trans hL₁, hU₂.trans hU₁⟩
  · rw [K₂.arr _ (by omega), h5₁]
  · rw [h6₂]
    simp only [K₁.arr (d + 6) (by omega), K₁.arr (d + 60) (by omega)]
  · have K : Keeps (fun x => x = v + 6 ∨ x = v + 7 ∨ x = v + 8 ∨ win v 115 118 x)
        (fun B => B = d + 5 ∨ B = d + 6) σ σ₂ :=
      (K₁.mono (fun x h => Or.inr (Or.inr (Or.inr (by simp only [win]; omega))))
        fun B h => Or.inl h).trans
        (K₂.mono (fun x h => Or.inr (Or.inr (Or.inr (by simp only [win]; omega))))
          fun B h => Or.inr h)
    exact ((K.setVar (x := v + 7) (Or.inr (Or.inl rfl)) _).setVar (x := v + 6) (Or.inl rfl)
      _).setVar (x := v + 8) (Or.inr (Or.inr (Or.inl rfl))) _

/-! ### The state after a step -/

/-- The state `ρ` after a step from the state `σ`, up to the scratch arrays: the next state
`k + 1` of the propagation phase, the frame, and the lengths of the arrays `d + 3, …, d + 6`. -/
structure Good (v d : ℕ) (X : Graph n) (c : Fin n → ℕ) (k : ℕ) (σ ρ : HState) : Prop where
  prop : PropAt v d X c (k + 1) ρ
  keeps : Keeps (win v 6 200) (fun B => d + 3 ≤ B ∧ B ≤ d + 6 ∨ d + 20 ≤ B ∧ B < d + 100) σ ρ
  len : ∀ i, 3 ≤ i → i ≤ 6 → (ρ.arr (d + i)).length = n

/-- A state of the propagation phase is kept when an array outside `d + 3, …, d + 6` is
released. -/
theorem propAt_free {v d : ℕ} {X : Graph n} {c : Fin n → ℕ} {k : ℕ} {ρ : HState}
    (h : PropAt v d X c k ρ) {A : ℕ} (hA : ∀ i, 3 ≤ i → i ≤ 6 → A ≠ d + i) :
    PropAt v d X c k (ρ.free A) := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h.act
  have ha : ∀ i, 3 ≤ i → i ≤ 6 → (ρ.free A).arr (d + i) = ρ.arr (d + i) := fun i hi hi' => by
    simp [(hA i hi hi').symm]
  exact ⟨by simpa using h.step, by simpa using h.nn,
    by rw [ha 3 (by omega) (by omega)]; exact h.names,
    ⟨l, h1, h2, by simpa using h3, by rw [ha 5 (by omega) (by omega)]; exact h4,
      by rw [ha 6 (by omega) (by omega)]; exact h5, by rw [ha 4 (by omega) (by omega)]; exact h6⟩⟩

/-- The state after a step is kept when a scratch array is released. -/
theorem Good.free {v d : ℕ} {X : Graph n} {c : Fin n → ℕ} {k : ℕ} {σ ρ : HState}
    (h : Good v d X c k σ ρ) {A : ℕ} (hA : d + 20 ≤ A ∧ A < d + 100) :
    Good v d X c k σ (ρ.free A) :=
  ⟨propAt_free h.prop fun i _ _ => by omega, h.keeps.free (Or.inr hA), fun i hi hi' => by
    simp only [HState.free_arr, show d + i ≠ A by omega, ↓reduceIte]
    exact h.len i hi hi'⟩

/-- **The frame of a step.** In the environment of the stages, the state after a step with the
live arrays of the state before it and its scratch arrays empty is in the frame `Fr 6 False`. -/
theorem Good.fr {w M t a v d : ℕ} {es : List (ℕ × ℕ)} {X : Graph n} {c : Fin n → ℕ} {k : ℕ}
    {σ ρ : HState} (hE : Env w M t a v d n es σ) (h : Good v d X c k σ ρ)
    (hl : ρ.live = σ.live) (hdead : ∀ B, B ∉ σ.live → σ.arr B = [] → ρ.arr B = []) :
    Fr 6 False v d σ ρ := by
  have hlen : ∀ B, (ρ.arr B).length = (σ.arr B).length := by
    intro B
    by_cases h1 : d + 3 ≤ B ∧ B ≤ d + 6
    · obtain ⟨i, rfl⟩ : ∃ i, B = d + i := ⟨B - d, by omega⟩
      rw [h.len i (by omega) (by omega), hE.len i (by omega) (by omega) (by omega)]
    by_cases h2 : d + 20 ≤ B ∧ B < d + 100
    · obtain ⟨i, rfl⟩ : ∃ i, B = d + i := ⟨B - d, by omega⟩
      rw [hdead _ (hE.scratch i (by omega) (by omega)) (hE.dead i (by omega) (by omega)),
        hE.dead i (by omega) (by omega)]
    · rw [h.keeps.arr B (by omega)]
  refine ⟨⟨h.keeps.var, fun B hB => h.keeps.arr B (by omega), by rw [hl]; rfl, ?_,
    h.keeps.out, h.keeps.tape, h.keeps.head⟩, h.keeps.inp, hlen⟩
  simp only [HState.used, hl, Nat.add_zero]
  exact usedOf_congr fun B _ => hlen B

end GraphLinear.Dense.PropStep
