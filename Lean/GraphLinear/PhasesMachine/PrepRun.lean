import GraphLinear.PhasesMachine.PrepScoped
import GraphLinear.PhasesMachine.Contracts
import GraphLinear.BlocksMachine.BlockPrep

/-!
# The preparation of the phases on the word RAM

`prepImpl t a v d` (`components def::phases`, the input of the phases): the positions of the
names in the labelling (`namesPass`), the active set `V` of the remaining vertices in increasing
order, the compact colours `colJ V sigRank` and the rows of the compact graph `J` on `V`
(`prepScoped`), then `off := |names|` and `pos := 0`. `prepImpl_spec : PrepSpec prepImpl`: at
most `120 n + 200 m + 120` operations, within the `600 (n + m + 1)` of the contract, and at
most `20 n + 20 m + 10` scratch cells at the peak, within its `40 (n + m + 1)`.
-/

namespace GraphLinear.PhasesMachine

open Finset Machine Blocks Structured Routines BlocksMachine Input Pilot Dense.Comp
open scoped Classical

variable {w : ℕ}

/-- **The preparation of the phases.** -/
def prepImpl (t a v d : ℕ) : Stmt :=
  .seq (.const (v + 1200) 0) <| .seq (.const (v + 1201) 1) <| .seq (namesPass v d) <|
  .seq (prepScoped t a v d) <|
  .seq (.alu .mul (v + 202) (v + 6) (v + 204)) (.const (v + 200) 0)

/-- **The contract of the preparation.** -/
theorem prepImpl_spec : PrepSpec prepImpl := by
  intro w t a v d n X es I σ hes hnd hR hN hsr ht ha h204 h9 h101 h102 h114 h115 hdead hcap
  set N := I.names.map Fin.val with hNdef
  have hNnd : N.Nodup := hnd.map Fin.val_injective
  have hNlt : ∀ y ∈ N, y < n := by
    intro y hy; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact x.2
  have hnn : I.names.length ≤ n := by
    have := length_restList_add_of_nodup hnd; omega
  have hNl : N.length = I.names.length := by simp [hNdef]
  -- the constants
  rw [prepImpl, wp_seq, wp_const, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine ⟨by omega, ?_⟩
  set σ₁ := (σ.setVar (v + 1200) 0).setVar (v + 1201) 1 with hσ₁
  -- the positions of the names
  rw [wp_seq]
  refine (namesPass_wp (n := n) (N := N) hNnd hNlt (by simp [hσ₁, hN.nn, hNdef])
    (by simp [hσ₁]) (by simpa [hσ₁, hNdef] using hN.names) (by simp [hσ₁, h9])
    (by omega)).mono fun c₁ σ₂ ⟨hc₁, hπ₂, h9₂, K₂, hL₂, hU₂⟩ => ?_
  have v₂ : ∀ x, x ≠ v + 1260 → x ≠ v + 1261 → x ≠ v + 1262 → x ≠ v + 1200 →
      x ≠ v + 1201 → σ₂.var x = σ.var x := fun x h₁ h₂ h₃ h₄ h₅ => by
    rw [K₂.var x (by omega)]; simp [hσ₁, h₄, h₅]
  have a₂ : ∀ B, B ≠ d + 9 → σ₂.arr B = σ.arr B := fun B hB => by rw [K₂.arr B hB]; rfl
  have hL₂' : σ₂.live = σ.live := by rw [hL₂]; rfl
  have hU₂' : σ₂.used = σ.used := by rw [hU₂]; rfl
  -- the compact graph, its colours and the active set
  rw [wp_seq]
  refine (prepScoped_wp (X := X) (I := I) hes hnd
    (hR.congr (v₂ _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (v₂ _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (v₂ _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (a₂ _ (by omega)) (a₂ _ (by omega)) (a₂ _ (by omega)))
    { nn := by rw [v₂ _ (by omega) (by omega) (by omega) (by omega) (by omega), hN.nn]
      names := by rw [a₂ _ (by omega)]; exact hN.names
      marks := by rw [a₂ _ (by omega)]; exact hN.marks
      cols := fun x hx => by rw [a₂ _ (by omega)]; exact hN.cols x hx }
    (fun x hx => by rw [a₂ _ (by omega)]; exact hsr x hx) ht ha
    (by rw [v₂ _ (by omega) (by omega) (by omega) (by omega) (by omega), h204])
    (by rw [K₂.var _ (by omega)]; simp [hσ₁]) (by rw [K₂.var _ (by omega)]; simp [hσ₁])
    (by rw [a₂ _ (by omega), h101]) (by rw [a₂ _ (by omega), h102])
    (by rw [a₂ _ (by omega), h114]) (by rw [a₂ _ (by omega), h115])
    (fun i hi => by rw [hL₂', a₂ _ (by omega)]; exact hdead i hi)
    (by rw [hU₂']; exact hcap)).mono
    fun c₂ σ₃ ⟨hc₂, hu₃, hh₃, hrows₃, hcol₃, horig₃, K₃, hL₃, l101, l102, l114, l115, hD₃⟩ => ?_
  have v₃ : ∀ x, x ≠ v + 1000 → x ≠ v + 1001 → (x < v + 1200 ∨ v + 1400 ≤ x) →
      σ₃.var x = σ.var x := fun x h₁ h₂ h₃ => by
    rw [K₃.var x (by simp only [win]; omega),
      v₂ x (by omega) (by omega) (by omega) (by omega) (by omega)]
  have e9 : σ₃.arr (d + 9) = σ₂.arr (d + 9) := K₃.arr _ (by omega)
  -- `off` and `pos`
  wp_simp [v₃ (v + 6) (by omega) (by omega) (by omega), v₃ (v + 204) (by omega) (by omega)
    (by omega), hN.nn, h204]
  simp only [Nat.mul_one]
  set W : ℕ → Prop := fun x => x = v + 200 ∨ x = v + 202 ∨ x = v + 1000 ∨ x = v + 1001 ∨
    win v 1200 1400 x with hW
  set Bw : ℕ → Prop := fun B => B = d + 9 ∨ B = d + 101 ∨ B = d + 102 ∨ B = d + 114 ∨
    B = d + 115 ∨ d + 300 ≤ B ∧ B < d + 400 with hBw
  have KK₃ : Keeps W Bw σ σ₃ :=
    ((((Keeps.refl σ).setVar (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))) _).setVar
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))) _).trans
      (K₂.mono (fun x h => Or.inr (Or.inr (Or.inr (Or.inr (by simp only [win]; omega)))))
        fun B h => Or.inl h)).trans
      (K₃.mono (fun x h => by
          rcases h with h | h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
        fun B h => Or.inr h)
  refine ⟨by omega, by omega, hu₃, hh₃, hrows₃.of_eq rfl rfl, hcol₃.of_eq rfl, horig₃,
    fun k hk => ?_, trivial,
    BlockRun.Fr.of_keeps ((KK₃.setVar (Or.inr (Or.inl rfl)) _).setVar (Or.inl rfl) _)
      (by simp [hL₃, hL₂']) fun A hA => ?_⟩
  · rw [e9]
    have := hπ₂ k (by simpa [hNdef] using hk)
    simpa [hNdef] using this
  · simp only [HState.setVar_arr]
    simp only [hBw] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | ⟨hA₁, hA₂⟩
    · rw [e9, h9₂, h9]
    · rw [l101, h101]
    · rw [l102, h102]
    · rw [l114, h114]
    · rw [l115, h115]
    · have := hdead (A - (d + 300)) (by omega)
      rw [show d + 300 + (A - (d + 300)) = A by omega] at this
      rw [hD₃ A hA₁ hA₂, this.2]

end GraphLinear.PhasesMachine
