import GraphLinear.PhasesMachine.Code
import GraphLinear.PhasesMachine.LocalSteps

/-!
# The placement of the removed vertices

`place v d` writes `OUT[ORIG[RL[b]]] := off + PI[b]` for `b < r` (`r` in `v + 208`, `off` in
`v + 202`, `RL = d + 111`, `ORIG = d + 101`, `PI = d + 509`, `OUT = d + 9`). `place_wp`: when the
positions `ORIG[RL[b]]` are distinct cells of the labelling and the written values are words,
the labelling holds `off + PI[b]` at the position of every `b < r` and is unchanged elsewhere,
in at most `9 r + 4` operations.
-/

namespace GraphLinear.PhasesMachine.LocalPlace

open Structured Routines BlocksMachine

variable {w : ℕ}

/-- **The placement.** -/
theorem place_wp {v d r off : ℕ} {rl pi pos : ℕ → ℕ} {σ : HState}
    (hr : σ.var (v + 208) = r) (h1 : σ.var (v + 204) = 1) (hoff : σ.var (v + 202) = off)
    (hrl : ∀ b < r, (σ.arr (d + 111))[b]? = some (rl b))
    (hpi : ∀ b < r, (σ.arr (d + 509))[b]? = some (pi b))
    (horig : ∀ b < r, (σ.arr (d + 101))[rl b]? = some (pos b))
    (hpos : ∀ b < r, pos b < (σ.arr (d + 9)).length)
    (hinj : ∀ b b', b < r → b' < r → pos b = pos b' → b = b')
    (hval : ∀ b < r, off + pi b < 2 ^ w) (hw : r + 1 < 2 ^ w) :
    WP w (place v d) (fun c τ => c ≤ 9 * r + 4 ∧
      (∀ b < r, (τ.arr (d + 9))[pos b]? = some (off + pi b)) ∧
      (∀ x, (∀ b < r, x ≠ pos b) → (τ.arr (d + 9))[x]? = (σ.arr (d + 9))[x]?) ∧
      Fr (win v 1210 1216) (· = d + 9) σ τ) σ := by
  have hW : ∀ i, 1210 ≤ i → i < 1216 → win v 1210 1216 (v + i) := fun i h1 h2 => by
    simp only [win]; omega
  unfold place
  refine forLoop_wp_const r (fun k ρ =>
      (∀ b < k, (ρ.arr (d + 9))[pos b]? = some (off + pi b)) ∧
      (∀ x, (∀ b < k, x ≠ pos b) → (ρ.arr (d + 9))[x]? = (σ.arr (d + 9))[x]?) ∧
      Fr (win v 1210 1216) (· = d + 9) σ ρ) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) hr h1 hw
    ?_ ?_ ⟨fun b hb => absurd hb (Nat.not_lt_zero _), fun x _ => rfl, Fr.refl σ⟩ ?_ ?_
  · rintro k ρ y ⟨h0, h1, h2⟩
    exact ⟨h0, h1, h2.trans (Fr.setVar _ (hW 1210 le_rfl (by omega)) _)⟩
  · rintro k ρ y ⟨h0, h1, h2⟩
    exact ⟨h0, h1, h2.trans (Fr.setVar _ (hW 1211 (by omega) (by omega)) _)⟩
  · rintro k ρ hk ⟨hP, hK, hf⟩ hi - -
    have a111 : ρ.arr (d + 111) = σ.arr (d + 111) := hf.arr _ (by omega)
    have a101 : ρ.arr (d + 101) = σ.arr (d + 101) := hf.arr _ (by omega)
    have a509 : ρ.arr (d + 509) = σ.arr (d + 509) := hf.arr _ (by omega)
    have v202 : ρ.var (v + 202) = off := (hf.var _ (by simp only [win]; omega)).trans hoff
    have l9 : (ρ.arr (d + 9)).length = (σ.arr (d + 9)).length := hf.len _
    have e1 := hrl k hk
    have e2 := horig k hk
    have e3 := hpi k hk
    have lt1 : k < (σ.arr (d + 111)).length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at e1; exact absurd e1 (by simp)
    have lt2 : rl k < (σ.arr (d + 101)).length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at e2; exact absurd e2 (by simp)
    have lt3 : k < (σ.arr (d + 509)).length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at e3; exact absurd e3 (by simp)
    rw [wp_seq, wp_load]
    refine ⟨by rw [hi, a111]; exact lt1, ?_⟩
    rw [wp_seq, wp_load]
    simp only [HState.setVar_var, HState.setVar_arr, Function.update_self, hi, a111, e1,
      Option.getD_some, a101]
    refine ⟨lt2, ?_⟩
    rw [wp_seq, wp_load]
    simp only [HState.setVar_var, HState.setVar_arr, e2,
      Option.getD_some, Function.update_of_ne (show v + 1210 ≠ v + 1213 by omega),
      Function.update_of_ne (show v + 1210 ≠ v + 1212 by omega), hi, a509]
    refine ⟨lt3, ?_⟩
    rw [wp_seq, wp_alu]
    simp only [HState.setVar_var, Function.update_self, e3,
      Option.getD_some, Function.update_of_ne (show v + 202 ≠ v + 1214 by omega),
      Function.update_of_ne (show v + 202 ≠ v + 1213 by omega),
      Function.update_of_ne (show v + 202 ≠ v + 1212 by omega), v202, Machine.AluOp.eval]
    refine ⟨hval k hk, ?_⟩
    rw [wp_store]
    simp only [HState.setVar_var, HState.setVar_arr, Function.update_self,
      Function.update_of_ne (show v + 1213 ≠ v + 1215 by omega),
      Function.update_of_ne (show v + 1213 ≠ v + 1214 by omega)]
    refine ⟨by rw [l9]; exact hpos k hk, by omega, ?_, ?_, ?_⟩
    · intro b hb
      simp only [HState.setArr_arr, ite_true]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
      · rw [List.getElem?_set_ne fun e => by
          have := hinj k b hk (by omega) e; omega]
        exact hP b hb
      · rw [List.getElem?_set_self (by rw [l9]; exact hpos b hk)]
    · intro x hx
      simp only [HState.setArr_arr, ite_true]
      rw [List.getElem?_set_ne fun e => hx k (Nat.lt_succ_self k) e.symm]
      exact hK x fun b hb => hx b (by omega)
    · refine BlocksMachine.Code.fr_set (W := win v 1210 1216) (B := (· = d + 9)) (A := d + 9)
        ?_ rfl _ _
      refine hf.trans ((((Fr.setVar _ (hW 1212 (by omega) (by omega)) _).trans
        (Fr.setVar _ (hW 1213 (by omega) (by omega)) _)).trans
        (Fr.setVar _ (hW 1214 (by omega) (by omega)) _)).trans
        (Fr.setVar _ (hW 1215 (by omega) (by omega)) _))
  · rintro c ρ hc ⟨hP, hK, hf⟩ - - - -
    exact ⟨by omega, hP, hK, hf⟩

end GraphLinear.PhasesMachine.LocalPlace
