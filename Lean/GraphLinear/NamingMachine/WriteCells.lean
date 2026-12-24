import GraphLinear.NamingMachine.WriteCellsLoops
import GraphLinear.NamingMachine.ContractsSend

/-!
# The new cells on the word RAM

Algorithm batches, `Send(S)`, the last step (`writeCellsImpl`): from the sort `OUT₂` of the
receivers by the rank of their word, the receivers in the order of the ranks are written into
`QV`, the offsets of the nonempty classes into `QO` and their number into `v + 25`; then `seen`
is cleared on the receivers (`writeCellsImpl_spec`). At most `20 nr + 13` operations.
-/

namespace GraphLinear.NamingMachine

open Structured Structured.Incidence Routines

/-- **The new cells**: `QV[k] := RV[OUT₂[k]]`; `QO[0] := 0` and the offsets of the nonempty
blocks of the sort, their number in `v + 25`; `seen[RV[k]] := 0` (`k < nr`, `nr` in
`v + 41`). -/
def writeCellsImpl (t v d : ℕ) : Stmt :=
  .seq (forLoop (v + 46) (v + 41) (v + 47) (t + 4) (wcQV v d)) <|
  .seq (.const (v + 54) 0) <| .seq (.const (v + 25) 0) <| .seq (.const (v + 51) 0) <|
  .seq (.store (d + 26) (v + 54) (v + 54)) <|
  .seq (forLoop (v + 49) (v + 41) (v + 50) (t + 4) (wcQO t v d)) <|
    forLoop (v + 55) (v + 41) (v + 56) (t + 4) (wcClear v d)

namespace WriteCells

open PassBasics WriteCellsLists

theorem core {w t v d n nr : ℕ} {RV RES : List ℕ} {σ : HState}
    (h41 : σ.var (v + 41) = nr) (h1 : σ.var (t + 4) = 1) (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hw : nr + 2 < 2 ^ w) (hkey : ∀ k < nr, RES.getD k 0 < nr) (hRVl : RV.length = nr)
    (hRVn : ∀ y ∈ RV, y < n) (hnd : RV.Nodup) (hRV : (σ.arr (d + 32)).take nr = RV)
    (hOut : σ.arr (d + 41) = sortIdx (fun k => RES.getD k 0) nr nr)
    (hC : σ.arr (d + 40) =
      tab nr (fun c => off (keyed (fun k => RES.getD k 0) (List.range nr)) (c + 1)))
    (h25 : nr ≤ (σ.arr (d + 25)).length) (h26 : nr + 1 ≤ (σ.arr (d + 26)).length)
    (h24l : (σ.arr (d + 24)).length = n)
    (h24 : ∀ y < n, y ∉ RV → (σ.arr (d + 24))[y]? = some 0) :
    WP w (writeCellsImpl t v d) (fun c τ => c ≤ 30 * nr + 20 ∧
      τ.var (v + 25) = ((cls RV RES nr).filter (· ≠ [])).length ∧
      (τ.arr (d + 25)).take nr = ((cls RV RES nr).filter (· ≠ [])).flatten ∧
      (τ.arr (d + 26)).take (((cls RV RES nr).filter (· ≠ [])).length + 1) =
        tab (((cls RV RES nr).filter (· ≠ [])).length + 1)
          (offs ((cls RV RES nr).filter (· ≠ []))) ∧
      τ.arr (d + 24) = List.replicate n 0) σ := by
  rw [writeCellsImpl, wp_seq]
  refine (qv_loop ht hw hkey hRVl h41 h1 hOut hRV h25).mono
    fun c₁ ρ₁ ⟨hc₁, ha₁, hl₁, ht₁, hv₁⟩ => ?_
  have hl26 : 0 < (ρ₁.arr (d + 26)).length := by rw [ha₁ (d + 26) (by omega)]; omega
  have e41 : ρ₁.var (v + 41) = nr := (hv₁ (v + 41) (by omega)).trans h41
  have e1 : ρ₁.var (t + 4) = 1 := (hv₁ (t + 4) (by omega)).trans h1
  have e40 := ha₁ (d + 40) (by omega)
  have e26 := ha₁ (d + 26) (by omega)
  have e32 := ha₁ (d + 32) (by omega)
  have e24 := ha₁ (d + 24) (by omega)
  wp_simp [hl26]
  refine (qo_loop ht hw hkey hRVl hnd (by simp [e41])
    (by simp [show t ≠ v + 21 by omega, show t ≠ v + 47 by omega, show t ≠ v + 50 by omega, e1])
    (by simp [e40, hC]) (by simp) (by simp) (by simp) ?_
    (by simp [e26]; omega)).mono fun c₂ ρ₂ ⟨hc₂, ha₂, hl₂, h25₂, ht₂, h54₂, hv₂⟩ =>
      ?_
  · simp only [HState.setArr_arr, ↓reduceIte]
    rw [take_set_self hl26, List.take_zero, List.nil_append]
  refine (clear_loop ht hw hRVl hRVn ?_ ?_ h54₂ ?_ ?_ ?_).mono
    fun c₃ ρ₃ ⟨hc₃, ha₃, hz₃, hv₃⟩ => ⟨by omega, ?_, ?_, ?_, hz₃⟩
  · rw [hv₂ (v + 41) (by omega) (by omega)]
    simp [e41]
  · rw [hv₂ (t + 4) (by omega) (by omega)]
    simp [show t ≠ v + 21 by omega, show t ≠ v + 47 by omega, show t ≠ v + 50 by omega, e1]
  · rw [ha₂ (d + 32) (by omega)]
    simp [e32, hRV]
  · rw [ha₂ (d + 24) (by omega)]
    simp [e24, h24l]
  · rw [ha₂ (d + 24) (by omega)]
    simpa [e24] using h24
  · rw [hv₃ (v + 25) (by omega)]
    exact h25₂
  · rw [ha₃ (d + 25) (by omega), ha₂ (d + 25) (by omega)]
    simp only [HState.setArr_arr, show d + 25 ≠ d + 26 by omega, ↓reduceIte,
      HState.setVar_arr]
    rw [ht₁, List.flatten_filter_ne_nil, flatten_cls hRVl hnd]
  · rw [ha₃ (d + 26) (by omega)]
    exact ht₂

end WriteCells

open PassBasics in
/-- **The new cells** meet their contract. -/
theorem writeCellsImpl_spec : WriteCellsSpec writeCellsImpl := by
  intro w t v d n nr RV RES σ h41 h1 ht hw hkey hRESl hRVl hRVn hnd h38 hRV hOut hC h25 h26
    h24l h24
  refine (wp_frm (WriteCells.core h41 h1 ht hw hkey hRVl hRVn hnd hRV hOut hC h25 h26 h24l h24)
    (by simp [writeCellsImpl, wcQV, wcQO, wcClear, forLoop, NoScope])
    (fun A => by simp [writeCellsImpl, wcQV, wcQO, wcClear, forLoop, Stmt.Pushes])
    (fun x hx => ?_) (fun B hB => ?_)
    (by simp [writeCellsImpl, wcQV, wcQO, wcClear, forLoop, Stmt.Reads])
    (by simp [writeCellsImpl, wcQV, wcQO, wcClear, forLoop, Stmt.Prints])
    (by simp [writeCellsImpl, wcQV, wcQO, wcClear, forLoop, Stmt.Moves])).mono
    fun c τ ⟨⟨hc, h25', hqv, hqo, hz⟩, hf⟩ => ⟨hc, ⟨_, rfl, h25', hqv, hqo⟩, hz, hf⟩
  · simp only [writeCellsImpl, wcQV, wcQO, wcClear, forLoop, Stmt.Assigns, false_or,
      or_assoc] at hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h <;> omega
  · simp only [writeCellsImpl, wcQV, wcQO, wcClear, forLoop, Stmt.Writes] at hB
    simp only [or_false, false_or] at hB
    omega

end GraphLinear.NamingMachine
