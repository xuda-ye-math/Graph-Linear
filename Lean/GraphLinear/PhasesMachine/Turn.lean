import GraphLinear.PhasesMachine.Glue

/-!
# The cost of a turn and the end of a turn

`turnCost` is the bound of one turn of the phase loop (components lem::order: the work
`30000 t (u + h)` only after passed tests, the local calls only after a passed histogram
test); `work_arith` is the arithmetic of a non-empty turn. `PreEnd` and `TurnPost` are the
states before and after the end of a turn, and `turnEnd_post` the end of a turn.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Phases Scales Input Pilot
open scoped Classical

variable {n : ℕ}

/-- **The bound of one turn** (`components lem::order`, the cost on either input subject to the
tests): a constant for the log and the end of the turn; the work `30000 t (u + h)` of the phase
only if the tests before it passed (`Phases.PassAct`); the local calls only if the histogram test
passed (`Phases.PassHist`), with `Dense.compCost Fl` per removed component. -/
noncomputable def turnCost (Fl : ℕ → ℕ) (DG : RunData) (A : Mat n) (s₀ : State n) (i : ℕ) : ℕ :=
  60 + (if PassAct DG A s₀ i then 30000 * phaseWork A s₀ i else 0) +
    (if PassHist DG A s₀ i then phaseCalls (Dense.compCost Fl) A s₀ i else 0)

/-- The arithmetic of a non-empty turn: `Cut`, the components, the histogram, the records and
the constants of the turn. -/
theorem work_arith {t u h hE : ℕ} (ht : 1 ≤ t) (hu : 1 ≤ u) (hhE : hE ≤ 2 * h) :
    (3200 * t + 2200) * (u + h + 1) + 150 * (u + hE + 1) + 100 * (u + 1) +
      4000 * (u + h + 1) + 40 ≤ 30000 * (t * (u + h)) := by
  have h1 : u + h + 1 ≤ 2 * (u + h) := by omega
  have h2 : t * (u + h + 1) ≤ 2 * (t * (u + h)) := by nlinarith
  have h3 : u + h ≤ t * (u + h) := Nat.le_mul_of_pos_left _ ht
  nlinarith

/-- The state before the end of a turn: the context, the frame of the turn so far, the
counters of phase `i`, and either the state before phase `i + 1` or a failed test (`ok = 0`)
with different turn words. -/
def PreEnd (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop)
    (w M t v d vref dref n m : ℕ) (X : Graph n) (I : Residual.Input n) (DX DG : RunData)
    (i : ℕ) (σ₀ σ : HState) : Prop :=
  PCtx w M t v d vref dref n m DG σ ∧ Fr (BV v) (BA d) σ₀ σ ∧
    σ.var (v + 201) = i ∧ σ.var (v + 1002) = 2 ^ i ∧
    (PSt lc v d X I DX DG (i + 1) σ ∨ (σ.var (v + 5) = 0 ∧ turnWords DX i ≠ turnWords DG i))

/-- The state after a turn: the context, the frame of the turn, and either the state before
phase `i + 1` with the loop flag `[i + 1 < b n]`, or a failed test with the loop flag `0`. -/
def TurnPost (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop)
    (w M t v d vref dref n m : ℕ) (X : Graph n) (I : Residual.Input n) (DX DG : RunData)
    (i : ℕ) (σ₀ τ : HState) : Prop :=
  PCtx w M t v d vref dref n m DG τ ∧ Fr (BV v) (BA d) σ₀ τ ∧
    ((PAt lc v d X I DX DG (i + 1) τ ∧ τ.var (v + 203) = if i + 1 < b n then 1 else 0) ∨
      (τ.var (v + 5) = 0 ∧ τ.var (v + 203) = 0 ∧ turnWords DX i ≠ turnWords DG i))

/-- **The end of a turn** (from `turnEnd_wp`). -/
theorem turnEnd_post {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    {w M t v d vref dref n m : ℕ} {X : Graph n} {I : Residual.Input n} {DX DG : RunData}
    {i : ℕ} {σ₀ σ : HState} (hsep : t + 5 ≤ v ∨ v + 6000 ≤ t) (hi : i < b n)
    (h : PreEnd lc w M t v d vref dref n m X I DX DG i σ₀ σ) :
    WP w (turnEnd v) (fun c τ => c ≤ 4 ∧
      TurnPost lc w M t v d vref dref n m X I DX DG i σ₀ τ) σ := by
  obtain ⟨hctx, hfr, hiv, htv, hst⟩ := h
  have hW := hctx.words
  have h2 := two_pow_lt_of_lt_b hi
  have hb := b_le_succ n
  have hw1 : 2 * 2 ^ i < 2 ^ w := by
    have := hW.2.1
    nlinarith
  have hw2 : i + 1 < 2 ^ w := by
    have := hW.2.1
    nlinarith
  have hok : σ.var (v + 5) ≤ 1 := by
    rcases hst with h | h
    · rw [h.ok]
    · rw [h.1]; omega
  refine (turnEnd_wp hiv htv hctx.one rfl hok hw1 hw2).mono
    fun c τ ⟨hc, ht, hi', hfl, hf⟩ => ⟨hc, ?_, ?_, ?_⟩
  · exact hctx.of_fr hf ⟨by omega, by omega, by omega, by omega⟩ fun _ h => h.elim
  · exact hfr.trans (hf.mono (fun x hx => by unfold BV; omega) fun _ h => h.elim)
  · have hv : σ.var v = b n := hctx.bn
    rcases hst with hs | ⟨h0, hd⟩
    · left
      refine ⟨⟨hs.of_fr hf ⟨by omega, by omega, by omega, by omega, by omega⟩
        ⟨id, id, id, id, id, id⟩, hi', by rw [ht, pow_succ]; ring⟩, ?_⟩
      rw [hfl, hs.ok, hv]
      simp
    · right
      refine ⟨(hf.var _ (by omega)).trans h0, by rw [hfl, h0]; simp, hd⟩


theorem CompsAt.of_fr {u v d : ℕ} {E : Mat u} {σ τ : HState} {W B : ℕ → Prop}
    (h : CompsAt v d E σ) (hf : Fr W B σ τ) (hW : ¬ W (v + 214))
    (hB : ¬ B (d + 108) ∧ ¬ B (d + 109) ∧ ¬ B (d + 110)) : CompsAt v d E τ := by
  obtain ⟨Ts, h1, h2, h3, h4, h5⟩ := h
  exact ⟨Ts, h1, (hf.var _ hW).trans h2, by rw [hf.arr _ hB.2.2]; exact h3,
    by rw [hf.arr _ hB.2.1]; exact h4, by rw [hf.arr _ hB.1]; exact h5⟩

end GraphLinear.PhasesMachine
