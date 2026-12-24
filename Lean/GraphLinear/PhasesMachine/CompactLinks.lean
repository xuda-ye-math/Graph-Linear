import GraphLinear.PhasesMachine.CompactSucc
import GraphLinear.PhasesMachine.Links

/-!
# The links of the compact instance

An empty phase (`u_i = 0`) has an empty successor (`u_{i+1} = 0`), and every part of the compact
instance in the block is the same for both: the order `0`, no ones, the empty rows and colours
and the empty active set (`pinst_succ_of_empty`). With the links of `CompactSucc` this gives
`CompactLinks` (`compactLinks`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured BlocksMachine Phases
open scoped Classical

variable {n : ℕ}

namespace CompactLinksProof

theorem rowsAt_of_zero {u u' : ℕ} (hu : u = 0) (hu' : u' = 0) {M : Mat u} {M' : Mat u'}
    {OFF ADJ : ℕ} {σ : HState} (h : RowsAt M OFF ADJ σ) : RowsAt M' OFF ADJ σ := by
  subst hu hu'
  have e : M' = M := funext fun a => a.elim0
  rw [e]
  exact h

theorem colAt_of_zero {u u' : ℕ} (hu : u = 0) (hu' : u' = 0) {c : Fin u → ℕ} {c' : Fin u' → ℕ}
    {C : ℕ} {σ : HState} (h : ColAt c C σ) : ColAt c' C σ := by
  subst hu hu'
  have e : c' = c := funext fun a => a.elim0
  rw [e]
  exact h

end CompactLinksProof

open CompactLinksProof

/-- An empty phase has an empty successor. -/
theorem actAt_succ_of_uC_eq_zero {A : Mat n} {s₀ : State n} {i : ℕ} (h0 : uC A s₀ i = 0) :
    actAt A s₀ (i + 1) = ∅ := by
  rw [uC_eq, card_eq_zero] at h0
  exact subset_empty.1 (h0 ▸ actAt_succ_subset A s₀ i)

theorem uC_succ_of_eq_zero {A : Mat n} {s₀ : State n} {i : ℕ} (h0 : uC A s₀ i = 0) :
    uC A s₀ (i + 1) = 0 := by
  rw [uC_eq, actAt_succ_of_uC_eq_zero h0, card_empty]

/-- **Link**: an empty phase leaves the compact instance in the block as it is. -/
theorem pinst_succ_of_empty {v d i : ℕ} {X : Graph n} {I : Residual.Input n} {σ : HState}
    (h0 : uC (matOf X I) (stateOf X I) i = 0) (h : PInst v d X I i σ) :
    PInst v d X I (i + 1) σ := by
  have h1 := uC_succ_of_eq_zero h0
  have e0 : actAt (matOf X I) (stateOf X I) i = ∅ := by
    rw [uC_eq, card_eq_zero] at h0
    exact h0
  refine ⟨by rw [h.vu, h0, h1], ?_, rowsAt_of_zero h0 h1 h.rows, colAt_of_zero h0 h1 h.col, ?_⟩
  · rw [h.vh, onesOn_matC, onesOn_matC, e0, actAt_succ_of_uC_eq_zero h0]
  · have e : origL (matOf X I) (stateOf X I) (i + 1) = [] :=
      List.eq_nil_of_length_eq_zero (by rw [origL, List.length_ofFn, h1])
    rw [e]
    exact List.nil_prefix

/-- **The links of the compact instance.** -/
theorem compactLinks : CompactLinks :=
  ⟨map_remC, hist_cutC, card_survC, matC_succ, colC_succ, origL_succ, pinst_succ_of_empty⟩

end GraphLinear.PhasesMachine
