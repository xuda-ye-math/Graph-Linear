import GraphLinear.PhasesMachine.PrepRows
import GraphLinear.Dense.CompColours

/-!
# The data of the preparation in the terms of the compact instance

The values of the remaining vertices `K = (restList I).map Fin.val` are the active set of the
compact instance in increasing order (`ofFn_orderEmb_val`), their colours from the global
colours are the compact colours `colJ` (`ofFn_colJ`), and the family of the renumbered
remaining neighbours has the offsets and the number of entries of the rows of the compact
graph `matJ` (`offs_restFam`, `length_flatten_restFam`); its entries are points of the compact
instance (`lt_of_mem_restFam`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks BlocksMachine Input Structured Routines Dense.Comp
open scoped Classical

variable {n : ℕ}

namespace PrepRows

theorem length_restVals (I : Residual.Input n) :
    ((restList I).map Fin.val).length = #(Residual.rest I) := by
  rw [List.length_map, length_restList]

/-- The active set of the compact instance, in increasing order, is the list of the values of
the remaining vertices. -/
theorem ofFn_orderEmb_val (I : Residual.Input n) :
    List.ofFn (fun a : Fin #(Residual.rest I) => ((Residual.rest I).orderEmbOfFin rfl a).val) =
      (restList I).map Fin.val := by
  rw [restList_eq_ofFn, List.map_ofFn]
  rfl

theorem getElem_restVals (I : Residual.Input n) (b : Fin #(Residual.rest I)) :
    ((restList I).map Fin.val)[b.val]'(by rw [length_restVals]; exact b.2) =
      ((Residual.rest I).orderEmbOfFin rfl b).val := by
  simp only [← ofFn_orderEmb_val, List.getElem_ofFn]

/-- The compact colours from the colours read off a table of the global colours. -/
theorem ofFn_colJ (X : Graph n) (I : Residual.Input n) {f : ℕ → ℕ}
    (hf : ∀ x ∈ Residual.rest I, f x.val = Residual.sigRank X I x) :
    List.ofFn (colJ (Residual.rest I) (Residual.sigRank X I)) =
      ((restList I).map Fin.val).map f := by
  rw [← ofFn_orderEmb_val, List.map_ofFn]
  refine congrArg List.ofFn (funext fun a => ?_)
  simp only [Function.comp_apply, colJ, compressCol]
  exact (hf _ ((Residual.rest I).orderEmbOfFin_mem rfl a)).symm

variable {X : Graph n} {I : Residual.Input n} {es : List (Fin n × Fin n)}

/-- The family of the renumbered remaining neighbours has the offsets of the rows of the
compact graph. -/
theorem offs_restFam (hes : IsEdgeList X es) {mk pos : ℕ → ℕ}
    (hmk : ∀ z, z < n → (mk z = 0 ↔ markFn I z ≠ 0))
    (hpos : ∀ b : Fin #(Residual.rest I), pos ((Residual.rest I).orderEmbOfFin rfl b).val = b.val)
    (i : ℕ) :
    offs (rawFam (Dense.rowsN es) mk pos ((restList I).map Fin.val)) i =
      offs (rowsOf (matJ (Residual.restGraph X I) (Residual.rest I))) i := by
  rw [← map_msetSort_restFam hes hmk hpos, offs_map_msetSort]

/-- The family of the renumbered remaining neighbours has the ones of the compact graph. -/
theorem length_flatten_restFam (hes : IsEdgeList X es) {mk pos : ℕ → ℕ}
    (hmk : ∀ z, z < n → (mk z = 0 ↔ markFn I z ≠ 0))
    (hpos : ∀ b : Fin #(Residual.rest I), pos ((Residual.rest I).orderEmbOfFin rfl b).val = b.val) :
    (rawFam (Dense.rowsN es) mk pos ((restList I).map Fin.val)).flatten.length =
      onesOn (matJ (Residual.restGraph X I) (Residual.rest I)) univ := by
  rw [← length_flatten_map_msetSort, map_msetSort_restFam hes hmk hpos, length_flatten_rowsOf]

/-- The entries of the family are points of the compact instance. -/
theorem lt_of_mem_restFam (hes : IsEdgeList X es) {mk pos : ℕ → ℕ}
    (hmk : ∀ z, z < n → (mk z = 0 ↔ markFn I z ≠ 0))
    (hpos : ∀ b : Fin #(Residual.rest I), pos ((Residual.rest I).orderEmbOfFin rfl b).val = b.val) :
    ∀ l ∈ rawFam (Dense.rowsN es) mk pos ((restList I).map Fin.val), ∀ x ∈ l,
      x < ((restList I).map Fin.val).length := by
  intro l hl x hx
  have h₁ : Lists.msetSort l ∈ rowsOf (matJ (Residual.restGraph X I) (Residual.rest I)) := by
    rw [← map_msetSort_restFam hes hmk hpos]
    exact List.mem_map_of_mem hl
  rw [length_restVals]
  exact lt_of_mem_rowsOf _ h₁ x ((Lists.msetSort_perm l).mem_iff.2 hx)

end PrepRows

end GraphLinear.PhasesMachine
