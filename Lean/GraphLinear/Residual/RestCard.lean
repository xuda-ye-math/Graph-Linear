import GraphLinear.Residual.Basic

/-!
# The order of the remaining graph

The remaining vertices of a residual input are the vertices that are not named; with distinct
names there are `n - |names|` of them (`card_rest_eq`).
-/

namespace GraphLinear.Residual

open Finset

variable {n : ℕ}

/-- The remaining vertices are the complement of the names. -/
theorem rest_eq_sdiff (I : Input n) : rest I = univ \ I.names.toFinset := by
  ext x
  simp [rest]

/-- With distinct names, the number of remaining vertices is `n` minus the number of names. -/
theorem card_rest_eq (I : Input n) (h : I.names.Nodup) : #(rest I) = n - I.names.length := by
  rw [rest_eq_sdiff, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    List.toFinset_card_of_nodup h]

end GraphLinear.Residual
