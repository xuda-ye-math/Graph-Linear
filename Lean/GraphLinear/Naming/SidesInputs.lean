import GraphLinear.Naming.Work

/-!
# The residual input of a successful naming

anchors def::sides: when `Name(G)` returns the residual input `I`, its names are distinct and
its colours (the sides) are below `n`, which is what the residual completion reads
(`compStage_inputs`); a successful naming needs `n ≥ Nmin` (`nmin_le_of_sides`). The compared
data are present exactly when the naming succeeds (`sidesData_isSome`).
-/

namespace GraphLinear.Naming

open Finset
open scoped Classical

variable {n : ℕ}

/-- A successful naming needs `n ≥ Nmin`. -/
theorem nmin_le_of_sides {X : Graph n} {I : Residual.Input n} (h : sides X = some I) :
    Nmin ≤ n := by
  by_contra hc
  rw [sides_eq_none_of_lt X (by omega)] at h
  exact absurd h (by simp)

/-- The threshold `Nmin` is at least `2`. -/
theorem two_le_nmin : 2 ≤ Nmin := by
  rw [Nmin]
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (16 * (r₀ + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A successful naming needs at least two vertices. -/
theorem two_le_of_sides {X : Graph n} {I : Residual.Input n} (h : sides X = some I) : 2 ≤ n :=
  two_le_nmin.trans (nmin_le_of_sides h)

/-- The residual input of a successful naming has distinct names and colours below `n`. -/
theorem compStage_inputs {X : Graph n} {I : Residual.Input n} (h : sides X = some I) :
    I.names.Nodup ∧ Residual.ColoursIn I := by
  refine ⟨sides_names_nodup h, fun x _ => ?_⟩
  have hn := two_le_of_sides h
  rw [sides_col h]
  have : sideOf X x < 2 := Nat.mod_lt _ (by norm_num)
  omega

/-- The compared data are present exactly when the naming succeeds. -/
theorem sidesData_isSome (X : Graph n) : (sidesData X).isSome = (sides X).isSome := by
  simp [sidesData]

end GraphLinear.Naming
