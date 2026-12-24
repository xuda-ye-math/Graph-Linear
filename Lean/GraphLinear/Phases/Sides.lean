import GraphLinear.Phases.Data
import GraphLinear.Naming.SidesFacts
import GraphLinear.Naming.Work

/-!
# The second procedure with the naming by sides

components thm::independent: "try that naming procedure. If it declines, canonize the entire
input exactly. Otherwise order first the named points `K` in their name order and then `J` by
phases." The naming of anchors def::sides (`Naming.sides`) is a naming rule (`sidesRule`): it is
equivariant and its names are distinct. For this rule the admissible outputs are canonical and
exist, the decline flag is invariant, the counted cost is invariant, monotone in the constant of
the bound of the local calls, covers the call on the whole graph on a decline and is at most
`f (a + 4) j n` on every graph, and the sizes of `J` in the compared data are the data of the
naming (`Naming.sidesData`).
-/

namespace GraphLinear.Phases

open Finset Scales
open scoped Classical

/-- **The naming of anchors def::sides as the naming rule of the second procedure.** -/
noncomputable def sidesRule : NamingRule :=
  ⟨Naming.sides, Naming.sides_smul, fun _ _ h => Naming.sides_names_nodup h⟩

variable {n : ℕ}

/-- The naming rule `sidesRule` declines exactly when `Naming.sides` declines. -/
theorem fails_sidesRule_iff {G : Graph n} : Fails sidesRule G ↔ Naming.sides G = none :=
  Iff.rfl

/-- **components thm::independent, canonicity**: all admissible outputs of the second procedure
on isomorphic graphs give the same labelled graph. -/
theorem sides_canonical (C : Relations.GraphCanonizer) (n : ℕ) :
    IsCanonicalRel (IndepOutput sidesRule C (n := n)) :=
  indepOutput_isCanonicalRel sidesRule C

/-- An admissible output of the second procedure exists on every graph. -/
theorem sides_exists_output (C : Relations.GraphCanonizer) {n : ℕ} (G : Graph n) :
    ∃ τ, IndepOutput sidesRule C G τ :=
  exists_indepOutput sidesRule C G

/-- The decline of the naming is an isomorphism invariant. -/
theorem sides_fails_iso {n : ℕ} {G G' : Graph n} (φ : G ≃g G') :
    Fails sidesRule G' ↔ Fails sidesRule G :=
  fails_iso sidesRule φ

/-- On a decline the canonization of the whole graph is an admissible output. -/
theorem sides_output_of_fails (C : Relations.GraphCanonizer) {n : ℕ} (G : Graph n)
    (h : Fails sidesRule G) : IndepOutput sidesRule C G (C.canon n G) :=
  indepOutput_of_fails sidesRule C h

/-- The counted cost of the second procedure is an isomorphism invariant. -/
theorem sides_count_iso (a j : ℕ) {n : ℕ} {G G' : Graph n} (φ : G ≃g G') :
    indepCount a j sidesRule G' = indepCount a j sidesRule G :=
  indepCount_iso a j sidesRule φ

/-- On a decline the counted cost covers the naming attempt and the call on the whole graph. -/
theorem sides_le_count_of_fails (a j : ℕ) {n : ℕ} (G : Graph n) (h : Fails sidesRule G) :
    n + Input.edgeCount G + f a j n ≤ indepCount a j sidesRule G :=
  le_indepCount_of_fails a j sidesRule h

/-- The counted cost is monotone in the constant of the bound of the local calls. -/
theorem sides_count_mono {a a' : ℕ} (j : ℕ) (h : a ≤ a') {n : ℕ} (G : Graph n) :
    indepCount a j sidesRule G ≤ indepCount a' j sidesRule G :=
  indepCount_mono j h sidesRule G

/-- **components thm::independent, the worst case**: on every graph the counted cost of the
second procedure is at most `f (a + 4) j n`. -/
theorem sides_count_le_f (a : ℕ) {j : ℕ} (hj : 1 ≤ j) {n : ℕ} (G : Graph n) :
    indepCount a j sidesRule G ≤ f (a + 4) j n :=
  indepCount_le_f a hj sidesRule G

/-- On a successful naming the counted cost is `n + m` and the counted cost of the phases on
`J = Residual.restGraph G I` with the vertex set `Residual.rest I` and the initial colours
`Residual.sigRank G I` (`matOf G I` and `stateOf G I` are `startMat` and `start` of these by
definition). -/
theorem sides_count_of_sides (a j : ℕ) {G : Graph n} {I : Residual.Input n}
    (h : Naming.sides G = some I) :
    indepCount a j sidesRule G =
      n + Input.edgeCount G + phaseCount (f a j) (matOf G I) (stateOf G I) :=
  indepCount_of_sides a j sidesRule h

/-- The sizes of `J` in the compared data are the data of the naming. -/
theorem map_size_dataOf_sidesRule (G : Graph n) :
    (dataOf sidesRule G).map RunData.size = Naming.sidesData G :=
  map_size_dataOf sidesRule G

end GraphLinear.Phases
