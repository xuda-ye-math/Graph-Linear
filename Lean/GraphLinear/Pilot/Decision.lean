import GraphLinear.Canon.Compare
import GraphLinear.Pilot.EdgeList
import GraphLinear.Pilot.Log
import GraphLinear.Routines.TapeSpec

/-!
# The comparison of the pilot

The second graph `H` is compared with the first graph `G` under the check discipline of
`model lem::exact_comparison`: the run on `H` rejects as soon as the edge count or the check
log differs from that of `G`; otherwise both graphs are numbered onto their canonical forms
`canonPilot F` and the canonical edge lists are compared.

* `exact_comparison_pilot`: `G ≅ H` iff the edge counts, the check logs and the canonical forms
  agree;
* `Decision G H d`: the words of the decision, `0` when `G ≇ H`, otherwise `1` and the images of
  an isomorphism; `decision_of_lists` gives it from the two canonical edge lists, with the
  witness `σ = π_G π_H⁻¹` (`Compare.witness`);
* `outputSpec_of_decision`: the output of the canonical part on `G` followed by a decision is
  the output required by `Input.OutputSpec`.

The canonical form `F` is the one of the Wiebking hypothesis (`Routines.Tape.WiebkingSpec`).
-/

namespace GraphLinear.Pilot

open Machine Input Structured Refine Routines.Tape

variable {n A j κW : ℕ} {W : Program} {F : ∀ u, Graph u → Graph u}

/-- Every graph has a numbering onto the canonical form `F` of the hypothesis. -/
theorem exists_numbering (hW : WiebkingSpec A j W κW F) (u : ℕ) (K : Graph u) :
    ∃ π : Equiv.Perm (Fin u), π • K = F u K :=
  ⟨_, (hW.writes le_rfl K).2.2⟩

/-- Every graph has a numbering onto its canonical form `canonPilot F`. -/
theorem exists_numbering_canonPilot (hW : WiebkingSpec A j W κW F) (G : Graph n) :
    ∃ π : Equiv.Perm (Fin n), π • G = canonPilot F n G := by
  by_cases hG : IsDiscrete (mrounds G 2)
  · exact ⟨labelling (mrounds G 2), (numbers_of_isDiscrete F hG).1⟩
  · rw [canonPilot_of_not_isDiscrete F hG]
    exact exists_numbering hW n G

/-- **The comparison of the pilot is exact** (`model lem::exact_comparison`): two graphs are
isomorphic iff their edge counts, their check logs and their canonical forms agree. -/
theorem exact_comparison_pilot (hW : WiebkingSpec A j W κW F) {G H : Graph n} :
    Nonempty (G ≃g H) ↔
      edgeCount G = edgeCount H ∧ cellLog G = cellLog H ∧ canonPilot F n G = canonPilot F n H := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨edgeCount_iso φ, cellLog_iso φ,
      isCanonForm_canonPilot hW.isCanonForm n G H ⟨φ⟩⟩
  · rintro ⟨-, -, h⟩
    obtain ⟨πG, hG⟩ := exists_numbering_canonPilot hW G
    obtain ⟨πH, hH⟩ := exists_numbering_canonPilot hW H
    exact ⟨isoOfSmulEq (Compare.witness_smul (hG.trans (h.trans hH.symm)))⟩

/-- The words of the decision: `0` when `G ≇ H`, otherwise `1` and the images of an
isomorphism. -/
def Decision (G H : Graph n) (d : List ℕ) : Prop :=
  (IsEmpty (G ≃g H) ∧ d = [0]) ∨ ∃ s : G ≃g H, d = 1 :: permWords s

/-- The canonical part on `G` followed by a decision is the required output. -/
theorem outputSpec_of_decision {K G H : Graph n} {π : Equiv.Perm (Fin n)} (hπ : π • G = K)
    {d : List ℕ} (hd : Decision G H d) :
    OutputSpec K G H (edgeWords K ++ permWords π ++ d) := by
  refine ⟨isoOfSmulEq hπ, ?_⟩
  rcases hd with ⟨he, rfl⟩ | ⟨s, rfl⟩
  · exact Or.inl ⟨he, rfl⟩
  · exact Or.inr ⟨s, rfl⟩

theorem decision_reject {G H : Graph n} (h : ¬ Nonempty (G ≃g H)) : Decision G H [0] :=
  Or.inl ⟨not_nonempty_iff.1 h, rfl⟩

/-- The final decision of the comparison from the two canonical edge lists. -/
theorem decision_of_lists (hF : IsCanonForm F) {G H : Graph n} {πG πH : Equiv.Perm (Fin n)}
    (hG : πG • G = canonPilot F n G) (hH : πH • H = canonPilot F n H)
    {LG LH : List ℕ} (hLG : LG ++ [n] = edgeWords (canonPilot F n G))
    (hLH : LH ++ [n] = edgeWords (canonPilot F n H)) :
    Decision G H (if LG = LH then 1 :: permWords (Compare.witness πG πH) else [0]) := by
  split_ifs with hL
  · have hK : canonPilot F n G = canonPilot F n H :=
      edgeWords_inj (by rw [← hLG, ← hLH, hL])
    exact Or.inr ⟨isoOfSmulEq (Compare.witness_smul (hG.trans (hK.trans hH.symm))), rfl⟩
  · refine decision_reject fun hiso => hL ?_
    have hK := isCanonForm_canonPilot hF n G H hiso
    rw [hK, ← hLH] at hLG
    exact List.append_cancel_right hLG

end GraphLinear.Pilot
