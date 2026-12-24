import GraphLinear.Kernel.Restore
import GraphLinear.KernelMachine.Arcs

/-!
# The path list of the restoration

The path list `pathList G R B` keeps one arc of every kernel edge (`pathChosen`: from the
endpoint listed first in the branch list `B`; for a loop the arc with the smaller word, the
stored one for equal words) and sorts the kept arcs by their path keys with a stable sort.

* `pathChosen_iff`, `pathChosen_opp`: exactly one of the two arcs of a kernel edge is kept;
* `isPathList_pathList`: the path list is an admissible path list (`Kernel.IsPathList`).
-/

namespace GraphLinear.KernelMachine

open Finset Decomp HEGraph Kernel Routines

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The kept arcs, as a proposition. -/
theorem pathChosen_iff (B : List (KVert G)) (h : KHalf G) :
    pathChosen G B h = true ↔
      ((kernel G).vtx h ≠ (kernel G).head h ∧
          B.idxOf ((kernel G).vtx h) < B.idxOf ((kernel G).head h)) ∨
        ((kernel G).vtx h = (kernel G).head h ∧
          (wordKey G h < wordKey G ((kernel G).opp h) ∨
            (wordKey G h = wordKey G ((kernel G).opp h) ∧ IsStored G h))) := by
  unfold pathChosen
  split_ifs with hne
  · simp [hne]
  · simp only [not_not] at hne
    simp [hne]

/-- **Exactly one arc of every kernel edge is kept**, for a branch list that lists every
kernel vertex once. -/
theorem pathChosen_opp {B : List (KVert G)} (hB : B.Nodup ∧ ∀ x, x ∈ B) (h : KHalf G) :
    pathChosen G B h = true ↔ ¬ pathChosen G B ((kernel G).opp h) = true := by
  classical
  have hidx : ∀ a b : KVert G, B.idxOf a = B.idxOf b → a = b := fun a b hab => by
    have ha := List.getElem?_idxOf (hB.2 a)
    have hb := List.getElem?_idxOf (hB.2 b)
    rw [hab] at ha
    exact Option.some_injective _ (ha.symm.trans hb)
  have hvo : (kernel G).vtx ((kernel G).opp h) = (kernel G).head h := rfl
  have hho : (kernel G).head ((kernel G).opp h) = (kernel G).vtx h := head_opp _ h
  rw [pathChosen_iff, pathChosen_iff, hvo, hho, (kernel G).opp_opp]
  by_cases hl : (kernel G).vtx h = (kernel G).head h
  · have hst := isStored_opp_iff G hl
    simp only [hl, ne_eq, not_true_eq_false, false_and, false_or, true_and]
    rcases lt_trichotomy (wordKey G h) (wordKey G ((kernel G).opp h)) with hlt | heq | hgt
    · simp [hlt, hlt.ne', not_lt.2 hlt.le]
    · simp [heq, hst]
    · simp [hgt, hgt.ne', not_lt.2 hgt.le]
  · have hne : B.idxOf ((kernel G).vtx h) ≠ B.idxOf ((kernel G).head h) := fun he =>
      hl (hidx _ _ he)
    have hl' : (kernel G).head h ≠ (kernel G).vtx h := Ne.symm hl
    simp only [hl, hl', ne_eq, not_false_eq_true, true_and, false_and, or_false]
    omega

/-- **The sorted representing arcs form a path list.** -/
theorem isPathList_pathList {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) {B : List (KVert G)}
    (hB : B.Nodup ∧ ∀ x, x ∈ B) : IsPathList G B (pathList G R B) := by
  classical
  have hmem : ∀ h, h ∈ pathList G R B ↔ pathChosen G B h = true := fun h => by
    rw [pathList, List.mem_mergeSort, List.mem_filter]
    exact and_iff_right ((arcs_spec G hG).2 h)
  refine ⟨(List.mergeSort_perm _ _).nodup_iff.2 ((arcs_spec G hG).1.filter _), fun h => ?_,
    fun h hh => ?_, ?_⟩
  · rw [hmem, hmem]
    exact pathChosen_opp G hB h
  · rw [hmem, pathChosen_iff] at hh
    constructor
    · intro hne
      rcases hh with hh | hh
      · exact hh.2
      · exact absurd hh.1 hne
    · intro hl
      rcases hh with hh | hh
      · exact absurd hl hh.1
      · rcases hh.2 with h1 | h1
        · exact h1.le
        · exact h1.1.le
  · rw [List.pairwise_map]
    exact (List.pairwise_mergeSort
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
      (fun a b => by simpa using le_total (pathKey G B a) (pathKey G B b)) _).imp
      fun hab => by simpa using hab

end GraphLinear.KernelMachine
