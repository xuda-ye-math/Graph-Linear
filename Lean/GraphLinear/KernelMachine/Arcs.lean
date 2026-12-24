import GraphLinear.KernelMachine.Encoding
import GraphLinear.Routines.PeelSpec

/-!
# The kernel procedure on the machine: the numbering of the kernel arcs

For rows `R` that list the neighbours of every vertex once, the list `arcs G R` contains every
kernel arc exactly once (`arcs_spec`): the arc with tail `v` whose path starts with the edge
`v w` is found at the entry `w` of the row of `v` (`arc?_eq_some_iff`). So the index `arcIdx`
is a numbering of the kernel arcs by the numbers below `(arcs G R).length`.
-/

namespace GraphLinear.KernelMachine

open Finset Decomp HEGraph Kernel Routines

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The entry `w` of the row of `v` gives the kernel arc `h` exactly when `h` is the dart
`(v, w)`. -/
theorem arc?_eq_some_iff {v w : ℕ} {h : KHalf G} :
    arc? G v w = some h ↔ h.1.fst.val = v ∧ h.1.snd.val = w := by
  constructor
  · intro e
    unfold arc? at e
    split_ifs at e with hex
    obtain rfl := Option.some.inj e
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    have hex : ∃ (hv : h.1.fst.val < n) (hw : h.1.snd.val < n),
        (coreGraph G).Adj ⟨h.1.fst.val, hv⟩ ⟨h.1.snd.val, hw⟩ ∧
          (coreHE G).Kept ⟨h.1.fst.val, hv⟩ := ⟨h.1.fst.2, h.1.snd.2, h.1.adj, h.2⟩
    simp only [arc?, hex, ↓reduceDIte]

/-- The kernel arcs are listed once each. -/
theorem arcs_spec {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) :
    (arcs G R).Nodup ∧ ∀ h, h ∈ arcs G R := by
  constructor
  · unfold arcs
    rw [List.nodup_flatMap]
    refine ⟨fun v hv => ?_, List.nodup_range.imp fun {v v'} hne => ?_⟩
    · have hv' : v < n := List.mem_range.1 hv
      refine (hG ⟨v, hv'⟩).1.filterMap fun w w' h hw hw' => ?_
      rw [((arc?_eq_some_iff G).1 hw).2.symm, ((arc?_eq_some_iff G).1 hw').2.symm]
    · refine List.disjoint_left.2 fun h ha hb => hne ?_
      obtain ⟨w, -, e⟩ := List.mem_filterMap.1 ha
      obtain ⟨w', -, e'⟩ := List.mem_filterMap.1 hb
      rw [← ((arc?_eq_some_iff G).1 e).1, ← ((arc?_eq_some_iff G).1 e').1]
  · intro h
    unfold arcs
    rw [List.mem_flatMap]
    exact ⟨h.1.fst.val, List.mem_range.2 h.1.fst.2, List.mem_filterMap.2 ⟨h.1.snd.val,
      ((hG h.1.fst).2 _).2 ⟨h.1.snd.2, h.1.adj.1⟩, (arc?_eq_some_iff G).2 ⟨rfl, rfl⟩⟩⟩

/-- The index of a kernel arc is below the number of kernel arcs, and the arc is found at its
index. -/
theorem arcIdx_lt {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) (h : KHalf G) :
    arcIdx G R h < (arcs G R).length :=
  List.idxOf_lt_length_of_mem ((arcs_spec G hG).2 h)

end GraphLinear.KernelMachine
