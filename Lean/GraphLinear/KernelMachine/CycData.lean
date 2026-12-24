import GraphLinear.KernelMachine.CycCount
import GraphLinear.KernelMachine.CycOut
import GraphLinear.KernelMachine.CycPick
import GraphLinear.KernelMachine.CycScanM

/-!
# The data of the block of the pure cycles

The facts that link the machine loops of the stage `cycBlock` to the function `cycOut` of
`KernelMachine.CycSpec`: the readings of the scan are nonempty lists of vertices with at most `n`
entries in all (`cycScan_facts`), the ranks of the decorated trees are below `n`
(`coreRk_lt`), the selected rotations are the chosen readings (`outSel_eq`), the output of the
readings in the order of their keys is `cycOut` (`outPref_eq_cycOut`), and the traversals at the
vertices of the pure cycles have `#(cycPart G)` entries in all.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Routines Decomp Kernel

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The ranks of the decorated trees are below `n`. -/
theorem coreRk_lt (x : ℕ) (hn : 0 < n) : coreRk G x < n := by
  unfold coreRk ext0
  split_ifs with hx
  · by_cases hc : (⟨x, hx⟩ : Fin n) ∈ core G
    · simp only [bit, hc, ↓reduceIte, one_mul]
      refine lt_of_lt_of_le (Rank.rankIn_lt_card (mem_image_of_mem _ hc)) ?_
      exact card_image_le.trans ((card_le_univ _).trans (by simp))
    · simp [bit, hc, hn]
  · exact hn

variable {G}

/-- The readings of the scan: nonempty lists of vertices, at most `n` entries in all. -/
theorem cycScan_facts {R : ℕ → List ℕ} (hR : Peel.IsRowsOf G R) :
    (∀ c ∈ cycScan R (ext0 (coreDeg G)) (ext0 (kind G)) n, c ≠ [] ∧ ∀ v ∈ c, v < n) ∧
    (cycScan R (ext0 (coreDeg G)) (ext0 (kind G)) n).flatten.length ≤ n ∧
    (cycScan R (ext0 (coreDeg G)) (ext0 (kind G)) n).length ≤ n := by
  obtain ⟨csF, he, hnd, -, hc⟩ := cycScan_spec hR
  obtain ⟨-, -, hl, hC⟩ := scanAcc_facts hR (k := n) le_rfl
  refine ⟨fun c hc' => ?_, hl, hC⟩
  rw [he, List.mem_map] at hc'
  obtain ⟨c', hc'', rfl⟩ := hc'
  refine ⟨List.ne_nil_of_length_pos (by have := (hc c' hc'').2.1; simp; omega), fun v hv => ?_⟩
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
  exact u.2

section Sel

variable {rk : ℕ → ℕ} {cs : List (List ℕ)}

/-- The selected rotation is the chosen reading. -/
theorem outSel_eq {i : ℕ} (hi : i < cs.length) :
    outSel (pickOf rk cs) (cs.map (rotR rk)) (cs.map fun c => rotR rk c.reverse) i =
      chooseRd rk (cs.getD i []) := by
  rw [outSel, CycPick.chooseRd_eq_pick hi, List.getD_eq_getElem _ _ (by simpa using hi),
    List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
  simp

theorem cycOrder_perm : (cycOrder (chosenWords rk cs)).Perm (List.range cs.length) := by
  rw [← CycPick.sortIdx_keyOf]
  exact sortIdx_perm fun i hi => CycPick.keyOf_lt hi

/-- **The output of the readings in the order of their keys is `cycOut`.** -/
theorem outPref_eq (Tr : ℕ → List ℕ) :
    outPref (pickOf rk cs) (cs.map (rotR rk)) (cs.map fun c => rotR rk c.reverse) Tr
      (cycOrder (chosenWords rk cs)) cs.length =
      (cycSorted rk cs).flatMap fun c => c.flatMap Tr := by
  have hp := cycOrder_perm (rk := rk) (cs := cs)
  rw [outPref, List.take_of_length_le (by rw [hp.length_eq, List.length_range]),
    CycSpec.flatMap_flatMap, cycSorted]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.1 (hp.mem_iff.1 hi)
  rw [outSel_eq hi', List.getD_eq_getElem _ _ hi',
    List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map]

/-- The blocks of a family of lists of the same lengths as `cs`, read at the offsets of `cs`. -/
theorem CycData.blk_flatten {cs : List (List ℕ)} {f : List ℕ → List ℕ}
    (hf : ∀ c, (f c).length = c.length) {i : ℕ} (hi : i < cs.length) :
    offs cs i + (f (cs.getD i [])).length = offs cs (i + 1) ∧
      ∀ j < (f (cs.getD i [])).length, offs cs i + j < ((cs.map f).flatten).length ∧
        ((cs.map f).flatten)[offs cs i + j]?.getD 0 = (f (cs.getD i [])).getD j 0 := by
  have ho : ∀ k, offs (cs.map f) k = offs cs k := fun k => by
    rw [offs, offs, List.map_map]
    congr 2
    exact List.map_congr_left fun c _ => hf c
  have hl : (f (cs.getD i [])).length = len cs i := by rw [hf, len]
  have hs := offs_succ (ls := cs) hi
  have hfl : ((cs.map f).flatten).length = cs.flatten.length := by
    rw [← offs_length, ← offs_length, ho]; simp
  have hle := List.sum_take_add_sum_drop (cs.map List.length) (i + 1)
  refine ⟨by rw [hl, hs], fun j hj => ⟨?_, ?_⟩⟩
  · rw [hfl, List.length_flatten]
    have : offs cs (i + 1) = ((cs.map List.length).take (i + 1)).sum := rfl
    omega
  · have hj' : j < len (cs.map f) i := by
      rw [len, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
      rw [List.getD_eq_getElem _ _ hi] at hj; exact hj
    rw [← ho, getElem?_flatten (ls := cs.map f) (i := i) (k := j) (by simpa using hi) hj',
      Option.getD_some, List.getD_eq_getElem (cs.map f) [] (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem cs [] hi]

end Sel

end GraphLinear.KernelMachine
