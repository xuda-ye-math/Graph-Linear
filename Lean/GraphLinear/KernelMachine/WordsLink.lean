import GraphLinear.KernelMachine.WordsMath

/-!
# The kernel procedure on the machine: the stored words from the ranks of the words

The stage `words` computes, for the arc of index `j` with tail `tl j`, head `hd j` and opposite
arc `op j`, from the shortlex ranks `r` of the words:

* `svOf`: for a loop, the smaller of the ranks of its word and of its reversal (the word of the
  opposite arc), otherwise the rank of its word: the rank among all words of its stored word;
* `f24Of`: zero exactly for a loop whose reversed word is smaller;
* `f25Of`: for a loop, the comparison of the first internal vertices of the arc and of its
  opposite arc (`e`), one otherwise.

On the kernel these are the stored words (`wordRank_eq_rankBy`: the dense ranks of `svOf` are
the ranks `wordRank` of the stored words), the flags `bit (word h = storedWord h)`
(`f24Of_arcIdx`) and the flags `bit (IsStored h)` (`f25Of_arcIdx`).
-/

namespace GraphLinear.KernelMachine

open Finset Structured Structured.Incidence Decomp HEGraph Kernel Routines

/-- The rank of the stored word: for a loop the smaller rank of its word and of the word of the
opposite arc. -/
def svOf (tl hd op r : ℕ → ℕ) (j : ℕ) : ℕ :=
  if tl j = hd j then (if r (op j) < r j then r (op j) else r j) else r j

/-- The flag of the arcs whose own word is the stored word. -/
def f24Of (tl hd op r : ℕ → ℕ) (j : ℕ) : ℕ :=
  if tl j = hd j then 1 - (if r (op j) < r j then 1 else 0) else 1

/-- The flag of the stored arcs, from the first internal vertices `e`. -/
def f25Of (tl hd op e : ℕ → ℕ) (j : ℕ) : ℕ :=
  if tl j = hd j then (if e j < e (op j) then 1 else 0) else 1

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- The tails of the arcs as numbers. -/
noncomputable abbrev tlK (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) : ℕ → ℕ :=
  anum G R fun h => h.1.fst.val

/-- The heads of the arcs as numbers. -/
noncomputable abbrev hdK (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) : ℕ → ℕ :=
  anum G R fun h => vnum G ((kernel G).head h)

/-- The opposite arcs as indices. -/
noncomputable abbrev opK (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) : ℕ → ℕ :=
  anum G R fun h => arcIdx G R ((kernel G).opp h)

/-- The first internal vertex of the arc of index `j`. -/
noncomputable def eK (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) (j : ℕ) : ℕ :=
  ((ints G R).flatten)[offs (ints G R) j]?.getD 0

theorem loop_iff (hG : Peel.IsRowsOf G R) (x : KHalf G) :
    tlK G R (arcIdx G R x) = hdK G R (arcIdx G R x) ↔ (kernel G).vtx x = (kernel G).head x := by
  unfold tlK hdK
  rw [anum_arcIdx hG, anum_arcIdx hG]
  constructor
  · intro h
    exact Subtype.ext (Fin.ext h)
  · intro h
    exact congrArg (fun y : KVert G => y.1.val) h

theorem opK_arcIdx (hG : Peel.IsRowsOf G R) (x : KHalf G) :
    opK G R (arcIdx G R x) = arcIdx G R ((kernel G).opp x) :=
  anum_arcIdx hG _ x

/-- The arc whose word is the stored word. -/
noncomputable def selArc (G : Graph n) [DecidableRel G.Adj] (x : KHalf G) : KHalf G := by
  classical
  exact if (kernel G).vtx x = (kernel G).head x ∧ wordKey G ((kernel G).opp x) < wordKey G x
    then (kernel G).opp x else x

theorem word_selArc (x : KHalf G) : word G (selArc G x) = storedWord G x := by
  unfold selArc storedWord
  split_ifs <;> rfl

theorem svOf_arcIdx (hG : Peel.IsRowsOf G R) (x : KHalf G) :
    svOf (tlK G R) (hdK G R) (opK G R) (lsRank (wds G R)) (arcIdx G R x) =
      lsRank (wds G R) (arcIdx G R (selArc G x)) := by
  unfold svOf selArc
  rw [opK_arcIdx hG]
  have hw' := lsRank_wds_lt_iff hG ((kernel G).opp x) x
  by_cases hl : (kernel G).vtx x = (kernel G).head x
  · simp only [(loop_iff hG x).2 hl, ↓reduceIte, hl, true_and]
    by_cases hw : wordKey G ((kernel G).opp x) < wordKey G x
    · simp [hw, hw'.2 hw]
    · have hr : ¬ lsRank (wds G R) (arcIdx G R ((kernel G).opp x)) <
          lsRank (wds G R) (arcIdx G R x) := fun h => hw (hw'.1 h)
      simp [hw, hr]
  · have hn : ¬ tlK G R (arcIdx G R x) = hdK G R (arcIdx G R x) :=
      fun h => hl ((loop_iff hG x).1 h)
    simp [hn, hl]

/-- **The dense ranks of the ranks of the stored words are the ranks of the stored words.** -/
theorem wordRank_eq_rankBy (hG : Peel.IsRowsOf G R) (x : KHalf G) :
    wordRank G (storedWord G x) = rankBy (svOf (tlK G R) (hdK G R) (opK G R) (lsRank (wds G R)))
      (List.range (arcs G R).length) (arcIdx G R x) := by
  rw [rankBy, image_arcIdx hG, wordRank]
  have h : ∀ y ∈ (univ : Finset (KHalf G)), ∀ z ∈ (univ : Finset (KHalf G)),
      svOf (tlK G R) (hdK G R) (opK G R) (lsRank (wds G R)) (arcIdx G R y) <
        svOf (tlK G R) (hdK G R) (opK G R) (lsRank (wds G R)) (arcIdx G R z) ↔
      Lists.shortlexKey (storedWord G y) < Lists.shortlexKey (storedWord G z) := by
    intro y _ z _
    rw [svOf_arcIdx hG, svOf_arcIdx hG, lsRank_wds_lt_iff hG, wordKey, wordKey, word_selArc,
      word_selArc]
  convert (Rank.rankIn_image_eq_of_lt_iff h (mem_univ x)).symm using 2
  ext
  simp

theorem f24Of_arcIdx (hG : Peel.IsRowsOf G R) (x : KHalf G) :
    f24Of (tlK G R) (hdK G R) (opK G R) (lsRank (wds G R)) (arcIdx G R x) =
      bit (word G x = storedWord G x) := by
  unfold f24Of
  rw [opK_arcIdx hG]
  have hw' := lsRank_wds_lt_iff hG ((kernel G).opp x) x
  by_cases hl : (kernel G).vtx x = (kernel G).head x
  · simp only [(loop_iff hG x).2 hl, ↓reduceIte]
    by_cases hw : wordKey G ((kernel G).opp x) < wordKey G x
    · have hne : word G x ≠ storedWord G x := by
        intro h
        have hc : (kernel G).vtx x = (kernel G).head x ∧
            wordKey G ((kernel G).opp x) < wordKey G x := ⟨hl, hw⟩
        rw [storedWord] at h
        simp only [hc] at h
        rw [wordKey, wordKey, h] at hw
        exact lt_irrefl _ hw
      simp [hw'.2 hw, bit, hne]
    · have heq : word G x = storedWord G x := by
        have hc : ¬ ((kernel G).vtx x = (kernel G).head x ∧
            wordKey G ((kernel G).opp x) < wordKey G x) := fun h => hw h.2
        rw [storedWord]
        simp only [hc, ↓reduceIte]
      have hr : ¬ lsRank (wds G R) (arcIdx G R ((kernel G).opp x)) <
          lsRank (wds G R) (arcIdx G R x) := fun h => hw (hw'.1 h)
      simp [hr, bit, heq]
  · have heq : word G x = storedWord G x := by
      have hc : ¬ ((kernel G).vtx x = (kernel G).head x ∧
          wordKey G ((kernel G).opp x) < wordKey G x) := fun h => hl h.1
      rw [storedWord]
      simp only [hc, ↓reduceIte]
    have hn : ¬ tlK G R (arcIdx G R x) = hdK G R (arcIdx G R x) :=
      fun h => hl ((loop_iff hG x).1 h)
    simp [hn, bit, heq]

/-- The first internal vertex of a loop. -/
theorem eK_arcIdx_of_loop (hG : Peel.IsRowsOf G R) {x : KHalf G}
    (hl : (kernel G).vtx x = (kernel G).head x) : eK G R (arcIdx G R x) = x.1.snd.val := by
  obtain ⟨rest, hr⟩ := head_interior_of_loop hl
  have hi : arcIdx G R x < (ints G R).length := by simpa [ints] using arcIdx_lt G hG x
  have hint : (ints G R).getD (arcIdx G R x) [] = x.1.snd.val :: rest.map Fin.val := by
    rw [List.getD_eq_getElem _ _ hi]
    simp [ints, getElem_arcIdx hG, hr]
  have hk : 0 < len (ints G R) (arcIdx G R x) := by rw [len, hint]; simp
  rw [eK, show offs (ints G R) (arcIdx G R x) = offs (ints G R) (arcIdx G R x) + 0 from rfl,
    getElem?_flatten hi hk, hint]
  rfl

/-- The offset of the internal vertices of a loop is inside the entries. -/
theorem offs_lt_of_loop (hG : Peel.IsRowsOf G R) {x : KHalf G}
    (hl : (kernel G).vtx x = (kernel G).head x) :
    offs (ints G R) (arcIdx G R x) < (ints G R).flatten.length := by
  obtain ⟨rest, hr⟩ := head_interior_of_loop hl
  have hi : arcIdx G R x < (ints G R).length := by simpa [ints] using arcIdx_lt G hG x
  have hk : 0 < len (ints G R) (arcIdx G R x) := by
    rw [len, List.getD_eq_getElem _ _ hi]
    simp [ints, getElem_arcIdx hG, hr]
  have h := getElem?_flatten hi hk
  rw [Nat.add_zero] at h
  exact (List.getElem?_eq_some_iff.1 h).1

theorem f25Of_arcIdx (hG : Peel.IsRowsOf G R) (x : KHalf G) :
    f25Of (tlK G R) (hdK G R) (opK G R) (eK G R) (arcIdx G R x) = bit (IsStored G x) := by
  unfold f25Of
  rw [opK_arcIdx hG]
  by_cases hl : (kernel G).vtx x = (kernel G).head x
  · simp only [(loop_iff hG x).2 hl, ↓reduceIte]
    have hl' : (kernel G).vtx ((kernel G).opp x) = (kernel G).head ((kernel G).opp x) := by
      rw [head_opp]; exact hl.symm
    rw [eK_arcIdx_of_loop hG hl, eK_arcIdx_of_loop hG hl']
    have hs : IsStored G x ↔ x.1.snd.val < ((kernel G).opp x).1.snd.val := by
      unfold IsStored
      simp only [hl, ne_eq, not_true_eq_false, false_or]
      rfl
    by_cases h : x.1.snd.val < ((kernel G).opp x).1.snd.val
    · simp [h, bit, hs.2 h]
    · simp [h, bit, show ¬ IsStored G x from fun h' => h (hs.1 h')]
  · have hn : ¬ tlK G R (arcIdx G R x) = hdK G R (arcIdx G R x) :=
      fun h => hl ((loop_iff hG x).1 h)
    simp [hn, bit, isStored_of_ne G hl]

end GraphLinear.KernelMachine
