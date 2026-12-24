import GraphLinear.KernelMachine.Arcs
import GraphLinear.KernelMachine.Functional
import GraphLinear.Kernel.PathMap
import GraphLinear.Routines.ListRankSpec

/-!
# The kernel procedure on the machine: the words as tables

The facts about the numbering of the kernel arcs and about their words that the stages `words`
and `records` need.

* `anum_arcIdx`, `tab_eq_atab`: a table over the indices of the arcs is the table of a
  function on the arcs when it agrees with it at the index of every arc;
* `length_arcs_le`, `length_flatten_ints_le`: there are at most `2 m` kernel arcs, and their
  suppressed paths have at most `2 n` internal vertices in all (every internal vertex lies on
  the paths of one arc and of its reverse);
* `wds`: the family of the words of the arcs, with the offsets of the lists of internal vertices
  (`offs_wds`), the entries read through the ranks of the core vertices (`map_flatten_ints`)
  and the shortlex ranks that compare as the words (`lsRank_wds_lt_iff`);
* `head_interior_of_loop`: the suppressed path of a loop has internal vertices, the first being
  the second vertex of the first dart.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Structured.Incidence Decomp HEGraph Kernel Routines

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ)

/-! ### Tables over the arcs -/

/-- A table over the arcs is the table of its entries. -/
theorem atab_eq_tab (f : KHalf G → ℕ) :
    atab G R f = tab (arcs G R).length (anum G R f) := by
  exact eq_tab (by simp [atab])

variable {G R}

theorem arcIdx_getElem (hG : Peel.IsRowsOf G R) {j : ℕ} (hj : j < (arcs G R).length) :
    arcIdx G R (arcs G R)[j] = j :=
  List.Nodup.idxOf_getElem (arcs_spec G hG).1 j hj

theorem getElem_arcIdx (hG : Peel.IsRowsOf G R) (x : KHalf G) :
    (arcs G R)[arcIdx G R x]'(arcIdx_lt G hG x) = x :=
  List.getElem_idxOf _

/-- The value of a table over the arcs at the index of an arc. -/
theorem anum_arcIdx (hG : Peel.IsRowsOf G R) (f : KHalf G → ℕ) (x : KHalf G) :
    anum G R f (arcIdx G R x) = f x := by
  rw [anum, atab, List.getElem?_map, List.getElem?_eq_getElem (arcIdx_lt G hG x),
    getElem_arcIdx hG]
  rfl

/-- A table over the indices that agrees with a function at the index of every arc is the
table of the function. -/
theorem tab_eq_atab (hG : Peel.IsRowsOf G R) {F : ℕ → ℕ} {f : KHalf G → ℕ}
    (h : ∀ x, F (arcIdx G R x) = f x) : tab (arcs G R).length F = atab G R f := by
  refine List.ext_getElem (by simp [atab]) fun j h₁ h₂ => ?_
  simp only [length_tab] at h₁
  simp only [tab, List.getElem_map, List.getElem_range, atab]
  rw [← h, arcIdx_getElem hG h₁]

/-- Every index below the number of arcs is the index of an arc. -/
theorem exists_arcIdx_eq (hG : Peel.IsRowsOf G R) {j : ℕ} (hj : j < (arcs G R).length) :
    ∃ x, arcIdx G R x = j :=
  ⟨_, arcIdx_getElem hG hj⟩

/-- The indices of the arcs are the numbers below the number of arcs. -/
theorem image_arcIdx (hG : Peel.IsRowsOf G R) {β : Type*} [DecidableEq β] (F : ℕ → β) :
    (List.range (arcs G R).length).toFinset.image F = univ.image fun x => F (arcIdx G R x) := by
  ext b
  simp only [mem_image, List.mem_toFinset, List.mem_range, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨x, rfl⟩ := exists_arcIdx_eq hG hj
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, arcIdx_lt G hG x, rfl⟩

/-! ### The numbers of arcs and of internal vertices -/

/-- There are at most as many kernel arcs as entries of the rows. -/
theorem length_arcs_le_rows :
    (arcs G R).length ≤ ∑ v ∈ Finset.range n, (R v).length := by
  rw [arcs, List.length_flatMap, ← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  exact Finset.sum_le_sum fun v _ => List.length_filterMap_le _ _

variable (G) in
/-- **There are at most `2 m` kernel arcs.** -/
theorem length_arcs_le {es : List (Fin n × Fin n)} :
    (arcs G (rows es)).length ≤ 2 * es.length := by
  have hv : ∀ e ∈ vals es, e.1 < n ∧ e.2 < n := by
    intro e he
    simp only [vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  have h := off_eq_length (fst_mem_half hv)
  rw [length_half, show (vals es).length = es.length by simp [vals]] at h
  refine length_arcs_le_rows.trans (le_of_eq ?_)
  rw [← h, off]
  rfl

/-- The internal vertices of the suppressed paths, counted over all arcs. -/
theorem length_flatten_ints (hG : Peel.IsRowsOf G R) :
    (ints G R).flatten.length = ∑ x : KHalf G, (interior G x).length := by
  rw [List.length_flatten, ints, List.map_map]
  have hp : (arcs G R).Perm (univ : Finset (KHalf G)).toList :=
    (List.perm_ext_iff_of_nodup (arcs_spec G hG).1 (Finset.nodup_toList _)).2 fun x => by
      simp [(arcs_spec G hG).2 x]
  rw [hp.map _ |>.sum_eq, ← Finset.sum_map_toList]
  simp [Function.comp_def]

variable (G) in
/-- An internal vertex lies on the paths of at most two arcs. -/
theorem card_filter_mem_interior_le (v : Fin n) :
    #(univ.filter fun x : KHalf G => v ∈ interior G x) ≤ 2 := by
  classical
  by_cases h : ∃ x : KHalf G, v ∈ interior G x
  · obtain ⟨x, hx⟩ := h
    refine (card_le_card (t := {x, (kernel G).opp x}) fun y hy => ?_).trans card_le_two
    rw [mem_filter] at hy
    rcases interior_unique G hx hy.2 with rfl | rfl <;> simp
  · push Not at h
    simp [filter_false_of_mem fun x _ => h x]

/-- **The suppressed paths have at most `2 n` internal vertices in all.** -/
theorem length_flatten_ints_le (hG : Peel.IsRowsOf G R) :
    (ints G R).flatten.length ≤ 2 * n := by
  classical
  rw [length_flatten_ints hG]
  have e : ∀ x : KHalf G, (interior G x).length =
      ∑ v : Fin n, if v ∈ interior G x then 1 else 0 := fun x => by
    rw [Finset.sum_boole, ← List.toFinset_card_of_nodup (interior_spec G x).1]
    congr 1
    ext v
    simp
  simp only [e]
  rw [Finset.sum_comm]
  calc ∑ v : Fin n, ∑ x : KHalf G, (if v ∈ interior G x then 1 else 0)
      = ∑ v : Fin n, #(univ.filter fun x : KHalf G => v ∈ interior G x) := by
        simp [Finset.sum_boole]
    _ ≤ ∑ _v : Fin n, 2 := Finset.sum_le_sum fun v _ => card_filter_mem_interior_le G v
    _ = 2 * n := by simp [mul_comm]

/-! ### The words -/

variable (G R) in
/-- The words of the kernel arcs, in the order of the arcs. -/
noncomputable def wds : List (List ℕ) := (arcs G R).map (word G)

@[simp] theorem length_wds : (wds G R).length = (arcs G R).length := List.length_map _

theorem getD_wds (hG : Peel.IsRowsOf G R) (x : KHalf G) :
    (wds G R).getD (arcIdx G R x) [] = word G x := by
  rw [List.getD_eq_getElem _ _ (by simpa using arcIdx_lt G hG x)]
  simp [wds, getElem_arcIdx hG]

/-- The words have the lengths of the lists of internal vertices. -/
theorem offs_wds : offs (wds G R) = offs (ints G R) := by
  funext i
  simp [offs, wds, ints, word, Function.comp_def]

/-- The rank of a core vertex is below `n`. -/
theorem coreRank_lt {v : Fin n} (hv : v ∈ core G) : coreRank G v < n :=
  (Rank.rankIn_lt_card (mem_image_of_mem _ hv)).trans_le
    (card_image_le.trans ((card_le_univ _).trans (by simp)))

/-- The entries of the words are below `n`. -/
theorem lt_of_mem_wds : ∀ l ∈ wds G R, ∀ y ∈ l, y < n := by
  intro l hl y hy
  simp only [wds, List.mem_map] at hl
  obtain ⟨x, -, rfl⟩ := hl
  simp only [word, List.mem_map] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  exact coreRank_lt (mem_core_of_mem_interior G hv)

/-- **Reading the internal vertices through the ranks of the core vertices gives the words.** -/
theorem map_flatten_ints :
    (ints G R).flatten.map
        (fun u => (List.ofFn fun v => bit (v ∈ core G) * coreRank G v)[u]?.getD 0) =
      (wds G R).flatten := by
  rw [List.map_flatten, ints, wds, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, List.map_map, word]
  refine List.map_congr_left fun v hv => ?_
  simp [bit, mem_core_of_mem_interior G hv]

/-- **The shortlex ranks of the words compare as the words.** -/
theorem lsRank_wds_lt_iff (hG : Peel.IsRowsOf G R) (x y : KHalf G) :
    lsRank (wds G R) (arcIdx G R x) < lsRank (wds G R) (arcIdx G R y) ↔
      wordKey G x < wordKey G y := by
  rw [lsRank, lsRank, rankBy_lt_iff (List.mem_range.2 (by simpa using arcIdx_lt G hG x)),
    getD_wds hG, getD_wds hG]
  rfl

/-! ### The first internal vertex of a loop -/

/-- **The suppressed path of a loop has internal vertices**, and the first one is the second
vertex of the first dart. -/
theorem head_interior_of_loop {x : KHalf G} (hl : (kernel G).vtx x = (kernel G).head x) :
    ∃ rest, interior G x = x.1.snd :: rest := by
  have hlen : (interior G x).length = (coreHE G).suppressLen x.1 := by
    simp [Kernel.interior, suppressInterior]
  rcases hk : (coreHE G).suppressLen x.1 with _ | k
  · exfalso
    have hh : ((kernel G).head x).1 = x.1.snd := by
      show (coreHE G).vtx ((coreHE G).suppressOpp x.1) = x.1.snd
      rw [suppressOpp, hk]
      rfl
    have hv : ((kernel G).vtx x).1 = x.1.fst := rfl
    exact G.ne_of_adj (x.1.adj.1) (by
      have := congrArg Subtype.val hl
      rw [hv, hh] at this
      exact this)
  · refine ⟨((List.range k).map fun i => (coreHE G).head ((coreHE G).arcSeq x.1 (i + 1))), ?_⟩
    simp only [Kernel.interior, suppressInterior, hk, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    rfl

end GraphLinear.KernelMachine
