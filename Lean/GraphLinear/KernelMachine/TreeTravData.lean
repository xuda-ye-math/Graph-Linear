import GraphLinear.KernelMachine.TreeTravSpec
import GraphLinear.KernelMachine.TreeTravWalk

/-!
# The data of the walk of the decorated trees

The walk of the stage `treeTrav` (`TreeTrav.walk_wp`) is instantiated with the decoration
forest of a graph: the traversals `trTr G u` and the sorted children `trKs G u` of the vertices
`u < n`. The arrays of the branch give its inputs:

* `trTr_eq`, `trKs_lt`, `length_trTr_le`: the recursion of the traversals;
* `blocks_trKs`: the stable sort of the vertices by level rank and then by parent number lists
  the children of every vertex as one block (`TreeTrav.Blocks`);
* `fam_eq_trs`, `countOf_eq`: the family written by the walk is `trs G`, and the count of the
  vertices in the core or with a parent is its total length.
-/

namespace GraphLinear.KernelMachine

open Finset Decomp HEGraph Kernel Routines Structured Structured.Incidence

namespace TreeTrav

theorem ofFn_eq_tab {n : ℕ} (f : Fin n → ℕ) : List.ofFn f = tab n (ext0 f) := by
  rw [List.ofFn_eq_map, tab, ← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun v _ => (ext0_val f v).symm

end TreeTrav

open TreeTrav

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The traversal of the decorated tree at a number (empty from `n` on). -/
noncomputable def trTr (u : ℕ) : List ℕ :=
  if h : u < n then (trav (decoForest G) n ⟨u, h⟩).map Fin.val else []

/-- The sorted children of a number in the decoration forest (empty from `n` on). -/
noncomputable def trKs (u : ℕ) : List ℕ :=
  if h : u < n then (kids (decoForest G) ⟨u, h⟩).map Fin.val else []

theorem trTr_val (v : Fin n) : trTr G v = (trav (decoForest G) n v).map Fin.val := by
  simp [trTr]

theorem trTr_eq {u : ℕ} (hu : u < n) : trTr G u = u :: (trKs G u).flatMap (trTr G) := by
  simp only [trTr, trKs, hu, ↓reduceDIte]
  rw [trav_full (decoForest_acyclic G), List.map_cons, List.map_flatMap, List.flatMap_map]
  exact congrArg _ (List.flatMap_congr fun c _ => (trTr_val G c).symm)

theorem trKs_lt {u : ℕ} (_ : u < n) {x : ℕ} (hx : x ∈ trKs G u) : x < n := by
  unfold trKs at hx
  split_ifs at hx
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
  exact c.2

theorem length_trTr_le (u : ℕ) : (trTr G u).length ≤ n := by
  unfold trTr
  split_ifs with h
  · rw [List.length_map]
    have := ((isCanonTrav_trav G ⟨u, h⟩).nodup_mem (decoForest_acyclic G)).1.length_le_card
    simpa using this
  · simp

theorem dpar_lt (i : ℕ) : ext0 (dpar G) i < n + 1 := by
  unfold ext0 dpar
  split_ifs with h
  · cases (decoForest G).parent ⟨i, h⟩ with
    | none => simp
    | some u => simp
  · omega

theorem levelRank_lt {i : ℕ} (hi : i < n) : ext0 (decoForest G).levelRank i < n := by
  rw [show i = (⟨i, hi⟩ : Fin n).val from rfl, ext0_val]
  exact ((decoForest G).levelRank_lt_card _).trans_le ((Finset.card_le_univ _).trans (by simp))

/-- **The children are blocks of the stable sort**: the vertices sorted by level rank and then
stably by parent number, with the ends of the blocks of the parent numbers. -/
theorem blocks_trKs :
    Blocks (tab (n + 1) fun c => off (keyed (ext0 (dpar G))
        (sortIdx (ext0 (decoForest G).levelRank) n n)) (c + 1))
      (csort (ext0 (dpar G)) (n + 1) (sortIdx (ext0 (decoForest G).levelRank) n n))
      (trKs G) n := by
  set L₂ := sortIdx (ext0 (decoForest G).levelRank) n n with hL₂
  set H := keyed (ext0 (dpar G)) L₂ with hH
  have hk₂ : ∀ i < n, ext0 (decoForest G).levelRank i < n := fun i hi => levelRank_lt G hi
  have hL₂l : L₂.length = n := length_sortIdx hk₂
  have hH1 : ∀ p ∈ H, p.1 < n + 1 := fun p hp => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    exact dpar_lt G x
  have hrow : ∀ u (hu : u < n), row H (u + 1) = trKs G u := fun u hu => by
    rw [hH, row_keyed]
    simp only [trKs, hu, ↓reduceDIte]
    rw [kids_eq_filter (K₂ := n) _ hk₂]
    rfl
  intro u hu
  have hdeg : deg H (u + 1) = (trKs G u).length := by rw [deg, hrow u hu]
  have hOl : (csort (ext0 (dpar G)) (n + 1) L₂).length = n := by
    rw [length_csort fun x _ => dpar_lt G x, hL₂l]
  refine ⟨by simp; omega, ?_, ?_, fun j hj => ?_⟩
  · rw [getD_tab _ (by omega), getD_tab _ (by omega), off_succ, hdeg]
  · rw [getD_tab _ (by omega), hOl]
    have := off_le_length hH1 (v := u + 1 + 1) (by omega)
    rwa [hH, length_keyed, hL₂l] at this
  · rw [getD_tab _ (by omega), csort_eq_rows, ← hH,
      getElem?_flatMap_row (by omega) (by rw [hdeg]; exact hj), hrow u hu]

/-- The family written by the walk is the family of the traversals at the core vertices. -/
theorem fam_eq_trs : fam (ext0 fun v => coreDeg G v) (trTr G) n = trs G := by
  refine List.ext_getElem (by simp [fam, trs]) fun i h₁ h₂ => ?_
  have hi : i < n := by simpa [fam] using h₁
  rw [getElem_fam]
  simp only [trs, List.getElem_ofFn]
  have e1 : ext0 (fun v => coreDeg G v) i = coreDeg G ⟨i, hi⟩ := by simp [ext0, hi]
  have e2 : trTr G i = (trav (decoForest G) n ⟨i, hi⟩).map Fin.val := by simp [trTr, hi]
  rw [e1, e2]
  by_cases hc : (⟨i, hi⟩ : Fin n) ∈ core G
  · have : coreDeg G ⟨i, hi⟩ ≠ 0 := by
      have := two_le_coreDeg G hc
      omega
    simp [hc, this]
  · simp [hc, coreDeg_eq_zero G hc]

/-- The count of the vertices in the core or with a parent is the total length of the
traversals. -/
theorem countOf_eq :
    countOf (ext0 fun v => coreDeg G v) (ext0 (dpar G)) n = (trs G).flatten.length := by
  rw [length_flatten_trs, card_filter, countOf, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ext0_val, ext0_val]
  have : coreDeg G v ≠ 0 ↔ v ∈ core G :=
    ⟨mem_core_of_coreDeg_ne_zero G, fun hc => by have := two_le_coreDeg G hc; omega⟩
  simp only [this]

end GraphLinear.KernelMachine
