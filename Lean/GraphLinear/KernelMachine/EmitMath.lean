import GraphLinear.Kernel.Partition
import GraphLinear.KernelMachine.Arcs
import GraphLinear.KernelMachine.EmitBody
import GraphLinear.KernelMachine.Functional
import GraphLinear.Routines.CoreRun

/-!
# The labelling of the kernel procedure: the sizes of the pieces

The facts about the lists stored in the arrays that the stage `emit` reads, for rows `R` that
list the neighbours of every vertex once and an admissible path list `P`:

* the branch list has `#(branchSet G)` entries (`length_branchList`);
* every kernel arc or its reverse, not both, is in `P`, so `2 |P|` is the number of kernel arcs
  (`two_mul_length_pathList`), and a sum over the kernel arcs is a sum over `P` of the values at
  an arc and its reverse (`sum_arcs_eq`);
* the internal vertices of the paths of `P` are distinct (`nodup_pathInteriors`), so the lists of
  internal vertices of all kernel arcs have total length at most `2 n` (`ints_flatten_le`);
* the canonical traversals of the decorated trees at the core vertices are disjoint, so their
  total length is at most `n` (`trs_flatten_le`);
* there are at most `2 m` kernel arcs for `m` edges (`length_arcs_le`).
-/

namespace GraphLinear.KernelMachine.Emit

open Finset Decomp HEGraph Kernel Routines Structured Structured.Incidence

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The branch list has one entry for every branch vertex. -/
theorem length_branchList (loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k)) (ℓ : ℕ) :
    (branchList G loc ℓ).length = #(branchSet G) := by
  obtain ⟨hnd, hall⟩ := branchList_nodup G loc ℓ
  rw [← List.toFinset_card_of_nodup hnd, Finset.eq_univ_of_forall fun x => List.mem_toFinset.2
    (hall x), Finset.card_univ]
  exact Fintype.card_of_subtype (branchSet G) fun v => (kept_iff_mem_branchSet G v).symm

variable {G}

/-- **A sum over the kernel arcs is a sum over an admissible path list** of the values at an arc
and at its reverse. -/
theorem sum_arcs_eq {B : List (KVert G)} {P : List (KHalf G)} (hP : IsPathList G B P)
    (f : KHalf G → ℕ) :
    ∑ h, f h = (P.map fun h => f h + f ((kernel G).opp h)).sum := by
  classical
  have hinj : Function.Injective (kernel G).opp := fun x y e => by
    rw [← (kernel G).opp_opp x, e, (kernel G).opp_opp]
  have hc : univ \ P.toFinset = P.toFinset.image (kernel G).opp := by
    ext h
    simp only [mem_sdiff, mem_univ, true_and, List.mem_toFinset, mem_image]
    constructor
    · intro hh
      refine ⟨(kernel G).opp h, ?_, (kernel G).opp_opp h⟩
      by_contra ho
      exact hh ((hP.2.1 h).2 ho)
    · rintro ⟨g, hg, rfl⟩
      exact (hP.2.1 g).1 hg
  rw [← Finset.sum_sdiff (Finset.subset_univ P.toFinset), hc, Finset.sum_image
    fun x _ y _ e => hinj e, List.sum_map_add, ← List.sum_toFinset _ hP.1,
    ← List.sum_toFinset _ hP.1, add_comm]

/-- Twice the length of an admissible path list is the number of kernel arcs. -/
theorem two_mul_length_pathList {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) {B : List (KVert G)}
    {P : List (KHalf G)} (hP : IsPathList G B P) : 2 * P.length = (arcs G R).length := by
  obtain ⟨hnd, hall⟩ := arcs_spec G hG
  have h := sum_arcs_eq hP fun _ => 1
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Finset.card_univ, ← Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (hall x),
    List.toFinset_card_of_nodup hnd] at h
  rw [h]
  simp [mul_comm]

/-- The internal vertices of the paths of an admissible path list are distinct. -/
theorem nodup_pathInteriors {B : List (KVert G)} {P : List (KHalf G)} (hP : IsPathList G B P) :
    (P.map (interior G)).flatten.Nodup :=
  nodup_flatten_map hP.1 (fun h _ => (interior_spec G h).1) fun h hh h' hh' v hv hv' => by
    rcases interior_unique G hv hv' with rfl | rfl
    · rfl
    · exact absurd hh' ((hP.2.1 h).1 hh)

/-- The paths of an admissible path list have at most `n` internal vertices in all. -/
theorem pathInteriors_length_le {B : List (KVert G)} {P : List (KHalf G)}
    (hP : IsPathList G B P) : (P.map (interior G)).flatten.length ≤ n := by
  have := (nodup_pathInteriors hP).length_le_card
  rwa [Fintype.card_fin] at this

/-- The lists of internal vertices of all kernel arcs have total length at most `2 n`. -/
theorem ints_flatten_le {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) {B : List (KVert G)}
    {P : List (KHalf G)} (hP : IsPathList G B P) : (ints G R).flatten.length ≤ 2 * n := by
  classical
  obtain ⟨hnd, hall⟩ := arcs_spec G hG
  have e1 : (ints G R).flatten.length = ∑ h, (interior G h).length := by
    rw [List.length_flatten, ints, List.map_map, ← Finset.eq_univ_of_forall
      fun x => List.mem_toFinset.2 (hall x), List.sum_toFinset _ hnd]
    simp [Function.comp_def]
  have e2 := sum_arcs_eq hP fun h => (interior G h).length
  simp only [interior_opp, List.length_reverse] at e2
  have e3 : (P.map fun h => (interior G h).length + (interior G h).length).sum =
      2 * (P.map (interior G)).flatten.length := by
    rw [List.length_flatten, List.map_map, List.sum_map_add, two_mul]
    rfl
  have := pathInteriors_length_le hP
  omega

variable (G)

/-- The family of the traversals of the decorated trees has one list for every vertex. -/
theorem length_trs : (trs G).length = n := by simp [trs]

/-- The traversal of the decorated tree at a core vertex. -/
theorem trs_getD {v : Fin n} (hv : v ∈ core G) :
    (trs G).getD v.val [] = (trav (decoForest G) n v).map Fin.val := by
  unfold trs
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp [hv]

theorem lt_of_mem_trs {l : List ℕ} (hl : l ∈ trs G) {x : ℕ} (hx : x ∈ l) : x < n := by
  rw [trs, List.mem_ofFn] at hl
  obtain ⟨v, rfl⟩ := hl
  split_ifs at hx
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact y.2
  · simp at hx

/-- **The traversals of the decorated trees at the core vertices are disjoint**: their total
length is at most `n`. -/
theorem trs_flatten_le
    (hT : ∀ v ∈ core G, (decoForest G).IsCanonTrav v (trav (decoForest G) n v)) :
    (trs G).flatten.length ≤ n := by
  classical
  let f : Fin n → List (Fin n) := fun v => if v ∈ core G then trav (decoForest G) n v else []
  have e : trs G = (List.finRange n).map fun v => (f v).map Fin.val := by
    rw [trs, List.ofFn_eq_map]
    refine List.map_congr_left fun v _ => ?_
    simp only [f]
    split_ifs <;> rfl
  have hnd : ((List.finRange n).map f).flatten.Nodup := by
    refine nodup_flatten_map (List.nodup_finRange n) (fun v _ => ?_) fun v _ v' _ x hx hx' => ?_
    · simp only [f]
      split_ifs with h
      · exact ((hT v h).nodup_mem (decoForest_acyclic G)).1
      · exact List.nodup_nil
    · simp only [f] at hx hx'
      split_ifs at hx hx' with h h'
      · exact eq_of_eq_or_isAttachedAt h h' ((mem_of_isCanonTrav h (hT v h) x).1 hx)
          ((mem_of_isCanonTrav h' (hT v' h') x).1 hx')
      all_goals simp at hx hx'
  have hl : (trs G).flatten.length = ((List.finRange n).map f).flatten.length := by
    rw [e, List.length_flatten, List.length_flatten, List.map_map, List.map_map]
    simp [Function.comp_def]
  have := hnd.length_le_card
  rw [Fintype.card_fin] at this
  omega

/-- There are at most `2 m` kernel arcs. -/
theorem length_arcs_le (es : List (Fin n × Fin n)) :
    (arcs G (rows es)).length ≤ 2 * es.length := by
  have key : ∀ k, ((List.range k).flatMap fun v => (rows es v).filterMap (arc? G v)).length ≤
      Peel.ofs (rows es) k := by
    intro k
    induction k with
    | zero => simp [Peel.ofs]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, Peel.ofs_succ]
      have := List.length_filterMap_le (arc? G k) (rows es k)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      omega
  have hes2 : ∀ e ∈ vals es, e.1 < n ∧ e.2 < n := by
    intro e he
    simp only [vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  have hofs : Peel.ofs (rows es) n = 2 * es.length := by
    rw [rows, Peel.ofs_row, off_eq_length (fst_mem_half hes2), length_half]
    simp [vals]
  exact (key n).trans hofs.le

theorem length_ints (R : ℕ → List ℕ) : (ints G R).length = (arcs G R).length := by simp [ints]

theorem lt_of_mem_ints {R : ℕ → List ℕ} {l : List ℕ} (hl : l ∈ ints G R) {x : ℕ} (hx : x ∈ l) :
    x < n := by
  simp only [ints, List.mem_map] at hl
  obtain ⟨h, -, rfl⟩ := hl
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact y.2

/-- The internal vertices of the arc with a given index. -/
theorem ints_getD_arcIdx {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) (h : KHalf G) :
    (ints G R).getD (arcIdx G R h) [] = (interior G h).map Fin.val := by
  have hlt := arcIdx_lt G hG h
  rw [List.getD_eq_getElem _ _ (by simpa [ints] using hlt)]
  simp only [ints, List.getElem_map, arcIdx, List.getElem_idxOf]

/-- **The five pieces read from the arrays form the traversal** of the decorated trees `trav`,
the branch list `B`, the path list `P` and the blocks `Lc`, `Lf`. -/
theorem travOf_eq {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) (B : List (KVert G))
    (P : List (KHalf G)) (Lc Lf : List (Fin n)) :
    travOf (trs G) (ints G R) (B.map (vnum G)) (P.map (arcIdx G R)) (Lc.map Fin.val)
        (Lf.map Fin.val) =
      (B.map Subtype.val ++ (B.map fun b => (trav (decoForest G) n b.1).tail).flatten ++
        (P.map fun h => ((interior G h).map (trav (decoForest G) n)).flatten).flatten ++ Lc ++
          Lf).map Fin.val := by
  simp only [travOf, pathTrees, List.map_append, List.map_flatten, List.map_map]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·) rfl ?_) ?_) rfl) rfl
  · refine congrArg List.flatten (List.map_congr_left fun b _ => ?_)
    simp only [Function.comp_apply, vnum, trs_getD G (kVert_mem_core G b), List.drop_one,
      List.map_tail]
  · refine congrArg List.flatten (List.map_congr_left fun h _ => ?_)
    simp only [Function.comp_apply, ints_getD_arcIdx G hG h, List.map_map, List.map_flatten]
    congr 1
    refine List.map_congr_left fun u hu => ?_
    exact trs_getD G ((interior_spec G h).2 u hu).1

variable {G}

/-- The labels of a traversal that lists every vertex once are the words of the labelling read
off the traversal. -/
theorem tab_labOf_eq_permWords {τ : List (Fin n)} (hnd : τ.Nodup) {π : Equiv.Perm (Fin n)}
    (hπ : Forest.TravLabels τ π) : tab n (labOf (τ.map Fin.val)) = Input.permWords π := by
  rw [Input.permWords, List.ofFn_eq_map, tab, ← List.map_coe_finRange_eq_range, List.map_map]
  refine List.map_congr_left fun v _ => ?_
  have hnd' : (τ.map Fin.val).Nodup := hnd.map Fin.val_injective
  have h1 : (τ.map Fin.val)[(π v : ℕ)]? = some v.val := by
    rw [List.getElem?_map, hπ v]
    rfl
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 h1
  have hmem : v.val ∈ τ.map Fin.val := he ▸ List.getElem_mem hlt
  simp only [Function.comp_apply]
  rw [labOf_eq_idxOf hnd' _ hmem, ← he, hnd'.idxOf_getElem]

end GraphLinear.KernelMachine.Emit
