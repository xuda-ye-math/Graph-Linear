import GraphLinear.KernelMachine.SeedBfs
import GraphLinear.KernelMachine.SeedNameMath
import GraphLinear.Routines.PeelScan

/-!
# The forest of the unfoldings of the retained candidates: the hypotheses of the machine

The facts about the kernel that the construction of the forest of the unfoldings on the machine
needs (`SeedBuild`): the model `SeedKernel.kmodel` fits the tables of the kernel arcs
(`fits_kmodel`); the flagged entries of the list of the candidates are the retained candidates
in increasing order (`roots_klist`, the list `retList`); every end vertex is a vertex
(`vx_lt`); the number of kernel arcs is at most `2 m` (`length_arcs_le`); and when the first
test passes, `(1 + Δ)` times the number of nodes of the forest is at most `n`
(`length_full_mul_le_of_firstTest`), so the forest fits into `n` cells and the queue works in
linear time.
-/

namespace GraphLinear.KernelMachine.SeedSetup

open Finset Decomp HEGraph Kernel SeedForest SeedKernel SeedBuild SeedNameMath Routines
  Structured

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ} {ℓ : ℕ}

/-! ### The model fits the tables -/

/-- **The model fits the tables of the kernel arcs.** -/
theorem fits_kmodel (hG : Peel.IsRowsOf G R) (ℓ : ℕ) :
    Fits n (arcs G R).length (kmodel G R ℓ) (koff G R) where
  out _ := rfl
  mono v := koff_mono G R (Nat.le_succ v)
  le v hv := koff_le_length G R (by omega)
  hd j hj := by
    simp only [kmodel, anum, atab, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some]
    exact ((kernel G).head _).1.2
  op j hj := by
    simp only [kmodel, anum, atab, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some]
    exact arcIdx_lt G hG _

/-- The end vertices of the nodes are vertices. -/
theorem vx_lt (hG : Peel.IsRowsOf G R) {xs : List ℕ} (hxs : ∀ x ∈ xs, x < n) :
    ∀ u ∈ (kmodel G R ℓ).full xs, u.vx < n := by
  intro u hu
  rw [Model.full_eq] at hu
  rcases List.mem_append.1 hu with hu | hu
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
    exact hxs x hx
  · obtain ⟨q, -, hu⟩ := List.mem_flatMap.1 hu
    unfold Model.kids at hu
    split_ifs at hu
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
      obtain ⟨hjA, -⟩ := (mem_out G R).1 (List.mem_filter.1 hj).1
      exact (fits_kmodel hG ℓ).hd j hjA
    · simp at hu

/-! ### The number of kernel arcs -/

theorem length_flatMap_blk_le (m : ℕ) :
    ((List.range m).flatMap (blk G R)).length ≤ Peel.ofs R m := by
  induction m with
  | zero => simp [Peel.ofs]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      Peel.ofs_succ]
    have : (blk G R m).length ≤ (R m).length := List.length_filterMap_le _ _
    omega

/-- **The number of kernel arcs is at most `2 m`.** -/
theorem length_arcs_le {es : List (Fin n × Fin n)} :
    (arcs G (rows es)).length ≤ 2 * es.length := by
  have hes2 : ∀ e ∈ Incidence.vals es, e.1 < n ∧ e.2 < n := by
    intro e he
    simp only [Incidence.vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  have hofs : Peel.ofs (rows es) n = 2 * es.length := by
    change Incidence.off _ n = _
    rw [Incidence.off_eq_length (Incidence.fst_mem_half hes2), Incidence.length_half]
    simp [Incidence.vals]
  have := length_flatMap_blk_le (G := G) (R := rows es) n
  rw [hofs] at this
  exact this

/-! ### The roots -/

/-- The retained candidates in increasing order. -/
noncomputable def retList (G : Graph n) [DecidableRel G.Adj] (ℓ : ℕ) : List (KVert G) :=
  ((candidates G ℓ).sort (· ≤ ·)).filter fun x => x ∈ retained G ℓ

theorem retList_nodup : (retList G ℓ).Nodup :=
  (Finset.sort_nodup _ _).filter _

theorem mem_retList {x : KVert G} : x ∈ retList G ℓ ↔ x ∈ retained G ℓ := by
  simp only [retList, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨retained_subset_candidates G ℓ h, h⟩⟩

theorem length_retList : (retList G ℓ).length = #(retained G ℓ) := by
  rw [← List.toFinset_card_of_nodup retList_nodup]
  congr 1
  ext x
  simp [mem_retList]

theorem kflags_vnum (S : Finset (KVert G)) (x : KVert G) :
    (kflags G S)[vnum G x]?.getD 0 = bit (x ∈ S) := by
  simp only [kflags, ktab, List.getElem?_ofFn, vnum, x.1.2, ↓reduceDIte, Option.getD_some]
  simp [onKernel, x.2]

/-- **The flagged candidates are the retained candidates**, in increasing order. -/
theorem roots_klist :
    roots (klist G (candidates G ℓ)) (kflags G (retained G ℓ))
        (klist G (candidates G ℓ)).length = (retList G ℓ).map (vnum G) := by
  rw [roots, List.take_length, klist, retList, List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp only [Function.comp_apply, kflags_vnum, ne_eq, bit_eq_zero_iff, not_not]

/-! ### The size of the forest -/

/-- **With the first test, the forest fits into `n` cells**: `(1 + Δ)` times the number of its
nodes is at most `n`. -/
theorem length_full_mul_le_of_firstTest (hG : Peel.IsRowsOf G R) (hF : FirstTest G ℓ) :
    ((kmodel G R ℓ).full ((retList G ℓ).map (vnum G))).length * (1 + kernelMaxDegree G) ≤ n := by
  have h1 := (kmodel G R ℓ).length_full_mul_le (length_out_le hG ℓ)
    ((retList G ℓ).map (vnum G))
  rw [List.length_map, length_retList] at h1
  have h2 : #(retained G ℓ) ≤ numCandidates G ℓ := card_le_card (retained_subset_candidates G ℓ)
  have h3 := (firstTest_iff G ℓ).1 hF
  rw [Fintype.card_fin] at h3
  have h4 : (1 + kernelMaxDegree G) ^ (seedRadius ℓ + 1) ≤
      (1 + kernelMaxDegree G) ^ (3 * seedRadius ℓ + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc _ ≤ #(retained G ℓ) * (1 + kernelMaxDegree G) ^ ((kmodel G R ℓ).r + 1) := h1
    _ ≤ numCandidates G ℓ * (1 + kernelMaxDegree G) ^ (3 * seedRadius ℓ + 2) :=
      Nat.mul_le_mul h2 h4
    _ ≤ n := h3

/-- The hypotheses of the names hold for the retained candidates. -/
theorem setup (hG : Peel.IsRowsOf G R) (hF : FirstTest G ℓ) : Setup G R ℓ (retList G ℓ) :=
  ⟨hG, retList_nodup, fun _ => mem_retList,
    (Nat.le_mul_of_pos_right _ (by omega)).trans (length_full_mul_le_of_firstTest hG hF)⟩

end GraphLinear.KernelMachine.SeedSetup
