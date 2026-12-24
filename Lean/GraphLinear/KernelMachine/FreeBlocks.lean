import GraphLinear.KernelMachine.FreeOrder

/-!
# The blocks of centres of the free trees

The list `freeCB` has, for every lead centre in the order of `freeOrd`, the centres of its tree,
the lead first. When the forest of the parents computed from the rounds is the rooted forest of
`freeMG G`, these blocks list every free centre once (`nodup_flatten_freeCB`,
`mem_flatten_freeCB_iff`), each block is the set of centres of one tree (`freeCB_block`), the
blocks come in nondecreasing order of the free codes of their trees (`pairwise_node_freeCB`) and
every block in nondecreasing order of the codes (`pairwise_code_freeCB`): the conditions of a
canonical traversal of a forest of free trees, for the free trees of `G`. The output list is
the list of these centres, each followed by its traversal (`freeOut_eq`).
-/

namespace GraphLinear.KernelMachine

open Finset Decomp Kernel Routines Forest Forest.RForest

/-- The blocks of the centres of the free trees, in the order of the trees. -/
def freeCB (n : ℕ) (R : ℕ → List ℕ) (kd : ℕ → ℕ) : List (List (Fin n)) :=
  (FreeOrder.leads n R kd (fPar n R kd) (fRk n R kd)).map (FreeOrder.blk n R kd (fPar n R kd))

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

section Blocks

variable (hR : Peel.IsRowsOf G R)
  (hF : fForest n R (ext0 (kind G)) = rootedForest (freeMG G))
include hR hF

omit hF in
theorem mem_leads_iff_lead (l : Fin n) :
    l.val ∈ FreeOrder.leads n R (ext0 (kind G)) (fPar n R (ext0 (kind G)))
        (fRk n R (ext0 (kind G))) ↔
      freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G))) l =
        true := by
  rw [FreeOrder.mem_leads_iff hR.symRows.lt fun v hv => fRk_lt hv]
  exact ⟨fun h => h.2, fun h => ⟨l.2, h⟩⟩

omit hF in
theorem exists_fin_of_mem_leads {v : ℕ}
    (hv : v ∈ FreeOrder.leads n R (ext0 (kind G)) (fPar n R (ext0 (kind G)))
      (fRk n R (ext0 (kind G)))) :
    ∃ l : Fin n, l.val = v ∧
      freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G))) l =
        true := by
  obtain ⟨hvn, hl⟩ := (FreeOrder.mem_leads_iff hR.symRows.lt (fun v hv => fRk_lt hv) v).1 hv
  exact ⟨⟨v, hvn⟩, rfl, hl⟩

omit hF in
theorem mem_freeCB_iff (t : List (Fin n)) :
    t ∈ freeCB n R (ext0 (kind G)) ↔ ∃ l : Fin n,
      freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G))) l =
        true ∧ FreeOrder.blk n R (ext0 (kind G)) (fPar n R (ext0 (kind G))) l = t := by
  rw [freeCB, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨l, rfl, hl⟩ := exists_fin_of_mem_leads hR hv
    exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, (mem_leads_iff_lead hR l).2 hl, rfl⟩

theorem mem_blk_iff {l : Fin n}
    (hl : freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G))) l =
      true) (x : Fin n) :
    x ∈ FreeOrder.blk n R (ext0 (kind G)) (fPar n R (ext0 (kind G))) l ↔
      x ∈ centresOf (freeGraph G) l := by
  rw [FreeOrder.blk, Peel.mem_finList, mem_freeBlk_iff hR hF hl]

theorem nodup_blk {l : Fin n}
    (hl : freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G))) l =
      true) : (FreeOrder.blk n R (ext0 (kind G)) (fPar n R (ext0 (kind G))) l).Nodup := by
  refine List.Nodup.of_map Fin.val ?_
  rw [FreeOrder.blk, Peel.map_val_finList fun u hu =>
    (mem_freeBlk hR.symRows.lt hl l.2 hu).1]
  exact nodup_freeBlk hR hF hl

/-- **Every free centre is listed once.** -/
theorem nodup_flatten_freeCB : (freeCB n R (ext0 (kind G))).flatten.Nodup := by
  refine List.nodup_flatten.2 ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := (mem_freeCB_iff hR t).1 ht
    exact nodup_blk hR hF hl
  · rw [freeCB, List.pairwise_map]
    refine (FreeOrder.nodup_leads hR.symRows.lt fun v hv => fRk_lt hv).pairwise_of_forall_ne
      fun v hv v' hv' hne => List.disjoint_left.2 fun {x} hx hx' => hne ?_
    obtain ⟨l, rfl, hl⟩ := exists_fin_of_mem_leads hR hv
    obtain ⟨l', rfl, hl'⟩ := exists_fin_of_mem_leads hR hv'
    have h1 := mem_centresOf.1 ((mem_blk_iff hR hF hl x).1 hx)
    have h2 := mem_centresOf.1 ((mem_blk_iff hR hF hl' x).1 hx')
    rw [eq_of_freeLead hR hF hl hl' (h1.2.trans h2.2.symm)]

/-- **The listed centres are the centres of the free trees.** -/
theorem mem_flatten_freeCB_iff (x : Fin n) :
    x ∈ (freeCB n R (ext0 (kind G))).flatten ↔
      x ∈ forestCentre (freeGraph G) ∧ IsFreeVertex G x := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨l, hl, rfl⟩ := (mem_freeCB_iff hR t).1 ht
    have h := mem_centresOf.1 ((mem_blk_iff hR hF hl x).1 hx)
    exact ⟨h.1, isFreeVertex_of_reachable h.2 ((freeLead_iff hR hF l).1 hl).1⟩
  · rintro ⟨hc, hf⟩
    obtain ⟨l, hl, hxl⟩ := exists_freeLead hR hF (fRk n R (ext0 (kind G))) hf hc
    exact ⟨_, (mem_freeCB_iff hR _).2 ⟨l, hl, rfl⟩, (mem_blk_iff hR hF hl x).2 hxl⟩

/-- **Every block is the set of the centres of one tree.** -/
theorem freeCB_block {t : List (Fin n)} (ht : t ∈ freeCB n R (ext0 (kind G))) :
    t ≠ [] ∧ ∀ a ∈ t, ∀ b, b ∈ t ↔
      b ∈ forestCentre (freeGraph G) ∧ (freeGraph G).Reachable a b := by
  obtain ⟨l, hl, rfl⟩ := (mem_freeCB_iff hR t).1 ht
  have hlc := ((freeLead_iff hR hF l).1 hl).2.1
  refine ⟨List.ne_nil_of_mem ((mem_blk_iff hR hF hl l).2 (mem_centresOf.2 ⟨hlc, .refl l⟩)),
    fun a ha b => ?_⟩
  rw [mem_blk_iff hR hF hl] at ha ⊢
  rw [mem_centresOf] at ha ⊢
  exact ⟨fun h => ⟨h.1, ha.2.symm.trans h.2⟩, fun h => ⟨h.1, ha.2.trans h.2⟩⟩

/-- **The blocks come in nondecreasing order of the free codes of their trees.** -/
theorem pairwise_node_freeCB :
    ((freeCB n R (ext0 (kind G))).map fun t =>
      node 0 ((t.map (rootedForest (freeMG G)).code : List (List ℕ)) :
        Multiset (List ℕ))).Pairwise (· ≤ ·) := by
  rw [freeCB, List.map_map, List.pairwise_map]
  refine (FreeOrder.pairwise_key_leads (R := R) (kd := ext0 (kind G))
    (par := fPar n R (ext0 (kind G))) (rk := fRk n R (ext0 (kind G)))).imp_of_mem
    fun {v v'} hv hv' hk => ?_
  obtain ⟨l, rfl, hl⟩ := exists_fin_of_mem_leads hR hv
  obtain ⟨l', rfl, hl'⟩ := exists_fin_of_mem_leads hR hv'
  exact node_le_node_of_key_le hR hF hl hl' hk

/-- **Every block comes in nondecreasing order of the codes.** -/
theorem pairwise_code_freeCB {t : List (Fin n)} (ht : t ∈ freeCB n R (ext0 (kind G))) :
    (t.map (rootedForest (freeMG G)).code).Pairwise (· ≤ ·) := by
  obtain ⟨l, hl, rfl⟩ := (mem_freeCB_iff hR t).1 ht
  exact pairwise_code_blk hR hF hl

omit hF in
/-- **The output list** is the list of the listed centres, each followed by its traversal. -/
theorem freeOut_eq :
    freeOut n R (ext0 (kind G)) (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G))) =
      ((freeCB n R (ext0 (kind G))).flatten.map Fin.val).flatMap
        (freeTr n (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G)))) := by
  have hb : (FreeOrder.leads n R (ext0 (kind G)) (fPar n R (ext0 (kind G)))
      (fRk n R (ext0 (kind G)))).flatMap
        (freeBlk (freePt R (ext0 (kind G)) (fPar n R (ext0 (kind G))))) =
      (freeCB n R (ext0 (kind G))).flatten.map Fin.val := by
    rw [freeCB, List.map_flatten, List.map_map, List.flatMap]
    congr 1
    refine List.map_congr_left fun v hv => ?_
    obtain ⟨l, rfl, hl⟩ := exists_fin_of_mem_leads hR hv
    rw [Function.comp_apply, FreeOrder.blk, Peel.map_val_finList fun u hu =>
      (mem_freeBlk hR.symRows.lt hl l.2 hu).1]
  rw [← hb]
  rfl

end Blocks

end GraphLinear.KernelMachine
