import GraphLinear.Forest.FreeForestCanonical

/-!
# Canonical traversals of forests of free trees exist

Every marked forest of free trees has a canonical traversal and hence an admissible canonical
labelling (records lem::forest): list the lead centres in nondecreasing order of the free codes
of their trees, replace each by the centres of its tree in nondecreasing order of their codes,
and traverse each centre canonically (`exists_freeForestCanonRel`). Hence marked forests of free
trees are isomorphic exactly when their multisets of tree codes agree (`iso_iff_treeCodes_eq`).
The `_of` forms take the statements on canonical traversals of rooted subtrees
(`exists_isCanonTrav`, `IsCanonTrav.nodup_mem`) as hypotheses.
-/

namespace GraphLinear.Forest

open Finset

variable {N : ℕ}

/-- A list sorted by a key in nondecreasing order. -/
theorem pairwise_mergeSort_key {α β : Type*} [LinearOrder β] (key : α → β) (l : List α) :
    (l.mergeSort fun a b => decide (key a ≤ key b)).Pairwise fun a b => key a ≤ key b := by
  refine (List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b)) ?_ ?_ l).imp
    fun h => of_decide_eq_true h
  · intro a b c hab hbc
    simp only [decide_eq_true_eq] at hab hbc ⊢
    exact hab.trans hbc
  · intro a b
    simpa using le_total (key a) (key b)

/-- Every marked forest of free trees has a canonical traversal, which enumerates the vertices
once, given canonical traversals of rooted subtrees. -/
theorem exists_isFreeForestTrav_of
    (htrav : ∀ F : RForest N, F.Acyclic → ∀ v, ∃ τ, F.IsCanonTrav v τ)
    (hnm : ∀ F : RForest N, F.Acyclic → ∀ v τ, F.IsCanonTrav v τ →
      τ.Nodup ∧ (∀ w, w ∈ τ ↔ w ∈ F.desc v) ∧ τ.head? = some v)
    {X : MGraph N} (hX : X.graph.IsAcyclic) :
    ∃ τ, IsFreeForestTrav X τ ∧ τ.Nodup ∧ ∀ v, v ∈ τ := by
  classical
  set G := X.graph
  set F := rootedForest X
  obtain ⟨hF, hroots⟩ := rootedForest_spec hX
  choose trav htr using htrav F hF
  set Ls := (leadCentres G).toList.mergeSort fun a b => decide (treeCode X a ≤ treeCode X b)
  set block : Fin N → List (Fin N) := fun l =>
    (centresOf G l).toList.mergeSort fun a b => decide (F.code a ≤ F.code b)
  have hmemb : ∀ l a, a ∈ block l ↔ a ∈ centresOf G l := fun l a => by
    simp [block]
  have hndb : ∀ l, (block l).Nodup := fun l =>
    (List.mergeSort_perm _ _).nodup_iff.2 (nodup_toList _)
  have hmemL : ∀ l, l ∈ Ls ↔ l ∈ leadCentres G := fun l => by simp [Ls]
  have hndL : Ls.Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (nodup_toList _)
  set cs := Ls.map block
  have hcs : ∀ t, t ∈ cs ↔ ∃ l ∈ leadCentres G, block l = t := fun t => by
    simp only [cs, List.mem_map, hmemL]
  have hflat : ∀ c, c ∈ cs.flatten ↔ c ∈ forestCentre G := by
    intro c
    rw [List.mem_flatten]
    constructor
    · rintro ⟨t, ht, hc⟩
      obtain ⟨l, -, rfl⟩ := (hcs t).1 ht
      exact (mem_centresOf.1 ((hmemb l c).1 hc)).1
    · intro hc
      obtain ⟨l, hl, hr⟩ := exists_mem_leadCentres G c
      exact ⟨block l, (hcs _).2 ⟨l, hl, rfl⟩, (hmemb l c).2 (mem_centresOf.2 ⟨hc, hr.symm⟩)⟩
  have hB : IsCentreBlocks G cs := by
    refine ⟨?_, hflat, fun t ht => ?_⟩
    · refine List.nodup_flatten.2 ⟨fun t ht => ?_, ?_⟩
      · obtain ⟨l, -, rfl⟩ := (hcs t).1 ht
        exact hndb l
      · refine List.pairwise_map.2 (hndL.pairwise_of_forall_ne fun l hl l' hl' hne => ?_)
        refine List.disjoint_left.2 fun {a} ha ha' => hne ?_
        rw [hmemb, mem_centresOf] at ha ha'
        exact eq_of_mem_leadCentres ((hmemL l).1 hl) ((hmemL l').1 hl') (ha.2.trans ha'.2.symm)
    · obtain ⟨l, hl, rfl⟩ := (hcs t).1 ht
      have hlC := (mem_leadCentres.1 hl).1
      refine ⟨List.ne_nil_of_mem ((hmemb l l).2 (mem_centresOf.2 ⟨hlC, .refl l⟩)),
        fun a ha b => ?_⟩
      rw [hmemb, mem_centresOf] at ha ⊢
      exact ⟨fun h => ⟨h.1, ha.2.symm.trans h.2⟩, fun h => ⟨h.1, ha.2.trans h.2⟩⟩
  have hcode_block : ∀ l, node 0 ((block l).map F.code : Multiset (List ℕ)) = treeCode X l := by
    intro l
    rw [treeCode, ← Multiset.map_coe,
      Multiset.coe_eq_coe.2 (List.mergeSort_perm (centresOf G l).toList _), coe_toList]
  set ts := cs.map fun t => (t.map trav).flatten
  have hτ : ts.flatten = (cs.flatten.map trav).flatten := by
    rw [List.map_flatten, List.flatten_flatten, List.map_map]
    rfl
  have hnm' : List.Forall₂ (fun r u => u.Nodup ∧ ∀ w, w ∈ u ↔ w ∈ F.desc r) cs.flatten
      (cs.flatten.map trav) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun r _ =>
      ⟨(hnm F hF r _ (htr r)).1, (hnm F hF r _ (htr r)).2.1⟩)
  obtain ⟨hnd, hmem⟩ := RForest.nodup_flatten_of_forall₂ hF hB.1
    (fun r hr => hroots ▸ (hflat r).1 hr) hnm'
  refine ⟨ts.flatten, ⟨cs, ts, hB.1, hflat, hB.2.2, ?_, ?_, rfl⟩, hτ ▸ hnd, fun v => ?_⟩
  · have : (cs.map fun t => node 0 (t.map F.code : Multiset (List ℕ))) = Ls.map (treeCode X) := by
      rw [List.map_map]
      exact List.map_congr_left fun l _ => hcode_block l
    rw [this]
    exact List.pairwise_map.2 (pairwise_mergeSort_key (treeCode X) _)
  · refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun t ht => ⟨?_, t.map trav,
      List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun r _ => htr r), rfl⟩)
    obtain ⟨l, -, rfl⟩ := (hcs t).1 ht
    exact List.pairwise_map.2 (pairwise_mergeSort_key F.code _)
  · rw [hτ, hmem]
    obtain ⟨r, ⟨hr, hv⟩, -⟩ := RForest.existsUnique_root_mem_desc hF v
    exact ⟨r, (hflat r).2 (hroots ▸ hr), hv⟩

/-- Every marked forest of free trees has an admissible canonical labelling, given canonical
traversals of rooted subtrees. -/
theorem exists_freeForestCanonRel_of
    (htrav : ∀ F : RForest N, F.Acyclic → ∀ v, ∃ τ, F.IsCanonTrav v τ)
    (hnm : ∀ F : RForest N, F.Acyclic → ∀ v τ, F.IsCanonTrav v τ →
      τ.Nodup ∧ (∀ w, w ∈ τ ↔ w ∈ F.desc v) ∧ τ.head? = some v)
    {X : MGraph N} (hX : X.graph.IsAcyclic) : ∃ π, freeForestCanonRel X π := by
  obtain ⟨τ, hτ, hnd, hall⟩ := exists_isFreeForestTrav_of htrav hnm hX
  obtain ⟨π, hπ⟩ := exists_travLabels hnd hall
  exact ⟨π, hX, τ, hτ, hπ⟩

/-- Every marked forest of free trees has an admissible canonical labelling. -/
theorem exists_freeForestCanonRel {X : MGraph N} (hX : X.graph.IsAcyclic) :
    ∃ π, freeForestCanonRel X π :=
  exists_freeForestCanonRel_of (fun _ hF v => RForest.exists_isCanonTrav hF v)
    (fun _ hF _ _ h => RForest.IsCanonTrav.nodup_mem hF h) hX

/-- Marked forests of free trees are isomorphic exactly when their multisets of tree codes
agree. -/
theorem iso_iff_treeCodes_eq {X Y : MGraph N} (hX : X.graph.IsAcyclic)
    (hY : Y.graph.IsAcyclic) :
    (∃ σ : Equiv.Perm (Fin N), σ • X = Y) ↔ treeCodes X = treeCodes Y :=
  iso_iff_treeCodes_eq_of (fun _ hF v => RForest.isCode_code hF v)
    (fun _ hF _ _ h => RForest.IsCanonTrav.nodup_mem hF h)
    (fun _ _ hF hF' _ _ _ _ h h' => RForest.labelled_eq_iff hF hF' h h')
    (fun _ hX => exists_freeForestCanonRel hX) hX hY

end GraphLinear.Forest
