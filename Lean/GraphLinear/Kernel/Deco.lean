import GraphLinear.Core.Exterior
import GraphLinear.Core.Iso
import GraphLinear.Forest.CanonTrav
import GraphLinear.Forest.RootSet

/-!
# The decoration forest of the kernel procedure

`kernel prop::completion` step 2 roots "one rooted tree at each core vertex": the decoration
graph (all edges except those inside the `2`-core) is a forest, and each of its trees contains at
most one core vertex (`eq_of_decoGraph_reachable`). Rooting it at the core (`decoForest`) makes
every core vertex a root whose subtree is the vertex with the trees attached to it
(`mem_desc_decoForest`); every other vertex of an attached tree has as parent its neighbour closer
to the core; the vertices of the free trees are roots without children. The forest is acyclic and
equivariant. The depth-`0` rank of a core vertex (`coreRank`) is the rank of its code among the
codes of the core vertices.
-/

namespace GraphLinear.Kernel

open Finset Decomp

section General

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Along a walk of the decoration graph that ends at a core vertex `w`, the start is attached at
`w` when it lies outside the core and equals `w` when it lies in the core. -/
theorem decoWalk_spec : ∀ {u w : V} (_ : (decoGraph G).Walk u w), w ∈ core G →
    (u ∉ core G → IsAttachedAt G u w) ∧ (u ∈ core G → u = w)
  | _, _, .nil, hw => ⟨fun hu => absurd hw hu, fun _ => rfl⟩
  | u, _, @SimpleGraph.Walk.cons _ _ _ b _ hab p, hw => by
    obtain ⟨ih1, ih2⟩ := decoWalk_spec p hw
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · by_cases hb : b ∈ core G
      · rw [← ih2 hb]
        exact ⟨ha, hb, u, SimpleGraph.Reachable.refl u, hab.1⟩
      · obtain ⟨-, hw', y, hby, hyw⟩ := ih1 hb
        have hext : (extGraph G).Adj u b := ⟨hab.1, ha, hb⟩
        exact ⟨ha, hw', y, hext.reachable.trans hby, hyw⟩
    · have hb : b ∉ core G := fun hb => hab.2 ⟨ha, hb⟩
      exact isAttachedAt_unique G ⟨hb, ha, b, SimpleGraph.Reachable.refl b, hab.1.symm⟩ (ih1 hb)

/-- A vertex outside the core that is joined to a core vertex in the decoration graph is attached
at it. -/
theorem isAttachedAt_of_reachable {u w : V} (hu : u ∉ core G) (hw : w ∈ core G)
    (h : (decoGraph G).Reachable u w) : IsAttachedAt G u w := by
  obtain ⟨p⟩ := h
  exact (decoWalk_spec G p hw).1 hu

/-- Every tree of the decoration graph contains at most one core vertex. -/
theorem eq_of_decoGraph_reachable {c c' : V} (hc : c ∈ core G) (hc' : c' ∈ core G)
    (h : (decoGraph G).Reachable c c') : c = c' := by
  obtain ⟨p⟩ := h
  exact (decoWalk_spec G p hc').2 hc

/-- A vertex attached at a core vertex is joined to it in the decoration graph. -/
theorem IsAttachedAt.decoReachable {x c : V} (h : IsAttachedAt G x c) :
    (decoGraph G).Reachable x c := by
  obtain ⟨hx, -, y, hxy, hyc⟩ := h
  have hy : y ∉ core G := outGraph_reachable_notMem G hxy hx
  have hle : extGraph G ≤ decoGraph G := fun _ _ h => ⟨h.1, fun h' => h.2.1 h'.1⟩
  have hadj : (decoGraph G).Adj y c := ⟨hyc, fun h' => hy h'.1⟩
  exact (hxy.mono hle).trans hadj.reachable

/-- The vertices joined to a core vertex `c` in the decoration graph are `c` and the vertices
attached at `c`. -/
theorem decoGraph_reachable_iff {c : V} (hc : c ∈ core G) (v : V) :
    (decoGraph G).Reachable v c ↔ v = c ∨ IsAttachedAt G v c := by
  constructor
  · intro h
    by_cases hv : v ∈ core G
    · exact Or.inl (eq_of_decoGraph_reachable G hv hc h)
    · exact Or.inr (isAttachedAt_of_reachable G hv hc h)
  · rintro (rfl | h)
    · rfl
    · exact IsAttachedAt.decoReachable G h

/-- A vertex outside the core is free exactly when its tree in the decoration graph contains no
core vertex. -/
theorem isFreeVertex_iff {v : V} (hv : v ∉ core G) :
    IsFreeVertex G v ↔ ¬ ∃ c ∈ core G, (decoGraph G).Reachable v c := by
  constructor
  · rintro ⟨-, hfree⟩ ⟨c, hc, hr⟩
    exact hfree c (isAttachedAt_of_reachable G hv hc hr)
  · intro h
    exact ⟨hv, fun c hatt => h ⟨c, hatt.2.1, IsAttachedAt.decoReachable G hatt⟩⟩

end General

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

open scoped Classical in
/-- The vertices of the components of `G` that contain a pure cycle: the pure cycles with the
trees attached to them. -/
noncomputable def cycPart : Finset (Fin n) :=
  univ.filter fun v => ∃ c, IsCycleVertex G c ∧ G.Reachable v c

open scoped Classical in
/-- The vertices of the free trees. -/
noncomputable def freePart : Finset (Fin n) := univ.filter (IsFreeVertex G)

theorem mem_cycPart {v : Fin n} : v ∈ cycPart G ↔ ∃ c, IsCycleVertex G c ∧ G.Reachable v c := by
  classical
  simp [cycPart]

theorem mem_freePart {v : Fin n} : v ∈ freePart G ↔ IsFreeVertex G v := by
  classical
  simp [freePart]

/-- The decoration forest (`kernel prop::completion` step 2, "one rooted tree at each core
vertex"): the forest `Forest.rootAt` of the decoration graph with the root set `C`. Every core
vertex is a root, and every other vertex of an attached tree has as parent its neighbour closer to
the core; the vertices of free trees are roots without children (the free trees are labelled
separately). All marks are `1` (`rootAt` shifts the zero marks). The subtree of a core vertex is
the vertex with all the trees attached to it. -/
noncomputable def decoForest : Forest.RForest n :=
  Forest.rootAt (decoGraph G) (fun _ => 0) (core G)

/-- The core meets every tree of the decoration graph at most once. -/
theorem core_meets_decoGraph :
    ∀ c ∈ core G, ∀ c' ∈ core G, (decoGraph G).Reachable c c' → c = c' :=
  fun _ hc _ hc' h => eq_of_decoGraph_reachable G hc hc' h

/-- The decoration forest has no cycle of parent pointers. -/
theorem decoForest_acyclic : (decoForest G).Acyclic :=
  Forest.rootAt_acyclic _ _

/-- Its roots are the core vertices and the vertices of the free trees. -/
theorem decoForest_roots : (decoForest G).roots = core G ∪ freePart G := by
  ext v
  rw [decoForest, Forest.mem_roots_rootAt, mem_union, mem_freePart]
  by_cases hv : v ∈ core G
  · simp [hv]
  · simp only [hv, false_or]
    exact (isFreeVertex_iff G hv).symm

/-- The parent of a vertex outside the core is its unique neighbour in the decoration graph that
is closer to the core. -/
theorem decoForest_parent_eq_some_iff (v w : Fin n) :
    (decoForest G).parent v = some w ↔
      v ∉ core G ∧ (decoGraph G).Adj v w ∧
        Forest.setDist (decoGraph G) (core G) w < Forest.setDist (decoGraph G) (core G) v :=
  Forest.rootAt_parent_eq_some_iff_of_meets (decoGraph_isAcyclic G) (core_meets_decoGraph G) _ v w

/-- The subtree of a core vertex consists of the vertex and the vertices attached to it. -/
theorem mem_desc_decoForest {c : Fin n} (hc : c ∈ core G) (v : Fin n) :
    v ∈ (decoForest G).desc c ↔ v = c ∨ IsAttachedAt G v c := by
  rw [decoForest, Forest.mem_desc_rootAt_iff (core_meets_decoGraph G) _ hc,
    decoGraph_reachable_iff G hc]

/-- The core is equivariant. -/
theorem core_smul (σ : Equiv.Perm (Fin n)) [DecidableRel (σ • G).Adj] :
    core (σ • G) = (core G).map σ.toEmbedding := by
  ext v
  obtain ⟨v, rfl⟩ := σ.surjective v
  rw [mem_map_equiv, Equiv.symm_apply_apply]
  exact mem_core_iso (smulIso σ G) v

/-- The decoration graph is equivariant. -/
theorem decoGraph_smul (σ : Equiv.Perm (Fin n)) [DecidableRel (σ • G).Adj] :
    decoGraph (σ • G) = σ • decoGraph G := by
  have hmem : ∀ w, σ w ∈ core (σ • G) ↔ w ∈ core G := mem_core_iso (smulIso σ G)
  ext a b
  obtain ⟨a, rfl⟩ := σ.surjective a
  obtain ⟨b, rfl⟩ := σ.surjective b
  show (σ • G).Adj (σ a) (σ b) ∧ ¬ (σ a ∈ core (σ • G) ∧ σ b ∈ core (σ • G)) ↔
    (σ • decoGraph G).Adj (σ a) (σ b)
  rw [smul_adj_apply, smul_adj_apply, hmem, hmem]
  rfl

/-- The decoration forest is equivariant. -/
theorem decoForest_smul (σ : Equiv.Perm (Fin n)) [DecidableRel (σ • G).Adj] :
    decoForest (σ • G) = σ • decoForest G := by
  unfold decoForest
  rw [decoGraph_smul, core_smul]
  exact Forest.rootAt_smul_of_meets (decoGraph_isAcyclic G) (core_meets_decoGraph G)
    (fun _ => 0) σ

/-- Canonical traversals of the decoration forest exist. -/
theorem exists_isCanonTrav_decoForest (v : Fin n) : ∃ t, (decoForest G).IsCanonTrav v t :=
  Forest.RForest.exists_isCanonTrav (decoForest_acyclic G) v

/-- The code of the rooted tree at a vertex in the decoration forest. -/
noncomputable def decoCode (v : Fin n) : List ℕ := (decoForest G).code v

/-- The depth-`0` rank of a core vertex (`kernel prop::completion` step 2, "rank all these trees
together"): the rank of the code of its rooted tree among the codes of the rooted trees of all core
vertices, in the lexicographic order of codes (the order of the level ranks of records
lem::forest). The depth-`0` level of the decoration forest also contains the vertices of the free
trees (childless roots), so the level rank at depth `0` may differ from `coreRank` by a uniform
shift; `coreRank` re-ranks the core vertices among themselves. -/
noncomputable def coreRank (v : Fin n) : ℕ :=
  Rank.rankIn ((core G).image (decoCode G)) (decoCode G v)

section Iso

variable {G} {G' : Graph n} [DecidableRel G'.Adj] (e : G ≃g G')

/-- The depth-`0` ranks are invariant. -/
theorem coreRank_iso (v : Fin n) : coreRank G' (e v) = coreRank G v := by
  obtain ⟨σ, hG, he⟩ : ∃ σ : Equiv.Perm (Fin n), σ • G = G' ∧ ∀ v, e v = σ v :=
    ⟨e.toEquiv, e.toEquiv_smul, fun _ => rfl⟩
  rw [he]
  subst hG
  have hcode : ∀ w, decoCode (σ • G) (σ w) = decoCode G w := fun w => by
    rw [decoCode, decoCode, decoForest_smul, Forest.RForest.code_smul]
  have hmem : ∀ w, σ w ∈ core (σ • G) ↔ w ∈ core G := mem_core_iso (smulIso σ G)
  have himg : (core (σ • G)).image (decoCode (σ • G)) = (core G).image (decoCode G) := by
    ext c
    simp only [mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : σ (σ⁻¹ w) = w := by simp
      refine ⟨σ⁻¹ w, ?_, ?_⟩
      · rw [← hmem, hw']
        exact hw
      · rw [← hcode, hw']
    · rintro ⟨w, hw, rfl⟩
      exact ⟨σ w, (hmem w).mpr hw, hcode w⟩
  unfold coreRank
  rw [himg, hcode]

end Iso

end GraphLinear.Kernel
