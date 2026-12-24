import GraphLinear.Core.KCore
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The `2`-core and the invariant decomposition

The `2`-core `C` of a finite simple graph (`kernel def::core`), the core graph `G[C]` as a spanning
subgraph, the exterior graph `G - C`, the decoration forest, core degrees and branch vertices.
Every vertex has exactly one of five kinds (`kernel lem::decomposition`): branch vertex, internal
vertex of a suppressed path, vertex of a pure cycle, vertex of an attached tree, vertex of a free
tree.
-/

namespace GraphLinear.Decomp

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `2`-core `C` (`kernel def::core`). -/
def core : Finset V := kCore G 2

/-- The graph `G - C'` outside a vertex set `C'`: the edges of `G` with no endpoint in `C'`
(vertices of `C'` are isolated). -/
def outGraph (C' : Finset V) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ u ∉ C' ∧ w ∉ C'
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance (C' : Finset V) : DecidableRel (outGraph G C').Adj := fun u w =>
  inferInstanceAs (Decidable (G.Adj u w ∧ u ∉ C' ∧ w ∉ C'))

/-- The core graph `G[C]`, as a spanning subgraph of `G`: the edges with both endpoints in the
`2`-core. Vertices outside the core are isolated. -/
def coreGraph : SimpleGraph V where
  Adj u w := G.Adj u w ∧ u ∈ core G ∧ w ∈ core G
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance : DecidableRel (coreGraph G).Adj := fun u w =>
  inferInstanceAs (Decidable (G.Adj u w ∧ u ∈ core G ∧ w ∈ core G))

/-- The exterior graph `G - C`: the edges with no endpoint in the `2`-core. -/
abbrev extGraph : SimpleGraph V := outGraph G (core G)

/-- The decoration forest: all edges of `G` except those with both endpoints in the `2`-core.
Its components are the rooted trees at the core vertices (each core vertex with the trees
attached to it) and the free trees. -/
def decoGraph : SimpleGraph V where
  Adj u w := G.Adj u w ∧ ¬ (u ∈ core G ∧ w ∈ core G)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 ⟨h'.2, h'.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance : DecidableRel (decoGraph G).Adj := fun u w =>
  inferInstanceAs (Decidable (G.Adj u w ∧ ¬ (u ∈ core G ∧ w ∈ core G)))

/-- The degree of `v` in the core graph `G[C]` (zero outside the core). -/
def coreDeg (v : V) : ℕ := (coreGraph G).degree v

/-- The branch vertices: the vertices of degree at least three in `G[C]`. -/
def branchSet : Finset V := (core G).filter fun v => 3 ≤ coreDeg G v

/-! ### The invariant decomposition (`kernel lem::decomposition`) -/

/-- `v` lies on a pure cycle: a core vertex all of whose component in `G[C]` has core degree
two. -/
def IsCycleVertex (v : V) : Prop :=
  v ∈ core G ∧ ∀ w, (coreGraph G).Reachable v w → coreDeg G w = 2

/-- `v` is an internal vertex of a suppressed path: a core vertex of core degree two outside the
pure cycles. -/
def IsPathVertex (v : V) : Prop :=
  v ∈ core G ∧ coreDeg G v = 2 ∧ ¬ IsCycleVertex G v

/-- The exterior vertex `x` hangs from the core vertex `c`: some vertex of the exterior component
of `x` is adjacent to `c`. -/
def IsAttachedAt (x c : V) : Prop :=
  x ∉ core G ∧ c ∈ core G ∧ ∃ y, (extGraph G).Reachable x y ∧ G.Adj y c

/-- `x` lies in a free tree: an exterior vertex whose exterior component has no edge to the
core. -/
def IsFreeVertex (x : V) : Prop := x ∉ core G ∧ ∀ c, ¬ IsAttachedAt G x c

/-- The five kinds of vertices in the invariant decomposition. -/
inductive VertexKind
  | branch
  | pathInterior
  | cycle
  | attached
  | free
  deriving DecidableEq

/-- The vertex `v` is of kind `κ` in the decomposition. -/
def HasKind (v : V) : VertexKind → Prop
  | .branch => v ∈ branchSet G
  | .pathInterior => IsPathVertex G v
  | .cycle => IsCycleVertex G v
  | .attached => ∃ c, IsAttachedAt G v c
  | .free => IsFreeVertex G v

/-! ### Core degrees -/

/-- The neighbours of a core vertex in `G[C]` are its neighbours in the core. -/
theorem neighborFinset_coreGraph {v : V} (hv : v ∈ core G) :
    (coreGraph G).neighborFinset v = G.neighborFinset v ∩ core G := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, mem_inter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hv, h.2⟩⟩

/-- The core degree of a core vertex is its number of neighbours in the core. -/
theorem coreDeg_eq_degIn {v : V} (hv : v ∈ core G) : coreDeg G v = degIn G (core G) v := by
  rw [coreDeg, ← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_coreGraph G hv, degIn]

/-- Every core vertex has core degree at least two. -/
theorem two_le_coreDeg {v : V} (hv : v ∈ core G) : 2 ≤ coreDeg G v := by
  rw [coreDeg_eq_degIn G hv]
  exact kCore_isDense G 2 v hv

/-- A vertex outside the core is isolated in `G[C]`. -/
theorem coreDeg_eq_zero {v : V} (hv : v ∉ core G) : coreDeg G v = 0 := by
  rw [coreDeg, ← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero,
    eq_empty_iff_forall_notMem]
  intro w hw
  exact hv ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).2.1

/-- A vertex of positive core degree lies in the core. -/
theorem mem_core_of_coreDeg_ne_zero {v : V} (hv : coreDeg G v ≠ 0) : v ∈ core G := by
  by_contra h
  exact hv (coreDeg_eq_zero G h)

/-- The branch vertices are the vertices of core degree at least three. -/
theorem mem_branchSet_iff {v : V} : v ∈ branchSet G ↔ 3 ≤ coreDeg G v := by
  rw [branchSet, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_core_of_coreDeg_ne_zero G (by omega), h⟩⟩

/-- A vertex of a pure cycle has core degree two. -/
theorem IsCycleVertex.coreDeg_eq {v : V} (h : IsCycleVertex G v) : coreDeg G v = 2 :=
  h.2 v (SimpleGraph.Reachable.refl v)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A walk outside `C'` that starts outside `C'` stays outside `C'`. -/
theorem outGraph_reachable_notMem {C' : Finset V} {x y : V} (h : (outGraph G C').Reachable x y)
    (hx : x ∉ C') : y ∉ C' := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons hadj _ ih => exact ih hadj.2.2

/-- An attached exterior vertex is not free. -/
theorem not_isFreeVertex_of_isAttachedAt {x c : V} (h : IsAttachedAt G x c) :
    ¬ IsFreeVertex G x := fun hf => hf.2 c h

/-- Vertex partition (`kernel lem::decomposition`): every vertex has exactly one kind among branch
vertex, internal vertex of a suppressed path, vertex of a pure cycle, vertex of an attached tree
and vertex of a free tree. -/
theorem existsUnique_kind (v : V) : ∃! κ : VertexKind, HasKind G v κ := by
  by_cases hv : v ∈ core G
  · have h2 := two_le_coreDeg G hv
    have hna : ∀ c, ¬ IsAttachedAt G v c := fun c h => h.1 hv
    have hnf : ¬ IsFreeVertex G v := fun h => h.1 hv
    by_cases h3 : 3 ≤ coreDeg G v
    · refine ⟨.branch, (mem_branchSet_iff G).mpr h3, fun κ hκ => ?_⟩
      cases κ with
      | branch => rfl
      | pathInterior => exact absurd hκ.2.1 (by omega)
      | cycle => exact absurd (hκ.coreDeg_eq G) (by omega)
      | attached => exact absurd hκ (by simpa [HasKind] using hna)
      | free => exact absurd hκ hnf
    · have hd : coreDeg G v = 2 := by omega
      have hnb : v ∉ branchSet G := fun h => h3 ((mem_branchSet_iff G).mp h)
      by_cases hc : IsCycleVertex G v
      · refine ⟨.cycle, hc, fun κ hκ => ?_⟩
        cases κ with
        | branch => exact absurd hκ hnb
        | pathInterior => exact absurd hc hκ.2.2
        | cycle => rfl
        | attached => exact absurd hκ (by simpa [HasKind] using hna)
        | free => exact absurd hκ hnf
      · refine ⟨.pathInterior, ⟨hv, hd, hc⟩, fun κ hκ => ?_⟩
        cases κ with
        | branch => exact absurd hκ hnb
        | pathInterior => rfl
        | cycle => exact absurd hκ hc
        | attached => exact absurd hκ (by simpa [HasKind] using hna)
        | free => exact absurd hκ hnf
  · have hnb : v ∉ branchSet G := fun h => hv (mem_filter.mp h).1
    have hnp : ¬ IsPathVertex G v := fun h => hv h.1
    have hnc : ¬ IsCycleVertex G v := fun h => hv h.1
    by_cases ha : ∃ c, IsAttachedAt G v c
    · refine ⟨.attached, ha, fun κ hκ => ?_⟩
      cases κ with
      | branch => exact absurd hκ hnb
      | pathInterior => exact absurd hκ hnp
      | cycle => exact absurd hκ hnc
      | attached => rfl
      | free => exact absurd hκ (not_isFreeVertex_of_isAttachedAt G ha.choose_spec)
    · have hf : IsFreeVertex G v := ⟨hv, fun c hc => ha ⟨c, hc⟩⟩
      refine ⟨.free, hf, fun κ hκ => ?_⟩
      cases κ with
      | branch => exact absurd hκ hnb
      | pathInterior => exact absurd hκ hnp
      | cycle => exact absurd hκ hnc
      | attached => exact absurd hκ ha
      | free => rfl

end GraphLinear.Decomp
