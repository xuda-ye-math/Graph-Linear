import GraphLinear.Core.Decomposition
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Invariance of cores and of the decomposition

A graph isomorphism carries the `k`-cores, the `2`-core, the core graph, the exterior graph, the
core degrees, the branch vertices and the kind of every vertex in the decomposition
(`kernel lem::decomposition`, last sentence) to those of the image graph.
-/

namespace GraphLinear.Decomp

open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
variable (e : G ≃g G')

omit [DecidableEq V] [DecidableEq W] in
/-- An isomorphism carries neighbourhoods to neighbourhoods. -/
theorem neighborFinset_iso (v : V) :
    G'.neighborFinset (e v) = (G.neighborFinset v).map e.toEquiv.toEmbedding := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, mem_map]
  constructor
  · intro h
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [SimpleGraph.mem_neighborFinset, ← e.map_adj_iff, e.apply_symm_apply]
    exact h
  · rintro ⟨u, hu, rfl⟩
    exact e.map_adj_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)

omit [DecidableEq V] [DecidableEq W] in
/-- An isomorphism preserves degrees. -/
theorem degree_iso (v : V) : G'.degree (e v) = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_iso e, card_map]

/-- An isomorphism preserves the numbers of neighbours inside corresponding sets. -/
theorem degIn_iso (S : Finset V) (v : V) :
    degIn G' (S.map e.toEquiv.toEmbedding) (e v) = degIn G S v := by
  rw [degIn, degIn, neighborFinset_iso e, ← map_inter, card_map]

/-- An isomorphism carries dense sets to dense sets. -/
theorem IsDense.map_iso {k : ℕ} {S : Finset V} (hS : IsDense G k S) :
    IsDense G' k (S.map e.toEquiv.toEmbedding) := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
  exact (hS v hv).trans_eq (degIn_iso e S v).symm

/-- An isomorphism carries the `k`-core into the `k`-core. -/
theorem kCore_map_subset (k : ℕ) : (kCore G k).map e.toEquiv.toEmbedding ⊆ kCore G' k :=
  subset_kCore G' ((kCore_isDense G k).map_iso e)

/-- An isomorphism preserves membership in the `k`-cores. -/
theorem mem_kCore_iso (k : ℕ) (v : V) : e v ∈ kCore G' k ↔ v ∈ kCore G k := by
  constructor
  · intro h
    have := kCore_map_subset e.symm k (mem_map_of_mem e.symm.toEquiv.toEmbedding h)
    simpa using this
  · intro h
    exact kCore_map_subset e k (mem_map_of_mem e.toEquiv.toEmbedding h)

/-- An isomorphism preserves membership in the `2`-core. -/
theorem mem_core_iso (v : V) : e v ∈ core G' ↔ v ∈ core G := mem_kCore_iso e 2 v

/-- The isomorphism of the core graphs induced by a graph isomorphism. -/
def coreGraphIso : coreGraph G ≃g coreGraph G' where
  toEquiv := e.toEquiv
  map_rel_iff' {u w} := by
    change G'.Adj (e u) (e w) ∧ e u ∈ core G' ∧ e w ∈ core G' ↔ _
    rw [e.map_adj_iff, mem_core_iso e, mem_core_iso e]
    rfl

/-- The isomorphism of the exterior graphs induced by a graph isomorphism. -/
def extGraphIso : extGraph G ≃g extGraph G' where
  toEquiv := e.toEquiv
  map_rel_iff' {u w} := by
    change G'.Adj (e u) (e w) ∧ e u ∉ core G' ∧ e w ∉ core G' ↔ _
    rw [e.map_adj_iff, mem_core_iso e, mem_core_iso e]
    rfl

@[simp] theorem coreGraphIso_apply (v : V) : coreGraphIso e v = e v := rfl

@[simp] theorem extGraphIso_apply (v : V) : extGraphIso e v = e v := rfl

/-- An isomorphism preserves core degrees. -/
theorem coreDeg_iso (v : V) : coreDeg G' (e v) = coreDeg G v :=
  degree_iso (coreGraphIso e) v

/-- An isomorphism preserves branch vertices. -/
theorem mem_branchSet_iso (v : V) : e v ∈ branchSet G' ↔ v ∈ branchSet G := by
  rw [mem_branchSet_iff, mem_branchSet_iff, coreDeg_iso e]

/-- An isomorphism preserves the vertices of pure cycles. -/
theorem isCycleVertex_iso (v : V) : IsCycleVertex G' (e v) ↔ IsCycleVertex G v := by
  unfold IsCycleVertex
  rw [mem_core_iso e]
  refine and_congr Iff.rfl ⟨fun h w hw => ?_, fun h w hw => ?_⟩
  · rw [← coreDeg_iso e]
    exact h _ ((coreGraphIso e).reachable_iff.mpr hw)
  · rw [← e.apply_symm_apply w, coreDeg_iso e]
    refine h _ ((coreGraphIso e).reachable_iff.mp ?_)
    simpa using hw

/-- An isomorphism preserves the internal vertices of suppressed paths. -/
theorem isPathVertex_iso (v : V) : IsPathVertex G' (e v) ↔ IsPathVertex G v := by
  unfold IsPathVertex
  rw [mem_core_iso e, coreDeg_iso e, isCycleVertex_iso e]

/-- The attachment of exterior vertices is invariant. -/
theorem isAttachedAt_iso (x c : V) : IsAttachedAt G' (e x) (e c) ↔ IsAttachedAt G x c := by
  unfold IsAttachedAt
  rw [mem_core_iso e, mem_core_iso e]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun ⟨y, hy, hyc⟩ => ?_, fun ⟨y, hy, hyc⟩ => ?_⟩)
  · refine ⟨e.symm y, (extGraphIso e).reachable_iff.mp ?_, ?_⟩
    · simpa using hy
    · rw [← e.map_adj_iff, e.apply_symm_apply]
      exact hyc
  · exact ⟨e y, (extGraphIso e).reachable_iff.mpr hy, e.map_adj_iff.mpr hyc⟩

/-- The kind of every vertex in the decomposition is invariant. -/
theorem hasKind_iso (v : V) (κ : VertexKind) : HasKind G' (e v) κ ↔ HasKind G v κ := by
  cases κ with
  | branch => exact mem_branchSet_iso e v
  | pathInterior => exact isPathVertex_iso e v
  | cycle => exact isCycleVertex_iso e v
  | attached =>
    refine ⟨fun ⟨c, hc⟩ => ⟨e.symm c, ?_⟩, fun ⟨c, hc⟩ => ⟨e c, (isAttachedAt_iso e v c).mpr hc⟩⟩
    rw [← isAttachedAt_iso e, e.apply_symm_apply]
    exact hc
  | free =>
    refine and_congr (not_congr (mem_core_iso e v)) ⟨fun h c hc => ?_, fun h c hc => ?_⟩
    · exact h (e c) ((isAttachedAt_iso e v c).mpr hc)
    · rw [← e.apply_symm_apply c, isAttachedAt_iso e] at hc
      exact h _ hc

end GraphLinear.Decomp
