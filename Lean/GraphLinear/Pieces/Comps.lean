import GraphLinear.Blocks.Matrix
import GraphLinear.Components.Comps
import GraphLinear.Canon.Action

/-!
# Components of an induced graph: sizes and relabellings

Generic facts on the components `Components.comps G S` of the graph induced on a vertex set `S`:
`S` is the disjoint union of its components, a vertex of a component has that component, and a
relabelling that carries a matrix on `S` carries the components of its off-diagonal graph.
-/

namespace GraphLinear.Pieces

open Finset Blocks Components
open scoped Classical

variable {n : ℕ}

/-- The set `S` is the disjoint union of the components of `G[S]`. -/
theorem card_eq_sum_card_comps (G : Graph n) (S : Finset (Fin n)) :
    #S = ∑ T ∈ comps G S, #T := by
  have hS : S = (comps G S).biUnion id := by
    ext v
    rw [mem_biUnion]
    constructor
    · intro hv
      exact ⟨compAt G S v, compAt_mem_comps G hv, mem_compAt_self G S v⟩
    · rintro ⟨T, hT, hvT⟩
      exact subset_of_mem_comps hT hvT
  conv_lhs => rw [hS]
  exact card_biUnion fun T hT T' hT' hne => disjoint_of_mem_comps hT hT' hne

/-- The graph of the off-diagonal ones inside the active set of a copy is the relabelled
graph. -/
theorem inducedOn_offDiag_copy {σ : Equiv.Perm (Fin n)} {E E' : Mat n} {S : Finset (Fin n)}
    (h : ∀ x ∈ S, ∀ y ∈ S, E' (σ x) (σ y) = E x y) :
    inducedOn (offDiag E') (S.map σ.toEmbedding) = σ • inducedOn (offDiag E) S := by
  ext a b
  rw [smul_adj, inducedOn_adj, inducedOn_adj, Blocks.offDiag, Blocks.offDiag,
    SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
  have hmem : ∀ z, z ∈ S.map σ.toEmbedding ↔ σ⁻¹ z ∈ S := by
    intro z
    rw [mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hx
      exact ⟨σ⁻¹ z, hx, by simp⟩
  rw [hmem a, hmem b]
  constructor
  · rintro ⟨⟨hne, hE⟩, haS, hbS⟩
    have e1 : E' a b = E (σ⁻¹ a) (σ⁻¹ b) := by simpa using h _ haS _ hbS
    have e2 : E' b a = E (σ⁻¹ b) (σ⁻¹ a) := by simpa using h _ hbS _ haS
    refine ⟨⟨fun hh => hne (σ⁻¹.injective hh), ?_⟩, haS, hbS⟩
    rw [← e1, ← e2]
    exact hE
  · rintro ⟨⟨hne, hE⟩, haS, hbS⟩
    have e1 : E' a b = E (σ⁻¹ a) (σ⁻¹ b) := by simpa using h _ haS _ hbS
    have e2 : E' b a = E (σ⁻¹ b) (σ⁻¹ a) := by simpa using h _ hbS _ haS
    refine ⟨⟨fun hh => hne (by rw [hh]), ?_⟩, haS, hbS⟩
    rw [e1, e2]
    exact hE

/-- A vertex of a component has the same component. -/
theorem compAt_eq_of_mem {G : Graph n} {S : Finset (Fin n)} {v w : Fin n}
    (h : w ∈ compAt G S v) : compAt G S w = compAt G S v := by
  rw [mem_compAt_iff] at h
  ext u
  rw [mem_compAt_iff, mem_compAt_iff]
  exact ⟨fun hu => h.trans hu, fun hu => h.symm.trans hu⟩

/-- The component of the image of a vertex in a copy. -/
theorem compAt_copy {σ : Equiv.Perm (Fin n)} {E E' : Mat n} {S : Finset (Fin n)}
    (h : ∀ x ∈ S, ∀ y ∈ S, E' (σ x) (σ y) = E x y) (v : Fin n) :
    compAt (offDiag E') (S.map σ.toEmbedding) (σ v) =
      (compAt (offDiag E) S v).map σ.toEmbedding := by
  ext w
  rw [mem_compAt_iff, inducedOn_offDiag_copy h, mem_map]
  have hr : ∀ x, (σ • inducedOn (offDiag E) S).Reachable (σ v) (σ x) ↔
      (inducedOn (offDiag E) S).Reachable v x :=
    fun x => (smulIso σ (inducedOn (offDiag E) S)).reachable_iff
  constructor
  · intro hw
    exact ⟨σ⁻¹ w, mem_compAt_iff.2 ((hr _).1 (by simpa using hw)), by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hr x).2 (mem_compAt_iff.1 hx)

/-- The components of a copy. -/
theorem comps_copy {σ : Equiv.Perm (Fin n)} {E E' : Mat n} {S : Finset (Fin n)}
    (h : ∀ x ∈ S, ∀ y ∈ S, E' (σ x) (σ y) = E x y) :
    comps (offDiag E') (S.map σ.toEmbedding) = (comps (offDiag E) S).map
      ⟨fun T => T.map σ.toEmbedding, fun _ _ h => Finset.map_injective _ h⟩ := by
  ext T
  rw [comps, mem_image, mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨compAt (Blocks.offDiag E) S v, compAt_mem_comps _ hv, (compAt_copy h v).symm⟩
  · rintro ⟨T₀, hT₀, rfl⟩
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hT₀
    exact ⟨σ v, mem_map_of_mem _ hv, compAt_copy h v⟩

end GraphLinear.Pieces
