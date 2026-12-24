import GraphLinear.Propagation.Outside

/-!
# Components of induced subgraphs and the cut of the exterior

The components of the graph induced on a vertex set `S` (`comps G S`, a finset of vertex sets)
and their basic properties: they are nonempty, connected, pairwise disjoint and cover `S`, and a
component of `G[S]` inside `U` lies inside a component of `G[U]`. The components of the residual
completion (records prop::residual) are the components of the graph induced on its remaining
vertices (`components_eq_comps`).

For the exterior `U = V \ B` of the auxiliary core `B` (propagation def::exterior), every vertex
of `U` has fewer than `k` neighbours in `B`, so fewer than `k |W|` edges leave a nonempty union
`W` of components of `G[U]` (`cutSize_biUnion_lt`, components lem::witnesses, step 1).
-/

namespace GraphLinear.Components

open Finset Scales GraphLinear.Propagation Decomp
open scoped Classical

variable {n : ℕ}

/-! ### Components -/

/-- The graph induced on the vertex set `S`, on all of `[n]` (vertices outside `S` isolated). -/
def inducedOn (G : Graph n) (S : Finset (Fin n)) : Graph n :=
  SimpleGraph.fromRel fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S

/-- The component of `v` in the graph induced on `S`. -/
noncomputable def compAt (G : Graph n) (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun w => (inducedOn G S).Reachable v w

/-- The components of the graph induced on `S`. -/
noncomputable def comps (G : Graph n) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  S.image (compAt G S)

/-- `J` is nonempty and induces a connected subgraph of `G`. -/
def ConnectedOn (G : Graph n) (J : Finset (Fin n)) : Prop :=
  J.Nonempty ∧ ∀ x ∈ J, ∀ y ∈ J, (inducedOn G J).Reachable x y

/-- Adjacency in the graph induced on `S`. -/
theorem inducedOn_adj (G : Graph n) (S : Finset (Fin n)) (a c : Fin n) :
    (inducedOn G S).Adj a c ↔ G.Adj a c ∧ a ∈ S ∧ c ∈ S := by
  rw [inducedOn, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
  · intro h
    exact ⟨h.1.ne, Or.inl h⟩

/-- The graph of the completion's remaining vertices is the graph induced on them. -/
theorem restGraph_eq (G : Graph n) (I : Residual.Input n) :
    Residual.restGraph G I = inducedOn G (Residual.rest I) := by
  ext a c
  rw [Residual.restGraph_adj, inducedOn_adj, Residual.mem_rest_iff, Residual.mem_rest_iff]

/-- The components of the completion (records prop::residual) are the components of the graph
induced on the remaining vertices. -/
theorem components_eq_comps (G : Graph n) (I : Residual.Input n) :
    Residual.components G I = comps G (Residual.rest I) := by
  have h : Residual.compOf G I = compAt G (Residual.rest I) := by
    funext v
    ext w
    rw [Residual.mem_compOf_iff, compAt, mem_filter, restGraph_eq]
    simp
  rw [Residual.components, h, comps]

/-- The cost of the local calls of the completion, as a sum over `comps`. -/
theorem componentCost_eq (f : ℕ → ℕ) (G : Graph n) (I : Residual.Input n) :
    Residual.componentCost f G I = ∑ T ∈ comps G (Residual.rest I), f #T := by
  rw [Residual.componentCost, components_eq_comps]

/-- There are at most `|S|` components. -/
theorem card_comps_le (G : Graph n) (S : Finset (Fin n)) : #(comps G S) ≤ #S :=
  card_image_le

/-- The component of `v` consists of the vertices reachable from `v` in `G[S]`. -/
theorem mem_compAt_iff {G : Graph n} {S : Finset (Fin n)} {v w : Fin n} :
    w ∈ compAt G S v ↔ (inducedOn G S).Reachable v w := by
  simp [compAt]

/-- A vertex lies in its own component. -/
theorem mem_compAt_self (G : Graph n) (S : Finset (Fin n)) (v : Fin n) : v ∈ compAt G S v :=
  mem_compAt_iff.2 (SimpleGraph.Reachable.refl v)

/-- The component of a vertex of `S` is a component of `G[S]`. -/
theorem compAt_mem_comps (G : Graph n) {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) :
    compAt G S v ∈ comps G S :=
  mem_image_of_mem _ hv

/-- Components lie inside `S`. -/
theorem subset_of_mem_comps {G : Graph n} {S T : Finset (Fin n)} (hT : T ∈ comps G S) :
    T ⊆ S := by
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hT
  intro w hw
  obtain ⟨q⟩ := (mem_compAt_iff.1 hw).symm
  cases q with
  | nil => exact hv
  | cons h _ => exact ((inducedOn_adj G S _ _).1 h).2.1

/-- A walk of `G[S]` from a vertex of the component of `v` stays in that component. -/
theorem reachable_compAt {G : Graph n} {S : Finset (Fin n)} {v : Fin n} :
    ∀ {u w : Fin n} (_ : (inducedOn G S).Walk u w), u ∈ compAt G S v →
      (inducedOn G (compAt G S v)).Reachable u w := by
  intro u w q
  induction q with
  | nil => exact fun _ => SimpleGraph.Reachable.refl _
  | @cons a c d h q ih =>
    intro ha
    have hc : c ∈ compAt G S v := mem_compAt_iff.2 ((mem_compAt_iff.1 ha).trans h.reachable)
    have hadj : (inducedOn G (compAt G S v)).Adj a c :=
      (inducedOn_adj G _ a c).2 ⟨((inducedOn_adj G S a c).1 h).1, ha, hc⟩
    exact hadj.reachable.trans (ih hc)

/-- Components are nonempty and connected. -/
theorem connectedOn_of_mem_comps {G : Graph n} {S T : Finset (Fin n)} (hT : T ∈ comps G S) :
    ConnectedOn G T := by
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hT
  refine ⟨⟨v, mem_compAt_self G S v⟩, fun x hx y hy => ?_⟩
  obtain ⟨qx⟩ := mem_compAt_iff.1 hx
  obtain ⟨qy⟩ := mem_compAt_iff.1 hy
  exact (reachable_compAt qx (mem_compAt_self G S v)).symm.trans
    (reachable_compAt qy (mem_compAt_self G S v))

/-- Distinct components are disjoint. -/
theorem disjoint_of_mem_comps {G : Graph n} {S T T' : Finset (Fin n)} (hT : T ∈ comps G S)
    (hT' : T' ∈ comps G S) (h : T ≠ T') : Disjoint T T' := by
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hT
  obtain ⟨v', hv', rfl⟩ := mem_image.1 hT'
  rw [Finset.disjoint_left]
  intro w hw hw'
  apply h
  ext u
  rw [mem_compAt_iff, mem_compAt_iff]
  have h1 := mem_compAt_iff.1 hw
  have h2 := mem_compAt_iff.1 hw'
  exact ⟨fun hu => h2.trans (h1.symm.trans hu), fun hu => h1.trans (h2.symm.trans hu)⟩

/-- A vertex of `S` adjacent to a vertex of a component `T` of `G[S]` lies in `T`. -/
theorem mem_of_adj_of_mem_comps {G : Graph n} {S T : Finset (Fin n)} (hT : T ∈ comps G S)
    {x y : Fin n} (hx : x ∈ T) (hy : y ∈ S) (hxy : G.Adj x y) : y ∈ T := by
  have hxS : x ∈ S := subset_of_mem_comps hT hx
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hT
  exact mem_compAt_iff.2 ((mem_compAt_iff.1 hx).trans
    ((inducedOn_adj G S x y).2 ⟨hxy, hxS, hy⟩).reachable)

/-- Components have at most `|S|` vertices. -/
theorem card_le_of_mem_comps {G : Graph n} {S T : Finset (Fin n)} (hT : T ∈ comps G S) :
    #T ≤ #S :=
  card_le_card (subset_of_mem_comps hT)

/-- A component of `G[S]` contained in `U` lies inside a component of `G[U]` (a path of `G[S]`
inside the component stays in `U`). -/
theorem exists_comp_superset {G : Graph n} {S U T : Finset (Fin n)} (hT : T ∈ comps G S)
    (hTU : T ⊆ U) : ∃ J ∈ comps G U, T ⊆ J := by
  obtain ⟨-, hconn⟩ := connectedOn_of_mem_comps hT
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hT
  have hle : inducedOn G (compAt G S v) ≤ inducedOn G U := fun x y h => by
    rw [inducedOn_adj] at h ⊢
    exact ⟨h.1, hTU h.2.1, hTU h.2.2⟩
  have hvT := mem_compAt_self G S v
  refine ⟨compAt G U v, mem_image_of_mem _ (hTU hvT), fun w hw => ?_⟩
  exact mem_compAt_iff.2 ((hconn v hvT w hw).mono hle)

/-- The cost of the local calls is at most `|S| f(|S|)` for nondecreasing `f` (at most `|S|`
components of at most `|S|` vertices). -/
theorem componentCost_le_card {f : ℕ → ℕ} (hf : Monotone f) (G : Graph n)
    (I : Residual.Input n) :
    Residual.componentCost f G I ≤ #(Residual.rest I) * f #(Residual.rest I) := by
  rw [componentCost_eq]
  calc ∑ T ∈ comps G (Residual.rest I), f #T
      ≤ ∑ _T ∈ comps G (Residual.rest I), f #(Residual.rest I) :=
        sum_le_sum fun T hT => hf (card_le_of_mem_comps hT)
    _ = #(comps G (Residual.rest I)) * f #(Residual.rest I) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_comps_le G _)

/-! ### Cuts and the exterior of the auxiliary core -/

/-- The cut of `X` counts, for each vertex of `X`, its neighbours outside `X`. -/
theorem cutSize_eq_sum (G : Graph n) (X : Finset (Fin n)) :
    cutSize G X = ∑ x ∈ X, degIn G Xᶜ x := by
  rw [cutSize, card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter, degIn]
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborFinset, and_comm]

/-- A vertex outside the `k`-core has fewer than `k` neighbours in it (otherwise the core with
this vertex added would induce minimum degree `k`). -/
theorem degIn_kCore_lt (G : Graph n) (k : ℕ) {v : Fin n} (hv : v ∉ kCore G k) :
    degIn G (kCore G k) v < k := by
  by_contra h
  push Not at h
  have hd : IsDense G k (insert v (kCore G k)) := by
    intro w hw
    rcases mem_insert.1 hw with rfl | hw
    · exact h.trans (degIn_mono (subset_insert _ _) _)
    · exact (kCore_isDense G k w hw).trans (degIn_mono (subset_insert _ _) _)
  exact hv (subset_kCore G hd (mem_insert_self _ _))

/-- lem::witnesses, step 1 (deterministic): all edges leaving a union `W` of components of
`G[U]` go to the core `B` (a neighbour in `U` lies in the same component), and every vertex of
`U` has fewer than `k` neighbours in `B`; hence fewer than `k |W|` edges leave a nonempty such
union. -/
theorem cutSize_biUnion_lt {G : Graph n} {p : ℝ} {F : Finset (Finset (Fin n))}
    (hF : F ⊆ comps G (exterior G p)) (hne : (F.biUnion id).Nonempty) :
    cutSize G (F.biUnion id) < kOf n p * #(F.biUnion id) := by
  set W := F.biUnion id with hW
  have hx : ∀ x ∈ W, degIn G Wᶜ x < kOf n p := by
    intro x hxW
    obtain ⟨J, hJF, hxJ⟩ := mem_biUnion.1 hxW
    have hJ := hF hJF
    have hxU : x ∈ exterior G p := subset_of_mem_comps hJ hxJ
    have hsub : G.neighborFinset x ∩ Wᶜ ⊆ G.neighborFinset x ∩ auxCore G p := by
      intro y hy
      rw [mem_inter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      by_contra hyB
      have hyU : y ∈ exterior G p := by simp [exterior, hyB]
      have hyJ := mem_of_adj_of_mem_comps hJ hxJ hyU ((G.mem_neighborFinset x y).1 hy.1)
      exact (mem_compl.1 hy.2) (mem_biUnion.2 ⟨J, hJF, hyJ⟩)
    have hxB : x ∉ kCore G (kOf n p) := by
      simpa [exterior, auxCore] using hxU
    calc degIn G Wᶜ x ≤ degIn G (auxCore G p) x := by
          unfold degIn
          exact card_le_card hsub
      _ < kOf n p := degIn_kCore_lt G _ hxB
  rw [cutSize_eq_sum]
  calc ∑ x ∈ W, degIn G Wᶜ x < ∑ _x ∈ W, kOf n p := sum_lt_sum_of_nonempty hne hx
    _ = kOf n p * #W := by rw [sum_const, smul_eq_mul, mul_comm]

end GraphLinear.Components
