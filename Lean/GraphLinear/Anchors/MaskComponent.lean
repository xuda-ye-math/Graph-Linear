import GraphLinear.Anchors.Mask

/-!
# A large connected part of the bipartite mask (`anchors lem::tree` part 1, step T2)

On the mask property with the parameter `k ≥ 1`, the bipartite mask `M ⊓ crossBlock X Y`
between two disjoint sets of at least `4 k` vertices has a connected part that misses fewer than
`k` vertices of either set (`exists_component`). A set closed under the bipartite mask that
holds at least `k` vertices of `X` misses fewer than `k` vertices of `Y`, and symmetrically
(`card_sdiff_lt_of_closed`). Among the closed sets with at least `k` vertices of `X` one with
the fewest vertices of `X` is the component of any of its vertices: otherwise it would hold
fewer than `2 k` vertices of `X`, while it misses fewer than `k` of them.
-/

namespace GraphLinear

open Finset

namespace Anchors

open GraphLinear.Refine

variable {n : ℕ}

namespace MaskComponent

/-- `P` is closed under the graph `G`: the neighbours of its vertices lie in it. -/
def Closed (G : Graph n) (P : Finset (Fin n)) : Prop :=
  ∀ a ∈ P, ∀ b, G.Adj a b → b ∈ P

/-- A closed set holds every vertex reachable from one of its vertices. -/
theorem Closed.mem_of_reachable {G : Graph n} {P : Finset (Fin n)} (hP : Closed G P)
    {a b : Fin n} (ha : a ∈ P) (hab : G.Reachable a b) : b ∈ P := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact ha
  | cons h _ ih => exact ih (hP _ ha _ h)

open Classical in
/-- The vertices reachable from `v`. -/
noncomputable def reach (G : Graph n) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun w => G.Reachable v w

theorem mem_reach {G : Graph n} {v w : Fin n} : w ∈ reach G v ↔ G.Reachable v w := by
  classical
  simp [reach]

theorem closed_reach (G : Graph n) (v : Fin n) : Closed G (reach G v) := by
  intro a ha b hab
  rw [mem_reach] at ha ⊢
  exact ha.trans hab.reachable

/-- Removing a closed set from a closed set leaves a closed set. -/
theorem Closed.sdiff {G : Graph n} {P C : Finset (Fin n)} (hP : Closed G P) (hC : Closed G C) :
    Closed G (P \ C) := by
  intro a ha b hab
  rw [mem_sdiff] at ha ⊢
  exact ⟨hP a ha.1 b hab, fun hb => ha.2 (hC b hb a hab.symm)⟩

/-- The part of `G` inside `C`. -/
def inside (G : Graph n) (C : Finset (Fin n)) : Graph n := G ⊓ crossBlock C C

theorem inside_adj {G : Graph n} {C : Finset (Fin n)} {a b : Fin n} :
    (inside G C).Adj a b ↔ G.Adj a b ∧ a ∈ C ∧ b ∈ C := by
  rw [inside, SimpleGraph.inf_adj, crossBlock_adj_iff]
  constructor
  · rintro ⟨h, ⟨⟨ha, hb⟩ | ⟨hb, ha⟩, -⟩⟩
    · exact ⟨h, ha, hb⟩
    · exact ⟨h, ha, hb⟩
  · rintro ⟨h, ha, hb⟩
    exact ⟨h, Or.inl ⟨ha, hb⟩, G.ne_of_adj h⟩

/-- The part of `G` inside the vertices reachable from `v` is connected on them. -/
theorem connectedOn_inside_reach (G : Graph n) (v : Fin n) :
    ConnectedOn (inside G (reach G v)) (reach G v) := by
  have hcl := closed_reach G v
  have hv : v ∈ reach G v := mem_reach.2 (SimpleGraph.Reachable.refl v)
  have key : ∀ a b, a ∈ reach G v → G.Reachable a b →
      (inside G (reach G v)).Reachable a b := by
    intro a b ha hab
    obtain ⟨p⟩ := hab
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih =>
      have hb := hcl _ ha _ h
      exact (inside_adj.2 ⟨h, ha, hb⟩).reachable.trans (ih hb)
  refine ⟨⟨v, hv⟩, fun a b h => (inside_adj.1 h).2, fun a ha b hb => ?_⟩
  exact (key v a hv (mem_reach.1 ha)).symm.trans (key v b hv (mem_reach.1 hb))

/-- An edge of the mask from `X` to `Y` is an edge of the bipartite mask. -/
theorem cross_adj {M : Graph n} {X Y : Finset (Fin n)} {x y : Fin n} (hx : x ∈ X)
    (hy : y ∈ Y) (h : M.Adj x y) : (M ⊓ crossBlock X Y).Adj x y :=
  ⟨h, crossBlock_adj_iff.2 ⟨Or.inl ⟨hx, hy⟩, M.ne_of_adj h⟩⟩

/-- A set closed under the bipartite mask that holds at least `k` vertices of `X` misses fewer
than `k` vertices of `Y`. -/
theorem card_sdiff_lt_of_closed {k : ℕ} {M : Graph n} (hM : MaskGood k M)
    {X Y P : Finset (Fin n)} (hP : Closed (M ⊓ crossBlock X Y) P) (hk : k ≤ #(X ∩ P)) :
    #(Y \ P) < k := by
  by_contra hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := hM (X ∩ P) (Y \ P)
    (disjoint_of_subset_left inter_subset_right (disjoint_sdiff_self_right)) hk (not_lt.1 hlt)
  rw [mem_inter] at hx
  rw [mem_sdiff] at hy
  exact hy.2 (hP x hx.2 y (cross_adj hx.1 hy.1 hxy))

/-- A set closed under the bipartite mask that holds at least `k` vertices of `Y` misses fewer
than `k` vertices of `X`. -/
theorem card_sdiff_lt_of_closed' {k : ℕ} {M : Graph n} (hM : MaskGood k M)
    {X Y P : Finset (Fin n)} (hP : Closed (M ⊓ crossBlock X Y) P) (hk : k ≤ #(Y ∩ P)) :
    #(X \ P) < k := by
  by_contra hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := hM (X \ P) (Y ∩ P)
    (disjoint_of_subset_right inter_subset_right (sdiff_disjoint)) (not_lt.1 hlt) hk
  rw [mem_inter] at hy
  rw [mem_sdiff] at hx
  exact hx.2 (hP y hy.2 x (cross_adj hx.1 hy.1 hxy).symm)

/-- A closed set with at least `k` vertices of `X` misses fewer than `k` vertices of either set,
when both sets have at least `4 k` vertices. -/
theorem card_sdiff_both {k : ℕ} {M : Graph n} (hM : MaskGood k M) {X Y P : Finset (Fin n)}
    (hY : 4 * k ≤ #Y) (hP : Closed (M ⊓ crossBlock X Y) P) (hk : k ≤ #(X ∩ P)) :
    #(X \ P) < k ∧ #(Y \ P) < k := by
  have h1 := card_sdiff_lt_of_closed hM hP hk
  have hc := card_inter_add_card_sdiff Y P
  exact ⟨card_sdiff_lt_of_closed' hM hP (by omega), h1⟩

end MaskComponent

open MaskComponent in
/-- **`lem::tree` part 1, step T2** (deterministic; "accumulate components"): on the mask
property with the parameter `k`, the bipartite mask between two disjoint sets of at least `4 k`
vertices has a connected part that misses fewer than `k` vertices of either set. (The argument
does not use the disjointness of `X` and `Y`.) -/
theorem exists_component {k : ℕ} {M : Graph n} (hM : MaskGood k M) (hk : 1 ≤ k)
    {X Y : Finset (Fin n)} (_hXY : Disjoint X Y) (hX : 4 * k ≤ #X) (hY : 4 * k ≤ #Y) :
    ∃ H : Graph n, H ≤ M ⊓ crossBlock X Y ∧ ∃ τ : Finset (Fin n), τ ⊆ X ∪ Y ∧
      ConnectedOn H τ ∧ #(X \ τ) < k ∧ #(Y \ τ) < k := by
  classical
  set G := M ⊓ crossBlock X Y with hG
  -- a closed set with at least `k` vertices of `X` and the fewest such vertices
  have hne : ((univ : Finset (Finset (Fin n))).filter
      fun P => Closed G P ∧ k ≤ #(X ∩ P)).Nonempty :=
    ⟨univ, by
      rw [mem_filter, inter_univ]
      exact ⟨mem_univ _, fun _ _ _ _ => mem_univ _, by omega⟩⟩
  obtain ⟨P, hPm, hmin⟩ := exists_min_image _ (fun P => #(X ∩ P)) hne
  rw [mem_filter] at hPm
  obtain ⟨-, hPc, hPk⟩ := hPm
  obtain ⟨v, hv⟩ : (X ∩ P).Nonempty := card_pos.1 (by omega)
  have hvX := (mem_inter.1 hv).1
  set C := reach G v with hC
  have hCc : Closed G C := closed_reach G v
  have hvC : v ∈ C := mem_reach.2 (SimpleGraph.Reachable.refl v)
  -- the component of `v` holds at least `k` vertices of `X`
  have hCk : k ≤ #(X ∩ C) := by
    by_contra hlt
    have hsub : X ∩ (P \ C) ⊂ X ∩ P := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_inter_left sdiff_subset, fun h => ?_⟩
      have : v ∈ X ∩ (P \ C) := h ▸ hv
      exact (mem_sdiff.1 (mem_inter.1 this).2).2 hvC
    have hlt' : #(X ∩ (P \ C)) < #(X ∩ P) := card_lt_card hsub
    have hsmall : #(X ∩ (P \ C)) < k := by
      by_contra hge
      have := hmin (P \ C) (by
        rw [mem_filter]
        exact ⟨mem_univ _, hPc.sdiff hCc, not_lt.1 hge⟩)
      omega
    have hunion : #(X ∩ P) ≤ #(X ∩ C) + #(X ∩ (P \ C)) := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro w hw
      rw [mem_inter] at hw
      rw [mem_union, mem_inter, mem_inter, mem_sdiff]
      by_cases hwC : w ∈ C
      · exact Or.inl ⟨hw.1, hwC⟩
      · exact Or.inr ⟨hw.1, hw.2, hwC⟩
    have hb := (card_sdiff_both hM hY hPc hPk).1
    have hc := card_inter_add_card_sdiff X P
    omega
  -- the component of `v` lies in `X ∪ Y`
  have hCsub : C ⊆ X ∪ Y := by
    have hcl : Closed G (X ∪ Y) := by
      intro a _ b hab
      rw [hG, SimpleGraph.inf_adj, crossBlock_adj_iff] at hab
      rw [mem_union]
      rcases hab.2.1 with ⟨-, hb⟩ | ⟨hb, -⟩
      · exact Or.inr hb
      · exact Or.inl hb
    intro w hw
    exact hcl.mem_of_reachable (mem_union_left _ hvX) (mem_reach.1 hw)
  obtain ⟨h1, h2⟩ := card_sdiff_both hM hY hCc hCk
  exact ⟨inside G C, inf_le_left, C, hCsub, connectedOn_inside_reach G v, h1, h2⟩

end Anchors

end GraphLinear
