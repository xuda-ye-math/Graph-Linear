import GraphLinear.Components.Comps
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Spanning forests of families of disjoint sets

The witnesses of components lem::witnesses are families of `t` pairwise disjoint `a`-sets
(`families n a t`), and the forests with one spanning tree on each set of a family
(`forestsOn F`). Such a forest has exactly `t (a - 1)` edges, all inside the union of the family
(`forest_spec`), and a family of connected sets of `G` carries such a forest inside `G`
(`exists_forest_le`, from Mathlib's spanning trees of connected graphs).
-/

namespace GraphLinear.Components

open Finset
open scoped Classical

variable {n : ℕ}

/-- The families of `t` pairwise disjoint `a`-sets of vertices. -/
noncomputable def families (n a t : ℕ) : Finset (Finset (Finset (Fin n))) :=
  ((univ.powersetCard a).powersetCard t).filter fun F =>
    (F : Set (Finset (Fin n))).PairwiseDisjoint id

/-- `T` is a tree spanning `J`: its edges lie inside `J`, it connects `J`, and it has `|J| - 1`
edges. -/
def IsTreeOn (T : Graph n) (J : Finset (Fin n)) : Prop :=
  (∀ x y, T.Adj x y → x ∈ J ∧ y ∈ J) ∧ T.edgeSet.ncard + 1 = #J ∧
    ∀ x ∈ J, ∀ y ∈ J, T.Reachable x y

/-- The forests made of one spanning tree on each set of the family `F`. -/
noncomputable def forestsOn (F : Finset (Finset (Fin n))) : Finset (Graph n) :=
  univ.filter fun T => (∀ x y, T.Adj x y → ∃ J ∈ F, x ∈ J ∧ y ∈ J) ∧
    ∀ J ∈ F, IsTreeOn (T ⊓ inducedOn ⊤ J) J

/-- The union of a family of `t` disjoint `a`-sets has `t a` vertices. -/
theorem card_biUnion_of_mem_families {a t : ℕ} {F : Finset (Finset (Fin n))}
    (hF : F ∈ families n a t) : #(F.biUnion id) = t * a := by
  rw [families, mem_filter, mem_powersetCard] at hF
  obtain ⟨⟨hsub, hcard⟩, hdisj⟩ := hF
  rw [card_biUnion hdisj, sum_congr rfl fun J hJ =>
    (show #(id J) = a from (mem_powersetCard.1 (hsub hJ)).2), sum_const,
    hcard, smul_eq_mul]

/-- lem::witnesses, step 2c: a forest with one spanning tree on each set of a family of `t`
disjoint `a`-sets has exactly `t (a - 1)` edges, all inside the union of the family. Its edge
set is the disjoint union of the edge sets of its trees. -/
theorem forest_spec {a t : ℕ} {F : Finset (Finset (Fin n))} (hF : F ∈ families n a t)
    {T : Graph n} (hT : T ∈ forestsOn F) :
    T.edgeSet.ncard = t * (a - 1) ∧
      ∀ x y, T.Adj x y → x ∈ F.biUnion id ∧ y ∈ F.biUnion id := by
  rw [forestsOn, mem_filter] at hT
  obtain ⟨-, hin, htree⟩ := hT
  rw [families, mem_filter, mem_powersetCard] at hF
  obtain ⟨⟨hsub, hcard⟩, hdisj⟩ := hF
  refine ⟨?_, fun x y h => ?_⟩
  · have hEJ : ∀ J ∈ F, #(T ⊓ inducedOn ⊤ J).edgeFinset = a - 1 := by
      intro J hJ
      have h1 := (htree J hJ).2.1
      have h2 : #J = a := (mem_powersetCard.1 (hsub hJ)).2
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      omega
    have heq : T.edgeFinset = F.biUnion fun J => (T ⊓ inducedOn ⊤ J).edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_biUnion,
          SimpleGraph.inf_adj, inducedOn_adj, SimpleGraph.top_adj]
        constructor
        · intro h
          obtain ⟨J, hJ, hx, hy⟩ := hin x y h
          exact ⟨J, hJ, h, h.ne, hx, hy⟩
        · rintro ⟨J, -, h, -⟩
          exact h
    have hdisjE : (F : Set (Finset (Fin n))).PairwiseDisjoint
        fun J => (T ⊓ inducedOn ⊤ J).edgeFinset := by
      intro J hJ J' hJ' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he he'
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj,
          inducedOn_adj] at he he'
        exact Finset.disjoint_left.1 (hdisj hJ hJ' hne) he.2.2.1 he'.2.2.1
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, heq, card_biUnion hdisjE,
      sum_congr rfl hEJ, sum_const, hcard, smul_eq_mul]
  · obtain ⟨J, hJ, hx, hy⟩ := hin x y h
    exact ⟨mem_biUnion.2 ⟨J, hJ, hx⟩, mem_biUnion.2 ⟨J, hJ, hy⟩⟩

/-- A walk of `G[J]` between two vertices of `J` gives a walk of Mathlib's induced graph
`G.induce J` on the subtype. -/
theorem induce_reachable_of_walk {G : Graph n} {J : Finset (Fin n)} :
    ∀ {x y : Fin n} (_ : (inducedOn G J).Walk x y) (hx : x ∈ J) (hy : y ∈ J),
      (G.induce (J : Set (Fin n))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  intro x y q
  induction q with
  | nil => exact fun _ _ => SimpleGraph.Reachable.refl _
  | @cons a c d h q ih =>
    intro ha hd
    have hadj := (inducedOn_adj G J a c).1 h
    have hK : (G.induce (J : Set (Fin n))).Adj ⟨a, ha⟩ ⟨c, hadj.2.2⟩ := hadj.1
    exact hK.reachable.trans (ih hadj.2.2 hd)

/-- A connected set `J` carries a spanning tree of `G`: a spanning tree of the connected graph
`G.induce J` (`SimpleGraph.Connected.exists_isTree_le`), mapped to `Fin n`. -/
theorem exists_isTreeOn {G : Graph n} {J : Finset (Fin n)} (hJ : ConnectedOn G J) :
    ∃ T : Graph n, T ≤ G ∧ IsTreeOn T J := by
  obtain ⟨⟨v, hv⟩, hr⟩ := hJ
  have hconn : (G.induce (J : Set (Fin n))).Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u w => ?_, ⟨⟨v, hv⟩⟩⟩
    obtain ⟨q⟩ := hr u u.2 w w.2
    exact induce_reachable_of_walk q u.2 w.2
  obtain ⟨T₀, hT₀, htree⟩ := hconn.exists_isTree_le
  set e := Function.Embedding.subtype fun x => x ∈ (J : Set (Fin n)) with he
  refine ⟨T₀.map e, fun x y h => ?_, fun x y h => ?_, ?_, fun x hx y hy => ?_⟩
  · obtain ⟨u, w, huw, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
    exact hT₀ huw
  · obtain ⟨u, w, huw, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
    exact ⟨u.2, w.2⟩
  · rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ e.sym2Map.injective,
      ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, htree.card_edgeFinset]
    simp
  · exact (htree.connected.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map
      (SimpleGraph.Embedding.map e T₀).toHom

/-- lem::witnesses, step 2a: a family of disjoint connected sets carries a forest of `G` with
one spanning tree on each set: the supremum of spanning trees of the sets, whose part inside
each set is the tree of that set because the sets are disjoint. -/
theorem exists_forest_le {a t : ℕ} {G : Graph n} {F : Finset (Finset (Fin n))}
    (hF : F ∈ families n a t) (hc : ∀ J ∈ F, ConnectedOn G J) :
    ∃ T ∈ forestsOn F, T ≤ G := by
  have hdisj := (mem_filter.1 hF).2
  choose tr htrG htr using fun J (hJ : J ∈ F) => exists_isTreeOn (hc J hJ)
  set T : Graph n := ⨆ J : F, tr J.1 J.2 with hT
  have hadj : ∀ x y, T.Adj x y ↔ ∃ J : F, (tr J.1 J.2).Adj x y := fun x y => by
    rw [hT, SimpleGraph.iSup_adj]
  have hpart : ∀ J (hJ : J ∈ F), T ⊓ inducedOn ⊤ J = tr J hJ := by
    intro J hJ
    ext x y
    rw [SimpleGraph.inf_adj, inducedOn_adj, hadj, SimpleGraph.top_adj]
    constructor
    · rintro ⟨⟨⟨J', hJ'⟩, h'⟩, -, hx, -⟩
      by_cases heq : J' = J
      · subst heq
        exact h'
      · exact absurd ((htr J' hJ').1 x y h').1
          (Finset.disjoint_left.1 (hdisj hJ' hJ heq) · hx)
    · intro h
      exact ⟨⟨⟨J, hJ⟩, h⟩, h.ne, (htr J hJ).1 x y h⟩
  refine ⟨T, mem_filter.2 ⟨mem_univ _, fun x y h => ?_, fun J hJ => ?_⟩, ?_⟩
  · obtain ⟨⟨J, hJ⟩, h⟩ := (hadj x y).1 h
    exact ⟨J, hJ, (htr J hJ).1 x y h⟩
  · rw [hpart J hJ]
    exact htr J hJ
  · exact iSup_le fun J => htrG J.1 J.2

end GraphLinear.Components
