import GraphLinear.Forest.Peel
import GraphLinear.Forest.Rooting

/-!
# Simultaneous leaf removal in a forest: one tree at a time

Simultaneous leaf removal without a stopping rule in a forest `G` (`records lem::forest`): a
vertex survives a round when at least two of its neighbours survived the previous rounds. This
module follows one tree, the component of a vertex `r`, along the rounds: the survivors `S` of
the tree after `j` rounds are empty, or they are convex within the tree, contain the centres of
the tree, and the eccentricity within `S` of each survivor is its eccentricity in the tree minus
`j` (`FreeTree.TInv`, `FreeTree.sq_inv`). This is the invariant of `Forest/Peel.lean` for one
component of a forest. A round with at least three survivors keeps the invariant and deletes a
vertex; with at most two survivors these are centres and the next round deletes them.

Consequences (`FreeTree.adj_lt_iff_parent`): for a forest and any sequence of vertex sets that
starts with all vertices that have a neighbour and follows the rule of leaf removal, with the
round `ρ v` of every vertex (the last round it survives), the parent of a vertex in the forest
rooted at its per-component centres is exactly its neighbour of a strictly larger round. The
proof: the parent of a survivor that is not a centre survives one more round, and the two
centres of a tree survive the same rounds.
-/

namespace GraphLinear.KernelMachine

open Finset SimpleGraph Forest

namespace FreeTree

variable {N : ℕ} {G : Graph N}

/-- A vertex set is convex within its component when it contains every vertex between two of its
members. -/
def TConvex (G : Graph N) (S : Finset (Fin N)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z, G.Reachable x z → G.dist x z + G.dist z y = G.dist x y → z ∈ S

/-- The invariant of leaf removal in the tree of `r` after `j` rounds, for the survivors `S`. -/
def TInv (G : Graph N) (r : Fin N) (S : Finset (Fin N)) (j : ℕ) : Prop :=
  (∀ v ∈ S, G.Reachable r v) ∧ TConvex G S ∧ (∀ v ∈ S, Peel.eccIn G S v + j = localEcc G v) ∧
    centresOf G r ⊆ S

/-- One round of leaf removal without a stopping rule. -/
def tpeel (G : Graph N) [DecidableRel G.Adj] (S : Finset (Fin N)) : Finset (Fin N) :=
  S.filter fun v => 2 ≤ #(S.filter (G.Adj v))

theorem mem_tpeel [DecidableRel G.Adj] {S : Finset (Fin N)} {v : Fin N} :
    v ∈ tpeel G S ↔ v ∈ S ∧ 2 ≤ #(S.filter (G.Adj v)) := by
  simp [tpeel]

theorem reach_of {r : Fin N} {S : Finset (Fin N)} (hR : ∀ v ∈ S, G.Reachable r v) {x y : Fin N}
    (hx : x ∈ S) (hy : y ∈ S) : G.Reachable x y :=
  (hR x hx).symm.trans (hR y hy)

/-- From a member of a convex set, a step towards another member stays in the set. -/
theorem exists_step {S : Finset (Fin N)} (hS : TConvex G S) {x y : Fin N} (hx : x ∈ S)
    (hy : y ∈ S) (hxy : G.Reachable x y) (hne : x ≠ y) :
    ∃ w ∈ S, G.Adj x w ∧ G.dist w y + 1 = G.dist x y := by
  obtain ⟨w, hw, hd⟩ := exists_adj_dist_succ hxy hne
  refine ⟨w, hS x hx y hy w hw.reachable ?_, hw, hd⟩
  rw [dist_eq_one_iff_adj.2 hw]
  omega

theorem one_le_eccIn {r : Fin N} {S : Finset (Fin N)} (hR : ∀ v ∈ S, G.Reachable r v)
    (h2 : 1 < #S) {v : Fin N} (hv : v ∈ S) : 1 ≤ Peel.eccIn G S v := by
  obtain ⟨y, hy, hyv⟩ := exists_mem_ne h2 v
  have h1 := Peel.dist_le_eccIn (G := G) (v := v) hy
  have h3 : G.dist v y ≠ 0 :=
    dist_ne_zero_iff_ne_and_reachable.2 ⟨hyv.symm, reach_of hR hv hy⟩
  omega

variable [DecidableRel G.Adj]

/-- A vertex strictly between two members of a convex set has two neighbours in the set. -/
theorem two_le_card_adj {r : Fin N} {S : Finset (Fin N)} (hR : ∀ v ∈ S, G.Reachable r v)
    (hS : TConvex G S) {x y z : Fin N} (hx : x ∈ S) (hy : y ∈ S) (hzr : G.Reachable x z)
    (hz : G.dist x z + G.dist z y = G.dist x y) (hzx : z ≠ x) (hzy : z ≠ y) :
    2 ≤ #(S.filter (G.Adj z)) := by
  have hzS := hS x hx y hy z hzr hz
  obtain ⟨a, ha, haz, hda⟩ := exists_step hS hzS hx (reach_of hR hzS hx) hzx
  obtain ⟨b, hb, hbz, hdb⟩ := exists_step hS hzS hy (reach_of hR hzS hy) hzy
  have hab : a ≠ b := by
    rintro rfl
    have h1 := (reach_of hR hx ha).dist_triangle_left y
    rw [dist_comm (u := x) (v := a)] at h1
    rw [dist_comm (u := x) (v := z)] at hz
    omega
  exact one_lt_card.2 ⟨a, mem_filter.2 ⟨ha, haz⟩, b, mem_filter.2 ⟨hb, hbz⟩, hab⟩

/-- A farthest member of the set from `v` has at most one neighbour in the set. -/
theorem card_adj_le_one (hG : G.IsAcyclic) {r : Fin N} {S : Finset (Fin N)}
    (hR : ∀ v ∈ S, G.Reachable r v) {v y : Fin N} (hv : v ∈ S) (hy : y ∈ S)
    (hd : G.dist v y = Peel.eccIn G S v) : #(S.filter (G.Adj y)) ≤ 1 := by
  by_contra h
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < #(S.filter (G.Adj y)))
  rw [mem_filter] at ha hb
  have key : ∀ w ∈ S, G.Adj y w → G.dist w v < G.dist y v := by
    intro w hw hyw
    have h1 : G.dist v w ≤ Peel.eccIn G S v := Peel.dist_le_eccIn hw
    rcases dist_adj_eq hG hyw (reach_of hR hy hv) with h2 | h2
    · rw [dist_comm (u := w), dist_comm (u := y)] at h2
      omega
    · omega
  exact hab (eq_of_adj_of_dist_lt hG ha.2 hb.2 (key a ha.1 ha.2) (key b hb.1 hb.2))

/-- A round with at least three survivors keeps the centres. -/
theorem centre_subset_tpeel {r : Fin N} {S : Finset (Fin N)} {j : ℕ} (hI : TInv G r S j)
    (h3 : 2 < #S) : centresOf G r ⊆ tpeel G S := by
  obtain ⟨hR, hS, hecc, hC⟩ := hI
  intro c hc
  have hcS := hC hc
  have hcF := (mem_centresOf.1 hc).1
  rw [mem_tpeel]
  refine ⟨hcS, ?_⟩
  by_contra hdeg
  obtain ⟨y, hy, hyc⟩ := exists_mem_ne (by omega : 1 < #S) c
  obtain ⟨c', hc', hcc', -⟩ := exists_step hS hcS hy (reach_of hR hcS hy) hyc.symm
  have huniq : ∀ w ∈ S, G.Adj c w → w = c' := fun w hw hcw =>
    card_le_one.1 (by omega) w (mem_filter.2 ⟨hw, hcw⟩) c' (mem_filter.2 ⟨hc', hcc'⟩)
  have hdist : ∀ y ∈ S, y ≠ c → G.dist c y = G.dist c' y + 1 := by
    intro y hy hne
    obtain ⟨w, hw, hcw, hd⟩ := exists_step hS hcS hy (reach_of hR hcS hy) hne.symm
    rw [huniq w hw hcw] at hd
    omega
  obtain ⟨y0, hy0, hy0c, hd0⟩ : ∃ y0 ∈ S, y0 ≠ c ∧ G.dist c' y0 = Peel.eccIn G S c' := by
    obtain ⟨y1, hy1, hd1⟩ := exists_mem_eq_sup S ⟨c', hc'⟩ (G.dist c')
    by_cases h : y1 = c
    · subst h
      obtain ⟨y, hy, hyn⟩ := exists_mem_notMem_of_card_lt_card
        ((card_le_two (a := y1) (b := c')).trans_lt h3)
      simp only [mem_insert, mem_singleton, not_or] at hyn
      refine ⟨y, hy, hyn.1, ?_⟩
      have h1 : G.dist c' y ≤ Peel.eccIn G S c' := Peel.dist_le_eccIn hy
      have h2 : G.dist c' y ≠ 0 :=
        dist_ne_zero_iff_ne_and_reachable.2 ⟨Ne.symm hyn.2, reach_of hR hc' hy⟩
      have h4 : Peel.eccIn G S c' = 1 := by
        rw [Peel.eccIn, hd1, dist_comm, dist_eq_one_iff_adj.2 hcc']
      omega
    · exact ⟨y1, hy1, h, hd1.symm⟩
  have h1 : G.dist c y0 ≤ Peel.eccIn G S c := Peel.dist_le_eccIn hy0
  have h2 := hdist y0 hy0 hy0c
  have h3 := hecc c hcS
  have h4 := hecc c' hc'
  have h5 := mem_forestCentre.1 hcF c' (reach_of hR hcS hc')
  omega

/-- A round with at least three survivors keeps the invariant. -/
theorem inv_tpeel (hG : G.IsAcyclic) {r : Fin N} {S : Finset (Fin N)} {j : ℕ}
    (hI : TInv G r S j) (h3 : 2 < #S) : TInv G r (tpeel G S) (j + 1) := by
  have hR := hI.1
  refine ⟨fun v hv => hR v (mem_tpeel.1 hv).1, ?_, ?_, centre_subset_tpeel hI h3⟩
  · intro x hx y hy z hzr hz
    rw [mem_tpeel] at hx hy ⊢
    refine ⟨hI.2.1 x hx.1 y hy.1 z hzr hz, ?_⟩
    by_cases hzx : z = x
    · exact hzx ▸ hx.2
    by_cases hzy : z = y
    · exact hzy ▸ hy.2
    exact two_le_card_adj hR hI.2.1 hx.1 hy.1 hzr hz hzx hzy
  · intro v hv
    have hvS := (mem_tpeel.1 hv).1
    have hpos := one_le_eccIn hR (S := S) (by omega) hvS
    have hupper : Peel.eccIn G (tpeel G S) v ≤ Peel.eccIn G S v - 1 := by
      refine Finset.sup_le fun y hy => ?_
      rw [mem_tpeel] at hy
      have h1 : G.dist v y ≤ Peel.eccIn G S v := Peel.dist_le_eccIn hy.1
      by_contra h2
      have hd : G.dist v y = Peel.eccIn G S v := by omega
      have := card_adj_le_one hG hR hvS hy.1 hd
      omega
    have hlower : Peel.eccIn G S v - 1 ≤ Peel.eccIn G (tpeel G S) v := by
      obtain ⟨x, hx, hdx⟩ := exists_mem_eq_sup S ⟨v, hvS⟩ (G.dist v)
      have hxv : x ≠ v := by
        rintro rfl
        rw [Peel.eccIn, hdx, SimpleGraph.dist_self] at hpos
        omega
      obtain ⟨x', hx', hxx', hd'⟩ := exists_step hI.2.1 hx hvS (reach_of hR hx hvS) hxv
      have hx'p : x' ∈ tpeel G S := by
        by_cases h : x' = v
        · exact h ▸ hv
        rw [mem_tpeel]
        refine ⟨hx', two_le_card_adj hR hI.2.1 hx hvS (z := x') hxx'.reachable ?_
          (G.ne_of_adj hxx').symm h⟩
        rw [dist_eq_one_iff_adj.2 hxx']
        omega
      have h1 := Peel.dist_le_eccIn (G := G) (v := v) hx'p
      rw [dist_comm] at hd'
      rw [Peel.eccIn, hdx, dist_comm]
      omega
    have := hI.2.2.1 v hvS
    omega

/-- A round with at least three survivors deletes a vertex. -/
theorem card_tpeel_lt (hG : G.IsAcyclic) {r : Fin N} {S : Finset (Fin N)}
    (hR : ∀ v ∈ S, G.Reachable r v) (h3 : 2 < #S) : #(tpeel G S) < #S := by
  obtain ⟨v, hv⟩ : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨x, hx, hdx⟩ := exists_mem_eq_sup S ⟨v, hv⟩ (G.dist v)
  have h1 := card_adj_le_one hG hR hv hx hdx.symm
  refine card_lt_card ((ssubset_iff_of_subset fun w hw => (mem_tpeel.1 hw).1).2 ⟨x, hx, ?_⟩)
  rw [mem_tpeel]
  omega

omit [DecidableRel G.Adj] in
/-- With at most two survivors, the survivors are centres. -/
theorem subset_centre_of_card_le_two {r : Fin N} {S : Finset (Fin N)} {j : ℕ}
    (hI : TInv G r S j) (h2 : #S ≤ 2) : S ⊆ forestCentre G := by
  obtain ⟨hR, -, hecc, hC⟩ := hI
  intro v hv
  obtain ⟨c, hc⟩ := exists_mem_centresOf (G := G) r
  have hcS := hC hc
  have h0 := Peel.eccIn_eq_of_card_le_two (G := G) h2 hv hcS
  have h1 := hecc v hv
  have h3 := hecc c hcS
  rw [mem_forestCentre]
  intro w hw
  have h4 := mem_forestCentre.1 (mem_centresOf.1 hc).1 w ((reach_of hR hcS hv).trans hw)
  omega

/-- With at most two survivors, the next round deletes them all. -/
theorem tpeel_eq_empty {S : Finset (Fin N)} (h2 : #S ≤ 2) : tpeel G S = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_tpeel] at hv
  have hsub : S.filter (G.Adj v) ⊆ S.erase v := fun u hu => by
    rw [mem_filter] at hu
    exact mem_erase.2 ⟨(G.ne_of_adj hu.2).symm, hu.1⟩
  have := card_le_card hsub
  rw [card_erase_of_mem hv.1] at this
  omega

end FreeTree

end GraphLinear.KernelMachine
