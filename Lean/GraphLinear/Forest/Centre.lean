import GraphLinear.Forest.Distance
import GraphLinear.Forest.Free

/-!
# Centres of trees and of forests

The centre part of records lem::forest. In a forest every tree has one centre or two adjacent
centres, where the centres of a tree are its vertices of minimum eccentricity within the tree
(`centresOf_card`). Two centres at distance at least `2` are impossible: the neighbour of one of
them towards the other would have smaller eccentricity. For a tree the per-component centre is
Mathlib's centre (`forestCentre_eq_centre`), so a tree has one centre or two adjacent centres
(`centre_card`).
-/

namespace GraphLinear.Forest

open Finset SimpleGraph

variable {N : ℕ} {G : Graph N}

theorem mem_compVerts {v w : Fin N} : w ∈ compVerts G v ↔ G.Reachable v w := by
  simp [compVerts]

theorem compVerts_eq {v w : Fin N} (h : G.Reachable v w) : compVerts G v = compVerts G w := by
  ext x
  rw [mem_compVerts, mem_compVerts]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

theorem dist_le_localEcc {v w : Fin N} (h : G.Reachable v w) : G.dist v w ≤ localEcc G v :=
  le_sup (f := G.dist v) (mem_compVerts.2 h)

theorem exists_dist_eq_localEcc (v : Fin N) :
    ∃ w, G.Reachable v w ∧ G.dist v w = localEcc G v := by
  obtain ⟨w, hw, he⟩ :=
    exists_mem_eq_sup (compVerts G v) ⟨v, mem_compVerts.2 (Reachable.refl v)⟩ (G.dist v)
  exact ⟨w, mem_compVerts.1 hw, he.symm⟩

theorem localEcc_le_iff {v : Fin N} {k : ℕ} :
    localEcc G v ≤ k ↔ ∀ w, G.Reachable v w → G.dist v w ≤ k := by
  simp [localEcc, Finset.sup_le_iff, mem_compVerts]

theorem mem_forestCentre {v : Fin N} :
    v ∈ forestCentre G ↔ ∀ w, G.Reachable v w → localEcc G v ≤ localEcc G w := by
  simp [forestCentre]

theorem mem_centresOf {v c : Fin N} :
    c ∈ centresOf G v ↔ c ∈ forestCentre G ∧ G.Reachable v c := by
  simp [centresOf]

/-- Every component contains a centre. -/
theorem exists_mem_centresOf (v : Fin N) : ∃ c, c ∈ centresOf G v := by
  obtain ⟨c, hc, hmin⟩ := (compVerts G v).exists_min_image (localEcc G)
    ⟨v, mem_compVerts.2 (Reachable.refl v)⟩
  refine ⟨c, mem_centresOf.2 ⟨mem_forestCentre.2 fun w hw => hmin w ?_, mem_compVerts.1 hc⟩⟩
  exact mem_compVerts.2 ((mem_compVerts.1 hc).trans hw)

/-- Every vertex reaches a centre. -/
theorem exists_mem_forestCentre_reachable (v : Fin N) :
    ∃ c ∈ forestCentre G, G.Reachable v c := by
  obtain ⟨c, hc⟩ := exists_mem_centresOf (G := G) v
  exact ⟨c, (mem_centresOf.1 hc).1, (mem_centresOf.1 hc).2⟩

theorem localEcc_eq_of_mem_forestCentre {a b : Fin N} (ha : a ∈ forestCentre G)
    (hb : b ∈ forestCentre G) (h : G.Reachable a b) : localEcc G a = localEcc G b :=
  le_antisymm (mem_forestCentre.1 ha b h) (mem_forestCentre.1 hb a h.symm)

/-- Two distinct centres of one tree of a forest are adjacent. -/
theorem adj_of_mem_forestCentre (hG : G.IsAcyclic) {a b : Fin N} (ha : a ∈ forestCentre G)
    (hb : b ∈ forestCentre G) (hab : G.Reachable a b) (hne : a ≠ b) : G.Adj a b := by
  rw [← dist_eq_one_iff_adj]
  have hpos : G.dist a b ≠ 0 := dist_ne_zero_iff_ne_and_reachable.2 ⟨hne, hab⟩
  by_contra h1
  obtain ⟨m, ham, hmb⟩ := exists_adj_dist_succ hab hne
  have hmbr : G.Reachable m b := ham.symm.reachable.trans hab
  have hmne : m ≠ b := by
    rintro rfl
    simp only [SimpleGraph.dist_self] at hmb
    omega
  obtain ⟨m', hmm', hm'b⟩ := exists_adj_dist_succ hmbr hmne
  have hm'a : a ≠ m' := by
    rintro rfl
    omega
  have hbm : G.dist b m ≠ 0 := dist_ne_zero_iff_ne_and_reachable.2 ⟨hmne.symm, hmbr.symm⟩
  have heq := localEcc_eq_of_mem_forestCentre ha hb hab
  have hlt : localEcc G m < localEcc G a := by
    have hpos' : 0 < localEcc G a := lt_of_lt_of_le (by omega) (dist_le_localEcc hab)
    rw [localEcc, Finset.sup_lt_iff (by simpa using hpos')]
    intro x hx
    have hax : G.Reachable a x := ham.reachable.trans (mem_compVerts.1 hx)
    rcases dist_adj_eq hG ham hax with h | h
    · have h2 := dist_eq_add_of_steps_ne (x := x) (b := b) hG ham.symm hmm' hm'a (by omega)
        (by omega)
      have hbx : G.dist b x ≤ localEcc G b := dist_le_localEcc (hab.symm.trans hax)
      omega
    · have := dist_le_localEcc hax
      omega
  exact absurd (mem_forestCentre.1 ha m ham.reachable) (not_le.2 hlt)

/-- An acyclic graph has no triangle. -/
theorem not_triangle_of_isAcyclic {V : Type*} {H : SimpleGraph V} (hH : H.IsAcyclic) {a b c : V}
    (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) : False := by
  have h1 := dist_adj_eq hH hab hac.reachable
  rw [dist_eq_one_iff_adj.2 hac, dist_eq_one_iff_adj.2 hbc] at h1
  omega

/-- In a forest every tree has one centre or two adjacent centres. -/
theorem centresOf_card (hG : G.IsAcyclic) (v : Fin N) :
    #(centresOf G v) = 1 ∨
      (#(centresOf G v) = 2 ∧ ∀ a ∈ centresOf G v, ∀ b ∈ centresOf G v, a ≠ b → G.Adj a b) := by
  have hadj : ∀ a ∈ centresOf G v, ∀ b ∈ centresOf G v, a ≠ b → G.Adj a b := by
    intro a ha b hb hne
    rw [mem_centresOf] at ha hb
    exact adj_of_mem_forestCentre hG ha.1 hb.1 (ha.2.symm.trans hb.2) hne
  obtain ⟨c, hc⟩ := exists_mem_centresOf (G := G) v
  have h1 : 1 ≤ #(centresOf G v) := card_pos.2 ⟨c, hc⟩
  have h3 : #(centresOf G v) ≤ 2 := by
    by_contra h
    obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ :=
      (two_lt_card (s := centresOf G v)).1 (by omega)
    exact not_triangle_of_isAcyclic hG (hadj a ha b hb hab) (hadj a ha d hd had)
      (hadj b hb d hd hbd)
  rcases (by omega : #(centresOf G v) = 1 ∨ #(centresOf G v) = 2) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hadj⟩

/-- For a connected graph the eccentricity within the component is the eccentricity. -/
theorem localEcc_eq_eccent (hG : G.Connected) (v : Fin N) :
    (localEcc G v : ℕ∞) = G.eccent v := by
  apply le_antisymm
  · obtain ⟨w, hw, he⟩ := exists_dist_eq_localEcc (G := G) v
    rw [← he, hw.coe_dist_eq_edist]
    exact edist_le_eccent
  · rw [eccent_le_iff]
    intro w
    rw [← (hG.preconnected v w).coe_dist_eq_edist]
    exact_mod_cast dist_le_localEcc (hG.preconnected v w)

/-- For a tree the per-component centre is the centre. -/
theorem forestCentre_eq_centre (hG : G.IsTree) : forestCentre G = centre G := by
  ext v
  rw [mem_forestCentre, mem_centre, mem_center_iff]
  have hc := hG.connected
  constructor
  · intro h
    apply le_antisymm
    · refine le_iInf fun w => ?_
      rw [← localEcc_eq_eccent hc, ← localEcc_eq_eccent hc]
      exact_mod_cast h w (hc.preconnected v w)
    · exact radius_le_eccent
  · intro h w _
    have h1 : G.eccent v ≤ G.eccent w := h ▸ radius_le_eccent
    rw [← localEcc_eq_eccent hc, ← localEcc_eq_eccent hc] at h1
    exact_mod_cast h1

/-- In a tree the centres of the tree of any vertex form the centre. -/
theorem centresOf_eq_centre (hG : G.IsTree) (v : Fin N) : centresOf G v = centre G := by
  rw [← forestCentre_eq_centre hG]
  ext c
  rw [mem_centresOf]
  exact ⟨fun h => h.1, fun h => ⟨h, hG.connected.preconnected v c⟩⟩

/-- A tree has one centre or two adjacent centres. -/
theorem centre_card {G : Graph N} (hG : G.IsTree) :
    #(centre G) = 1 ∨ (#(centre G) = 2 ∧ ∀ a ∈ centre G, ∀ b ∈ centre G, a ≠ b → G.Adj a b) := by
  obtain ⟨v⟩ := hG.connected.nonempty
  rw [← centresOf_eq_centre hG v]
  exact centresOf_card hG.isAcyclic v

end GraphLinear.Forest
