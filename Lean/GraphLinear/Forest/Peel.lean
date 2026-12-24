import GraphLinear.Forest.Centre

/-!
# Leaf peeling finds the centre of a tree

Simultaneous leaf peeling (`peelCentre`, records lem::forest) leaves exactly the centre of a tree
(`peelCentre_eq_centre`). The remaining set after `j` rounds is convex (it contains every vertex
between two of its members), contains the centre, and the eccentricity of each remaining vertex
within the remaining set is its eccentricity in the tree minus `j`: a round deletes the leaves,
the farthest vertices are leaves, and the second vertex on a path towards a farthest vertex
survives. A centre is never a leaf while at least three vertices remain. When at most two
vertices remain they have equal eccentricities, so they are all centres.
-/

namespace GraphLinear.Forest

open Finset SimpleGraph

variable {N : ℕ} {G : Graph N}

namespace Peel

/-- A vertex set is convex when it contains every vertex between two of its members. -/
def Convex (G : Graph N) (S : Finset (Fin N)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z, G.dist x z + G.dist z y = G.dist x y → z ∈ S

/-- The eccentricity of `v` within the vertex set `S`. -/
noncomputable def eccIn (G : Graph N) (S : Finset (Fin N)) (v : Fin N) : ℕ := S.sup (G.dist v)

/-- The invariant of peeling after `j` rounds. -/
def Inv (G : Graph N) (S : Finset (Fin N)) (j : ℕ) : Prop :=
  Convex G S ∧ (∀ v ∈ S, eccIn G S v + j = localEcc G v) ∧ forestCentre G ⊆ S

theorem dist_le_eccIn {S : Finset (Fin N)} {v y : Fin N} (hy : y ∈ S) :
    G.dist v y ≤ eccIn G S v :=
  le_sup (f := G.dist v) hy

/-- From a member of a convex set, a step towards another member stays in the set. -/
theorem exists_step (hG : G.IsTree) {S : Finset (Fin N)} (hS : Convex G S) {x y : Fin N}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ∃ w ∈ S, G.Adj x w ∧ G.dist w y + 1 = G.dist x y := by
  obtain ⟨w, hw, hd⟩ := exists_adj_dist_succ (hG.connected.preconnected x y) hne
  refine ⟨w, hS x hx y hy w ?_, hw, hd⟩
  rw [dist_eq_one_iff_adj.2 hw]
  omega

theorem one_le_eccIn (hG : G.IsTree) {S : Finset (Fin N)} (h2 : 1 < #S) (v : Fin N) :
    1 ≤ eccIn G S v := by
  obtain ⟨y, hy, hyv⟩ := exists_mem_ne h2 v
  have h1 := dist_le_eccIn (G := G) (v := v) hy
  have h3 : G.dist v y ≠ 0 :=
    dist_ne_zero_iff_ne_and_reachable.2 ⟨hyv.symm, hG.connected.preconnected v y⟩
  omega

variable [DecidableRel G.Adj]

/-- A vertex strictly between two members of a convex set has two neighbours in the set. -/
theorem two_le_card_adj (hG : G.IsTree) {S : Finset (Fin N)} (hS : Convex G S) {x y z : Fin N}
    (hx : x ∈ S) (hy : y ∈ S) (hz : G.dist x z + G.dist z y = G.dist x y) (hzx : z ≠ x)
    (hzy : z ≠ y) : 2 ≤ #(S.filter (G.Adj z)) := by
  have hzS := hS x hx y hy z hz
  obtain ⟨a, ha, haz, hda⟩ := exists_step hG hS hzS hx hzx
  obtain ⟨b, hb, hbz, hdb⟩ := exists_step hG hS hzS hy hzy
  have hab : a ≠ b := by
    rintro rfl
    have h1 := (hG.connected.preconnected x a).dist_triangle_left y
    rw [dist_comm (u := x) (v := a)] at h1
    rw [dist_comm (u := x) (v := z)] at hz
    omega
  exact one_lt_card.2 ⟨a, mem_filter.2 ⟨ha, haz⟩, b, mem_filter.2 ⟨hb, hbz⟩, hab⟩

/-- A farthest member of the set from `v` has at most one neighbour in the set. -/
theorem card_adj_le_one (hG : G.IsTree) {S : Finset (Fin N)} {v y : Fin N}
    (hd : G.dist v y = eccIn G S v) : #(S.filter (G.Adj y)) ≤ 1 := by
  by_contra h
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < #(S.filter (G.Adj y)))
  rw [mem_filter] at ha hb
  have key : ∀ w ∈ S, G.Adj y w → G.dist w v < G.dist y v := by
    intro w hw hyw
    have h1 : G.dist v w ≤ eccIn G S v := dist_le_eccIn hw
    rcases dist_adj_eq hG.isAcyclic hyw (hG.connected.preconnected y v) with h2 | h2
    · rw [dist_comm (u := w), dist_comm (u := y)] at h2
      omega
    · omega
  exact hab (eq_of_adj_of_dist_lt hG.isAcyclic ha.2 hb.2 (key a ha.1 ha.2) (key b hb.1 hb.2))

theorem mem_peel {S : Finset (Fin N)} (h3 : 2 < #S) {v : Fin N} :
    v ∈ peel G S ↔ v ∈ S ∧ 2 ≤ #(S.filter (G.Adj v)) := by
  simp only [peel, show ¬ #S ≤ 2 by omega, ↓reduceIte, mem_filter]

/-- A round of peeling with at least three remaining vertices keeps the centre. -/
theorem centre_subset_peel (hG : G.IsTree) {S : Finset (Fin N)} {j : ℕ} (hI : Inv G S j)
    (h3 : 2 < #S) : forestCentre G ⊆ peel G S := by
  obtain ⟨hS, hecc, hC⟩ := hI
  have hr := hG.connected.preconnected
  intro c hc
  have hcS := hC hc
  rw [mem_peel h3]
  refine ⟨hcS, ?_⟩
  by_contra hdeg
  obtain ⟨y, hy, hyc⟩ := exists_mem_ne (by omega : 1 < #S) c
  obtain ⟨c', hc', hcc', -⟩ := exists_step hG hS hcS hy hyc.symm
  have huniq : ∀ w ∈ S, G.Adj c w → w = c' := fun w hw hcw =>
    card_le_one.1 (by omega) w (mem_filter.2 ⟨hw, hcw⟩) c' (mem_filter.2 ⟨hc', hcc'⟩)
  have hdist : ∀ y ∈ S, y ≠ c → G.dist c y = G.dist c' y + 1 := by
    intro y hy hne
    obtain ⟨w, hw, hcw, hd⟩ := exists_step hG hS hcS hy hne.symm
    rw [huniq w hw hcw] at hd
    omega
  obtain ⟨y0, hy0, hy0c, hd0⟩ : ∃ y0 ∈ S, y0 ≠ c ∧ G.dist c' y0 = eccIn G S c' := by
    obtain ⟨y1, hy1, hd1⟩ := exists_mem_eq_sup S ⟨c', hc'⟩ (G.dist c')
    by_cases h : y1 = c
    · subst h
      obtain ⟨y, hy, hyn⟩ := exists_mem_notMem_of_card_lt_card
        ((card_le_two (a := y1) (b := c')).trans_lt h3)
      simp only [mem_insert, mem_singleton, not_or] at hyn
      refine ⟨y, hy, hyn.1, ?_⟩
      have h1 : G.dist c' y ≤ eccIn G S c' := dist_le_eccIn hy
      have h2 : G.dist c' y ≠ 0 := dist_ne_zero_iff_ne_and_reachable.2 ⟨Ne.symm hyn.2, hr _ _⟩
      have h4 : eccIn G S c' = 1 := by
        rw [eccIn, hd1, dist_comm, dist_eq_one_iff_adj.2 hcc']
      omega
    · exact ⟨y1, hy1, h, hd1.symm⟩
  have h1 : G.dist c y0 ≤ eccIn G S c := dist_le_eccIn hy0
  have h2 := hdist y0 hy0 hy0c
  have h3 := hecc c hcS
  have h4 := hecc c' hc'
  have h5 := mem_forestCentre.1 hc c' (hr c c')
  omega

/-- A round of peeling with at least three remaining vertices keeps the invariant. -/
theorem inv_peel (hG : G.IsTree) {S : Finset (Fin N)} {j : ℕ} (hI : Inv G S j) (h3 : 2 < #S) :
    Inv G (peel G S) (j + 1) := by
  refine ⟨?_, ?_, centre_subset_peel hG hI h3⟩
  · intro x hx y hy z hz
    rw [mem_peel h3] at hx hy ⊢
    refine ⟨hI.1 x hx.1 y hy.1 z hz, ?_⟩
    by_cases hzx : z = x
    · exact hzx ▸ hx.2
    by_cases hzy : z = y
    · exact hzy ▸ hy.2
    exact two_le_card_adj hG hI.1 hx.1 hy.1 hz hzx hzy
  · intro v hv
    have hvS := ((mem_peel h3).1 hv).1
    have hpos := one_le_eccIn hG (S := S) (by omega) v
    have hupper : eccIn G (peel G S) v ≤ eccIn G S v - 1 := by
      refine Finset.sup_le fun y hy => ?_
      rw [mem_peel h3] at hy
      have h1 : G.dist v y ≤ eccIn G S v := dist_le_eccIn hy.1
      by_contra h2
      have hd : G.dist v y = eccIn G S v := by omega
      have := card_adj_le_one hG hd (S := S)
      omega
    have hlower : eccIn G S v - 1 ≤ eccIn G (peel G S) v := by
      obtain ⟨x, hx, hdx⟩ := exists_mem_eq_sup S ⟨v, hvS⟩ (G.dist v)
      have hxv : x ≠ v := by
        rintro rfl
        rw [eccIn, hdx, SimpleGraph.dist_self] at hpos
        omega
      obtain ⟨x', hx', hxx', hd'⟩ := exists_step hG hI.1 hx hvS hxv
      have hx'p : x' ∈ peel G S := by
        by_cases h : x' = v
        · exact h ▸ hv
        rw [mem_peel h3]
        refine ⟨hx', two_le_card_adj hG hI.1 hx hvS (z := x') ?_ (G.ne_of_adj hxx').symm h⟩
        rw [dist_eq_one_iff_adj.2 hxx']
        omega
      have h1 := dist_le_eccIn (G := G) (v := v) hx'p
      rw [dist_comm] at hd'
      rw [eccIn, hdx, dist_comm]
      omega
    have := hI.2.1 v hvS
    omega

/-- A round of peeling with at least three remaining vertices deletes a vertex. -/
theorem card_peel_lt (hG : G.IsTree) {S : Finset (Fin N)} (h3 : 2 < #S) :
    #(peel G S) < #S := by
  obtain ⟨v, hv⟩ : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨x, hx, hdx⟩ := exists_mem_eq_sup S ⟨v, hv⟩ (G.dist v)
  have h1 := card_adj_le_one hG hdx.symm (S := S) (y := x)
  refine card_lt_card ((ssubset_iff_of_subset fun w hw => ((mem_peel h3).1 hw).1).2 ⟨x, hx, ?_⟩)
  rw [mem_peel h3]
  omega

theorem iterate_peel (hG : G.IsTree) (k : ℕ) :
    ∃ j, Inv G ((peel G)^[k] univ) j ∧ #((peel G)^[k] univ) ≤ max 2 (N - k) := by
  induction k with
  | zero =>
    refine ⟨0, ⟨fun _ _ _ _ z _ => mem_univ z, fun v _ => ?_, subset_univ _⟩, ?_⟩
    · have : compVerts G v = univ := eq_univ_of_forall fun w =>
        mem_compVerts.2 (hG.connected.preconnected v w)
      simp [eccIn, localEcc, this]
    · simp
  | succ k ih =>
    obtain ⟨j, hI, hcard⟩ := ih
    rw [Function.iterate_succ_apply']
    by_cases h2 : #((peel G)^[k] univ) ≤ 2
    · simp only [peel, h2, ↓reduceIte]
      exact ⟨j, hI, by omega⟩
    · exact ⟨j + 1, inv_peel hG hI (by omega), by
        have := card_peel_lt hG (by omega) (S := (peel G)^[k] univ)
        omega⟩

omit [DecidableRel G.Adj] in
theorem eccIn_eq_of_card_le_two {S : Finset (Fin N)} (h2 : #S ≤ 2) {v c : Fin N} (hv : v ∈ S)
    (hc : c ∈ S) : eccIn G S v = eccIn G S c := by
  by_cases hvc : v = c
  · rw [hvc]
  have hS : ({v, c} : Finset (Fin N)) = S :=
    eq_of_subset_of_card_le (insert_subset hv (singleton_subset_iff.2 hc))
      (by rw [card_pair hvc]; exact h2)
  rw [← hS]
  simp [eccIn, dist_comm]

end Peel

/-- Simultaneous leaf peeling leaves exactly the centre of a tree. -/
theorem peelCentre_eq_centre (G : Graph N) [DecidableRel G.Adj] (hG : G.IsTree) :
    peelCentre G = centre G := by
  obtain ⟨j, ⟨-, hecc, hC⟩, hcard⟩ := Peel.iterate_peel hG N
  rw [← forestCentre_eq_centre hG]
  have hcard' : #(peelCentre G) ≤ 2 := by
    rw [peelCentre]
    simpa using hcard
  change ∀ v ∈ (peel G)^[N] univ, _ at hecc
  change forestCentre G ⊆ peelCentre G at hC
  refine Subset.antisymm (fun v hv => ?_) hC
  rw [mem_forestCentre]
  intro w _
  obtain ⟨c, hc⟩ := exists_mem_forestCentre_reachable (G := G) v
  have hcS := hC hc.1
  have h0 := Peel.eccIn_eq_of_card_le_two (G := G) hcard' hv hcS
  have h1 := hecc v hv
  have h2 := hecc c hcS
  change Peel.eccIn G (peelCentre G) v + j = localEcc G v at h1
  change Peel.eccIn G (peelCentre G) c + j = localEcc G c at h2
  have h3 := mem_forestCentre.1 hc.1 w (hG.connected.preconnected c w)
  omega

end GraphLinear.Forest
