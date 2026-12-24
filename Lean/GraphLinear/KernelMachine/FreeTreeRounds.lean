import GraphLinear.KernelMachine.FreeTree

/-!
# Simultaneous leaf removal in a forest: the rounds and the parents towards the centres

A sequence of vertex sets `X j` of a forest `G` follows the rule of leaf removal
(`FreeTree.IsRule`) when a vertex lies in `X (j + 1)` exactly when it lies in `X j` and at least
two of its neighbours do. For the tree of a vertex `r` whose vertices all lie in `X 0`, the
survivors `Sq G X r j` satisfy the invariant `FreeTree.TInv` of `KernelMachine/FreeTree.lean`
until they vanish, and they vanish after at most `N` rounds (`FreeTree.sq_inv`).

The main result, `FreeTree.adj_lt_iff_parent`: when `X 0` contains every vertex with a
neighbour and `ρ v` is the last round that `v` survives, the parent of `v` in the forest rooted at
its per-component centres (`rootAt G m (forestCentre G)`) is exactly the neighbour of `v` of a
strictly larger round.
-/

namespace GraphLinear.KernelMachine

open Finset SimpleGraph Forest

namespace FreeTree

variable {N : ℕ} {G : Graph N} [DecidableRel G.Adj] {X : ℕ → Finset (Fin N)}

/-- The sequence `X` follows the rule of simultaneous leaf removal. -/
def IsRule (G : Graph N) [DecidableRel G.Adj] (X : ℕ → Finset (Fin N)) : Prop :=
  ∀ j v, v ∈ X (j + 1) ↔ v ∈ X j ∧ 2 ≤ #((X j).filter (G.Adj v))

open Classical in
/-- The survivors of the tree of `r` after `j` rounds. -/
noncomputable def Sq (G : Graph N) (X : ℕ → Finset (Fin N)) (r : Fin N) (j : ℕ) :
    Finset (Fin N) :=
  (X j).filter (G.Reachable r)

omit [DecidableRel G.Adj] in
theorem mem_Sq {r v : Fin N} {j : ℕ} : v ∈ Sq G X r j ↔ v ∈ X j ∧ G.Reachable r v := by
  simp [Sq]

theorem filter_Sq_adj {r v : Fin N} {j : ℕ} (hr : G.Reachable r v) :
    (Sq G X r j).filter (G.Adj v) = (X j).filter (G.Adj v) := by
  ext u
  simp only [mem_filter, mem_Sq]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hr.trans h.2.reachable⟩, h.2⟩⟩

theorem Sq_succ (hX : IsRule G X) (r : Fin N) (j : ℕ) :
    Sq G X r (j + 1) = tpeel G (Sq G X r j) := by
  ext v
  rw [mem_Sq, hX, mem_tpeel, mem_Sq]
  constructor
  · rintro ⟨⟨hv, h2⟩, hr⟩
    exact ⟨⟨hv, hr⟩, by rwa [filter_Sq_adj hr]⟩
  · rintro ⟨⟨hv, hr⟩, h2⟩
    exact ⟨⟨hv, by rwa [filter_Sq_adj hr] at h2⟩, hr⟩

/-- **The survivors of one tree.** If all vertices of the tree of `r` lie in `X 0`, then after `j`
rounds its survivors are empty or satisfy the invariant, with at most `N - j` survivors. -/
theorem sq_inv (hG : G.IsAcyclic) (hX : IsRule G X) {r : Fin N}
    (hT : ∀ v, G.Reachable r v → v ∈ X 0) :
    ∀ j, Sq G X r j = ∅ ∨ (TInv G r (Sq G X r j) j ∧ #(Sq G X r j) + j ≤ N) := by
  intro j
  induction j with
  | zero =>
    right
    have e : Sq G X r 0 = compVerts G r := by
      ext v
      rw [mem_Sq, mem_compVerts]
      exact ⟨fun h => h.2, fun h => ⟨hT v h, h⟩⟩
    rw [e]
    refine ⟨⟨fun v hv => mem_compVerts.1 hv, fun x hx y hy z hz _ =>
      mem_compVerts.2 ((mem_compVerts.1 hx).trans hz), fun v hv => ?_,
      fun c hc => mem_compVerts.2 (mem_centresOf.1 hc).2⟩, ?_⟩
    · rw [Nat.add_zero, Peel.eccIn, localEcc, compVerts_eq (mem_compVerts.1 hv)]
    · simpa using card_le_univ (compVerts G r)
  | succ j ih =>
    rw [Sq_succ hX]
    rcases ih with h0 | ⟨hI, hc⟩
    · left
      rw [h0]
      simp [tpeel]
    · by_cases h3 : 2 < #(Sq G X r j)
      · right
        exact ⟨inv_tpeel hG hI h3, by have := card_tpeel_lt hG hI.1 h3; omega⟩
      · left
        exact tpeel_eq_empty (by omega)

section Tree

variable (hG : G.IsAcyclic) (hX : IsRule G X) {r : Fin N}
  (hT : ∀ v, G.Reachable r v → v ∈ X 0)
include hG hX hT

/-- While the tree has survivors, its centres survive. -/
theorem centres_sub {j : ℕ} (hne : (Sq G X r j).Nonempty) : centresOf G r ⊆ Sq G X r j := by
  rcases sq_inv hG hX hT j with h0 | ⟨hI, -⟩
  · rw [h0] at hne
    simp at hne
  · exact hI.2.2.2

/-- No vertex of the tree survives `N` rounds. -/
theorem not_mem_N {v : Fin N} (hv : G.Reachable r v) : v ∉ X N := by
  intro hm
  rcases sq_inv hG hX hT N with h0 | ⟨-, hc⟩
  · have : v ∈ Sq G X r N := mem_Sq.2 ⟨hm, hv⟩
    rw [h0] at this
    simp at this
  · have : 0 < #(Sq G X r N) := card_pos.2 ⟨v, mem_Sq.2 ⟨hm, hv⟩⟩
    omega

/-- The parent towards the centres of a survivor that is not a centre survives one more
round. -/
theorem step_parent {v w : Fin N} (hr : G.Reachable r v) (hv : v ∉ forestCentre G)
    (hvw : G.Adj v w) (hd : setDist G (forestCentre G) w < setDist G (forestCentre G) v)
    {j : ℕ} (hvj : v ∈ X j) : w ∈ X (j + 1) := by
  have hvS : v ∈ Sq G X r j := mem_Sq.2 ⟨hvj, hr⟩
  rcases sq_inv hG hX hT j with h0 | ⟨hI, -⟩
  · rw [h0] at hvS
    simp at hvS
  have h3 : 2 < #(Sq G X r j) := by
    by_contra h
    exact hv (subset_centre_of_card_le_two hI (by omega) hvS)
  obtain ⟨c, hc, hrc, hdc⟩ := exists_setDist_eq (exists_mem_forestCentre_reachable (G := G) v)
  have hcC : c ∈ centresOf G r := mem_centresOf.2 ⟨hc, hr.trans hrc⟩
  have hcS : c ∈ Sq G X r j := hI.2.2.2 hcC
  have hvc : v ≠ c := fun e => hv (e ▸ hc)
  obtain ⟨w', hw', hd'⟩ := exists_adj_dist_succ hrc hvc
  have hw'd : setDist G (forestCentre G) w' < setDist G (forestCentre G) v :=
    (setDist_le hc (hw'.symm.reachable.trans hrc)).trans_lt (by omega)
  have e : w' = w := eq_of_setDist_lt hG hw' hw'd hvw hd
  rw [← e]
  have hmem : w' ∈ Sq G X r (j + 1) := by
    rw [Sq_succ hX]
    have hdist : G.dist v w' + G.dist w' c = G.dist v c := by
      rw [dist_eq_one_iff_adj.2 hw']
      omega
    by_cases hwc : w' = c
    · rw [hwc]
      exact centre_subset_tpeel hI h3 hcC
    · rw [mem_tpeel]
      exact ⟨hI.2.1 v hvS c hcS w' hw'.reachable hdist,
        two_le_card_adj hI.1 hI.2.1 hvS hcS hw'.reachable hdist (G.ne_of_adj hw').symm hwc⟩
  exact (mem_Sq.1 hmem).1

/-- The centres of a tree survive the same rounds. -/
theorem centre_mem {c c' : Fin N} (hc : c ∈ centresOf G r) (hc' : c' ∈ centresOf G r) {j : ℕ}
    (h : c ∈ X j) : c' ∈ X j :=
  (mem_Sq.1 (centres_sub hG hX hT ⟨c, mem_Sq.2 ⟨h, (mem_centresOf.1 hc).2⟩⟩ hc')).1

end Tree

omit [DecidableRel G.Adj] in
/-- When `X 0` contains every vertex with a neighbour, it contains the tree of every vertex with
a neighbour. -/
theorem reach_mem_X0 (hX0 : ∀ v w, G.Adj v w → v ∈ X 0) {r r' : Fin N} (hrr : G.Adj r r') :
    ∀ v, G.Reachable r v → v ∈ X 0 := by
  intro v hv
  by_cases e : v = r
  · rw [e]
    exact hX0 _ _ hrr
  · obtain ⟨w, hw, -⟩ := exists_adj_dist_succ hv.symm e
    exact hX0 v w hw

/-- **The parents towards the centres are the neighbours of a larger round.** For a forest `G`
and a sequence `X` that starts with every vertex with a neighbour and follows the rule of leaf
removal, with `ρ v` the last round that `v` survives, the parent of `v` in the forest rooted at
the per-component centres is its neighbour of a strictly larger round. -/
theorem adj_lt_iff_parent (hG : G.IsAcyclic) (hX0 : ∀ v w, G.Adj v w → v ∈ X 0)
    (hX : IsRule G X) (ρ : Fin N → ℕ) (hρ : ∀ v, v ∈ X 0 → v ∉ X N → ∀ j, v ∈ X j ↔ j ≤ ρ v)
    (m : Fin N → ℕ) (v w : Fin N) :
    (G.Adj v w ∧ ρ v < ρ w) ↔ (rootAt G m (forestCentre G)).parent v = some w := by
  have P3 : ∀ v w, (rootAt G m (forestCentre G)).parent v = some w → ρ v < ρ w := by
    intro v w h
    obtain ⟨hv, hvw, hd⟩ := rootAt_parent_eq_some h
    have hT := reach_mem_X0 hX0 hvw
    have hv0 := hX0 v w hvw
    have hvN := not_mem_N hG hX hT (Reachable.refl v)
    have hw0 := hX0 w v hvw.symm
    have hwN := not_mem_N hG hX hT hvw.reachable
    have h1 := (hρ v hv0 hvN (ρ v)).2 le_rfl
    have h2 := step_parent hG hX hT (Reachable.refl v) hv hvw hd h1
    exact (hρ w hw0 hwN _).1 h2
  have P4 : ∀ c c', c ∈ forestCentre G → c' ∈ forestCentre G → G.Adj c c' → ρ c = ρ c' := by
    intro c c' hc hc' h
    have hT := reach_mem_X0 hX0 h
    have m1 : c ∈ centresOf G c := mem_centresOf.2 ⟨hc, Reachable.refl c⟩
    have m2 : c' ∈ centresOf G c := mem_centresOf.2 ⟨hc', h.reachable⟩
    have hc0 := hX0 c c' h
    have hc0' := hX0 c' c h.symm
    have hcN := not_mem_N hG hX hT (Reachable.refl c)
    have hcN' := not_mem_N hG hX hT h.reachable
    have a1 := (hρ c' hc0' hcN' _).1 (centre_mem hG hX hT m1 m2 ((hρ c hc0 hcN _).2 le_rfl))
    have a2 := (hρ c hc0 hcN _).1 (centre_mem hG hX hT m2 m1 ((hρ c' hc0' hcN' _).2 le_rfl))
    omega
  constructor
  · rintro ⟨hvw, hlt⟩
    rcases (adj_iff_rootAt hG m v w).1 hvw with h | h | ⟨-, hv, hw, -⟩
    · exact h
    · exact absurd (P3 w v h) (by omega)
    · exact absurd (P4 v w hv hw hvw) (by omega)
  · intro h
    exact ⟨(rootAt_parent_eq_some h).2.1, P3 v w h⟩

end FreeTree

end GraphLinear.KernelMachine
