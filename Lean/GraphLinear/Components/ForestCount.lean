import GraphLinear.Components.Forests
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.BigOperators

/-!
# The number of spanning forests of a family

components lem::witnesses, step 2b (the tree count): a family of `t` disjoint `a`-sets carries
at most `(a^{a-1})^t` forests with one spanning tree on each set (`card_forestsOn_le`).

In the tree `T_J` of a forest on a set `J`, take the root `r = min J` and for every `v ∈ J`,
`v ≠ r`, a parent: a neighbour of `v` closer to `r` in `T` (the second vertex of a shortest
walk). The `a - 1` edges `{v, par v}` are distinct (the endpoint farther from `r` is `v`) and
are edges of `T_J`, which has `a - 1` edges, so they are all of them: the forest is determined
by its parent function (`eq_of_parentOf_eq`), no acyclicity being needed. The parent function
maps the non-root vertices of each set into the set and fixes every other vertex, so there are
at most `(a^{a-1})^t` of them.
-/

namespace GraphLinear.Components

open Finset
open scoped Classical

variable {n : ℕ}

/-- The block of `v` in a family of sets: the union of the sets containing `v` (the set
containing `v` for a family of disjoint sets, empty if no set contains `v`). -/
noncomputable def blockOf (F : Finset (Finset (Fin n))) (v : Fin n) : Finset (Fin n) :=
  (F.filter (v ∈ ·)).biUnion id

/-- The root of the block of `v`: its least vertex (`v` itself if no set contains `v`). -/
noncomputable def rootOf (F : Finset (Finset (Fin n))) (v : Fin n) : Fin n :=
  if h : (blockOf F v).Nonempty then (blockOf F v).min' h else v

/-- A parent of `v` in `T`: a neighbour of `v` closer to the root of its block (`v` itself if
there is none). -/
noncomputable def parentOf (T : Graph n) (F : Finset (Finset (Fin n))) (v : Fin n) : Fin n :=
  if h : ∃ u, T.Adj v u ∧ T.dist u (rootOf F v) < T.dist v (rootOf F v) then h.choose else v

section Family

variable {F : Finset (Finset (Fin n))} (hF : (F : Set (Finset (Fin n))).PairwiseDisjoint id)
include hF

/-- For a family of disjoint sets, the block of a vertex of a set is that set. -/
theorem blockOf_eq {J : Finset (Fin n)} (hJ : J ∈ F) {v : Fin n} (hv : v ∈ J) :
    blockOf F v = J := by
  ext w
  simp only [blockOf, mem_biUnion, mem_filter, id]
  constructor
  · rintro ⟨J', ⟨hJ', hvJ'⟩, hw⟩
    by_cases heq : J' = J
    · exact heq ▸ hw
    · exact absurd hv (Finset.disjoint_left.1 (hF hJ' hJ heq) hvJ')
  · exact fun hw => ⟨J, ⟨hJ, hv⟩, hw⟩

/-- For a family of disjoint sets, the root of a vertex of a set is the least vertex of the
set. -/
theorem rootOf_eq {J : Finset (Fin n)} (hJ : J ∈ F) {v : Fin n} (hv : v ∈ J) :
    rootOf F v = J.min' ⟨v, hv⟩ := by
  have hb := blockOf_eq hF hJ hv
  have hne : (blockOf F v).Nonempty := hb ▸ ⟨v, hv⟩
  rw [rootOf, dite_eq_left hne]
  have key : ∀ (s : Finset (Fin n)) (h1 : s.Nonempty), s = J →
      s.min' h1 = J.min' ⟨v, hv⟩ := by
    rintro s h1 rfl
    rfl
  exact key _ hne hb

end Family

/-- A vertex in no set of the family is its own root. -/
theorem rootOf_of_notMem {F : Finset (Finset (Fin n))} {v : Fin n} (h : ∀ J ∈ F, v ∉ J) :
    rootOf F v = v := by
  have hb : blockOf F v = ∅ := by
    rw [blockOf, filter_eq_empty_iff.2 fun J hJ => h J hJ, biUnion_empty]
  rw [rootOf, dite_eq_right (by rw [hb]; exact not_nonempty_empty)]

/-- A vertex `v ≠ r` joined to `r` has a neighbour closer to `r` (the second vertex of a
shortest walk). -/
theorem exists_adj_dist_lt {G : Graph n} {v r : Fin n} (h : G.Reachable v r) (hne : v ≠ r) :
    ∃ u, G.Adj v u ∧ G.dist u r < G.dist v r := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hne
  | cons h q =>
    refine ⟨_, h, ?_⟩
    have := SimpleGraph.dist_le q
    rw [SimpleGraph.Walk.length_cons] at hp
    omega

section Forest

variable {a t : ℕ} {F : Finset (Finset (Fin n))} {T : Graph n}

/-- The neighbours of a vertex of a set of the family lie in that set. -/
theorem mem_of_adj_of_mem_forestsOn (hF : F ∈ families n a t) (hT : T ∈ forestsOn F)
    {J : Finset (Fin n)} (hJ : J ∈ F) {v u : Fin n} (hv : v ∈ J) (h : T.Adj v u) : u ∈ J := by
  obtain ⟨J', hJ', hvJ', huJ'⟩ := (mem_filter.1 hT).2.1 v u h
  by_cases heq : J' = J
  · exact heq ▸ huJ'
  · exact absurd hv (Finset.disjoint_left.1 ((mem_filter.1 hF).2 hJ' hJ heq) hvJ')

/-- A vertex `v ≠ r` of a set `J` of the family is adjacent in `T` to its parent, which is
closer to the root `r = min J` and lies in `J`. -/
theorem parentOf_spec (hF : F ∈ families n a t) (hT : T ∈ forestsOn F) {J : Finset (Fin n)}
    (hJ : J ∈ F) {v : Fin n} (hv : v ∈ J) (hr : v ≠ J.min' ⟨v, hv⟩) :
    T.Adj v (parentOf T F v) ∧
      T.dist (parentOf T F v) (J.min' ⟨v, hv⟩) < T.dist v (J.min' ⟨v, hv⟩) ∧
      parentOf T F v ∈ J := by
  have hroot := rootOf_eq (mem_filter.1 hF).2 hJ hv
  have hreach : T.Reachable v (J.min' ⟨v, hv⟩) :=
    ((mem_filter.1 hT).2.2 J hJ).2.2 v hv _ (J.min'_mem _) |>.mono inf_le_left
  have hex : ∃ u, T.Adj v u ∧ T.dist u (rootOf F v) < T.dist v (rootOf F v) := by
    rw [hroot]
    exact exists_adj_dist_lt hreach hr
  have hpar : parentOf T F v = hex.choose := by rw [parentOf, dite_eq_left hex]
  have hspec := hex.choose_spec
  rw [← hpar, hroot] at hspec
  exact ⟨hspec.1, hspec.2, mem_of_adj_of_mem_forestsOn hF hT hJ hv hspec.1⟩

/-- The root of a set of the family is its own parent. -/
theorem parentOf_root (hF : F ∈ families n a t) {J : Finset (Fin n)} (hJ : J ∈ F) {v : Fin n}
    (hv : v ∈ J) (hr : v = J.min' ⟨v, hv⟩) : parentOf T F v = v := by
  have hroot := rootOf_eq (mem_filter.1 hF).2 hJ hv
  rw [parentOf, dite_eq_right]
  rintro ⟨u, -, hu⟩
  rw [hroot, ← hr, SimpleGraph.dist_self] at hu
  exact Nat.not_lt_zero _ hu

/-- A vertex outside the family is its own parent. -/
theorem parentOf_of_notMem (hT : T ∈ forestsOn F) {v : Fin n} (h : ∀ J ∈ F, v ∉ J) :
    parentOf T F v = v := by
  rw [parentOf, dite_eq_right]
  rintro ⟨u, hu, -⟩
  obtain ⟨J, hJ, hvJ, -⟩ := (mem_filter.1 hT).2.1 v u hu
  exact h J hJ hvJ

/-- The tree of `T` on a set `J` of the family consists of the edges from the non-root vertices
of `J` to their parents. -/
theorem edgeFinset_eq_image (hF : F ∈ families n a t) (hT : T ∈ forestsOn F)
    {J : Finset (Fin n)} (hJ : J ∈ F) (hne : J.Nonempty) :
    (T ⊓ inducedOn ⊤ J).edgeFinset =
      (J.erase (J.min' hne)).image fun v => s(v, parentOf T F v) := by
  have hsub : (J.erase (J.min' hne)).image (fun v => s(v, parentOf T F v)) ⊆
      (T ⊓ inducedOn ⊤ J).edgeFinset := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he
    obtain ⟨hvr, hvJ⟩ := mem_erase.1 hv
    obtain ⟨hadj, -, hpJ⟩ := parentOf_spec hF hT hJ hvJ hvr
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj,
      inducedOn_adj, SimpleGraph.top_adj]
    exact ⟨hadj, hadj.ne, hvJ, hpJ⟩
  have hinj : Set.InjOn (fun v => s(v, parentOf T F v))
      (J.erase (J.min' hne) : Set (Fin n)) := by
    intro v hv w hw hvw
    obtain ⟨hvr, hvJ⟩ := mem_erase.1 hv
    obtain ⟨hwr, hwJ⟩ := mem_erase.1 hw
    obtain ⟨-, hdv, -⟩ := parentOf_spec hF hT hJ hvJ hvr
    obtain ⟨-, hdw, -⟩ := parentOf_spec hF hT hJ hwJ hwr
    rcases Sym2.eq_iff.1 hvw with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    · rw [← h1] at hdw
      rw [h2] at hdv
      omega
  have hcard : #(T ⊓ inducedOn ⊤ J).edgeFinset ≤
      #((J.erase (J.min' hne)).image fun v => s(v, parentOf T F v)) := by
    rw [card_image_of_injOn hinj, card_erase_of_mem (J.min'_mem hne), ← Set.ncard_coe_finset,
      SimpleGraph.coe_edgeFinset]
    have := ((mem_filter.1 hT).2.2 J hJ).2.1
    omega
  exact (eq_of_subset_of_card_le hsub hcard).symm

/-- A forest of the family is determined by its parent function. -/
theorem eq_of_parentOf_eq (hF : F ∈ families n a t) {T' : Graph n} (hT : T ∈ forestsOn F)
    (hT' : T' ∈ forestsOn F) (h : parentOf T F = parentOf T' F) : T = T' := by
  have hpart : ∀ J ∈ F, T ⊓ inducedOn ⊤ J = T' ⊓ inducedOn ⊤ J := by
    intro J hJ
    rcases J.eq_empty_or_nonempty with rfl | hne
    · ext x y
      simp [inducedOn_adj]
    · apply SimpleGraph.edgeSet_injective
      rw [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset,
        edgeFinset_eq_image hF hT hJ hne, edgeFinset_eq_image hF hT' hJ hne, h]
  have key : ∀ {T₁ T₂ : Graph n}, T₁ ∈ forestsOn F →
      (∀ J ∈ F, T₁ ⊓ inducedOn ⊤ J = T₂ ⊓ inducedOn ⊤ J) → T₁ ≤ T₂ := by
    intro T₁ T₂ hT₁ hp x y hxy
    obtain ⟨J, hJ, hx, hy⟩ := (mem_filter.1 hT₁).2.1 x y hxy
    have h1 : (T₁ ⊓ inducedOn ⊤ J).Adj x y := by
      rw [SimpleGraph.inf_adj, inducedOn_adj, SimpleGraph.top_adj]
      exact ⟨hxy, hxy.ne, hx, hy⟩
    rw [hp J hJ] at h1
    exact h1.1
  exact le_antisymm (key hT hpart) (key hT' fun J hJ => (hpart J hJ).symm)

/-- components lem::witnesses, step 2b (the tree count): there are at most `(a^{a-1})^t` forests
with one spanning tree on each set of a family of `t` disjoint `a`-sets. The parent function
injects them into the maps sending each non-root vertex of a set into the set and fixing every
other vertex. -/
theorem card_forestsOn_le (hF : F ∈ families n a t) : #(forestsOn F) ≤ (a ^ (a - 1)) ^ t := by
  have hdisj := (mem_filter.1 hF).2
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 (mem_filter.1 hF).1
  set S : Fin n → Finset (Fin n) := fun v => if v ≠ rootOf F v then blockOf F v else {v}
    with hS
  have hmaps : Set.MapsTo (parentOf · F) (forestsOn F : Set (Graph n))
      (Fintype.piFinset S : Set (Fin n → Fin n)) := by
    intro T hT
    rw [mem_coe, Fintype.mem_piFinset]
    intro v
    show parentOf T F v ∈ if v ≠ rootOf F v then blockOf F v else {v}
    by_cases hv : ∃ J ∈ F, v ∈ J
    · obtain ⟨J, hJ, hvJ⟩ := hv
      have hroot := rootOf_eq hdisj hJ hvJ
      by_cases hr : v = J.min' ⟨v, hvJ⟩
      · rw [ite_eq_right (by rw [hroot]; exact not_not.2 hr), parentOf_root hF hJ hvJ hr]
        exact mem_singleton_self v
      · rw [ite_eq_left (by rw [hroot]; exact hr), blockOf_eq hdisj hJ hvJ]
        exact (parentOf_spec hF hT hJ hvJ hr).2.2
    · push Not at hv
      rw [ite_eq_right (by rw [rootOf_of_notMem hv]; exact not_not.2 rfl),
        parentOf_of_notMem hT hv]
      exact mem_singleton_self v
  have hinj : Set.InjOn (parentOf · F) (forestsOn F : Set (Graph n)) :=
    fun T hT T' hT' h => eq_of_parentOf_eq hF hT hT' h
  have hS1 : ∀ v ∈ (F.biUnion id)ᶜ, #(S v) = 1 := by
    intro v hv
    have hv' : ∀ J ∈ F, v ∉ J := fun J hJ hvJ => (mem_compl.1 hv) (mem_biUnion.2 ⟨J, hJ, hvJ⟩)
    show #(if v ≠ rootOf F v then blockOf F v else {v}) = 1
    rw [ite_eq_right (by rw [rootOf_of_notMem hv']; exact not_not.2 rfl), card_singleton]
  have hSJ : ∀ J ∈ F, ∏ v ∈ J, #(S v) = a ^ (a - 1) := by
    intro J hJ
    have hJa : #J = a := (mem_powersetCard.1 (hsub hJ)).2
    rcases J.eq_empty_or_nonempty with rfl | hne
    · rw [card_empty] at hJa
      subst hJa
      simp
    · have hval : ∀ v ∈ J, #(S v) = if v = J.min' hne then 1 else a := by
        intro v hv
        have hrv : rootOf F v = J.min' hne := rootOf_eq hdisj hJ hv
        show #(if v ≠ rootOf F v then blockOf F v else {v}) = _
        by_cases hr : v = J.min' hne
        · rw [ite_eq_left hr, ite_eq_right (by rw [hrv]; exact not_not.2 hr), card_singleton]
        · rw [ite_eq_right hr, ite_eq_left (by rw [hrv]; exact hr), blockOf_eq hdisj hJ hv,
            hJa]
      rw [prod_congr rfl hval, ← mul_prod_erase J _ (min'_mem J hne), ite_eq_left rfl, one_mul,
        prod_congr rfl fun v hv => ite_eq_right (ne_of_mem_erase hv), prod_const,
        card_erase_of_mem (min'_mem J hne), hJa]
  calc #(forestsOn F) ≤ #(Fintype.piFinset S) := card_le_card_of_injOn _ hmaps hinj
    _ = ∏ v, #(S v) := Fintype.card_piFinset S
    _ = (∏ v ∈ F.biUnion id, #(S v)) * ∏ v ∈ (F.biUnion id)ᶜ, #(S v) :=
        (prod_mul_prod_compl _ _).symm
    _ = ∏ J ∈ F, ∏ v ∈ J, #(S v) := by
        rw [prod_congr rfl hS1, prod_const_one, mul_one, prod_biUnion hdisj]
        rfl
    _ = (a ^ (a - 1)) ^ t := by rw [prod_congr rfl hSJ, prod_const, hcard]

end Forest

end GraphLinear.Components
