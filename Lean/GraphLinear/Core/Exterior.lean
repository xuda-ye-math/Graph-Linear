import GraphLinear.Core.Decomposition
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The exterior forest and the converse characterization of the `2`-core

The decoration forest and the exterior graph `G - C` are forests, and every exterior component has
at most one edge to the `2`-core (`kernel lem::decomposition`). Conversely, a vertex set that
induces minimum degree at least two, outside which the graph is a forest with at most one edge from
each component to the set, is the `2`-core. Re-attaching vertices that are isolated outside the
core, each to at most one core vertex, does not change the core.
-/

namespace GraphLinear.Decomp

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Neighbour counts on cycles, paths and forests -/

/-- Neighbour counts inside disjoint sets add up. -/
theorem degIn_union_of_disjoint {S T : Finset V} (h : Disjoint S T) (v : V) :
    degIn G (S ∪ T) v = degIn G S v + degIn G T v := by
  unfold degIn
  rw [inter_union_distrib_left]
  exact card_union_of_disjoint (h.mono inter_subset_right inter_subset_right)

/-- On a cycle of a subgraph of `G`, every vertex has at least two neighbours on the cycle. -/
theorem two_le_degIn_support_of_isCycle {H : SimpleGraph V} (hHG : H ≤ G) {u : V}
    {c : H.Walk u u} (hc : c.IsCycle) {v : V} (hv : v ∈ c.support) :
    2 ≤ degIn G c.support.toFinset v := by
  rw [← hc.ncard_neighborSet_toSubgraph_eq_two hv, degIn, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun w hw => ?_) (Finset.finite_toSet _)
  have hadj : c.toSubgraph.Adj v w := hw
  rw [coe_inter, Set.mem_inter_iff, mem_coe, mem_coe, SimpleGraph.mem_neighborFinset,
    List.mem_toFinset]
  exact ⟨hHG (c.toSubgraph.adj_sub hadj),
    c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hadj.symm)⟩

/-- Along a path of a subgraph of `G` from `x` to `y`, every vertex has at least two neighbours on
the path, when each end of the path counts as one more neighbour. -/
theorem two_le_degIn_support_of_isPath {H : SimpleGraph V} (hHG : H ≤ G) {x y : V}
    {p : H.Walk x y} (hp : p.IsPath) {v : V} (hv : v ∈ p.support) :
    2 ≤ degIn G p.support.toFinset v + (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    subst hv
    simp
  | @cons x z y h q ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    rw [SimpleGraph.Walk.support_cons, List.toFinset_cons]
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · have h1 : 1 ≤ degIn G (insert v q.support.toFinset) v :=
        card_pos.mpr ⟨z, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hHG h),
          mem_insert_of_mem (List.mem_toFinset.mpr q.start_mem_support)⟩⟩
      simp only [↓reduceIte]
      omega
    · have hvx : v ≠ x := fun e => hp.2 (e ▸ hv)
      have key := ih hp.1 hv
      have hz : degIn G q.support.toFinset v + (if v = z then 1 else 0) ≤
          degIn G (insert x q.support.toFinset) v := by
        split_ifs with hvz
        · subst hvz
          unfold degIn
          rw [inter_insert_of_mem ((G.mem_neighborFinset _ _).mpr (hHG h.symm)),
            card_insert_of_notMem fun hm => hp.2 (List.mem_toFinset.mp (mem_inter.mp hm).2)]
        · exact degIn_mono (subset_insert _ _) v
      simp only [hvx, ↓reduceIte]
      split_ifs at key hz ⊢ <;> omega

/-- In a forest, a nonempty vertex set `K` spans at most `#K - 1` edges: the numbers of neighbours
inside `K` sum to at most `2 #K - 2`. -/
theorem sum_card_neighborFinset_inter_add_two_le {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : H.IsAcyclic) {K : Finset V} (hK : K.Nonempty) :
    ∑ t ∈ K, #(H.neighborFinset t ∩ K) + 2 ≤ 2 * #K := by
  classical
  let F : SimpleGraph K := H.comap (Function.Embedding.subtype (· ∈ K))
  have : Nonempty K := hK.coe_sort
  have hF : F.IsAcyclic := hH.of_comap _
  have h1 := hF.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset] at h1
  have h2 := F.sum_degrees_eq_twice_card_edges
  have h3 : ∀ t : K, F.degree t = #(H.neighborFinset t.1 ∩ K) := by
    intro t
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← card_map (Function.Embedding.subtype (· ∈ K))]
    congr 1
    ext w
    simp only [mem_map, SimpleGraph.mem_neighborFinset, mem_inter,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨ha, a.2⟩
    · rintro ⟨hw, hwK⟩
      exact ⟨⟨w, hwK⟩, hw, rfl⟩
  rw [← sum_coe_sort K]
  simp_rw [← h3]
  omega

/-! ### The exterior forest (`kernel lem::decomposition`) -/

variable (G)

/-- The decoration forest is a forest: the vertices of a cycle avoiding core-core edges would
together with the core induce minimum degree two, so they would lie in the core. -/
theorem decoGraph_isAcyclic : (decoGraph G).IsAcyclic := by
  intro u c hc
  have hD : IsDense G 2 (core G ∪ c.support.toFinset) := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact (kCore_isDense G 2 v hv).trans (degIn_mono subset_union_left v)
    · exact (two_le_degIn_support_of_isCycle (H := decoGraph G) (fun _ _ h => h.1) hc
        (List.mem_toFinset.mp hv)).trans (degIn_mono subset_union_right v)
  have hsub : ∀ v ∈ c.support, v ∈ core G := fun v hv =>
    subset_kCore G hD (mem_union_right _ (List.mem_toFinset.mpr hv))
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons h p =>
    exact h.2 ⟨hsub _ (SimpleGraph.Walk.start_mem_support _),
      hsub _ (List.mem_cons_of_mem _ p.start_mem_support)⟩

/-- The exterior `G - C` is a forest (`kernel lem::decomposition`). -/
theorem extGraph_isAcyclic : (extGraph G).IsAcyclic := by
  have hle : extGraph G ≤ decoGraph G := fun _ _ h => ⟨h.1, fun h' => h.2.1 h'.1⟩
  exact (decoGraph_isAcyclic G).anti hle

/-- Every exterior component has at most one edge to the core (`kernel lem::decomposition`). -/
theorem ext_attach_unique {x y c c' : V} (hx : x ∉ core G) (hy : y ∉ core G) (hc : c ∈ core G)
    (hc' : c' ∈ core G) (hxy : (extGraph G).Reachable x y) (hxc : G.Adj x c) (hyc : G.Adj y c') :
    x = y ∧ c = c' := by
  by_contra hne
  have hnbr : ∀ {u w : V}, G.Adj u w → w ∈ core G → 1 ≤ degIn G (core G) u := fun huw hw =>
    card_pos.mpr ⟨_, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr huw, hw⟩⟩
  by_cases hxy' : x = y
  · subst hxy'
    have hcc : c ≠ c' := fun e => hne ⟨rfl, e⟩
    have h2 : 2 ≤ degIn G (core G) x := by
      have hsub : ({c, c'} : Finset V) ⊆ G.neighborFinset x ∩ core G := by
        intro w hw
        rw [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxc, hc⟩
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hyc, hc'⟩
      exact (card_pair hcc).symm.le.trans (card_le_card hsub)
    have hD : IsDense G 2 (core G ∪ {x}) := by
      intro v hv
      refine le_trans ?_ (degIn_mono subset_union_left v)
      rcases mem_union.mp hv with hv | hv
      · exact kCore_isDense G 2 v hv
      · rw [mem_singleton.mp hv]
        exact h2
    exact hx (subset_kCore G hD (mem_union_right _ (mem_singleton_self x)))
  · obtain ⟨q⟩ := hxy
    have hp : q.bypass.IsPath := q.bypass_isPath
    have hS : Disjoint (core G) q.bypass.support.toFinset := by
      rw [disjoint_right]
      intro v hv
      exact outGraph_reachable_notMem G ⟨q.bypass.takeUntil v (List.mem_toFinset.mp hv)⟩ hx
    have hD : IsDense G 2 (core G ∪ q.bypass.support.toFinset) := by
      intro v hv
      rcases mem_union.mp hv with hv | hv
      · exact (kCore_isDense G 2 v hv).trans (degIn_mono subset_union_left v)
      · rw [degIn_union_of_disjoint hS]
        have h1 := two_le_degIn_support_of_isPath (H := extGraph G) (fun _ _ h => h.1) hp
          (List.mem_toFinset.mp hv)
        have h2 : (if v = x then 1 else 0) + (if v = y then 1 else 0) ≤ degIn G (core G) v := by
          split_ifs with h3 h4 h4
          · exact absurd (h3.symm.trans h4) hxy'
          · rw [h3]
            exact hnbr hxc hc
          · rw [h4]
            exact hnbr hyc hc'
          · exact Nat.zero_le _
        omega
    exact hx (subset_kCore G hD
      (mem_union_right _ (List.mem_toFinset.mpr q.bypass.start_mem_support)))

/-- An exterior vertex hangs from at most one core vertex. -/
theorem isAttachedAt_unique {x c c' : V} (h : IsAttachedAt G x c) (h' : IsAttachedAt G x c') :
    c = c' := by
  obtain ⟨hx, hc, y, hxy, hyc⟩ := h
  obtain ⟨-, hc', y', hxy', hyc'⟩ := h'
  exact (ext_attach_unique G (outGraph_reachable_notMem G hxy hx)
    (outGraph_reachable_notMem G hxy' hx) hc hc' (hxy.symm.trans hxy') hyc hyc').2

/-! ### The converse characterization of the `2`-core -/

/-- Converse characterization of the `2`-core (used by `pairing lem::uniform` and
`seeds def::exposure`): `C'` is the `2`-core exactly when it induces minimum degree at least two,
the graph outside `C'` is a forest, and every component outside `C'` has at most one edge to
`C'`. -/
theorem core_eq_iff (C' : Finset V) :
    core G = C' ↔
      IsDense G 2 C' ∧ (outGraph G C').IsAcyclic ∧
        ∀ x y c c' : V, x ∉ C' → y ∉ C' → c ∈ C' → c' ∈ C' →
          (outGraph G C').Reachable x y → G.Adj x c → G.Adj y c' → x = y ∧ c = c' := by
  constructor
  · rintro rfl
    exact ⟨kCore_isDense G 2, extGraph_isAcyclic G,
      fun x y c c' hx hy hc hc' hxy hxc hyc => ext_attach_unique G hx hy hc hc' hxy hxc hyc⟩
  · rintro ⟨hC, hac, huniq⟩
    classical
    refine (kCore_eq_iff G 2 C').mpr ⟨hC, fun T hT hdis hdeg => ?_⟩
    obtain ⟨t₀, ht₀⟩ := hT
    have hTC : ∀ t ∈ T, t ∉ C' := fun t ht => disjoint_left.mp hdis ht
    set K := T.filter fun t => (outGraph G C').Reachable t₀ t with hKdef
    have hKT : K ⊆ T := filter_subset _ _
    have hKne : K.Nonempty := ⟨t₀, mem_filter.mpr ⟨ht₀, SimpleGraph.Reachable.refl _⟩⟩
    have hnbr : ∀ t ∈ K, degIn G T t = #((outGraph G C').neighborFinset t ∩ K) := by
      intro t ht
      have htK := mem_filter.mp ht
      unfold degIn
      congr 1
      ext w
      simp only [mem_inter, SimpleGraph.mem_neighborFinset, hKdef, mem_filter]
      constructor
      · rintro ⟨hw, hwT⟩
        have hadj : (outGraph G C').Adj t w := ⟨hw, hTC t htK.1, hTC w hwT⟩
        exact ⟨hadj, hwT, htK.2.trans hadj.reachable⟩
      · rintro ⟨hadj, hwT, -⟩
        exact ⟨hadj.1, hwT⟩
    have hsumC : ∑ t ∈ K, degIn G C' t ≤ 1 := by
      by_cases hex : ∃ t ∈ K, degIn G C' t ≠ 0
      · obtain ⟨t₁, ht₁, h₁⟩ := hex
        obtain ⟨c₁, hc₁⟩ := card_pos.mp (Nat.pos_of_ne_zero h₁)
        rw [mem_inter, SimpleGraph.mem_neighborFinset] at hc₁
        have hx₁ := hTC t₁ (hKT ht₁)
        rw [sum_eq_single_of_mem t₁ ht₁ fun t ht hne => ?_]
        · refine card_le_one.mpr fun c hc c' hc' => ?_
          rw [mem_inter, SimpleGraph.mem_neighborFinset] at hc hc'
          exact (huniq t₁ t₁ c c' hx₁ hx₁ hc.2 hc'.2 (SimpleGraph.Reachable.refl _)
            hc.1 hc'.1).2
        · by_contra h0
          obtain ⟨c, hc⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
          rw [mem_inter, SimpleGraph.mem_neighborFinset] at hc
          have hreach : (outGraph G C').Reachable t t₁ :=
            (mem_filter.mp ht).2.symm.trans (mem_filter.mp ht₁).2
          exact hne (huniq t t₁ c c₁ (hTC t (hKT ht)) hx₁ hc.2 hc₁.2 hreach hc.1 hc₁.1).1
      · push Not at hex
        rw [sum_eq_zero hex]
        exact Nat.zero_le _
    have hcount := sum_card_neighborFinset_inter_add_two_le hac hKne
    have hge : ∑ _t ∈ K, 2 ≤
        ∑ t ∈ K, (degIn G C' t + #((outGraph G C').neighborFinset t ∩ K)) := by
      refine sum_le_sum fun t ht => ?_
      have h := hdeg t (hKT ht)
      rwa [degIn_union_of_disjoint hdis.symm, hnbr t ht] at h
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hge
    omega

/-- Re-attaching vertices that are isolated outside the core, each to at most one core vertex,
does not change the `2`-core. Here `G'` agrees with `G` on every pair that does not join a vertex
of `I` to a core vertex. -/
theorem core_eq_of_reattach {G' : SimpleGraph V} [DecidableRel G'.Adj] (I : Finset V)
    (hI : ∀ i ∈ I, i ∉ core G ∧ ∀ y, y ∉ core G → ¬ G.Adj i y)
    (hagree : ∀ u w, (u ∈ I → w ∉ core G) → (w ∈ I → u ∉ core G) → (G'.Adj u w ↔ G.Adj u w))
    (hone : ∀ i ∈ I, ∀ c c', c ∈ core G → c' ∈ core G → G'.Adj i c → G'.Adj i c' → c = c') :
    core G' = core G := by
  have hIc : ∀ v ∈ core G, v ∉ I := fun v hv hvI => (hI v hvI).1 hv
  have hout : outGraph G' (core G) = extGraph G := by
    ext u w
    exact ⟨fun h => ⟨(hagree u w (fun _ => h.2.2) (fun _ => h.2.1)).mp h.1, h.2⟩,
      fun h => ⟨(hagree u w (fun _ => h.2.2) (fun _ => h.2.1)).mpr h.1, h.2⟩⟩
  have hadjI : ∀ x, x ∉ I → ∀ c ∈ core G, G'.Adj x c → G.Adj x c := fun x hxI c hc h =>
    (hagree x c (fun h' => absurd h' hxI) (fun h' => absurd h' (hIc c hc))).mp h
  have hsing : ∀ x ∈ I, ∀ y, (extGraph G).Reachable x y → y = x := by
    intro x hx y ⟨p⟩
    cases p with
    | nil => rfl
    | cons h _ => exact absurd h.1 ((hI x hx).2 _ h.2.2)
  refine (core_eq_iff G' (core G)).mpr ⟨fun v hv => ?_, ?_, ?_⟩
  · have hdeg : degIn G' (core G) v = degIn G (core G) v := by
      unfold degIn
      congr 1
      ext w
      simp only [mem_inter, SimpleGraph.mem_neighborFinset]
      exact and_congr_left fun hw =>
        hagree v w (fun h => absurd h (hIc v hv)) (fun h => absurd h (hIc w hw))
    rw [hdeg]
    exact kCore_isDense G 2 v hv
  · rw [hout]
    exact extGraph_isAcyclic G
  · intro x y c c' hx hy hc hc' hxy hxc hyc
    rw [hout] at hxy
    by_cases hxI : x ∈ I
    · have e := hsing x hxI y hxy
      subst e
      exact ⟨rfl, hone _ hxI c c' hc hc' hxc hyc⟩
    · have hyI : y ∉ I := fun hyI => hxI (by rw [hsing y hyI x hxy.symm]; exact hyI)
      exact ext_attach_unique G hx hy hc hc' hxy (hadjI x hxI c hc hxc) (hadjI y hyI c' hc' hyc)

end GraphLinear.Decomp
