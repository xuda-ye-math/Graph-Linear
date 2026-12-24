import GraphLinear.Kernel.Deco
import GraphLinear.Necklace.OfCore
import GraphLinear.Necklace.Presentation
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Building a presentation of a graph whose components are unicyclic

The construction behind `PresentationSteps` (records lem::necklaces). In a graph whose vertices
with a neighbour have degree two, every such vertex lies on a cyclic sequence without repetition,
of length at least `3`, whose consecutive pairs at its elements are exactly the edges there
(`exists_cycList`, read along a cycle of the component); the elements of such a sequence are the
vertices of the component. For a marked graph whose vertices lie on pure cycles or on trees
attached to core vertices, the core graph is such a graph: the cycles are read along its
components, one sequence per component (`exists_wellFormed_of_core`), and the forest takes the
parent pointers of the decoration graph rooted at the core, with the marks of the graph. Every
edge outside the core joins a vertex to its parent, since the distances to the unique core vertex
of a tree of the decoration graph differ by one along an edge.
-/

namespace GraphLinear.Necklace

open Finset SimpleGraph

section CycleList

variable {N : ℕ} {H : SimpleGraph (Fin N)}

/-- When consecutive elements of a cyclic sequence are adjacent, its elements are joined to each
other. -/
theorem reachable_of_mem {c : List (Fin N)} (hc : ∀ a ∈ c, ∀ b, CycAdj c a b → H.Adj a b)
    {a x : Fin N} (ha : a ∈ c) (hx : x ∈ c) : H.Reachable a x := by
  have key : ∀ i (hi : i < c.length), H.Reachable (c[0]'(by omega)) c[i] := by
    intro i
    induction i with
    | zero => exact fun _ => Reachable.refl _
    | succ i ih =>
      intro hi
      have hf : Follows c c[i] c[i + 1] :=
        ⟨i, by simp, by rw [Nat.mod_eq_of_lt hi]; simp⟩
      exact (ih (by omega)).trans (hc _ (List.getElem_mem _) _ (Or.inl hf)).reachable
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  exact (key i hi).symm.trans (key j hj)

/-- When every edge at an element of a cyclic sequence joins consecutive elements, the vertices
joined to an element lie on the sequence. -/
theorem mem_of_reachable {c : List (Fin N)} (hc : ∀ a ∈ c, ∀ b, H.Adj a b → CycAdj c a b)
    {a x : Fin N} (ha : a ∈ c) (h : H.Reachable a x) : x ∈ c := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | cons hab _ ih => exact ih (cycAdj_comm.1 (hc _ ha _ hab)).mem_left

/-- In a graph whose vertices with a neighbour have degree two, a vertex with a neighbour lies on
a cyclic sequence without repetition, of length at least `3`, whose consecutive pairs at each of
its elements are exactly the edges there. -/
theorem exists_cycList [DecidableRel H.Adj] (hH : ∀ v w, H.Adj v w → H.degree v = 2) {v w : Fin N}
    (hvw : H.Adj v w) :
    ∃ c : List (Fin N), c.Nodup ∧ 3 ≤ c.length ∧ v ∈ c ∧
      ∀ a ∈ c, ∀ b, CycAdj c a b ↔ H.Adj a b := by
  have hcyc : H.IsCycles := by
    rintro u ⟨x, hx⟩
    rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree]
    exact hH u x hx
  obtain ⟨p, hp, -⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk v) rfl ⟨w, hvw⟩
  have hm := hp.three_le_length
  set c := List.ofFn fun i : Fin p.length => p.getVert i with hcdef
  have hlen : c.length = p.length := List.length_ofFn
  have hget : ∀ i (hi : i < c.length), c[i] = p.getVert i := fun i hi => by
    simp [hcdef]
  have hnd : c.Nodup := List.nodup_ofFn.2 fun i j h =>
    Fin.ext (hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h)
  have hfw : ∀ a b, Follows c a b → H.Adj a b := by
    rintro a b ⟨i, h1, h2⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 h2
    rw [hget, hget]
    have e : p.getVert ((i + 1) % c.length) = p.getVert (i + 1) := by
      rw [hlen]
      by_cases hlt : i + 1 < p.length
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [show i + 1 = p.length by omega, Nat.mod_self, Walk.getVert_zero,
          Walk.getVert_length]
    rw [e]
    exact p.adj_getVert_succ (by omega)
  refine ⟨c, hnd, by omega, ?_, fun a ha b => ⟨fun h => h.elim (hfw a b) fun h => (hfw b a h).symm,
    fun hab => ?_⟩⟩
  · have h0 : c[0]'(by omega) = v := by
      rw [hget]
      exact p.getVert_zero
    exact h0 ▸ List.getElem_mem _
  · obtain ⟨⟨s, hs⟩, ⟨q, hq⟩⟩ := Necklaces.exists_follows ha
    have hsq : s ≠ q := fun e => Necklaces.follows_ne hnd (by omega) hs (e ▸ hq)
    have hsub : ({s, q} : Finset (Fin N)) ⊆ H.neighborFinset a := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact hfw _ _ hs
      · exact (hfw _ _ hq).symm
    have heq := eq_of_subset_of_card_le hsub (by
      rw [card_neighborFinset_eq_degree, hH a b hab, card_pair hsq])
    have hb : b ∈ ({s, q} : Finset (Fin N)) := heq ▸ (mem_neighborFinset _ _ _).2 hab
    rw [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact Or.inl hs
    · exact Or.inr hq

end CycleList

namespace Necklaces

open Decomp

variable {N : ℕ}

/-- A marked graph whose vertices lie on pure cycles or on trees attached to core vertices is the
marked graph of a well-formed collection of necklaces (records lem::necklaces): the cycles are the
components of the core graph read in cyclic order, and the forest is the decoration graph rooted
at the core with the marks of the graph. -/
theorem exists_wellFormed_of_core (Y : Forest.MGraph N) [DecidableRel Y.graph.Adj]
    (hY : ∀ v, IsCycleVertex Y.graph v ∨ ∃ c, IsAttachedAt Y.graph v c) :
    ∃ X : Necklaces N, X.WellFormed ∧ X.toMGraph = Y := by
  have hcv : ∀ v ∈ core Y.graph, IsCycleVertex Y.graph v := fun v hv =>
    (hY v).resolve_right fun ⟨_, h⟩ => h.1 hv
  have hdeg : ∀ v w, (coreGraph Y.graph).Adj v w → (coreGraph Y.graph).degree v = 2 :=
    fun v _ h => (hcv v h.2.1).coreDeg_eq
  have key : ∀ v, ∃ c : List (Fin N), v ∈ core Y.graph → c.Nodup ∧ 3 ≤ c.length ∧ v ∈ c ∧
      ∀ a ∈ c, ∀ b, CycAdj c a b ↔ (coreGraph Y.graph).Adj a b := by
    intro v
    by_cases hv : v ∈ core Y.graph
    · have hpos : 0 < (coreGraph Y.graph).degree v := by
        rw [show (coreGraph Y.graph).degree v = 2 from (hcv v hv).coreDeg_eq]
        omega
      obtain ⟨w, hw⟩ := ((coreGraph Y.graph).degree_pos_iff_exists_adj v).1 hpos
      obtain ⟨c, hc⟩ := exists_cycList hdeg hw
      exact ⟨c, fun _ => hc⟩
    · exact ⟨[], fun h => absurd h hv⟩
  choose cyc hcyc using key
  have hmem_core : ∀ v ∈ core Y.graph, ∀ a ∈ cyc v, a ∈ core Y.graph := by
    intro v hv a ha
    obtain ⟨⟨s, hs⟩, -⟩ := exists_follows ha
    exact (((hcyc v hv).2.2.2 a ha s).1 (Or.inl hs)).2.1
  have hreach : ∀ v ∈ core Y.graph, ∀ x, x ∈ cyc v ↔ (coreGraph Y.graph).Reachable v x := by
    intro v hv x
    obtain ⟨-, -, hvc, hc⟩ := hcyc v hv
    exact ⟨fun hx => reachable_of_mem (fun a ha b => (hc a ha b).1) hvc hx,
      fun h => mem_of_reachable (fun a ha b => (hc a ha b).2) hvc h⟩
  let reps := (core Y.graph).filter fun v => ∀ w ∈ cyc v, v ≤ w
  have hreps : ∀ r ∈ reps, r ∈ core Y.graph := fun r hr => (mem_filter.1 hr).1
  have hcover : ∀ x ∈ core Y.graph, ∃ r ∈ reps, x ∈ cyc r := by
    intro x hx
    have hne : (cyc x).toFinset.Nonempty := ⟨x, List.mem_toFinset.2 (hcyc x hx).2.2.1⟩
    have hr : (cyc x).toFinset.min' hne ∈ cyc x := List.mem_toFinset.1 (min'_mem _ _)
    have hrc := hmem_core x hx _ hr
    have hxr := (hreach x hx _).1 hr
    refine ⟨_, mem_filter.2 ⟨hrc, fun w hw => min'_le _ _ ?_⟩, (hreach _ hrc x).2 hxr.symm⟩
    exact List.mem_toFinset.2 ((hreach x hx w).2 (hxr.trans ((hreach _ hrc w).1 hw)))
  have hdisj : ∀ r ∈ reps, ∀ r' ∈ reps, ∀ x, x ∈ cyc r → x ∈ cyc r' → r = r' := by
    intro r hr r' hr' x hx hx'
    have h1 := (hreach r (hreps r hr) x).1 hx
    have h2 := (hreach r' (hreps r' hr') x).1 hx'
    exact le_antisymm ((mem_filter.1 hr).2 r' ((hreach r (hreps r hr) r').2 (h1.trans h2.symm)))
      ((mem_filter.1 hr').2 r ((hreach r' (hreps r' hr') r).2 (h2.trans h1.symm)))
  have hcycs : ∀ r ∈ reps, (cyc r).Nodup ∧ 3 ≤ (cyc r).length ∧ r ∈ cyc r ∧
      ∀ a ∈ cyc r, ∀ b, CycAdj (cyc r) a b ↔ (coreGraph Y.graph).Adj a b :=
    fun r hr => hcyc r (hreps r hr)
  let F := Forest.rootAt (decoGraph Y.graph) Y.mark (core Y.graph)
  let X : Necklaces N := ⟨reps.toList.map cyc, ⟨F.parent, Y.mark⟩⟩
  have hmemX : ∀ v, (∃ c ∈ X.cycles, v ∈ c) ↔ v ∈ core Y.graph := by
    intro v
    constructor
    · rintro ⟨_, hc, hv⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
      exact hmem_core r (hreps r (mem_toList.1 hr)) v hv
    · intro hv
      obtain ⟨r, hr, hvr⟩ := hcover v hv
      exact ⟨_, List.mem_map.2 ⟨r, mem_toList.2 hr, rfl⟩, hvr⟩
  have hcy : ∀ a b, (∃ c ∈ X.cycles, CycAdj c a b) ↔ (coreGraph Y.graph).Adj a b := by
    intro a b
    constructor
    · rintro ⟨_, hc, hab⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
      exact ((hcycs r (mem_toList.1 hr)).2.2.2 a hab.mem_left b).1 hab
    · intro h
      obtain ⟨r, hr, har⟩ := hcover a h.2.1
      exact ⟨_, List.mem_map.2 ⟨r, mem_toList.2 hr, rfl⟩, ((hcycs r hr).2.2.2 a har b).2 h⟩
  have hC := Kernel.core_meets_decoGraph Y.graph
  have hdr : ∀ v, ∃ c ∈ core Y.graph, (decoGraph Y.graph).Reachable v c := by
    intro v
    rcases hY v with h | ⟨c, h⟩
    · exact ⟨v, h.1, Reachable.refl v⟩
    · exact ⟨c, h.2.1, Kernel.IsAttachedAt.decoReachable Y.graph h⟩
  have hroot : ∀ v, F.parent v = none ↔ v ∈ core Y.graph := by
    intro v
    rw [← Forest.RForest.mem_roots, Forest.mem_roots_rootAt]
    exact ⟨fun h => h.resolve_right (not_not.2 (hdr v)), Or.inl⟩
  have hpar := Forest.rootAt_parent_eq_some_iff_of_meets (decoGraph_isAcyclic Y.graph) hC Y.mark
  refine ⟨X, ⟨?_, fun c hc => ?_, Forest.rootAt_acyclic Y.mark (core Y.graph), fun v => ?_⟩, ?_⟩
  · rw [List.nodup_flatten]
    refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
      exact (hcycs r (mem_toList.1 hr)).1
    · rw [List.pairwise_map]
      exact reps.nodup_toList.imp_of_mem fun {r r'} hr hr' hne => List.disjoint_left.2
        fun {x} hx hx' => hne (hdisj r (mem_toList.1 hr) r' (mem_toList.1 hr') x hx hx')
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    exact (hcycs r (mem_toList.1 hr)).2.1
  · rw [List.mem_flatten]
    exact (hroot v).trans (hmemX v).symm
  · refine Forest.MGraph.ext ?_ rfl
    ext a b
    rw [adj_toMGraph, hcy]
    change a ≠ b ∧ ((coreGraph Y.graph).Adj a b ∨ F.parent a = some b ∨ F.parent b = some a) ↔
      Y.graph.Adj a b
    constructor
    · rintro ⟨-, h | h | h⟩
      · exact h.1
      · exact ((hpar a b).1 h).2.1.1
      · exact ((hpar b a).1 h).2.1.1.symm
    · intro h
      refine ⟨Y.graph.ne_of_adj h, ?_⟩
      by_cases hab : a ∈ core Y.graph ∧ b ∈ core Y.graph
      · exact Or.inl ⟨h, hab⟩
      · right
        have hd : (decoGraph Y.graph).Adj a b := ⟨h, hab⟩
        obtain ⟨c, hc, hac⟩ := hdr a
        have hbc := hd.symm.reachable.trans hac
        rw [hpar, hpar, Forest.setDist_eq_dist hC hc hac, Forest.setDist_eq_dist hC hc hbc]
        rcases Forest.dist_adj_eq (decoGraph_isAcyclic Y.graph) hd hac with e | e
        · refine Or.inr ⟨fun hb => ?_, hd.symm, by omega⟩
          rw [hC b hb c hc hbc, SimpleGraph.dist_self] at e
          omega
        · refine Or.inl ⟨fun ha => ?_, hd, by omega⟩
          rw [hC a ha c hc hac, SimpleGraph.dist_self] at e
          omega

end Necklaces

/-- The construction of well-formed presentations (records lem::necklaces) holds. -/
theorem presentationSteps : PresentationSteps :=
  ⟨fun Y _ hY => Necklaces.exists_wellFormed_of_core Y hY⟩

/-- A marked graph whose vertices lie on pure cycles or on trees attached to core vertices has an
admissible canonical labelling as a collection of necklaces. -/
theorem exists_canonRel_of_core {N : ℕ} (Y : Forest.MGraph N) [DecidableRel Y.graph.Adj]
    (hY : ∀ v, Decomp.IsCycleVertex Y.graph v ∨ ∃ c, Decomp.IsAttachedAt Y.graph v c) :
    ∃ π, Necklaces.canonRel Y π :=
  presentationSteps.exists_canonRel Y hY

end GraphLinear.Necklace
