import GraphLinear.Kernel.Deco
import GraphLinear.Kernel.Decomposition

/-!
# The edge partition of the kernel decomposition

Every edge of a graph is an edge of the suppressed path of a kernel edge, a parent edge of the
decoration forest, or an edge with an endpoint in the pure cycles with their trees or in the free
trees (`kernel lem::decomposition`). The darts of a suppressed path join consecutive vertices of
the path (`pathDarts_map_toProd`), and an edge of the decoration graph outside the free trees joins
a vertex to its parent (`decoForest_parent_of_adj`). Hence a bijection of the vertices that
carries the kernel arcs with their suppressed paths, the parent pointers of the decoration forest
and the edges at the pure cycles and the free trees of one graph onto those of another graph is an
isomorphism (`adj_iff_of_pieces`).
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

section General

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices of the suppressed path of the kernel arc `h`, in order: its tail, its internal
vertices and its head. -/
noncomputable def pathVerts (h : KHalf G) : List V :=
  ((kernel G).vtx h).1 :: (interior G h ++ [((kernel G).head h).1])

/-- The tails of the darts of a suppressed path are its tail and its internal vertices. -/
theorem pathDarts_map_fst (h : KHalf G) :
    (pathDarts G h).map (fun d => d.fst) = ((kernel G).vtx h).1 :: interior G h := by
  simp only [pathDarts, suppressArcs, interior, suppressInterior, List.map_map]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact (coreHE G).vtx_arcSeq_succ h.1 i

/-- The heads of the darts of a suppressed path are its internal vertices and its head. -/
theorem pathDarts_map_snd (h : KHalf G) :
    (pathDarts G h).map (fun d => d.snd) = interior G h ++ [((kernel G).head h).1] := by
  simp only [pathDarts, suppressArcs, interior, suppressInterior, List.map_map]
  rw [List.range_succ, List.map_append, List.map_singleton]
  rfl

/-- The darts of the suppressed path of `h` join consecutive vertices of `pathVerts G h`. -/
theorem pathDarts_map_toProd (h : KHalf G) :
    (pathDarts G h).map (fun d => d.toProd) = (pathVerts G h).zip (pathVerts G h).tail := by
  have e1 : (pathVerts G h).tail = (pathDarts G h).map (fun d => d.snd) := by
    rw [pathDarts_map_snd, pathVerts, List.tail_cons]
  have e2 : pathVerts G h = (pathDarts G h).map (fun d => d.fst) ++ [((kernel G).head h).1] := by
    rw [pathDarts_map_fst, pathVerts, List.cons_append]
  rw [e1, e2]
  conv_rhs => rw [← List.append_nil ((pathDarts G h).map fun d => d.snd)]
  rw [List.zip_append (by simp), List.zip_nil_right, List.append_nil, List.zip_map']

/-- A dart on the suppressed path of `h` joins two consecutive vertices of the path. -/
theorem toProd_mem_zip_of_mem_pathDarts {h : KHalf G} {d : (coreGraph G).Dart}
    (hd : d ∈ pathDarts G h) : d.toProd ∈ (pathVerts G h).zip (pathVerts G h).tail := by
  rw [← pathDarts_map_toProd]
  exact List.mem_map_of_mem hd

/-- Consecutive vertices of a suppressed path are adjacent in `G[C]`. -/
theorem coreGraph_adj_of_mem_zip {h : KHalf G} {u w : V}
    (huw : (u, w) ∈ (pathVerts G h).zip (pathVerts G h).tail) : (coreGraph G).Adj u w := by
  rw [← pathDarts_map_toProd, List.mem_map] at huw
  obtain ⟨d, -, hd⟩ := huw
  have hadj := d.adj
  rwa [show d.fst = u from congrArg Prod.fst hd, show d.snd = w from congrArg Prod.snd hd]
    at hadj

end General

variable {n : ℕ}

/-- A parent edge of the decoration forest is an edge of the graph. -/
theorem adj_of_decoForest_parent (G : Graph n) [DecidableRel G.Adj] {a b : Fin n}
    (h : (decoForest G).parent a = some b) : G.Adj a b :=
  ((decoForest_parent_eq_some_iff G a b).1 h).2.1.1

/-- An edge of the decoration graph with an endpoint outside the free trees joins a vertex to its
parent in the decoration forest: its tree contains a core vertex, and the distances of the two
endpoints to it differ by one. -/
theorem decoForest_parent_of_adj (G : Graph n) [DecidableRel G.Adj] {a b : Fin n}
    (hab : (decoGraph G).Adj a b) (ha : a ∉ freePart G) :
    (decoForest G).parent a = some b ∨ (decoForest G).parent b = some a := by
  have hex : ∃ c ∈ core G, (decoGraph G).Reachable a c := by
    by_cases hac : a ∈ core G
    · exact ⟨a, hac, SimpleGraph.Reachable.refl a⟩
    · by_contra hne
      exact ha ((mem_freePart G).2 ((isFreeVertex_iff G hac).2 hne))
  obtain ⟨c, hc, hra⟩ := hex
  have hrb : (decoGraph G).Reachable b c := hab.symm.reachable.trans hra
  have hsa := Forest.setDist_eq_dist (core_meets_decoGraph G) hc hra
  have hsb := Forest.setDist_eq_dist (core_meets_decoGraph G) hc hrb
  have hz : ∀ v ∈ core G, Forest.setDist (decoGraph G) (core G) v = 0 := fun v hv =>
    Nat.le_zero.1 ((Forest.setDist_le hv (SimpleGraph.Reachable.refl v)).trans (by simp))
  rcases Forest.dist_adj_eq (decoGraph_isAcyclic G) hab hra with hd | hd
  · right
    have hb : b ∉ core G := fun hb => by
      have := hz b hb
      omega
    exact (decoForest_parent_eq_some_iff G b a).2 ⟨hb, hab.symm, by omega⟩
  · left
    have ha' : a ∉ core G := fun ha' => by
      have := hz a ha'
      omega
    exact (decoForest_parent_eq_some_iff G a b).2 ⟨ha', hab, by omega⟩

section Transfer

variable {G G' : Graph n} [DecidableRel G.Adj] [DecidableRel G'.Adj] {f : Fin n ≃ Fin n}
  {β : KVert G ≃ KVert G'} {α : KHalf G ≃ KHalf G'}

/-- A bijection carrying the kernel vertices by `β` and the kernel arcs by `α`, with the internal
vertices of every suppressed path position by position, carries the vertices of every suppressed
path position by position. -/
theorem pathVerts_map (hβ : ∀ x, (β x).1 = f x.1)
    (hvtx : ∀ h, (kernel G').vtx (α h) = β ((kernel G).vtx h))
    (hopp : ∀ h, α ((kernel G).opp h) = (kernel G').opp (α h))
    (hint : ∀ h, interior G' (α h) = (interior G h).map f) (h : KHalf G) :
    pathVerts G' (α h) = (pathVerts G h).map f := by
  have hhead : ((kernel G').head (α h)).1 = f ((kernel G).head h).1 := by
    rw [HEGraph.head, HEGraph.head, ← hopp, hvtx, hβ]
  rw [pathVerts, pathVerts, hvtx, hβ, hint, hhead]
  simp

/-- Under such a bijection, the image of an edge on a suppressed path is an edge. -/
theorem adj_of_mem_pathDarts (hβ : ∀ x, (β x).1 = f x.1)
    (hvtx : ∀ h, (kernel G').vtx (α h) = β ((kernel G).vtx h))
    (hopp : ∀ h, α ((kernel G).opp h) = (kernel G').opp (α h))
    (hint : ∀ h, interior G' (α h) = (interior G h).map f) {h : KHalf G}
    {d : (coreGraph G).Dart} (hd : d ∈ pathDarts G h) : G'.Adj (f d.fst) (f d.snd) := by
  have hm := toProd_mem_zip_of_mem_pathDarts G hd
  have hm' : (f d.fst, f d.snd) ∈ (pathVerts G' (α h)).zip (pathVerts G' (α h)).tail := by
    rw [pathVerts_map hβ hvtx hopp hint, ← List.map_tail, List.zip_map]
    exact List.mem_map_of_mem (f := Prod.map f f) hm
  exact (coreGraph_adj_of_mem_zip G' hm').1

/-- One direction of the edge partition: under a bijection of the vertices that carries the
kernel arcs with their suppressed paths, the parent pointers of the decoration forest outside the
pure cycles and the free trees, and the edges at the pure cycles and the free trees, every edge is
carried to an edge. -/
theorem adj_of_pieces (hβ : ∀ x, (β x).1 = f x.1)
    (hvtx : ∀ h, (kernel G').vtx (α h) = β ((kernel G).vtx h))
    (hopp : ∀ h, α ((kernel G).opp h) = (kernel G').opp (α h))
    (hint : ∀ h, interior G' (α h) = (interior G h).map f)
    (hpar : ∀ v, v ∉ cycPart G → v ∉ freePart G →
      (decoForest G').parent (f v) = ((decoForest G).parent v).map f)
    (hloc : ∀ a b, a ∈ cycPart G ∨ a ∈ freePart G → (G'.Adj (f a) (f b) ↔ G.Adj a b))
    {a b : Fin n} (hab : G.Adj a b) : G'.Adj (f a) (f b) := by
  by_cases ha : a ∈ cycPart G ∨ a ∈ freePart G
  · exact (hloc a b ha).2 hab
  by_cases hb : b ∈ cycPart G ∨ b ∈ freePart G
  · exact ((hloc b a hb).2 hab.symm).symm
  rw [not_or] at ha hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  by_cases hc : a ∈ core G ∧ b ∈ core G
  · let d : (coreGraph G).Dart := ⟨(a, b), hab, hc.1, hc.2⟩
    have hnc : ¬ IsCycleVertex G d.toProd.1 := fun hcv =>
      ha1 ((mem_cycPart G).2 ⟨a, hcv, SimpleGraph.Reachable.refl a⟩)
    obtain ⟨h, hd, -⟩ := existsUnique_pathDarts G d hnc
    exact adj_of_mem_pathDarts hβ hvtx hopp hint hd
  · rcases decoForest_parent_of_adj G ⟨hab, hc⟩ ha2 with hp | hp
    · have hp' := hpar a ha1 ha2
      rw [hp, Option.map_some] at hp'
      exact adj_of_decoForest_parent G' hp'
    · have hp' := hpar b hb1 hb2
      rw [hp, Option.map_some] at hp'
      exact (adj_of_decoForest_parent G' hp').symm

end Transfer

/-- The edge partition (`kernel lem::decomposition`): every edge is an edge of the suppressed path
of a unique kernel edge, a parent edge of the decoration forest, or an edge at the pure cycles
with their trees or at the free trees. Hence a bijection `f` of the vertices that maps the branch
vertices by `β`, the suppressed path of every kernel arc `h` onto that of `α h` position by
position, the parent pointers of the decoration forest outside the pure cycles and the free trees
onto those of `G'`, the pure cycles with their trees onto those of `G'`, the free trees onto those
of `G'`, and the edges at the pure cycles and the free trees onto edges, is an isomorphism. -/
theorem adj_iff_of_pieces {G G' : Graph n} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (f : Fin n ≃ Fin n) (β : KVert G ≃ KVert G') (hβ : ∀ x, (β x).1 = f x.1)
    (α : KHalf G ≃ KHalf G') (hvtx : ∀ h, (kernel G').vtx (α h) = β ((kernel G).vtx h))
    (hopp : ∀ h, α ((kernel G).opp h) = (kernel G').opp (α h))
    (hint : ∀ h, interior G' (α h) = (interior G h).map f)
    (hpar : ∀ v, v ∉ cycPart G → v ∉ freePart G →
      (decoForest G').parent (f v) = ((decoForest G).parent v).map f)
    (hcyc : ∀ v, f v ∈ cycPart G' ↔ v ∈ cycPart G)
    (hfree : ∀ v, f v ∈ freePart G' ↔ v ∈ freePart G)
    (hloc : ∀ a b, a ∈ cycPart G ∨ a ∈ freePart G → (G'.Adj (f a) (f b) ↔ G.Adj a b)) :
    ∀ a b, G'.Adj (f a) (f b) ↔ G.Adj a b := by
  intro a b
  refine ⟨fun hab => ?_, adj_of_pieces hβ hvtx hopp hint hpar hloc⟩
  have hβ' : ∀ y, (β.symm y).1 = f.symm y.1 := fun y => by
    rw [Equiv.eq_symm_apply, ← hβ, Equiv.apply_symm_apply]
  have hvtx' : ∀ h, (kernel G).vtx (α.symm h) = β.symm ((kernel G').vtx h) := fun h => by
    rw [Equiv.eq_symm_apply, ← hvtx, Equiv.apply_symm_apply]
  have hopp' : ∀ h, α.symm ((kernel G').opp h) = (kernel G).opp (α.symm h) := fun h => by
    rw [Equiv.symm_apply_eq, hopp, Equiv.apply_symm_apply]
  have hint' : ∀ h, interior G (α.symm h) = (interior G' h).map f.symm := fun h => by
    rw [← Equiv.apply_symm_apply α h, hint, Equiv.symm_apply_apply, List.map_map,
      Equiv.symm_comp_self, List.map_id]
  have hpar' : ∀ v, v ∉ cycPart G' → v ∉ freePart G' →
      (decoForest G).parent (f.symm v) = ((decoForest G').parent v).map f.symm := fun v h1 h2 => by
    have h1' : f.symm v ∉ cycPart G := by rwa [← hcyc, Equiv.apply_symm_apply]
    have h2' : f.symm v ∉ freePart G := by rwa [← hfree, Equiv.apply_symm_apply]
    rw [← Equiv.apply_symm_apply f v, hpar _ h1' h2', Option.map_map, Equiv.symm_apply_apply,
      Equiv.symm_comp_self, Option.map_id, id]
  have hloc' : ∀ a b, a ∈ cycPart G' ∨ a ∈ freePart G' →
      (G.Adj (f.symm a) (f.symm b) ↔ G'.Adj a b) := fun a b h => by
    have h' : f.symm a ∈ cycPart G ∨ f.symm a ∈ freePart G := by
      rwa [← hcyc, ← hfree, Equiv.apply_symm_apply]
    rw [← hloc _ _ h', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have := adj_of_pieces hβ' hvtx' hopp' hint' hpar' hloc' hab
  rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this

end GraphLinear.Kernel
