import GraphLinear.Kernel.Restore
import GraphLinear.KernelMachine.FreeBlocks
import GraphLinear.KernelMachine.FreeLocal
import GraphLinear.KernelMachine.FreeTrav

/-!
# The output list of the free trees is a block of the free trees

`kernel prop::completion` step 4 with records lem::forest. When the forest of the parents
computed from the rounds is the rooted forest of `freeMG G`, the output list `freeOut` of the
block of the free trees (the trees in the order of their keys, the centres of every tree, every
centre followed by its traversal along the children sorted by level rank) is a block of the free
trees (`freeOut_isPartBlock`).

The local instance of `freePart G` is enumerated by `ι`. The set of the free vertices is closed
under adjacency, so the rooted forest of the local instance is the restriction of the rooted
forest of `freeMG G` (`isPull_rootedForest`), with the same codes, and the blocks of centres and
the canonical traversals of the global forest lift along `ι` to a canonical traversal of the
local forest of free trees, which lists every local vertex once and gives the labelling.
-/

namespace GraphLinear.KernelMachine

open Finset Decomp Kernel Routines Forest Forest.RForest

namespace FreeLink

/-- A list whose elements are images is the image of a list. -/
theorem exists_map_eq {α β : Type*} {f : α → β} :
    ∀ {l : List β}, (∀ x ∈ l, ∃ a, f a = x) → ∃ l' : List α, l'.map f = l
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨a, rfl⟩ := h x (by simp)
    obtain ⟨l', rfl⟩ := exists_map_eq (l := l) fun y hy => h y (by simp [hy])
    exact ⟨a :: l', rfl⟩

end FreeLink

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- **The output list is a block of the free trees.** -/
theorem freeOut_isPartBlock (hR : Peel.IsRowsOf G R)
    (hF : fForest n R (ext0 (kind G)) = Forest.rootedForest (freeMG G)) :
    ∃ L, IsPartBlock G (fun _ => Forest.freeForestCanonRel) (freePart G) L ∧
      L.map Fin.val = freeOut n R (ext0 (kind G)) (fPar n R (ext0 (kind G)))
        (fRk n R (ext0 (kind G))) := by
  classical
  have hX : (freeGraph G).IsAcyclic := freeGraph_isAcyclic
  obtain ⟨hFa, hroots⟩ := rootedForest_spec (X := freeMG G) hX
  -- the canonical traversals of the global forest at the centres
  have htrG : ∀ c : Fin n, ∃ τ : List (Fin n), c ∈ forestCentre (freeGraph G) →
      τ.map Fin.val = freeTr n (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G))) c ∧
        (rootedForest (freeMG G)).IsCanonTrav c τ := by
    intro c
    by_cases hc : c ∈ forestCentre (freeGraph G)
    · have hac : (forestOf n (fPar n R (ext0 (kind G))) fun _ => 1).Acyclic := by
        change (fForest n R (ext0 (kind G))).Acyclic
        rw [hF]
        exact hFa
      have hp : (forestOf n (fPar n R (ext0 (kind G))) fun _ => 1).parent c = none := by
        change (fForest n R (ext0 (kind G))).parent c = none
        rw [hF, ← mem_roots, hroots]
        exact hc
      obtain ⟨τ, h1, h2⟩ := exists_isCanonTrav_freeTr hac c hp
      refine ⟨τ, fun _ => ⟨h1, ?_⟩⟩
      change (fForest n R (ext0 (kind G))).IsCanonTrav c τ at h2
      rwa [hF] at h2
    · exact ⟨[], fun h => absurd h hc⟩
  choose trG htrG using htrG
  -- the enumeration of the free part and the local instance
  let eF := (freePart G).equivFin
  let ι : Fin #(freePart G) → Fin n := fun a => (eF.symm a).1
  have hι : Function.Injective ι := fun a b h => eF.symm.injective (Subtype.ext h)
  have hS : ∀ v, v ∈ freePart G ↔ ∃ a, ι a = v := fun v =>
    ⟨fun hv => ⟨eF ⟨v, hv⟩, by simp [ι]⟩, by rintro ⟨a, rfl⟩; exact (eF.symm a).2⟩
  have hιf : ∀ a, IsFreeVertex G (ι a) := fun a => (mem_freePart G).1 (eF.symm a).2
  have hfree : ∀ v, IsFreeVertex G v → ∃ a, ι a = v := fun v hv =>
    (hS v).1 ((mem_freePart G).2 hv)
  have hcl : ∀ a y, (freeMG G).graph.Adj (ι a) y → ∃ b, ι b = y := fun a y h =>
    hfree y (isFreeVertex_of_freeGraph_adj h).2
  have hX' : localMGraph G ι = (freeMG G).restrict ι := by
    refine MGraph.ext ?_ rfl
    ext a b
    exact (freeGraph_adj_iff (hιf a)).symm
  have hX'g : (localMGraph G ι).graph = (freeGraph G).comap ι := by rw [hX']; rfl
  have hX'a : (localMGraph G ι).graph.IsAcyclic := by
    rw [hX'g]
    exact hX.comap (FreeLocal.homComap _ ι) hι
  have hpull : CycLocal.IsPull (rootedForest (freeMG G)) (rootedForest (localMGraph G ι)) ι := by
    rw [hX']
    exact isPull_rootedForest hX hι hcl
  have hF'a := hpull.acyclic hFa
  have hroots' := (rootedForest_spec (X := localMGraph G ι) hX'a).2
  have hmark : ∀ a, (rootedForest (localMGraph G ι)).mark a =
      (rootedForest (freeMG G)).mark (ι a) := fun _ => rfl
  have hcode : ∀ t : List (Fin #(freePart G)), t.map (rootedForest (localMGraph G ι)).code =
      (t.map ι).map (rootedForest (freeMG G)).code := fun t => by
    rw [List.map_map]
    exact List.map_congr_left fun a _ => hpull.code_eq hFa hmark a
  have hC' : ∀ a, a ∈ forestCentre (localMGraph G ι).graph ↔
      ι a ∈ forestCentre (freeGraph G) := fun a => by
    rw [hX'g]
    exact FreeLocal.mem_forestCentre_comap hι hcl a
  have hreach : ∀ a b, (localMGraph G ι).graph.Reachable a b ↔
      (freeGraph G).Reachable (ι a) (ι b) := fun a b => by
    rw [hX'g]
    exact FreeLocal.reachable_comap_iff hι hcl
  -- the blocks of centres, lifted
  obtain ⟨cs, hcs⟩ : ∃ cs : List (List (Fin #(freePart G))),
      cs.map (List.map ι) = freeCB n R (ext0 (kind G)) :=
    FreeLink.exists_map_eq fun t ht => FreeLink.exists_map_eq fun x hx =>
      hfree x ((mem_flatten_freeCB_iff hR hF x).1 (List.mem_flatten.2 ⟨t, ht, hx⟩)).2
  have hflat : cs.flatten.map ι = (freeCB n R (ext0 (kind G))).flatten := by
    rw [← hcs, List.map_flatten]
  have hmemflat : ∀ a, a ∈ cs.flatten ↔ ι a ∈ (freeCB n R (ext0 (kind G))).flatten := fun a => by
    rw [← hflat, List.mem_map]
    exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨b, hb, e⟩ => hι e ▸ hb⟩
  have hcen : ∀ a ∈ cs.flatten, ι a ∈ forestCentre (freeGraph G) := fun a ha =>
    ((mem_flatten_freeCB_iff hR hF _).1 ((hmemflat a).1 ha)).1
  have hcsB : ∀ t ∈ cs, t.map ι ∈ freeCB n R (ext0 (kind G)) := fun t ht => by
    rw [← hcs]
    exact List.mem_map_of_mem ht
  -- the traversals, lifted
  have htr' : ∀ a, ∃ τ : List (Fin #(freePart G)), ι a ∈ forestCentre (freeGraph G) →
      τ.map ι = trG (ι a) ∧ (rootedForest (localMGraph G ι)).IsCanonTrav a τ := by
    intro a
    by_cases ha : ι a ∈ forestCentre (freeGraph G)
    · obtain ⟨τ, h1, h2⟩ := hpull.isCanonTrav hFa (fun _ _ => Iff.rfl) (htrG _ ha).2
      exact ⟨τ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h => absurd h ha⟩
  choose tr' htr' using htr'
  set τ := (cs.map fun t => (t.map tr').flatten).flatten with hτdef
  have hτ : τ = (cs.flatten.map tr').flatten := by
    rw [hτdef, List.map_flatten, List.flatten_flatten, List.map_map]
    rfl
  -- the local traversal lists every vertex once
  have hndcs : cs.flatten.Nodup := List.Nodup.of_map ι (hflat ▸ nodup_flatten_freeCB hR hF)
  have hrootcs : ∀ r ∈ cs.flatten, r ∈ (rootedForest (localMGraph G ι)).roots := fun r hr => by
    rw [hroots', hC']
    exact hcen r hr
  obtain ⟨hnd, hmem⟩ := RForest.nodup_flatten_of_forall₂ hF'a hndcs hrootcs
    (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun r hr =>
      ⟨((htr' r (hcen r hr)).2.nodup_mem hF'a).1, ((htr' r (hcen r hr)).2.nodup_mem hF'a).2.1⟩))
  rw [← hτ] at hnd hmem
  have hall : ∀ w, w ∈ τ := fun w => by
    rw [hmem]
    obtain ⟨r, ⟨hr, hw⟩, -⟩ := RForest.existsUnique_root_mem_desc hF'a w
    refine ⟨r, (hmemflat r).2 ((mem_flatten_freeCB_iff hR hF _).2 ⟨?_, hιf r⟩), hw⟩
    rw [← hC', ← hroots']
    exact hr
  -- the local traversal is a canonical traversal of the local forest of free trees
  have htrav : IsFreeForestTrav (localMGraph G ι) τ := by
    refine ⟨cs, cs.map fun t => (t.map tr').flatten, hndcs, fun c => ?_, fun t ht => ?_, ?_, ?_,
      rfl⟩
    · rw [hmemflat, mem_flatten_freeCB_iff hR hF, hC']
      exact ⟨fun h => h.1, fun h => ⟨h, hιf c⟩⟩
    · obtain ⟨hne, hblk⟩ := freeCB_block hR hF (hcsB t ht)
      refine ⟨fun h => hne (by simp [h]), fun a ha b => ?_⟩
      rw [hC', hreach, ← hblk (ι a) (List.mem_map_of_mem ha) (ι b), List.mem_map]
      exact ⟨fun h => ⟨b, h, rfl⟩, fun ⟨b', hb', e⟩ => hι e ▸ hb'⟩
    · convert pairwise_node_freeCB hR hF using 1
      rw [← hcs, List.map_map]
      simp only [hcode]
      rfl
    · refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun t ht => ⟨?_, t.map tr',
        List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a ha =>
          (htr' a (hcen a (List.mem_flatten.2 ⟨t, ht, ha⟩))).2), rfl⟩)
      rw [hcode]
      exact pairwise_code_freeCB hR hF (hcsB t ht)
  -- the labelling and the output
  obtain ⟨lab, hlab⟩ := exists_travLabels hnd hall
  have hlen : τ.length = #(freePart G) := by
    rw [← List.toFinset_card_of_nodup hnd,
      Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (hall x)]
    simp
  have hL : (List.ofFn fun i => ι (lab⁻¹ i)) = τ.map ι := by
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    have h3 : i < τ.length := by simpa using h2
    have e : τ[i]? = some (lab⁻¹ ⟨i, hlen ▸ h3⟩) := hlab.getElem?_eq ⟨i, hlen ▸ h3⟩
    rw [List.getElem?_eq_getElem h3, Option.some.injEq] at e
    rw [List.getElem_ofFn, List.getElem_map, e]
  have hτι : τ.map ι = (freeCB n R (ext0 (kind G))).flatten.flatMap trG := by
    rw [hτ, ← hflat]
    simp only [List.flatMap, List.map_flatten, List.map_map]
    refine congrArg List.flatten (congrArg List.flatten (List.map_congr_left fun t ht => ?_))
    simp only [Function.comp_apply, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    exact (htr' a (hcen a (List.mem_flatten.2 ⟨t, ht, ha⟩))).1
  refine ⟨_, ⟨#(freePart G), ι, lab, hι, hS, ⟨hX'a, τ, htrav, hlab⟩, rfl⟩, ?_⟩
  rw [hL, hτι, freeOut_eq hR]
  simp only [List.flatMap, List.map_flatten, List.map_map]
  refine congrArg List.flatten (congrArg List.flatten (List.map_congr_left fun t ht => ?_))
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  exact (htrG c ((mem_flatten_freeCB_iff hR hF c).1 (List.mem_flatten.2 ⟨t, ht, hc⟩)).1).1

end GraphLinear.KernelMachine
