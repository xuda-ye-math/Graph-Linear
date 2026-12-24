import GraphLinear.KernelMachine.CycLocal
import GraphLinear.Forest.Relocate

/-!
# Forests rooted at their centres, restricted to a union of trees

Let `ι : Fin k → Fin n` enumerate injectively a set of vertices of a graph `H` closed under
adjacency (a union of components). Walks from a listed vertex stay among the listed vertices, so
the graph `H.comap ι` induced on them has the same reachability and the same distances
(`reachable_comap_iff`, `dist_comap`), hence the same eccentricities within components, the
same per-component centres (`mem_forestCentre_comap`) and the same distances to the centres
(`setDist_comap`). For a marked forest `X` the rooted forest of the local instance
`X.restrict ι` is therefore the restriction of the rooted forest of `X`
(`isPull_rootedForest`), and restrictions with equal marks have equal codes
(`CycLocal.IsPull.code_eq`).
-/

namespace GraphLinear.KernelMachine

open Finset SimpleGraph Forest Forest.RForest

namespace FreeLocal

variable {n k : ℕ} {H : Graph n} {ι : Fin k → Fin n}

/-- The enumeration as a graph homomorphism from the induced graph. -/
def homComap (H : Graph n) (ι : Fin k → Fin n) : H.comap ι →g H := ⟨ι, fun h => h⟩

variable (hι : Function.Injective ι) (hcl : ∀ a y, H.Adj (ι a) y → ∃ b, ι b = y)
include hcl

/-- Walks from a listed vertex lift to the induced graph with the same length. -/
theorem exists_walk_comap {x y : Fin n} (p : H.Walk x y) : ∀ a : Fin k, ι a = x →
    ∃ b, ι b = y ∧ ∃ q : (H.comap ι).Walk a b, q.length = p.length := by
  induction p with
  | nil => exact fun a ha => ⟨a, ha, .nil, rfl⟩
  | cons hxz p ih =>
    intro a ha
    subst ha
    obtain ⟨c, rfl⟩ := hcl a _ hxz
    obtain ⟨b, hb, q, hq⟩ := ih c rfl
    exact ⟨b, hb, .cons (show (H.comap ι).Adj a c from hxz) q, by simp [hq]⟩

/-- The vertices reachable from a listed vertex are listed. -/
theorem exists_eq_of_reachable {a : Fin k} {w : Fin n} (h : H.Reachable (ι a) w) :
    ∃ b, ι b = w := by
  obtain ⟨p⟩ := h
  obtain ⟨b, hb, -⟩ := exists_walk_comap hcl p a rfl
  exact ⟨b, hb⟩

include hι

theorem reachable_comap_iff {a b : Fin k} :
    (H.comap ι).Reachable a b ↔ H.Reachable (ι a) (ι b) := by
  refine ⟨fun h => h.map (homComap H ι), fun ⟨p⟩ => ?_⟩
  obtain ⟨b', hb', q, -⟩ := exists_walk_comap hcl p a rfl
  obtain rfl := hι hb'
  exact ⟨q⟩

theorem dist_comap (a b : Fin k) : (H.comap ι).dist a b = H.dist (ι a) (ι b) := by
  by_cases hr : H.Reachable (ι a) (ι b)
  · refine le_antisymm ?_ ((homComap H ι).dist_le ((reachable_comap_iff hι hcl).2 hr))
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    obtain ⟨b', hb', q, hq⟩ := exists_walk_comap hcl p a rfl
    obtain rfl := hι hb'
    exact (dist_le q).trans (hq.trans hp).le
  · rw [dist_eq_zero_of_not_reachable hr,
      dist_eq_zero_of_not_reachable fun h => hr ((reachable_comap_iff hι hcl).1 h)]

theorem compVerts_comap (a : Fin k) :
    compVerts H (ι a) = (compVerts (H.comap ι) a).map ⟨ι, hι⟩ := by
  ext w
  simp only [mem_compVerts, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro h
    obtain ⟨b, rfl⟩ := exists_eq_of_reachable hcl h
    exact ⟨b, (reachable_comap_iff hι hcl).2 h, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact (reachable_comap_iff hι hcl).1 hb

theorem localEcc_comap (a : Fin k) : localEcc (H.comap ι) a = localEcc H (ι a) := by
  rw [localEcc, localEcc, compVerts_comap hι hcl, sup_map]
  congr 1
  funext b
  exact dist_comap hι hcl a b

/-- The per-component centres of the induced graph are the listed centres. -/
theorem mem_forestCentre_comap (a : Fin k) :
    a ∈ forestCentre (H.comap ι) ↔ ι a ∈ forestCentre H := by
  rw [mem_forestCentre, mem_forestCentre]
  constructor
  · intro h w hw
    obtain ⟨b, rfl⟩ := exists_eq_of_reachable hcl hw
    rw [← localEcc_comap hι hcl, ← localEcc_comap hι hcl]
    exact h b ((reachable_comap_iff hι hcl).2 hw)
  · intro h b hb
    rw [localEcc_comap hι hcl, localEcc_comap hι hcl]
    exact h _ ((reachable_comap_iff hι hcl).1 hb)

/-- Distances to a set of listed vertices are distances in the induced graph. -/
theorem setDist_comap {C : Finset (Fin n)} {C' : Finset (Fin k)} (hC : ∀ c, c ∈ C' ↔ ι c ∈ C)
    (a : Fin k) : setDist (H.comap ι) C' a = setDist H C (ι a) := by
  unfold setDist
  congr 1
  ext d
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, ⟨hc, hr⟩, rfl⟩
    exact ⟨ι c, ⟨(hC c).1 hc, (reachable_comap_iff hι hcl).1 hr⟩, (dist_comap hι hcl a c).symm⟩
  · rintro ⟨w, ⟨hw, hr⟩, rfl⟩
    obtain ⟨c, rfl⟩ := exists_eq_of_reachable hcl hr
    exact ⟨c, ⟨(hC c).2 hw, (reachable_comap_iff hι hcl).2 hr⟩, dist_comap hι hcl a c⟩

end FreeLocal

open FreeLocal

variable {n k : ℕ} {ι : Fin k → Fin n}

/-- **The rooted forest of a local instance is a restriction**: for a marked forest `X` and an
injective enumeration `ι` of a set of vertices closed under adjacency, the rooted forest of
`X.restrict ι` is the restriction of the rooted forest of `X` along `ι`. -/
theorem isPull_rootedForest {X : MGraph n} (hX : X.graph.IsAcyclic) (hι : Function.Injective ι)
    (hcl : ∀ a y, X.graph.Adj (ι a) y → ∃ b, ι b = y) :
    CycLocal.IsPull (rootedForest X) (rootedForest (X.restrict ι)) ι := by
  have hX' : (X.restrict ι).graph.IsAcyclic := hX.comap (homComap X.graph ι) hι
  have hC : ∀ c, c ∈ forestCentre (X.restrict ι).graph ↔ ι c ∈ forestCentre X.graph :=
    mem_forestCentre_comap hι hcl
  refine ⟨hι, fun a b => ?_, fun a p hp => ?_, fun a c hc => ?_⟩
  · rw [rootedForest_parent_eq_some_iff hX', rootedForest_parent_eq_some_iff hX, hC,
      MGraph.restrict_adj]
    change _ ∧ _ ∧ setDist (X.graph.comap ι) _ b < setDist (X.graph.comap ι) _ a ↔ _
    rw [setDist_comap hι hcl hC, setDist_comap hι hcl hC]
  · exact hcl a p ((rootedForest_parent_eq_some_iff hX _ _).1 hp).2.1
  · exact hcl a c ((rootedForest_parent_eq_some_iff hX _ _).1 hc).2.1.symm

namespace CycLocal.IsPull

variable {F : RForest n} {F' : RForest k}

theorem codeAux_eq (h : IsPull F F' ι) (hm : ∀ a, F'.mark a = F.mark (ι a)) :
    ∀ (j : ℕ) (a : Fin k), F'.codeAux j a = F.codeAux j (ι a)
  | 0, _ => rfl
  | j + 1, a => by
    rw [codeAux, codeAux, h.children_val, Multiset.map_map, hm]
    congr 1
    exact Multiset.map_congr rfl fun b _ => codeAux_eq h hm j b

/-- **Restrictions with equal marks have equal codes.** -/
theorem code_eq (h : IsPull F F' ι) (hF : F.Acyclic) (hm : ∀ a, F'.mark a = F.mark (ι a))
    (a : Fin k) : F'.code a = F.code (ι a) := by
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective ι h.inj
  rw [← codeAux_eq_code (h.acyclic hF) a hkn, h.codeAux_eq hm]
  rfl

end CycLocal.IsPull

end GraphLinear.KernelMachine
