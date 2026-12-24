import GraphLinear.Kernel.Deco

/-!
# The pure cycles and the free trees are unions of components

A walk of `G` that starts at a core vertex `a` reaches only core vertices joined to `a` in the
core graph `G[C]` and vertices attached at such core vertices, since every exterior component has
a single edge to the core (`kernel lem::decomposition`). Hence the core vertices of `cycPart` are
the vertices of the pure cycles, no free vertex lies in `cycPart`, and `cycPart` and `freePart`
are closed under adjacency.
-/

namespace GraphLinear.Kernel

open Finset Decomp

section General

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertex `z` is seen from the core vertex `a`: a core vertex joined to `a` in `G[C]`, or a
vertex outside the core attached at such a core vertex. -/
def SeenFrom (a z : V) : Prop :=
  (z ∈ core G → (coreGraph G).Reachable a z) ∧
    (z ∉ core G → ∃ c, IsAttachedAt G z c ∧ (coreGraph G).Reachable a c)

variable {G}

/-- A core vertex is seen from itself. -/
theorem seenFrom_self {a : V} (ha : a ∈ core G) : SeenFrom G a a :=
  ⟨fun _ => SimpleGraph.Reachable.refl a, fun h => absurd ha h⟩

/-- The neighbours of a vertex seen from `a` are seen from `a`. -/
theorem SeenFrom.of_adj {a z z' : V} (hz : SeenFrom G a z) (h : G.Adj z z') :
    SeenFrom G a z' := by
  by_cases hzc : z ∈ core G
  · have hr := hz.1 hzc
    refine ⟨fun hz' => hr.trans (SimpleGraph.Adj.reachable ⟨h, hzc, hz'⟩), fun hz' => ?_⟩
    exact ⟨z, ⟨hz', hzc, z', SimpleGraph.Reachable.refl z', h.symm⟩, hr⟩
  · obtain ⟨c, hatt, hr⟩ := hz.2 hzc
    refine ⟨fun hz' => ?_, fun hz' => ?_⟩
    · have hatt' : IsAttachedAt G z z' := ⟨hzc, hz', z, SimpleGraph.Reachable.refl z, h⟩
      rw [← isAttachedAt_unique G hatt hatt']
      exact hr
    · obtain ⟨-, hc, y, hy, hyc⟩ := hatt
      have hext : (extGraph G).Adj z' z := ⟨h.symm, hz', hzc⟩
      exact ⟨c, ⟨hz', hc, y, hext.reachable.trans hy, hyc⟩, hr⟩

/-- Seen vertices propagate along walks. -/
theorem SeenFrom.of_walk {a : V} : ∀ {u w : V}, G.Walk u w → SeenFrom G a u → SeenFrom G a w
  | _, _, .nil, h => h
  | _, _, .cons hadj p, h => SeenFrom.of_walk p (h.of_adj hadj)

/-- Core vertices joined in `G` are joined in `G[C]`. -/
theorem coreReachable_of_reachable {a w : V} (ha : a ∈ core G) (hw : w ∈ core G)
    (h : G.Reachable a w) : (coreGraph G).Reachable a w := by
  obtain ⟨p⟩ := h
  exact ((seenFrom_self ha).of_walk p).1 hw

/-- A vertex outside the core that is joined in `G` to a core vertex is attached somewhere. -/
theorem exists_isAttachedAt_of_reachable {a w : V} (ha : a ∈ core G) (hw : w ∉ core G)
    (h : G.Reachable a w) : ∃ c, IsAttachedAt G w c := by
  obtain ⟨p⟩ := h
  obtain ⟨c, hc, -⟩ := ((seenFrom_self ha).of_walk p).2 hw
  exact ⟨c, hc⟩

/-- The neighbours of a free vertex are free. -/
theorem isFreeVertex_of_adj {a b : V} (ha : IsFreeVertex G a) (h : G.Adj a b) :
    IsFreeVertex G b := by
  by_cases hb : b ∈ core G
  · exact absurd ⟨ha.1, hb, a, SimpleGraph.Reachable.refl a, h⟩ (ha.2 b)
  · refine ⟨hb, fun c ⟨_, hc, y, hy, hyc⟩ => ha.2 c ⟨ha.1, hc, y, ?_, hyc⟩⟩
    exact (SimpleGraph.Adj.reachable (G := extGraph G) ⟨h, ha.1, hb⟩).trans hy

end General

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj]

/-- A vertex of the pure cycles lies in their part. -/
theorem mem_cycPart_of_isCycleVertex {v : Fin n} (hv : IsCycleVertex G v) : v ∈ cycPart G :=
  (mem_cycPart G).2 ⟨v, hv, SimpleGraph.Reachable.refl v⟩

/-- The core vertices of `cycPart` are the vertices of the pure cycles. -/
theorem isCycleVertex_of_mem_cycPart {v : Fin n} (hv : v ∈ core G) (h : v ∈ cycPart G) :
    IsCycleVertex G v := by
  obtain ⟨c, hc, hr⟩ := (mem_cycPart G).1 h
  have hcv := coreReachable_of_reachable hc.1 hv hr.symm
  exact ⟨hv, fun w hw => hc.2 w (hcv.trans hw)⟩

/-- No free vertex lies in `cycPart`. -/
theorem notMem_cycPart_of_isFreeVertex {v : Fin n} (hv : IsFreeVertex G v) : v ∉ cycPart G := by
  intro h
  obtain ⟨c, hc, hr⟩ := (mem_cycPart G).1 h
  obtain ⟨c', hc'⟩ := exists_isAttachedAt_of_reachable hc.1 hv.1 hr.symm
  exact hv.2 c' hc'

/-- `cycPart` is closed under adjacency. -/
theorem mem_cycPart_of_adj {a b : Fin n} (ha : a ∈ cycPart G) (h : G.Adj a b) :
    b ∈ cycPart G := by
  obtain ⟨c, hc, hr⟩ := (mem_cycPart G).1 ha
  exact (mem_cycPart G).2 ⟨c, hc, h.reachable.symm.trans hr⟩

/-- `freePart` is closed under adjacency. -/
theorem mem_freePart_of_adj {a b : Fin n} (ha : a ∈ freePart G) (h : G.Adj a b) :
    b ∈ freePart G :=
  (mem_freePart G).2 (isFreeVertex_of_adj ((mem_freePart G).1 ha) h)

/-- A vertex of `cycPart` outside the core is attached at a vertex of a pure cycle. -/
theorem exists_isCycleVertex_of_mem_cycPart {v : Fin n} (hv : v ∉ core G) (h : v ∈ cycPart G) :
    ∃ c, IsCycleVertex G c ∧ IsAttachedAt G v c := by
  have hnf : ¬ IsFreeVertex G v := fun hf => notMem_cycPart_of_isFreeVertex hf h
  have hex : ∃ c, IsAttachedAt G v c := by
    by_contra hne
    exact hnf ⟨hv, fun c hc => hne ⟨c, hc⟩⟩
  obtain ⟨c, hc⟩ := hex
  obtain ⟨-, hcc, y, hy, hyc⟩ := hc
  have hle : extGraph G ≤ G := fun _ _ h => h.1
  have hvc : G.Reachable v c := (hy.mono hle).trans hyc.reachable
  have hcp : c ∈ cycPart G := by
    obtain ⟨d, hd, hr⟩ := (mem_cycPart G).1 h
    exact (mem_cycPart G).2 ⟨d, hd, hvc.symm.trans hr⟩
  exact ⟨c, isCycleVertex_of_mem_cycPart hcc hcp, hv, hcc, y, hy, hyc⟩

end GraphLinear.Kernel
