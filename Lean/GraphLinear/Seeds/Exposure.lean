import GraphLinear.Basic
import GraphLinear.Core.Exterior
import GraphLinear.Kernel.Seeds

/-!
# Revealed data and attachments (`seeds def::exposure`)

Let `C` be the `2`-core of `G` and `I` the set of vertices that are isolated in the graph induced
outside `C`. The revealed data are encoded by the revealed graph `revealed G`: `G` without its
edges between `I` and `C`. It determines `C`, `I`, the graphs induced on `C` and outside `C`, and
every other edge between the core and the exterior. Each vertex of `I` has at most one neighbour
in `C`, so a graph with revealed graph `r` is the completion `attach r f` of `r` by an attachment
map `f` sending each vertex of `I` to `none` or to a core vertex; conversely every such
completion has revealed graph `r`, the same core and the same core graph, and distinct maps give
distinct completions. In a completion the leaf count of a core vertex is the number of vertices
attached to it, so acceptance of the kernel procedure is acceptance on the fixed kernel of `r`
with the attachment counts as leaf counts.

All statements about graphs `Graph n` use the classical decidability of adjacency.
-/

namespace GraphLinear.Seeds

open Finset Decomp Kernel HEGraph
open scoped Classical

variable {n : ℕ}

/-- The set `I` of vertices isolated in the graph induced outside the `2`-core. -/
noncomputable def isoSet (G : Graph n) : Finset (Fin n) :=
  univ.filter fun v => v ∉ core G ∧ ∀ w, w ∉ core G → ¬ G.Adj v w

theorem mem_isoSet {G : Graph n} {v : Fin n} :
    v ∈ isoSet G ↔ v ∉ core G ∧ ∀ w, w ∉ core G → ¬ G.Adj v w := by
  simp [isoSet]

/-- The revealed graph (`seeds def::exposure`): `G` without its edges between `I` and the core.
It records the core `C`, the graphs induced on `C` and outside `C`, and every edge from `C` to an
exterior vertex outside `I`; only the edges between `I` and `C` are hidden. -/
noncomputable def revealed (G : Graph n) : Graph n where
  Adj u w := G.Adj u w ∧ ¬ (u ∈ isoSet G ∧ w ∈ core G) ∧ ¬ (w ∈ isoSet G ∧ u ∈ core G)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- `r` is revealed data: `r` is the revealed graph of some graph (equivalently of itself). -/
def IsRevealed (r : Graph n) : Prop := revealed r = r

/-- The attachment maps allowed by revealed data `r`: every vertex of `I` goes to `none` (no core
neighbour) or to a core vertex; every other vertex goes to `none`. -/
noncomputable def attachments (r : Graph n) : Finset (Fin n → Option (Fin n)) :=
  univ.filter fun f => ∀ i, (i ∉ isoSet r → f i = none) ∧ ∀ c, f i = some c → c ∈ core r

/-- The completion of `r` by the attachment map `f`: the edges of `r` and the edges `i (f i)`. -/
def attach (r : Graph n) (f : Fin n → Option (Fin n)) : Graph n where
  Adj u w := r.Adj u w ∨ (u ≠ w ∧ (f u = some w ∨ f w = some u))
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) fun h => h.1 rfl⟩

/-- The attachment map of `G`: each vertex of `I` goes to its core neighbour, if it has one (it
has at most one, `ext_attach_unique`). -/
noncomputable def attachOf (G : Graph n) (i : Fin n) : Option (Fin n) :=
  if h : i ∈ isoSet G ∧ ∃ c, c ∈ core G ∧ G.Adj i c then some h.2.choose else none

/-- The number of vertices attached to `v`. For an allowed attachment map and a core vertex `v`
this is the leaf count `d₁(v)` of the completion (`leafCount_attach`). -/
noncomputable def countsOf (f : Fin n → Option (Fin n)) (v : Fin n) : ℕ :=
  #(univ.filter fun i => f i = some v)

/-- An allowed attachment map attaches only vertices of `I`. -/
theorem mem_isoSet_of_eq_some {r : Graph n} {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) {i c : Fin n} (h : f i = some c) : i ∈ isoSet r := by
  by_contra hi
  rw [((mem_filter.mp hf).2 i).1 hi] at h
  exact absurd h (by simp)

/-- An allowed attachment map attaches to core vertices only. -/
theorem mem_core_of_eq_some {r : Graph n} {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) {i c : Fin n} (h : f i = some c) : c ∈ core r :=
  ((mem_filter.mp hf).2 i).2 c h

/-- `seeds def::exposure`: removing the edges between `I` and the core keeps the core
(`core_eq_of_reattach`). -/
theorem core_revealed (G : Graph n) : core (revealed G) = core G := by
  refine core_eq_of_reattach G (isoSet G) (fun i hi => mem_isoSet.mp hi)
    (fun u w hu hw => ⟨fun h => h.1, fun h => ⟨h, fun h' => hu h'.1 h'.2,
      fun h' => hw h'.1 h'.2⟩⟩) ?_
  intro i hi c c' hc _ h _
  exact absurd ⟨hi, hc⟩ h.2.1

/-- `seeds def::exposure`: the revealed graph has the same set `I`. -/
theorem isoSet_revealed (G : Graph n) : isoSet (revealed G) = isoSet G := by
  ext v
  rw [mem_isoSet, mem_isoSet, core_revealed]
  refine and_congr_right fun hv => forall_congr' fun w => imp_congr_right fun hw => not_congr ?_
  exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hw h'.2, fun h' => hv h'.2⟩⟩

/-- Revealed graphs are revealed data. -/
theorem isRevealed_revealed (G : Graph n) : IsRevealed (revealed G) := by
  unfold IsRevealed
  ext u w
  show ((revealed G).Adj u w ∧ ¬ (u ∈ isoSet (revealed G) ∧ w ∈ core (revealed G)) ∧
    ¬ (w ∈ isoSet (revealed G) ∧ u ∈ core (revealed G))) ↔ (revealed G).Adj u w
  rw [isoSet_revealed, core_revealed]
  exact ⟨fun h => h.1, fun h => ⟨h, h.2.1, h.2.2⟩⟩

/-- Revealed data have no edge between `I` and the core. -/
theorem not_adj_of_isRevealed {r : Graph n} (hr : IsRevealed r) {i c : Fin n}
    (hi : i ∈ isoSet r) (hc : c ∈ core r) : ¬ r.Adj i c := fun h => by
  have h2 : (revealed r).Adj i c := by rw [hr]; exact h
  exact h2.2.1 ⟨hi, hc⟩

/-- `seeds def::exposure`, the core is fixed: completing revealed data by an allowed attachment map
keeps the core (`core_eq_of_reattach`: each vertex of `I` gets at most one core neighbour). -/
theorem core_attach {r : Graph n} (hr : IsRevealed r) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) : core (attach r f) = core r := by
  refine core_eq_of_reattach r (isoSet r) (fun i hi => mem_isoSet.mp hi) ?_ ?_
  · intro u w hu hw
    refine ⟨fun h => ?_, fun h => Or.inl h⟩
    rcases h with h | ⟨_, h | h⟩
    · exact h
    · exact absurd (mem_core_of_eq_some hf h) (hu (mem_isoSet_of_eq_some hf h))
    · exact absurd (mem_core_of_eq_some hf h) (hw (mem_isoSet_of_eq_some hf h))
  · intro i hi c c' hc hc' h h'
    have key : ∀ c, c ∈ core r → (attach r f).Adj i c → f i = some c := by
      intro c hc h
      rcases h with h | ⟨_, h | h⟩
      · exact absurd h (not_adj_of_isRevealed hr hi hc)
      · exact h
      · exact absurd hc (mem_isoSet.mp (mem_isoSet_of_eq_some hf h)).1
    exact Option.some_injective _ ((key c hc h).symm.trans (key c' hc' h'))

/-- `seeds def::exposure`: a completion has the same set `I`. -/
theorem isoSet_attach {r : Graph n} (hr : IsRevealed r) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) : isoSet (attach r f) = isoSet r := by
  ext v
  rw [mem_isoSet, mem_isoSet, core_attach hr hf]
  refine and_congr_right fun hv => forall_congr' fun w => imp_congr_right fun hw => not_congr ?_
  refine ⟨fun h => ?_, fun h => Or.inl h⟩
  rcases h with h | ⟨_, h | h⟩
  · exact h
  · exact absurd (mem_core_of_eq_some hf h) hw
  · exact absurd (mem_core_of_eq_some hf h) hv

/-- `seeds def::exposure`, the revealed data are fixed: a completion has revealed graph `r`. -/
theorem revealed_attach {r : Graph n} (hr : IsRevealed r) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) : revealed (attach r f) = r := by
  ext u w
  show (attach r f).Adj u w ∧ ¬ (u ∈ isoSet (attach r f) ∧ w ∈ core (attach r f)) ∧
    ¬ (w ∈ isoSet (attach r f) ∧ u ∈ core (attach r f)) ↔ r.Adj u w
  rw [isoSet_attach hr hf, core_attach hr hf]
  constructor
  · rintro ⟨h | ⟨_, h | h⟩, h1, h2⟩
    · exact h
    · exact absurd ⟨mem_isoSet_of_eq_some hf h, mem_core_of_eq_some hf h⟩ h1
    · exact absurd ⟨mem_isoSet_of_eq_some hf h, mem_core_of_eq_some hf h⟩ h2
  · intro h
    have h' : (revealed r).Adj u w := by rw [hr]; exact h
    exact ⟨Or.inl h, h'.2.1, h'.2.2⟩

/-- `seeds def::exposure`, every graph is a completion of its revealed graph. -/
theorem attach_attachOf (G : Graph n) :
    attachOf G ∈ attachments (revealed G) ∧ attach (revealed G) (attachOf G) = G := by
  have hsome : ∀ {i c}, attachOf G i = some c → i ∈ isoSet G ∧ c ∈ core G ∧ G.Adj i c := by
    intro i c h
    unfold attachOf at h
    split_ifs at h with hi
    · obtain rfl := Option.some_injective _ h
      exact ⟨hi.1, hi.2.choose_spec.1, hi.2.choose_spec.2⟩
  have hgood : ∀ {i c}, i ∈ isoSet G → c ∈ core G → G.Adj i c → attachOf G i = some c := by
    intro i c hi hc h
    have hex : i ∈ isoSet G ∧ ∃ c, c ∈ core G ∧ G.Adj i c := ⟨hi, c, hc, h⟩
    unfold attachOf
    split_ifs
    have hu := ext_attach_unique (G := G) (mem_isoSet.mp hi).1 (mem_isoSet.mp hi).1
      hex.2.choose_spec.1 hc (SimpleGraph.Reachable.refl _) hex.2.choose_spec.2 h
    rw [hu.2]
  refine ⟨mem_filter.mpr ⟨mem_univ _, fun i => ⟨fun hi => ?_, fun c hc => ?_⟩⟩, ?_⟩
  · rw [isoSet_revealed] at hi
    unfold attachOf
    split_ifs with h'
    · exact absurd h'.1 hi
    · rfl
  · rw [core_revealed]
    exact (hsome hc).2.1
  · ext u w
    constructor
    · rintro (h | ⟨_, h | h⟩)
      · exact h.1
      · exact (hsome h).2.2
      · exact (hsome h).2.2.symm
    · intro h
      by_cases h1 : u ∈ isoSet G ∧ w ∈ core G
      · exact Or.inr ⟨h.ne, Or.inl (hgood h1.1 h1.2 h)⟩
      by_cases h2 : w ∈ isoSet G ∧ u ∈ core G
      · exact Or.inr ⟨h.ne, Or.inr (hgood h2.1 h2.2 h.symm)⟩
      exact Or.inl ⟨h, h1, h2⟩

/-- In a completion, a vertex of `I` and a core vertex are adjacent exactly when the first is
attached to the second. -/
theorem attach_adj_iff {r : Graph n} (hr : IsRevealed r) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) {i c : Fin n} (hi : i ∈ isoSet r) (hc : c ∈ core r) :
    (attach r f).Adj i c ↔ f i = some c := by
  constructor
  · rintro (h | ⟨_, h | h⟩)
    · exact absurd h (not_adj_of_isRevealed hr hi hc)
    · exact h
    · exact absurd hc (mem_isoSet.mp (mem_isoSet_of_eq_some hf h)).1
  · intro h
    exact Or.inr ⟨fun e => (mem_isoSet.mp hi).1 (e ▸ hc), Or.inl h⟩

/-- `seeds def::exposure`, distinct attachment maps give distinct completions. -/
theorem attach_injOn {r : Graph n} (hr : IsRevealed r) :
    Set.InjOn (attach r) (attachments r) := by
  intro f hf g hg hfg
  have hf' : f ∈ attachments r := hf
  have hg' : g ∈ attachments r := hg
  funext i
  by_cases hi : i ∈ isoSet r
  · cases hfi : f i with
    | none =>
      cases hgi : g i with
      | none => rfl
      | some c =>
        have hc := mem_core_of_eq_some hg' hgi
        have h := (attach_adj_iff hr hg' hi hc).mpr hgi
        rw [← hfg, attach_adj_iff hr hf' hi hc, hfi] at h
        exact absurd h (by simp)
    | some c =>
      have hc := mem_core_of_eq_some hf' hfi
      have h := (attach_adj_iff hr hf' hi hc).mpr hfi
      rw [hfg, attach_adj_iff hr hg' hi hc] at h
      exact h.symm
  · rw [((mem_filter.mp hf').2 i).1 hi, ((mem_filter.mp hg').2 i).1 hi]

/-- `seeds def::exposure`, the core graph is fixed: a completion has the core graph of `r`. -/
theorem coreGraph_attach {r : Graph n} (hr : IsRevealed r) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) : coreGraph (attach r f) = coreGraph r := by
  ext u w
  show (attach r f).Adj u w ∧ u ∈ core (attach r f) ∧ w ∈ core (attach r f) ↔
    r.Adj u w ∧ u ∈ core r ∧ w ∈ core r
  rw [core_attach hr hf]
  refine ⟨fun ⟨h, hu, hw⟩ => ⟨?_, hu, hw⟩, fun ⟨h, hu, hw⟩ => ⟨Or.inl h, hu, hw⟩⟩
  rcases h with h | ⟨_, h | h⟩
  · exact h
  · exact absurd hu (mem_isoSet.mp (mem_isoSet_of_eq_some hf h)).1
  · exact absurd hw (mem_isoSet.mp (mem_isoSet_of_eq_some hf h)).1

end GraphLinear.Seeds
