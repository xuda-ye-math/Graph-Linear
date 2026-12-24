import GraphLinear.Kernel.Restore
import GraphLinear.Necklace.Build

/-!
# The block of the pure cycles

`kernel prop::completion` step 4 lists the pure cycles with their trees by an admissible
labelling of the necklaces (records lem::necklaces) of the local instance of `cycPart`. The
component of a pure cycle is the cycle with the trees attached to it: an excursion of a walk
outside the core returns to the core vertex it leaves (`walk_core_spec`), so no branch vertex and
no path vertex is reachable from a pure cycle. On a part of the vertices closed under reachability,
the induced graph has as core the preimage of the core (`mem_core_comap`), the same core degrees,
and its vertices keep their kinds; hence the local instance of `cycPart` satisfies the hypothesis
of `Necklace.PresentationSteps`, and the block exists (`exists_isPartBlock_cycPart`).
-/

namespace GraphLinear.Kernel

open Finset Decomp SimpleGraph

section General

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Along a walk that ends at a core vertex `w`, the start is joined to `w` in the core graph when
it lies in the core, and otherwise it is attached at a core vertex joined to `w` in the core
graph. -/
theorem walk_core_spec : ∀ {u w : V} (_ : G.Walk u w), w ∈ core G →
    (u ∈ core G → (coreGraph G).Reachable u w) ∧
      (u ∉ core G → ∃ c, IsAttachedAt G u c ∧ (coreGraph G).Reachable c w)
  | _, _, .nil, hw => ⟨fun _ => Reachable.refl _, fun hu => absurd hw hu⟩
  | u, _, @Walk.cons _ _ _ b _ hab p, hw => by
    obtain ⟨ih1, ih2⟩ := walk_core_spec p hw
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · by_cases hb : b ∈ core G
      · exact (Adj.reachable (G := coreGraph G) ⟨hab, hu, hb⟩).trans (ih1 hb)
      · obtain ⟨c, hbc, hcw⟩ := ih2 hb
        have hbu : IsAttachedAt G b u := ⟨hb, hu, b, Reachable.refl b, hab.symm⟩
        rw [isAttachedAt_unique G hbu hbc]
        exact hcw
    · by_cases hb : b ∈ core G
      · exact ⟨b, ⟨hu, hb, u, Reachable.refl u, hab⟩, ih1 hb⟩
      · obtain ⟨c, ⟨-, hc, y, hby, hyc⟩, hcw⟩ := ih2 hb
        have hext : (extGraph G).Adj u b := ⟨hab, hu, hb⟩
        exact ⟨c, ⟨hu, hc, y, hext.reachable.trans hby, hyc⟩, hcw⟩

/-- A vertex attached at a core vertex is joined to it. -/
theorem IsAttachedAt.reachable {x c : V} (h : IsAttachedAt G x c) : G.Reachable x c := by
  obtain ⟨-, -, y, hxy, hyc⟩ := h
  exact (hxy.mono (show extGraph G ≤ G from fun _ _ h => h.1)).trans hyc.reachable

/-- A core vertex joined to a vertex of a pure cycle lies on a pure cycle. -/
theorem IsCycleVertex.of_reachable {c v : V} (hc : IsCycleVertex G c) (h : G.Reachable v c)
    (hv : v ∈ core G) : IsCycleVertex G v := by
  obtain ⟨p⟩ := h
  have hvc := (walk_core_spec G p hc.1).1 hv
  exact ⟨hv, fun w hw => hc.2 w (hvc.symm.trans hw)⟩

/-- A vertex outside the core joined to a vertex of a pure cycle is attached at a vertex of a pure
cycle. -/
theorem exists_isAttachedAt_cycle_of_reachable {c v : V} (hc : IsCycleVertex G c)
    (h : G.Reachable v c) (hv : v ∉ core G) : ∃ c', IsAttachedAt G v c' ∧ IsCycleVertex G c' := by
  obtain ⟨p⟩ := h
  obtain ⟨c', hvc', hc'c⟩ := (walk_core_spec G p hc.1).2 hv
  exact ⟨c', hvc', hvc'.2.1, fun w hw => hc.2 w (hc'c.symm.trans hw)⟩

end General

section Comap

variable {n k : ℕ} (G : Graph n) [DecidableRel G.Adj] {ι : Fin k → Fin n}

/-- Walks starting in a part closed under reachability lift to the induced graph. -/
theorem exists_reachable_comap {K : SimpleGraph (Fin n)}
    (hK : ∀ a v, K.Reachable (ι a) v → ∃ b, ι b = v) {a : Fin k} {v : Fin n}
    (h : K.Reachable (ι a) v) : ∃ b, ι b = v ∧ (K.comap ι).Reachable a b := by
  have key : ∀ u w (p : K.Walk u w) a, ι a = u → ∃ b, ι b = w ∧ (K.comap ι).Reachable a b := by
    intro u w p
    induction p with
    | nil => exact fun a ha => ⟨a, ha, Reachable.refl a⟩
    | cons huw _ ih =>
      intro a ha
      subst ha
      obtain ⟨a', rfl⟩ := hK a _ huw.reachable
      obtain ⟨b, hb, hab⟩ := ih a' rfl
      exact ⟨b, hb, (Adj.reachable (G := K.comap ι) huw).trans hab⟩
  obtain ⟨p⟩ := h
  exact key _ _ p a rfl

variable (hι : Function.Injective ι) (hcl : ∀ a v, G.Reachable (ι a) v → ∃ b, ι b = v)
include hι hcl

/-- On a part closed under reachability, the core of the induced graph is the preimage of the
core. -/
theorem mem_core_comap (a : Fin k) : a ∈ core (G.comap ι) ↔ ι a ∈ core G := by
  have hC' : ∀ a, a ∈ (univ.filter fun a => ι a ∈ core G) ↔ ι a ∈ core G := fun a => by simp
  suffices h : core (G.comap ι) = univ.filter fun a => ι a ∈ core G by rw [h, hC']
  let f : outGraph (G.comap ι) (univ.filter fun a => ι a ∈ core G) →g extGraph G :=
    ⟨ι, fun {a b} h => ⟨h.1, (hC' a).not.1 h.2.1, (hC' b).not.1 h.2.2⟩⟩
  refine (core_eq_iff (G.comap ι) _).2 ⟨fun a ha => ?_, IsAcyclic.comap f hι (extGraph_isAcyclic G),
    fun x y c c' hx hy hc hc' hxy hxc hyc => ?_⟩
  · refine (kCore_isDense G 2 (ι a) ((hC' a).1 ha)).trans ?_
    unfold degIn
    rw [← card_map ⟨ι, hι⟩]
    refine card_le_card fun w hw => ?_
    rw [mem_inter, mem_neighborFinset] at hw
    obtain ⟨b, rfl⟩ := hcl a w hw.1.reachable
    exact mem_map.2 ⟨b, mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 hw.1, (hC' b).2 hw.2⟩, rfl⟩
  · have e := ext_attach_unique G ((hC' x).not.1 hx) ((hC' y).not.1 hy) ((hC' c).1 hc)
      ((hC' c').1 hc') (hxy.map f) hxc hyc
    exact ⟨hι e.1, hι e.2⟩

/-- On a part closed under reachability, the core graph of the induced graph is induced by the
core graph. -/
theorem coreGraph_comap_adj (a b : Fin k) :
    (coreGraph (G.comap ι)).Adj a b ↔ (coreGraph G).Adj (ι a) (ι b) := by
  change (G.comap ι).Adj a b ∧ a ∈ core (G.comap ι) ∧ b ∈ core (G.comap ι) ↔
    G.Adj (ι a) (ι b) ∧ ι a ∈ core G ∧ ι b ∈ core G
  rw [mem_core_comap G hι hcl, mem_core_comap G hι hcl, comap_adj]

/-- On a part closed under reachability, core degrees are those of the graph. -/
theorem coreDeg_comap (a : Fin k) : coreDeg (G.comap ι) a = coreDeg G (ι a) := by
  unfold coreDeg
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← card_map ⟨ι, hι⟩]
  congr 1
  ext w
  simp only [mem_map, mem_neighborFinset, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (coreGraph_comap_adj G hι hcl a b).1 hb
  · intro hw
    obtain ⟨b, rfl⟩ := hcl a w hw.1.reachable
    exact ⟨b, (coreGraph_comap_adj G hι hcl a b).2 hw, rfl⟩

/-- On a part closed under reachability, vertices of pure cycles stay on pure cycles. -/
theorem isCycleVertex_comap {a : Fin k} (h : IsCycleVertex G (ι a)) :
    IsCycleVertex (G.comap ι) a := by
  let f : coreGraph (G.comap ι) →g coreGraph G :=
    ⟨ι, fun {a b} h => (coreGraph_comap_adj G hι hcl a b).1 h⟩
  refine ⟨(mem_core_comap G hι hcl a).2 h.1, fun w hw => ?_⟩
  rw [coreDeg_comap G hι hcl]
  exact h.2 _ (hw.map f)

/-- On a part closed under reachability, attached vertices stay attached at the same vertex. -/
theorem isAttachedAt_comap {a c : Fin k} (h : IsAttachedAt G (ι a) (ι c)) :
    IsAttachedAt (G.comap ι) a c := by
  obtain ⟨ha, hc, y, hy, hyc⟩ := h
  have hK : ∀ a v, (extGraph G).Reachable (ι a) v → ∃ b, ι b = v :=
    fun a v h => hcl a v (h.mono (show extGraph G ≤ G from fun _ _ h => h.1))
  obtain ⟨b, rfl, hab⟩ := exists_reachable_comap hK hy
  have hle : (extGraph G).comap ι ≤ extGraph (G.comap ι) := fun x y h =>
    ⟨h.1, (mem_core_comap G hι hcl x).not.2 h.2.1, (mem_core_comap G hι hcl y).not.2 h.2.2⟩
  exact ⟨(mem_core_comap G hι hcl a).not.2 ha, (mem_core_comap G hι hcl c).2 hc, b,
    hab.mono hle, hyc⟩

end Comap

variable {n : ℕ}

/-- The block of the pure cycles exists (`kernel prop::completion` step 4): the local instance of
`cycPart` consists of pure cycles with the trees attached to them, so it is the marked graph of a
well-formed collection of necklaces with marks `0` (`Necklace.exists_canonRel_of_core`). -/
theorem exists_isPartBlock_cycPart (G : Graph n) [DecidableRel G.Adj] :
    ∃ L, IsPartBlock G (fun _ => Necklace.Necklaces.canonRel) (cycPart G) L := by
  let eC := (cycPart G).equivFin
  let ι : Fin #(cycPart G) → Fin n := fun a => (eC.symm a).1
  have hι : Function.Injective ι := fun a b h => eC.symm.injective (Subtype.ext h)
  have hS : ∀ v, v ∈ cycPart G ↔ ∃ a, ι a = v := fun v =>
    ⟨fun hv => ⟨eC ⟨v, hv⟩, by simp [ι]⟩, by rintro ⟨a, rfl⟩; exact (eC.symm a).2⟩
  have hcl : ∀ a v, G.Reachable (ι a) v → ∃ b, ι b = v := by
    intro a v h
    obtain ⟨c, hc, hac⟩ := (mem_cycPart G).1 (eC.symm a).2
    exact (hS v).1 ((mem_cycPart G).2 ⟨c, hc, h.symm.trans hac⟩)
  have hY : ∀ a, IsCycleVertex (G.comap ι) a ∨ ∃ c, IsAttachedAt (G.comap ι) a c := by
    intro a
    obtain ⟨c, hc, hac⟩ := (mem_cycPart G).1 (eC.symm a).2
    by_cases ha : ι a ∈ core G
    · exact Or.inl (isCycleVertex_comap G hι hcl (IsCycleVertex.of_reachable G hc hac ha))
    · obtain ⟨c', hac', -⟩ := exists_isAttachedAt_cycle_of_reachable G hc hac ha
      obtain ⟨b, rfl⟩ := hcl a c' (IsAttachedAt.reachable G hac')
      exact Or.inr ⟨b, isAttachedAt_comap G hι hcl hac'⟩
  obtain ⟨π, hπ⟩ := @Necklace.exists_canonRel_of_core _ (localMGraph G ι)
    (inferInstanceAs (DecidableRel (G.comap ι).Adj)) hY
  exact ⟨_, _, ι, π, hι, hS, hπ, rfl⟩

/-- The open steps of the restoration hold once the partition and the matching hold. -/
theorem restoreSteps_of_nodup_match (hnm : ∀ {n : ℕ} {G : Graph n} [DecidableRel G.Adj]
      {B : List (KVert G)}, (B.Nodup ∧ ∀ x, x ∈ B) → ∀ {τ : List (Fin n)},
        IsRestoration G B τ → τ.Nodup ∧ ∀ v, v ∈ τ)
    (hm : ∀ {n : ℕ} {G G' : Graph n} [DecidableRel G.Adj] [DecidableRel G'.Adj]
      (φ : G ≃g G') {B : List (KVert G)} {B' : List (KVert G')}, (B.Nodup ∧ ∀ x, x ∈ B) →
      B'.map Subtype.val = B.map (fun x => φ x.1) →
      ∀ {τ τ' : List (Fin n)}, IsRestoration G B τ → IsRestoration G' B' τ' →
        ∃ ψ : G ≃g G', τ' = τ.map ψ) : RestoreSteps :=
  ⟨fun G _ => exists_isPartBlock_cycPart G, hnm, hm⟩

end GraphLinear.Kernel
