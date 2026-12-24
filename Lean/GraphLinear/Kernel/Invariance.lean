import GraphLinear.Core.Iso
import GraphLinear.HEGraph.SuppressIso
import GraphLinear.Kernel.Seeds

/-!
# Invariance of the kernel procedure under graph isomorphisms

A rule assigning a value to every vertex of every finite simple graph is invariant when every
isomorphism carries the value at a vertex to the value at its image (`model def::canonical`); a
rule assigning a value to every graph is invariant when isomorphic graphs get equal values. A graph
isomorphism induces an isomorphism of the kernels over it, which carries the suppressed paths, the
leaf counts, the candidates, the retained candidates, the seeds, the messages, the colours, the set
`Q` and acceptance (for corresponding namings) to those of the image graph.
-/

namespace GraphLinear

/-- The general principle: a rule assigning a value to every vertex of every finite simple graph is
invariant when every isomorphism carries the value at a vertex to the value at its image
(`model def::canonical`: an invariant colour). -/
def IsVertexInvariant {α : Sort*}
    (F : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], V → α) :
    Prop :=
  ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (G : SimpleGraph V)
    (G' : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G ≃g G') (v : V),
    F G' (e v) = F G v

/-- A rule assigning a value to every finite simple graph is invariant when isomorphic graphs get
equal values. -/
def IsGraphInvariant {α : Sort*}
    (F : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], α) :
    Prop :=
  ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (G : SimpleGraph V)
    (G' : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel G'.Adj] (_ : G ≃g G'), F G' = F G

namespace HEGraph

variable {V H W K : Type*} {X : HEGraph V H} {Y : HEGraph W K}
variable [DecidableEq V] [Fintype H] [DecidableEq H] [DecidableEq W] [Fintype K] [DecidableEq K]
variable {f : V → W} {g : H ≃ K}

/-- The internal vertices of the suppressed paths correspond. -/
theorem suppressInterior_of_equiv (hf : Function.Injective f)
    (hvtx : ∀ h, Y.vtx (g h) = f (X.vtx h)) (hopp : ∀ h, Y.opp (g h) = g (X.opp h)) (x : H) :
    Y.suppressInterior (g x) = (X.suppressInterior x).map f := by
  unfold suppressInterior
  rw [suppressLen_of_equiv hf hvtx hopp, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, arcSeq_of_equiv hf hvtx hopp, head_of_equiv hvtx hopp]

end HEGraph

namespace Kernel

open Finset Decomp HEGraph

section OnKernel

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A function on the kernel vertices, extended by `none` to the other vertices. -/
def onKernel {α : Type*} (f : KVert G → α) (v : V) : Option α :=
  if h : (coreHE G).Kept v then some (f ⟨v, h⟩) else none

end OnKernel

section Iso

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
variable (e : G ≃g G')

/-- The isomorphism of the kernels induced by a graph isomorphism. -/
noncomputable def kernelIso : (kernel G).Iso (kernel G') :=
  suppressIsoOfEquiv (coreGraphIso e) (dartEquiv (coreGraphIso e)) (coreGraphIso e).injective
    (fun _ => rfl) (fun _ => rfl)

@[simp] theorem kernelIso_vmap (x : KVert G) : ((kernelIso e).vmap x).1 = e x.1 := rfl

@[simp] theorem kernelIso_hmap (h : KHalf G) :
    ((kernelIso e).hmap h).1.toProd = Prod.map e e h.1.toProd := rfl

/-- The kernel is invariant: an isomorphism of graphs induces an isomorphism of the kernels over
it, on vertices and on arcs (darts of the core graphs). -/
theorem kernel_iso :
    ∃ φ : (kernel G).Iso (kernel G'), (∀ x, (φ.vmap x).1 = e x.1) ∧
      ∀ h, (φ.hmap h).1.toProd = Prod.map e e h.1.toProd :=
  ⟨kernelIso e, fun _ => rfl, fun _ => rfl⟩

/-- The kernel vertices correspond. -/
theorem kept_iso (v : V) : (coreHE G').Kept (e v) ↔ (coreHE G).Kept v :=
  kept_iff_of_equiv (g := dartEquiv (coreGraphIso e)) (coreGraphIso e).injective (fun _ => rfl) v

/-- Extensions by `none` of corresponding functions on the kernels correspond. -/
theorem onKernel_iso {α : Type*} {f : KVert G → α} {f' : KVert G' → α}
    (hf : ∀ x, f' ((kernelIso e).vmap x) = f x) (v : V) :
    onKernel G' f' (e v) = onKernel G f v := by
  unfold onKernel
  by_cases h : (coreHE G).Kept v
  · rw [dite_eq_left h, dite_eq_left ((kept_iso e v).mpr h), ← hf ⟨v, h⟩]
    rfl
  · rw [dite_eq_right h, dite_eq_right (fun h' => h ((kept_iso e v).mp h'))]

omit [DecidableEq V] [DecidableEq W] in
/-- The leaf counts are invariant. -/
theorem leafCount_iso (v : V) : leafCount G' (e v) = leafCount G v := by
  rw [leafCount, leafCount, neighborFinset_iso e, filter_map, card_map]
  congr 1
  exact filter_congr fun u _ => by simp [degree_iso e]

theorem kLeafCount_iso (x : KVert G) : kLeafCount G' ((kernelIso e).vmap x) = kLeafCount G x :=
  leafCount_iso e x.1

theorem mark_iso (x : KVert G) : mark G' ((kernelIso e).vmap x) = mark G x := by
  simp only [mark, markOf, kLeafCount_iso e]

theorem mem_candidates_iso (ℓ : ℕ) (x : KVert G) :
    (kernelIso e).vmap x ∈ candidates G' ℓ ↔ x ∈ candidates G ℓ :=
  (kernelIso e).mem_candidatesOf ℓ (kLeafCount_iso e)

theorem mem_retained_iso (ℓ : ℕ) (x : KVert G) :
    (kernelIso e).vmap x ∈ retained G' ℓ ↔ x ∈ retained G ℓ :=
  (kernelIso e).mem_retainedOf ℓ (kLeafCount_iso e)

theorem mem_seeds_iso (ℓ : ℕ) (x : KVert G) :
    (kernelIso e).vmap x ∈ seeds G' ℓ ↔ x ∈ seeds G ℓ :=
  (kernelIso e).mem_seedsOf ℓ (kLeafCount_iso e)

include e in
theorem numCandidates_iso (ℓ : ℕ) : numCandidates G' ℓ = numCandidates G ℓ :=
  (kernelIso e).card_candidatesOf ℓ (kLeafCount_iso e)

include e in
theorem kernelMaxDegree_iso : kernelMaxDegree G' = kernelMaxDegree G :=
  (kernelIso e).maxDegree_eq

include e in
theorem firstTest_iso (ℓ : ℕ) : FirstTest G' ℓ ↔ FirstTest G ℓ := by
  unfold FirstTest
  rw [show Fintype.card W = Fintype.card V from (Fintype.card_congr e.toEquiv).symm]
  exact (kernelIso e).firstTestOf_iff _ ℓ (kLeafCount_iso e)

variable {e} {nm : KVert G → ℕ} {nm' : KVert G' → ℕ}

/-- The messages are invariant for corresponding namings. -/
theorem msgWith_iso (hnm : ∀ x, nm' ((kernelIso e).vmap x) = nm x) (ℓ : ℕ) (h : KHalf G) :
    msgWith G' ℓ nm' ((kernelIso e).hmap h) = msgWith G ℓ nm h :=
  (kernelIso e).msgWalk_eq (mem_seeds_iso e ℓ) hnm _ h

/-- The colours `χ` are invariant for corresponding namings. -/
theorem chiWith_iso (hnm : ∀ x, nm' ((kernelIso e).vmap x) = nm x) (ℓ : ℕ) (x : KVert G) :
    chiWith G' ℓ nm' ((kernelIso e).vmap x) = chiWith G ℓ nm x :=
  (kernelIso e).colour_eq (mem_seeds_iso e ℓ) hnm _ x

/-- The set `Q` is invariant for corresponding namings. -/
theorem mem_ambiguousWith_iso (hnm : ∀ x, nm' ((kernelIso e).vmap x) = nm x) (ℓ : ℕ)
    (x : KVert G) : (kernelIso e).vmap x ∈ ambiguousWith G' ℓ nm' ↔ x ∈ ambiguousWith G ℓ nm :=
  (kernelIso e).mem_ambiguous (mem_seeds_iso e ℓ) hnm _ x

/-- Acceptance is invariant for corresponding namings. -/
theorem kernelAcceptsWith_iso (hnm : ∀ x, nm' ((kernelIso e).vmap x) = nm x) (ℓ : ℕ) :
    KernelAcceptsWith G' ℓ nm' ↔ KernelAcceptsWith G ℓ nm := by
  unfold KernelAcceptsWith
  rw [show Fintype.card W = Fintype.card V from (Fintype.card_congr e.toEquiv).symm]
  exact (kernelIso e).acceptsWithOf_iff _ ℓ (kLeafCount_iso e) hnm

variable (e)

/-- The suppressed paths are invariant: an isomorphism of the kernels over a graph isomorphism
carries the internal vertices of each path, in order. -/
theorem interior_iso (φ : (kernel G).Iso (kernel G'))
    (hφ' : ∀ h, (φ.hmap h).1.toProd = Prod.map e e h.1.toProd) (h : KHalf G) :
    interior G' (φ.hmap h) = (interior G h).map e := by
  have : φ.hmap h = (kernelIso e).hmap h :=
    Subtype.ext (SimpleGraph.Dart.ext _ _ ((hφ' h).trans (kernelIso_hmap e h).symm))
  rw [this]
  exact suppressInterior_of_equiv (g := dartEquiv (coreGraphIso e)) (coreGraphIso e).injective
    (fun _ => rfl) (fun _ => rfl) h.1

end Iso

/-! ### Invariant rules -/

/-- The `k`-cores are invariant. -/
theorem isVertexInvariant_kCore (k : ℕ) :
    IsVertexInvariant fun G _ v => decide (v ∈ kCore G k) := by
  intro V W _ _ _ _ G G' _ _ e v
  simp only [decide_eq_decide]
  exact mem_kCore_iso e k v

/-- The core degrees are invariant. -/
theorem isVertexInvariant_coreDeg : IsVertexInvariant fun G _ v => coreDeg G v := by
  intro V W _ _ _ _ G G' _ _ e v
  exact coreDeg_iso e v

/-- The decomposition is invariant: the kind of every vertex is preserved. -/
theorem isVertexInvariant_hasKind (κ : VertexKind) :
    IsVertexInvariant fun G _ v => HasKind G v κ := by
  intro V W _ _ _ _ G G' _ _ e v
  exact propext (hasKind_iso e v κ)

/-- The leaf counts are invariant. -/
theorem isVertexInvariant_leafCount : IsVertexInvariant fun G _ v => leafCount G v := by
  intro V W _ _ _ _ G G' _ _ e v
  exact leafCount_iso e v

/-- The marks are invariant. -/
theorem isVertexInvariant_mark : IsVertexInvariant fun G _ => onKernel G (mark G) := by
  intro V W _ _ _ _ G G' _ _ e v
  exact onKernel_iso e (mark_iso e) v

/-- The candidates are invariant. -/
theorem isVertexInvariant_candidates (ℓ : ℕ) :
    IsVertexInvariant fun G _ => onKernel G fun x => decide (x ∈ candidates G ℓ) := by
  intro V W _ _ _ _ G G' _ _ e v
  exact onKernel_iso e (fun x => by simp only [mem_candidates_iso]) v

/-- The retained candidates are invariant. -/
theorem isVertexInvariant_retained (ℓ : ℕ) :
    IsVertexInvariant fun G _ => onKernel G fun x => decide (x ∈ retained G ℓ) := by
  intro V W _ _ _ _ G G' _ _ e v
  exact onKernel_iso e (fun x => by simp only [mem_retained_iso]) v

/-- The seeds are invariant. -/
theorem isVertexInvariant_seeds (ℓ : ℕ) :
    IsVertexInvariant fun G _ => onKernel G fun x => decide (x ∈ seeds G ℓ) := by
  intro V W _ _ _ _ G G' _ _ e v
  exact onKernel_iso e (fun x => by simp only [mem_seeds_iso]) v

/-- `N*` is invariant. -/
theorem isGraphInvariant_numCandidates (ℓ : ℕ) :
    IsGraphInvariant fun G _ => numCandidates G ℓ := by
  intro V W _ _ _ _ G G' _ _ e
  exact numCandidates_iso e ℓ

/-- `Δ` is invariant. -/
theorem isGraphInvariant_kernelMaxDegree : IsGraphInvariant fun G _ => kernelMaxDegree G := by
  intro V W _ _ _ _ G G' _ _ e
  exact kernelMaxDegree_iso e

/-- The first test is invariant. -/
theorem isGraphInvariant_firstTest (ℓ : ℕ) : IsGraphInvariant fun G _ => FirstTest G ℓ := by
  intro V W _ _ _ _ G G' _ _ e
  exact propext (firstTest_iso e ℓ)

end Kernel

end GraphLinear
