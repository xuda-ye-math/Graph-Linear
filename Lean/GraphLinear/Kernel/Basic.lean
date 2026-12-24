import GraphLinear.Core.Decomposition
import GraphLinear.HEGraph.Suppress

/-!
# The kernel of a graph

The kernel `J` of a finite simple graph (`kernel def::core`) is the suppression of the degree-two
vertices of the dart multigraph of the core graph `G[C]`. Its vertices are the branch vertices, its
arcs the darts of `G[C]` at branch vertices, and the reverse of an arc is the reversed last dart of
its suppressed path; pure cycles are not reached. Degrees in `J` are core degrees, so `J` has
minimum degree at least three. The kernel depends only on the core graph: equal core graphs give
kernels that are isomorphic by the identity on vertices and darts.
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The dart multigraph of the core graph `G[C]`. -/
abbrev coreHE : HEGraph V (coreGraph G).Dart := HEGraph.ofGraph (coreGraph G)

/-- The vertices of the kernel: the vertices kept by the suppression of `G[C]` (these are the
branch vertices, `kept_iff_mem_branchSet`). -/
abbrev KVert := {v : V // (coreHE G).Kept v}

/-- The arcs (half-edges) of the kernel: the darts of `G[C]` leaving a branch vertex. -/
abbrev KHalf := {h : (coreGraph G).Dart // (coreHE G).Kept ((coreHE G).vtx h)}

/-- The kernel `J` (`kernel def::core`): the suppression of the degree-two vertices of `G[C]`.
Its arcs are the darts of `G[C]` at branch vertices; the reverse of an arc is the reversed last
dart of its suppressed path. Pure cycles are not reached. This is the same construction as the
kernel of a pairing (`pairing lem::cycles`): `HEGraph.suppress` of a half-edge multigraph. -/
noncomputable def kernel : HEGraph (KVert G) (KHalf G) := (coreHE G).suppress

/-- The degree in the dart multigraph of `G[C]` is the core degree. -/
theorem coreHE_degree (v : V) : (coreHE G).degree v = coreDeg G v := ofGraph_degree _ v

/-- The kernel vertices are exactly the branch vertices. -/
theorem kept_iff_mem_branchSet (v : V) : (coreHE G).Kept v ↔ v ∈ branchSet G := by
  rw [Kept, coreHE_degree, mem_branchSet_iff]
  constructor
  · rintro ⟨h0, h2⟩
    have := two_le_coreDeg G (mem_core_of_coreDeg_ne_zero G h0)
    omega
  · intro h
    omega

/-- The degree of a kernel vertex in `J` is its degree in `G[C]`. -/
theorem kernel_degree (x : KVert G) : (kernel G).degree x = coreDeg G x.1 := by
  rw [kernel, suppress_degree, coreHE_degree]

/-- The kernel has minimum degree at least three. -/
theorem three_le_kernel_degree (x : KVert G) : 3 ≤ (kernel G).degree x := by
  rw [kernel_degree, ← mem_branchSet_iff]
  exact (kept_iff_mem_branchSet G x.1).mp x.2

/-- A kernel vertex lies in the core. -/
theorem kVert_mem_core (x : KVert G) : x.1 ∈ core G :=
  (mem_filter.mp ((kept_iff_mem_branchSet G x.1).mp x.2)).1

/-- The maximum degree `Δ` of the kernel (zero for an empty kernel). -/
noncomputable def kernelMaxDegree : ℕ := (kernel G).maxDegree

/-- A core degree is at most the degree in `G`. -/
theorem coreDeg_le_degree (v : V) : coreDeg G v ≤ G.degree v := by
  refine card_le_card fun w hw => ?_
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact hw.1

/-- `Δ` is at most the maximum degree of `G`. -/
theorem kernelMaxDegree_le : kernelMaxDegree G ≤ G.maxDegree :=
  maxDegree_le _ fun x => by
    rw [kernel_degree]
    exact (coreDeg_le_degree G x.1).trans (G.degree_le_maxDegree x.1)

/-- `Δ` is less than the size of the core (or zero). -/
theorem kernelMaxDegree_le_card_core : kernelMaxDegree G ≤ #(core G) - 1 :=
  maxDegree_le _ fun x => by
    have hx := kVert_mem_core G x
    rw [kernel_degree, coreDeg_eq_degIn G hx, degIn, ← card_erase_of_mem hx]
    refine card_le_card fun w hw => ?_
    rw [mem_inter, SimpleGraph.mem_neighborFinset] at hw
    exact mem_erase.mpr ⟨hw.1.ne.symm, hw.2⟩

/-- The kernel has at most as many vertices as the core. -/
theorem card_kVert_le : Fintype.card (KVert G) ≤ #(core G) := by
  rw [Fintype.card_subtype]
  exact card_le_card fun v hv => kVert_mem_core G ⟨v, (mem_filter.mp hv).2⟩

/-- The internal vertices of the suppressed path of the kernel arc `h`, read from its tail. -/
noncomputable def interior (h : KHalf G) : List V := (coreHE G).suppressInterior h.1

/-- The darts of the suppressed path of the kernel arc `h`, in order. -/
noncomputable def pathDarts (h : KHalf G) : List (coreGraph G).Dart :=
  (coreHE G).suppressArcs h.1

/-- The reverse arc reads the same suppressed path backwards. -/
theorem interior_opp (h : KHalf G) : interior G ((kernel G).opp h) = (interior G h).reverse :=
  (coreHE G).suppressInterior_suppressOpp h.2

/-! ### Congruence -/

/-- Equal graphs have suppressed dart multigraphs that are isomorphic by the identity on vertices
and darts, whatever the decidability instances. -/
theorem suppress_ofGraph_congr {H₁ H₂ : SimpleGraph V} [i₁ : DecidableRel H₁.Adj]
    [i₂ : DecidableRel H₂.Adj] (h : H₁ = H₂) :
    ∃ φ : (ofGraph H₁).suppress.Iso (ofGraph H₂).suppress,
      (∀ x, (φ.vmap x).1 = x.1) ∧ ∀ e, (φ.hmap e).1.toProd = e.1.toProd := by
  subst h
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  exact ⟨Iso.refl _, fun _ => rfl, fun _ => rfl⟩

/-- The kernel depends only on the core graph: if `G[C] = H` then `J` is isomorphic to the
suppression of the dart multigraph of `H`, by the identity on vertices and darts. -/
theorem kernel_congr {H : SimpleGraph V} [DecidableRel H.Adj] (h : coreGraph G = H) :
    ∃ φ : (kernel G).Iso (ofGraph H).suppress,
      (∀ x, (φ.vmap x).1 = x.1) ∧ ∀ e, (φ.hmap e).1.toProd = e.1.toProd :=
  suppress_ofGraph_congr h

end GraphLinear.Kernel
