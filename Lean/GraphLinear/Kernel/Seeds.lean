import GraphLinear.Kernel.Basic
import GraphLinear.HEGraph.Seeds

/-!
# Candidates, seeds and acceptance of the kernel procedure

The leaf count `d₁(v)` of a vertex is its number of neighbours of degree one. The candidates,
the first test, the retained candidates, the seeds, the messages, the colours `χ`, the set `Q` and
acceptance for a naming of the seeds (`kernel def::seeds`, `kernel def::messages`,
`kernel def::trial`) are the objects of the half-edge multigraph layer for the kernel `J`, the leaf
counts and `n = |V|`. Acceptance depends only on the core graph, the leaf counts of the branch
vertices and `n`, and not on the decidability instance of the adjacency relation.
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The leaf count `d₁(v)`: the number of neighbours of `v` of degree one in `G`. -/
def leafCount (v : V) : ℕ := #((G.neighborFinset v).filter fun w => G.degree w = 1)

/-- The leaf counts of the kernel vertices. -/
def kLeafCount (x : KVert G) : ℕ := leafCount G x.1

/-- The mark of a kernel vertex: whether it has a neighbour of degree one in `G`. -/
def mark (x : KVert G) : Bool := markOf (kLeafCount G) x

/-- The candidates: kernel vertices with at least `s = ℓ⁵` neighbours of degree one. -/
def candidates (ℓ : ℕ) : Finset (KVert G) := candidatesOf (kLeafCount G) ℓ

/-- The number `N*` of candidates. -/
def numCandidates (ℓ : ℕ) : ℕ := #(candidates G ℓ)

/-- The first test: `N* (1 + Δ)^(3r + 2) ≤ n`. -/
def FirstTest (ℓ : ℕ) : Prop := (kernel G).FirstTestOf (kLeafCount G) (Fintype.card V) ℓ

/-- The retained candidates: those whose radius-`3r` ball in `J` is a tree ball. -/
noncomputable def retained (ℓ : ℕ) : Finset (KVert G) := (kernel G).retainedOf (kLeafCount G) ℓ

/-- The seeds: retained candidates whose marked rooted radius-`r` ball is isomorphic to that of no
other retained candidate. -/
noncomputable def seeds (ℓ : ℕ) : Finset (KVert G) := (kernel G).seedsOf (kLeafCount G) ℓ

/-- The message of a kernel arc for a naming `nm` of the seeds. -/
noncomputable def msgWith (ℓ : ℕ) (nm : KVert G → ℕ) (h : KHalf G) : Msg :=
  (kernel G).msgWalk (seeds G ℓ) nm (messageRadius ℓ) h

/-- The colour `χ` of a kernel vertex for a naming `nm` of the seeds. -/
noncomputable def chiWith (ℓ : ℕ) (nm : KVert G → ℕ) (x : KVert G) : Colour :=
  (kernel G).colour (seeds G ℓ) nm (messageRadius ℓ) x

/-- The set `Q` of kernel vertices with a nonsingleton colour class, for a naming `nm`. -/
noncomputable def ambiguousWith (ℓ : ℕ) (nm : KVert G → ℕ) : Finset (KVert G) :=
  (kernel G).ambiguous (seeds G ℓ) nm (messageRadius ℓ)

/-- Acceptance of the kernel procedure for an arbitrary naming of the seeds: the first test and
the second test `|Q| ≤ U*`. The probability estimates (`seeds thm::sparse`) hold for every naming
that is injective on the seeds. -/
def KernelAcceptsWith (ℓ : ℕ) (nm : KVert G → ℕ) : Prop :=
  (kernel G).AcceptsWithOf (kLeafCount G) (Fintype.card V) ℓ nm

/-- The first test in the form `N* (1 + Δ)^(3r + 2) ≤ n`. -/
theorem firstTest_iff (ℓ : ℕ) :
    FirstTest G ℓ ↔
      numCandidates G ℓ * (1 + kernelMaxDegree G) ^ (3 * seedRadius ℓ + 2) ≤ Fintype.card V :=
  Iff.rfl

/-- Acceptance is the first test together with the second test `|Q| ≤ U*`. -/
theorem kernelAcceptsWith_iff (ℓ : ℕ) (nm : KVert G → ℕ) :
    KernelAcceptsWith G ℓ nm ↔ FirstTest G ℓ ∧ #(ambiguousWith G ℓ nm) ≤ ambiguityCap ℓ :=
  Iff.rfl

@[simp] theorem mem_candidates {ℓ : ℕ} {x : KVert G} :
    x ∈ candidates G ℓ ↔ leafThreshold ℓ ≤ leafCount G x.1 :=
  mem_candidatesOf _ _

/-- Without candidates the first test passes. -/
theorem firstTest_of_candidates_eq_empty (ℓ : ℕ) (h : candidates G ℓ = ∅) : FirstTest G ℓ :=
  firstTestOf_of_candidatesOf_eq_empty _ _ _ _ h

theorem retained_subset_candidates (ℓ : ℕ) : retained G ℓ ⊆ candidates G ℓ :=
  retainedOf_subset _ _ _

theorem seeds_subset_retained (ℓ : ℕ) : seeds G ℓ ⊆ retained G ℓ := seedsOf_subset _ _ _

/-- When the retained candidates have pairwise non-isomorphic marked balls, all of them are
seeds (`seeds lem::distinct`). -/
theorem seeds_eq_retained_of_distinct (ℓ : ℕ)
    (h : ∀ x ∈ retained G ℓ, ∀ y ∈ retained G ℓ, x ≠ y →
      ¬ (kernel G).MarkedBallIso (mark G) x y (seedRadius ℓ)) :
    seeds G ℓ = retained G ℓ :=
  seedsOf_eq_retainedOf _ _ _ h

/-- Seeds are coloured by their names and lie outside `Q` when the naming is injective on the
seeds. -/
theorem seeds_disjoint_ambiguousWith (ℓ : ℕ) {nm : KVert G → ℕ}
    (hnm : Set.InjOn nm (seeds G ℓ)) : Disjoint (seeds G ℓ) (ambiguousWith G ℓ nm) :=
  disjoint_ambiguous _ _ _ _ hnm

/-! ### Congruence -/

/-- Acceptance on the suppressed dart multigraph of a graph depends only on the graph and on the
leaf counts of the kept vertices, whatever the decidability instances. -/
theorem acceptsWithOf_suppress_congr {H₁ H₂ : SimpleGraph V} [i₁ : DecidableRel H₁.Adj]
    [i₂ : DecidableRel H₂.Adj] (h : H₁ = H₂) {d₁ d₂ : V → ℕ}
    (hd : ∀ v, (ofGraph H₁).Kept v → d₁ v = d₂ v) (n ℓ : ℕ) (nm : V → ℕ) :
    (ofGraph H₁).suppress.AcceptsWithOf (fun x => d₁ x.1) n ℓ (fun x => nm x.1) ↔
      (ofGraph H₂).suppress.AcceptsWithOf (fun x => d₂ x.1) n ℓ (fun x => nm x.1) := by
  subst h
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  have : (fun x : {v // (ofGraph H₁).Kept v} => d₁ x.1) = fun x => d₂ x.1 :=
    funext fun x => hd x.1 x.2
  rw [this]

/-- Acceptance depends only on the core graph and on the leaf counts of the branch vertices
(`seeds def::exposure`): graphs on the same vertices with equal core graphs and equal leaf counts
at the branch vertices are accepted together, for every naming. -/
theorem kernelAcceptsWith_congr {G' : SimpleGraph V} [DecidableRel G'.Adj]
    (h : coreGraph G = coreGraph G') (hl : ∀ v ∈ branchSet G, leafCount G v = leafCount G' v)
    (ℓ : ℕ) (nm : V → ℕ) :
    KernelAcceptsWith G ℓ (fun x => nm x.1) ↔ KernelAcceptsWith G' ℓ (fun x => nm x.1) :=
  acceptsWithOf_suppress_congr h (fun v hv => hl v ((kept_iff_mem_branchSet G v).mp hv))
    (Fintype.card V) ℓ nm

omit [DecidableRel G.Adj] in
/-- Acceptance does not depend on the decidability instance of the adjacency relation. -/
theorem kernelAcceptsWith_inst (i₁ i₂ : DecidableRel G.Adj) (ℓ : ℕ) (nm : V → ℕ) :
    @KernelAcceptsWith V _ _ G i₁ ℓ (fun x => nm x.1) ↔
      @KernelAcceptsWith V _ _ G i₂ ℓ (fun x => nm x.1) := by
  obtain rfl := Subsingleton.elim i₁ i₂
  rfl

end GraphLinear.Kernel
