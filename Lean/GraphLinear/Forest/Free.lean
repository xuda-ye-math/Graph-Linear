import GraphLinear.Canon.Action
import GraphLinear.Forest.Traversal
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Free trees and forests of free trees

The free-tree part of records lem::forest. A marked graph is a graph on `Fin N` with vertex
marks. The centre of a graph is the set of vertices of minimum eccentricity (Mathlib's
`SimpleGraph.center`); for a tree it is one vertex or two adjacent vertices, and it is what
simultaneous leaf peeling leaves. Rooting a tree at its centre makes the parent of every other
vertex its neighbour closer to the centre (`rootAt`); the free code is the code of an artificial
root with mark `0` whose children are the centres.

For a forest of free trees the centre is taken per component (`forestCentre`: minimum
eccentricity within the component); Mathlib's centre of a disconnected graph is every vertex.
The rooted forest of a marked forest of free trees roots every tree at its centres, the free
code of a tree is that of its centres (`treeCode`), and a canonical traversal lists the trees in
nondecreasing lexicographic order of their free codes, the centres of each tree in
nondecreasing order of their codes, and every centre by a canonical traversal of its subtree.
-/

namespace GraphLinear.Forest

open Finset

/-- A graph on `Fin N` with vertex marks. -/
@[ext] structure MGraph (N : ℕ) where
  /-- The graph. -/
  graph : Graph N
  /-- The marks. -/
  mark : Fin N → ℕ

instance {N : ℕ} : MulAction (Equiv.Perm (Fin N)) (MGraph N) where
  smul σ X := ⟨σ • X.graph, fun v => X.mark (σ⁻¹ v)⟩
  one_smul X := MGraph.ext (one_smul _ X.graph) rfl
  mul_smul σ τ X := MGraph.ext (mul_smul σ τ X.graph) rfl

@[simp] theorem MGraph.smul_graph {N : ℕ} (σ : Equiv.Perm (Fin N)) (X : MGraph N) :
    (σ • X).graph = σ • X.graph := rfl

@[simp] theorem MGraph.smul_mark {N : ℕ} (σ : Equiv.Perm (Fin N)) (X : MGraph N) (v : Fin N) :
    (σ • X).mark v = X.mark (σ⁻¹ v) := rfl

variable {N : ℕ}

/-! ### Free trees -/

/-- The centre: the vertices of minimum eccentricity (Mathlib's `SimpleGraph.center`). For a
disconnected graph every eccentricity is infinite and the centre is every vertex; use
`forestCentre` for forests. -/
noncomputable def centre (G : Graph N) : Finset (Fin N) := by
  classical exact univ.filter (· ∈ G.center)

theorem mem_centre {G : Graph N} {v : Fin N} : v ∈ centre G ↔ v ∈ G.center := by
  unfold centre
  simp

/-- One round of simultaneous leaf peeling inside `S`, stopping at one or two vertices. -/
def peel (G : Graph N) [DecidableRel G.Adj] (S : Finset (Fin N)) : Finset (Fin N) :=
  if #S ≤ 2 then S else S.filter (fun v => 2 ≤ #(S.filter (G.Adj v)))

/-- The result of peeling: what remains after `N` rounds. -/
def peelCentre (G : Graph N) [DecidableRel G.Adj] : Finset (Fin N) := (peel G)^[N] univ

/-- The distance from a vertex to the members of `C` in its component (`0` when its component
contains no member of `C`). -/
noncomputable def setDist (G : Graph N) (C : Finset (Fin N)) (v : Fin N) : ℕ :=
  sInf ((fun c => G.dist v c) '' {c | c ∈ C ∧ G.Reachable v c})

/-- The forest obtained by rooting a graph at the vertices of `C`: the parent of a vertex outside
`C` is a neighbour closer to `C` (for trees and for forests rooted at their centres it is unique,
see the characterization lemmas). Real marks are shifted by one: the mark `0` is reserved for the
artificial root at the head of `freeCode`, and no vertex of the forest carries it. In
consequence the codes of the subtrees of `rootAt` are codes for the marks `m + 1` and are not
comparable with codes of attached trees built from unshifted marks. -/
noncomputable def rootAt (G : Graph N) (m : Fin N → ℕ) (C : Finset (Fin N)) : RForest N := by
  classical
  exact ⟨fun v => if v ∈ C then none else
      if h : ∃ w, G.Adj v w ∧ setDist G C w < setDist G C v then some h.choose else none,
    fun v => m v + 1⟩

/-- The canonical code of a marked free tree: `node` of an artificial root with mark `0` whose
children are the centres. -/
noncomputable def freeCode (X : MGraph N) : List ℕ :=
  node 0 ((centre X.graph).val.map (rootAt X.graph X.mark (centre X.graph)).code)

/-- A canonical traversal of a free tree: canonical traversals of the centres in nondecreasing
code order (the artificial root removed). -/
def IsFreeCanonTrav (X : MGraph N) (τ : List (Fin N)) : Prop :=
  (rootAt X.graph X.mark (centre X.graph)).IsCanonForestTrav τ

/-- The admissible canonical labellings of a marked free tree. -/
def freeCanonRel (X : MGraph N) (π : Equiv.Perm (Fin N)) : Prop :=
  X.graph.IsTree ∧ ∃ τ, IsFreeCanonTrav X τ ∧ TravLabels τ π

/-! ### Forests of free trees -/

open Classical in
/-- The vertices of the component of `v`. -/
noncomputable def compVerts (G : Graph N) (v : Fin N) : Finset (Fin N) :=
  univ.filter (G.Reachable v)

/-- The eccentricity of `v` within its component. -/
noncomputable def localEcc (G : Graph N) (v : Fin N) : ℕ := (compVerts G v).sup (G.dist v)

open Classical in
/-- The per-component centre: the vertices of minimum eccentricity within their component. For a
forest these are the one or two centres of every tree. -/
noncomputable def forestCentre (G : Graph N) : Finset (Fin N) :=
  univ.filter fun v => ∀ w, G.Reachable v w → localEcc G v ≤ localEcc G w

/-- The rooted forest of a marked forest of free trees: every tree rooted at its centres. -/
noncomputable def rootedForest (X : MGraph N) : RForest N :=
  rootAt X.graph X.mark (forestCentre X.graph)

open Classical in
/-- The centres of the tree of `v`. -/
noncomputable def centresOf (G : Graph N) (v : Fin N) : Finset (Fin N) :=
  (forestCentre G).filter (G.Reachable v)

/-- The free code of the tree of `v`: `node` of an artificial root with mark `0` whose children are
the centres of the tree. For a tree it is `freeCode`. -/
noncomputable def treeCode (X : MGraph N) (v : Fin N) : List ℕ :=
  node 0 ((centresOf X.graph v).val.map (rootedForest X).code)

open Classical in
/-- The lead centre of every tree: its least centre in the order of `Fin N`. -/
noncomputable def leadCentres (G : Graph N) : Finset (Fin N) :=
  (forestCentre G).filter fun c => ∀ c' ∈ forestCentre G, G.Reachable c c' → c ≤ c'

/-- The multiset of the free codes of the trees. -/
noncomputable def treeCodes (X : MGraph N) : Multiset (List ℕ) :=
  (leadCentres X.graph).val.map (treeCode X)

/-- A canonical traversal of a marked forest of free trees: `cs` lists, for every tree, its
centres (`cs` covers the per-component centre once, and each block is the set of centres of one
tree); the trees come in nondecreasing order of their free codes; within a tree the centres come
in nondecreasing order of their codes, each followed by a canonical traversal of its subtree. -/
def IsFreeForestTrav (X : MGraph N) (τ : List (Fin N)) : Prop :=
  ∃ (cs : List (List (Fin N))) (ts : List (List (Fin N))),
    cs.flatten.Nodup ∧ (∀ c, c ∈ cs.flatten ↔ c ∈ forestCentre X.graph) ∧
    (∀ t ∈ cs, t ≠ [] ∧ ∀ a ∈ t, ∀ b, b ∈ t ↔ b ∈ forestCentre X.graph ∧ X.graph.Reachable a b) ∧
    (cs.map fun t => node 0 (t.map (rootedForest X).code : Multiset (List ℕ))).Pairwise (· ≤ ·) ∧
    List.Forall₂ (rootedForest X).IsCanonTravOf cs ts ∧ τ = ts.flatten

/-- The admissible canonical labellings of a marked forest of free trees. -/
def freeForestCanonRel (X : MGraph N) (π : Equiv.Perm (Fin N)) : Prop :=
  X.graph.IsAcyclic ∧ ∃ τ, IsFreeForestTrav X τ ∧ TravLabels τ π

/-! ### Relabelling -/

theorem eccent_smul (σ : Equiv.Perm (Fin N)) (G : Graph N) (v : Fin N) :
    (σ • G).eccent (σ v) = G.eccent v := by
  simp only [SimpleGraph.eccent_def]
  rw [← Equiv.iSup_comp (g := fun w => (σ • G).edist (σ v) w) σ]
  congr 1
  funext w
  exact (smulIso σ G).edist_eq v w

theorem radius_smul (σ : Equiv.Perm (Fin N)) (G : Graph N) : (σ • G).radius = G.radius := by
  unfold SimpleGraph.radius
  rw [← Equiv.iInf_comp (g := fun w => (σ • G).eccent w) σ]
  congr 1
  funext w
  exact eccent_smul σ G w

theorem centre_smul (σ : Equiv.Perm (Fin N)) (G : Graph N) :
    centre (σ • G) = (centre G).map σ.toEmbedding := by
  ext v
  have e : σ (σ⁻¹ v) = v := by simp
  simp only [mem_centre, mem_map, Equiv.toEmbedding_apply, SimpleGraph.mem_center_iff]
  constructor
  · intro h
    refine ⟨σ⁻¹ v, ?_, e⟩
    rw [← eccent_smul σ, e, h, radius_smul]
  · rintro ⟨w, hw, rfl⟩
    rw [eccent_smul, radius_smul, hw]

theorem reachable_smul (σ : Equiv.Perm (Fin N)) (G : Graph N) (v w : Fin N) :
    (σ • G).Reachable (σ v) (σ w) ↔ G.Reachable v w :=
  (smulIso σ G).reachable_iff

theorem dist_smul (σ : Equiv.Perm (Fin N)) (G : Graph N) (v w : Fin N) :
    (σ • G).dist (σ v) (σ w) = G.dist v w :=
  (smulIso σ G).dist_eq v w

theorem compVerts_smul (σ : Equiv.Perm (Fin N)) (G : Graph N) (v : Fin N) :
    compVerts (σ • G) (σ v) = (compVerts G v).map σ.toEmbedding := by
  ext w
  simp only [compVerts, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro h
    refine ⟨σ⁻¹ w, ?_, by simp⟩
    rw [← reachable_smul σ]
    simpa using h
  · rintro ⟨x, hx, rfl⟩
    exact (reachable_smul σ G v x).2 hx

theorem localEcc_smul (σ : Equiv.Perm (Fin N)) (G : Graph N) (v : Fin N) :
    localEcc (σ • G) (σ v) = localEcc G v := by
  rw [localEcc, localEcc, compVerts_smul, sup_map]
  congr 1
  funext w
  exact dist_smul σ G v w

theorem forestCentre_smul (σ : Equiv.Perm (Fin N)) (G : Graph N) :
    forestCentre (σ • G) = (forestCentre G).map σ.toEmbedding := by
  have key : ∀ v, σ v ∈ forestCentre (σ • G) ↔ v ∈ forestCentre G := fun v => by
    simp only [forestCentre, mem_filter, mem_univ, true_and]
    constructor
    · intro h w hw
      rw [← localEcc_smul σ G v, ← localEcc_smul σ G w]
      exact h _ ((reachable_smul σ G v w).2 hw)
    · intro h w' hw'
      have e : σ (σ⁻¹ w') = w' := by simp
      rw [← e] at hw' ⊢
      rw [localEcc_smul, localEcc_smul]
      exact h _ ((reachable_smul σ G _ _).1 hw')
  ext v
  rw [mem_map_equiv]
  show v ∈ forestCentre (σ • G) ↔ σ⁻¹ v ∈ forestCentre G
  rw [← key (σ⁻¹ v)]
  simp

end GraphLinear.Forest
