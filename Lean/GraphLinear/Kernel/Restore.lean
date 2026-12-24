import GraphLinear.Forest.FreeForestTrav
import GraphLinear.Forest.Relocate
import GraphLinear.Kernel.Words
import GraphLinear.Necklace.Necklaces

/-!
# The restoration of the kernel procedure

`kernel prop::completion` step 4: from an enumeration `B` of the kernel vertices (the branch
list), the vertices are listed as the branch vertices, the trees attached to them (canonical
traversals of the decoration forest), the suppressed paths in the order of an admissible path
list (one arc per kernel edge, read from the endpoint listed first or, for a loop, towards its
smaller word, sorted by endpoints and words), every internal vertex followed by its trees, the
pure cycles with their trees (records lem::necklaces on a local instance) and the free trees
(records lem::forest on a local instance). Admissible path lists, the block of the free trees and,
given the block of the pure cycles, restorations exist.

The open steps are collected in two structures: `PieceSteps` (the edge partition shared by the
two matchings, and the keys of admissible path lists) and `RestoreSteps` (the block of the pure
cycles, the partition of the vertices and the matching of restorations).
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The local instance of a part of the vertices enumerated by `ι`: the induced graph, all marks
`0`. -/
def localMGraph {k : ℕ} (ι : Fin k → Fin n) : Forest.MGraph k := ⟨G.comap ι, fun _ => 0⟩

omit [DecidableRel G.Adj] in
/-- The local instance is the restriction of the marked graph with marks `0`. -/
theorem localMGraph_eq_restrict {k : ℕ} (ι : Fin k → Fin n) :
    localMGraph G ι = (⟨G, fun _ => 0⟩ : Forest.MGraph n).restrict ι := rfl

/-- A block of the output for a part `S` of the vertices and a labelling relation `rel` of marked
graphs (records lem::necklaces, lem::forest): for an enumeration `ι` of `S` and an admissible
labelling `lab` of the local instance along `ι`, the vertex with local label `i` comes
`i`-th. -/
def IsPartBlock (rel : ∀ k : ℕ, Forest.MGraph k → Equiv.Perm (Fin k) → Prop) (S : Finset (Fin n))
    (L : List (Fin n)) : Prop :=
  ∃ (k : ℕ) (ι : Fin k → Fin n) (lab : Equiv.Perm (Fin k)), Function.Injective ι ∧
    (∀ v, v ∈ S ↔ ∃ a, ι a = v) ∧ rel k (localMGraph G ι) lab ∧ L = List.ofFn fun i => ι (lab⁻¹ i)

/-- The key of a path in the restoration: the positions of its tail and of its head in the branch
list, then its word in the order of records lem::lists. -/
noncomputable def pathKey (B : List (KVert G)) (h : KHalf G) : ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ List ℕ)) :=
  toLex (B.idxOf ((kernel G).vtx h), toLex (B.idxOf ((kernel G).head h), wordKey G h))

/-- An admissible list of the suppressed paths for the branch list `B` (`kernel prop::completion`
step 4): one arc for every kernel edge; a path between distinct branch vertices read from the
endpoint listed first in `B`; a loop read in the direction of its smaller word (either direction
for a palindrome); sorted by `pathKey` (ties exchange paths with the same endpoints and the same
word). -/
def IsPathList (B : List (KVert G)) (P : List (KHalf G)) : Prop :=
  P.Nodup ∧ (∀ h, h ∈ P ↔ (kernel G).opp h ∉ P) ∧
    (∀ h ∈ P, ((kernel G).vtx h ≠ (kernel G).head h →
        B.idxOf ((kernel G).vtx h) < B.idxOf ((kernel G).head h)) ∧
      ((kernel G).vtx h = (kernel G).head h → wordKey G h ≤ wordKey G ((kernel G).opp h))) ∧
    (P.map (pathKey G B)).Pairwise (· ≤ ·)

/-- The restoration from a branch list `B` (`kernel prop::completion` step 4). The vertices are
listed as
1. the branch vertices in the order of `B`;
2. after all branch vertices, for every branch vertex in this order, the trees attached to it, by
   a canonical traversal of its rooted tree in the decoration forest (the root removed);
3. the suppressed paths in the order of an admissible path list, every internal vertex followed
   by the trees attached to it (a canonical traversal of its rooted tree);
4. the pure cycles with their trees, by an admissible labelling of the necklaces (records
   lem::necklaces) of the local instance of `cycPart`;
5. the free trees, by an admissible labelling of the forest of free trees (records lem::forest)
   of the local instance of `freePart`. -/
def IsRestoration (B : List (KVert G)) (τ : List (Fin n)) : Prop :=
  ∃ (tr : Fin n → List (Fin n)) (P : List (KHalf G)) (Lc Lf : List (Fin n)),
    (∀ v ∈ core G, (decoForest G).IsCanonTrav v (tr v)) ∧ IsPathList G B P ∧
    IsPartBlock G (fun _ => Necklace.Necklaces.canonRel) (cycPart G) Lc ∧
    IsPartBlock G (fun _ => Forest.freeForestCanonRel) (freePart G) Lf ∧
    τ = B.map Subtype.val ++ (B.map fun b => (tr b.1).tail).flatten ++
      (P.map fun h => ((interior G h).map tr).flatten).flatten ++ Lc ++ Lf

/-- Admissible path lists exist for every enumeration of the kernel vertices. -/
theorem exists_isPathList {B : List (KVert G)} (hB : B.Nodup ∧ ∀ x, x ∈ B) :
    ∃ P, IsPathList G B P := by
  classical
  have hidx : ∀ a b : KVert G, B.idxOf a = B.idxOf b → a = b := fun a b hab => by
    have ha := List.getElem?_idxOf (hB.2 a)
    have hb := List.getElem?_idxOf (hB.2 b)
    rw [hab] at ha
    exact Option.some_injective _ (ha.symm.trans hb)
  let sel : KHalf G → Prop := fun h =>
    ((kernel G).vtx h ≠ (kernel G).head h ∧
        B.idxOf ((kernel G).vtx h) < B.idxOf ((kernel G).head h)) ∨
      ((kernel G).vtx h = (kernel G).head h ∧ (wordKey G h < wordKey G ((kernel G).opp h) ∨
        (wordKey G h = wordKey G ((kernel G).opp h) ∧ IsStored G h)))
  have hvo : ∀ h, (kernel G).vtx ((kernel G).opp h) = (kernel G).head h := fun h => rfl
  have hho : ∀ h, (kernel G).head ((kernel G).opp h) = (kernel G).vtx h := fun h =>
    head_opp _ h
  have hsel : ∀ h, sel h ↔ ¬ sel ((kernel G).opp h) := by
    intro h
    simp only [sel, hvo, hho, (kernel G).opp_opp]
    by_cases hl : (kernel G).vtx h = (kernel G).head h
    · have hst := isStored_opp_iff G hl
      simp only [hl, ne_eq, not_true_eq_false, false_and, false_or, true_and]
      rcases lt_trichotomy (wordKey G h) (wordKey G ((kernel G).opp h)) with hlt | heq | hgt
      · simp [hlt, hlt.ne', not_lt.2 hlt.le]
      · simp [heq, hst]
      · simp [hgt, hgt.ne', not_lt.2 hgt.le]
    · have hne : B.idxOf ((kernel G).vtx h) ≠ B.idxOf ((kernel G).head h) := fun he =>
        hl (hidx _ _ he)
      have hl' : (kernel G).head h ≠ (kernel G).vtx h := Ne.symm hl
      simp only [hl, hl', ne_eq, not_false_eq_true, true_and, false_and, or_false]
      omega
  let le : KHalf G → KHalf G → Bool := fun a b => decide (pathKey G B a ≤ pathKey G B b)
  let P := (univ.filter sel).toList.mergeSort le
  have hperm : P.Perm (univ.filter sel).toList := List.mergeSort_perm _ _
  have hmemP : ∀ h, h ∈ P ↔ sel h := fun h => by
    rw [hperm.mem_iff, mem_toList, mem_filter]
    simp
  refine ⟨P, hperm.nodup_iff.2 (univ.filter sel).nodup_toList, fun h => ?_, fun h hh => ?_, ?_⟩
  · rw [hmemP, hmemP]
    exact hsel h
  · rw [hmemP] at hh
    constructor
    · intro hne
      rcases hh with hh | hh
      · exact hh.2
      · exact absurd hh.1 hne
    · intro hl
      rcases hh with hh | hh
      · exact absurd hl hh.1
      · rcases hh.2 with h1 | h1
        · exact h1.le
        · exact h1.1.le
  · rw [List.pairwise_map]
    have hs := List.pairwise_mergeSort (le := le)
      (fun a b c hab hbc => by simp only [le, decide_eq_true_eq] at *; exact le_trans hab hbc)
      (fun a b => by simpa [le] using le_total (pathKey G B a) (pathKey G B b))
      (univ.filter sel).toList
    exact hs.imp fun hab => by simpa [le] using hab

/-- The block of the free trees exists: the local instance of `freePart` is acyclic, since the
free vertices lie outside the core and the graph outside the core is a forest (records
`Forest.exists_freeForestCanonRel`). -/
theorem exists_isPartBlock_freePart :
    ∃ L, IsPartBlock G (fun _ => Forest.freeForestCanonRel) (freePart G) L := by
  let eF := (freePart G).equivFin
  let ι : Fin #(freePart G) → Fin n := fun a => (eF.symm a).1
  have hι : Function.Injective ι := fun a b h => eF.symm.injective (Subtype.ext h)
  have hnc : ∀ a, ι a ∉ core G := fun a => ((mem_freePart G).1 (eF.symm a).2).1
  let f : G.comap ι →g extGraph G := ⟨ι, fun {a b} h => ⟨h, hnc a, hnc b⟩⟩
  have hacyc : (localMGraph G ι).graph.IsAcyclic :=
    SimpleGraph.IsAcyclic.comap f hι (extGraph_isAcyclic G)
  obtain ⟨lab, hlab⟩ := Forest.exists_freeForestCanonRel hacyc
  refine ⟨_, _, ι, lab, hι, fun v => ⟨fun hv => ⟨eF ⟨v, hv⟩, by simp [ι]⟩, ?_⟩, hlab, rfl⟩
  rintro ⟨a, rfl⟩
  exact (eF.symm a).2

/-- The steps shared by the matching of restorations and by the extension argument. -/
structure PieceSteps : Prop where
  /-- The edge partition (`kernel lem::decomposition`): every edge is an edge of the suppressed
  path of a unique kernel edge, a parent edge of the decoration forest, or an edge inside the pure
  cycles with their trees or inside the free trees. Hence a bijection of the vertices that maps the
  branch vertices by `β`, the suppressed path of every kernel arc `h` onto that of `α h` position
  by position, the parent pointers of the decoration forest outside the pure cycles and the free
  trees onto those of `G'`, and that is an isomorphism on the pure cycles and the free trees, is
  an isomorphism. -/
  adj_iff_of_pieces : ∀ {n : ℕ} {G G' : Graph n} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (f : Fin n ≃ Fin n) (β : KVert G ≃ KVert G'), (∀ x, (β x).1 = f x.1) →
    ∀ α : KHalf G ≃ KHalf G', (∀ h, (kernel G').vtx (α h) = β ((kernel G).vtx h)) →
    (∀ h, α ((kernel G).opp h) = (kernel G').opp (α h)) →
    (∀ h, interior G' (α h) = (interior G h).map f) →
    (∀ v, v ∉ cycPart G → v ∉ freePart G →
      (decoForest G').parent (f v) = ((decoForest G).parent v).map f) →
    (∀ v, f v ∈ cycPart G' ↔ v ∈ cycPart G) → (∀ v, f v ∈ freePart G' ↔ v ∈ freePart G) →
    (∀ a b, a ∈ cycPart G ∨ a ∈ freePart G → (G'.Adj (f a) (f b) ↔ G.Adj a b)) →
    ∀ a b, G'.Adj (f a) (f b) ↔ G.Adj a b
  /-- Along an isomorphism that matches the branch lists, two admissible path lists have the same
  sequence of keys: the keys of the oriented kernel edges form the same multiset (for a loop the
  key does not depend on the arc chosen), and both lists are sorted. -/
  pathList_map_pathKey : ∀ {n : ℕ} {G G' : Graph n} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (φ : G ≃g G') {B : List (KVert G)} {B' : List (KVert G')}, (B.Nodup ∧ ∀ x, x ∈ B) →
    B'.map Subtype.val = B.map (fun x => φ x.1) →
    ∀ {P : List (KHalf G)} {P' : List (KHalf G')}, IsPathList G B P → IsPathList G' B' P' →
      P'.map (pathKey G' B') = P.map (pathKey G B)

/-- The open steps of the restoration (`kernel prop::completion` step 4,
`kernel lem::decomposition`). -/
structure RestoreSteps : Prop where
  /-- The block of the pure cycles exists: the local instance of `cycPart` is a well-formed
  collection of necklaces (cycles read along the pure cycles, forest = attached trees, marks `0`;
  `Necklace.PresentationSteps`), and records `Necklaces.exists_canonRel` applies. -/
  exists_isPartBlock_cycPart : ∀ {n : ℕ} (G : Graph n) [DecidableRel G.Adj],
    ∃ L, IsPartBlock G (fun _ => Necklace.Necklaces.canonRel) (cycPart G) L
  /-- The partition (`kernel lem::decomposition`): a restoration from an enumeration of the kernel
  vertices lists every vertex exactly once. -/
  nodup_mem : ∀ {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {B : List (KVert G)},
    (B.Nodup ∧ ∀ x, x ∈ B) → ∀ {τ : List (Fin n)}, IsRestoration G B τ → τ.Nodup ∧ ∀ v, v ∈ τ
  /-- The restoration is determined up to isomorphism by the branch list (`kernel
  prop::completion` step 4: "any tie exchanges pieces having identical records and identical
  outside attachments"; "reversing a tied loop leaves its ordered tree ranks unchanged"). If an
  isomorphism `φ` carries the branch list `B` to `B'`, every restoration from `B` is carried to
  every restoration from `B'` by some isomorphism. -/
  restore_match : ∀ {n : ℕ} {G G' : Graph n} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (φ : G ≃g G') {B : List (KVert G)} {B' : List (KVert G')}, (B.Nodup ∧ ∀ x, x ∈ B) →
    B'.map Subtype.val = B.map (fun x => φ x.1) →
    ∀ {τ τ' : List (Fin n)}, IsRestoration G B τ → IsRestoration G' B' τ' →
      ∃ ψ : G ≃g G', τ' = τ.map ψ

/-- A restoration exists for every enumeration of the kernel vertices. -/
theorem exists_isRestoration (hR : RestoreSteps) {B : List (KVert G)}
    (hB : B.Nodup ∧ ∀ x, x ∈ B) : ∃ τ, IsRestoration G B τ := by
  choose tr htr using exists_isCanonTrav_decoForest G
  obtain ⟨P, hP⟩ := exists_isPathList G hB
  obtain ⟨Lc, hLc⟩ := hR.exists_isPartBlock_cycPart G
  obtain ⟨Lf, hLf⟩ := exists_isPartBlock_freePart G
  exact ⟨_, tr, P, Lc, Lf, fun v _ => htr v, hP, hLc, hLf, rfl⟩

end GraphLinear.Kernel
