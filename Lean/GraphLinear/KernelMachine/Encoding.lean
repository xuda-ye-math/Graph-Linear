import GraphLinear.Kernel.Output
import GraphLinear.Routines.LocalSpec
import GraphLinear.Structured.StageTests

/-!
# The kernel procedure on the machine: encodings

The encodings under which the arrays of the kernel branch hold the values of the kernel
specification. Vertices are the numbers below `n`; a kernel vertex is the number of its branch
vertex; the kernel arcs (`KHalf G`, the darts of the core graph at branch vertices) are numbered
in the order of the incidence lists: by tail, then by the position of the first vertex of the
path in the row of the tail.

* `ktab`, `kflags`, `klist`: functions, sets and sorted lists of kernel vertices as tables;
* `arcs G R`, `atab`, `arcIdx`, `koff`, `ints`: the kernel arcs in the order of the rows `R`,
  functions on arcs as tables, the offsets of the kernel incidence lists, the internal vertices
  of the suppressed paths;
* `kind`, `dpar`: the kinds of the vertices and the parents of the decoration forest;
* `namedList`, `qEnum`, `qInst`, `pcMat`, `lcOf`, `qOrder`, `branchList`: the named vertices in
  colour order, the small relation on the ambiguous vertices and its order under a local
  canonization function;
* `trav`, `trs`, `pathChosen`, `pathList`: the traversals and the path list fixed by stable
  sorts.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Decomp HEGraph Kernel

section Encodings

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The number of a kernel vertex. -/
def vnum (x : KVert G) : ℕ := x.1.val

/-- A function on the kernel vertices as a table over all vertices (`0` off the kernel). -/
noncomputable def ktab (f : KVert G → ℕ) : List ℕ := List.ofFn fun v => (onKernel G f v).getD 0

/-- The flags of a set of kernel vertices, as a table over all vertices. -/
noncomputable def kflags (S : Finset (KVert G)) : List ℕ := ktab G fun x => bit (x ∈ S)

/-- The numbers of the members of a set of kernel vertices, in increasing order. -/
noncomputable def klist (S : Finset (KVert G)) : List ℕ := (S.sort (· ≤ ·)).map (vnum G)

open Classical in
/-- The kernel arc with tail `v` whose path starts with the edge `v w`, if there is one. -/
noncomputable def arc? (v w : ℕ) : Option (KHalf G) :=
  if h : ∃ (hv : v < n) (hw : w < n),
      (coreGraph G).Adj ⟨v, hv⟩ ⟨w, hw⟩ ∧ (coreHE G).Kept ⟨v, hv⟩ then
    some ⟨⟨(⟨v, h.fst⟩, ⟨w, h.snd.fst⟩), h.snd.snd.1⟩, h.snd.snd.2⟩
  else none

/-- The kernel arcs in the order of the rows `R`. -/
noncomputable def arcs (R : ℕ → List ℕ) : List (KHalf G) :=
  (List.range n).flatMap fun v => (R v).filterMap (arc? G v)

/-- A function on the kernel arcs as a table in the order of the arcs. -/
noncomputable def atab (R : ℕ → List ℕ) (f : KHalf G → ℕ) : List ℕ := (arcs G R).map f

open Classical in
/-- The index of a kernel arc. -/
noncomputable def arcIdx (R : ℕ → List ℕ) (h : KHalf G) : ℕ := (arcs G R).idxOf h

/-- The number of kernel arcs with tail below `v`: the offsets of the kernel incidence lists. -/
noncomputable def koff (R : ℕ → List ℕ) (v : ℕ) : ℕ :=
  ((List.range v).flatMap fun u => (R u).filterMap (arc? G u)).length

/-- The internal vertices of the suppressed paths, in the order of the arcs. -/
noncomputable def ints (R : ℕ → List ℕ) : List (List ℕ) :=
  (arcs G R).map fun h => (interior G h).map Fin.val

open Classical in
/-- The kind of a vertex: `2` branch, `3` internal vertex of a suppressed path, `4` vertex of a
pure cycle, `1` vertex of a free tree, `0` vertex of a tree attached to the core. -/
noncomputable def kind (v : Fin n) : ℕ :=
  if v ∈ branchSet G then 2 else if IsPathVertex G v then 3 else if IsCycleVertex G v then 4
  else if IsFreeVertex G v then 1 else 0

/-- The parent in the decoration forest as a number: `u + 1` for the parent `u`, `0` at the
roots (the core vertices and all vertices of free trees). -/
noncomputable def dpar (v : Fin n) : ℕ := ((decoForest G).parent v).elim 0 fun u => u.val + 1

/-- The named vertices in increasing order of their colours. -/
noncomputable def namedList (ℓ : ℕ) : List (KVert G) := (exists_isNamedList G ℓ).choose

theorem isNamedList_namedList (ℓ : ℕ) : IsNamedList G ℓ (namedList G ℓ) :=
  (exists_isNamedList G ℓ).choose_spec

/-- The enumeration of the ambiguous vertices in increasing order of their numbers. -/
noncomputable def qEnum (ℓ : ℕ) : Fin (numAmbiguous G ℓ) → KVert G :=
  fun i => (ambiguousSet G ℓ).orderEmbOfFin rfl i

/-- The small relation on the ambiguous vertices, in this enumeration. -/
noncomputable def qInst (ℓ : ℕ) : Coloured (numAmbiguous G ℓ) := qStruct G ℓ (qEnum G ℓ)

/-- The pair colours of a coloured structure, row by row: the colour of the pair `(x, y)` at
the index `x * u + y`. -/
def pcMat {u : ℕ} (X : Coloured u) : List ℕ := tab (u * u) (Routines.pcTab X)

/-- A local canonization function as a relation. -/
def lcOf (loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k)) :
    ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop :=
  fun k X ρ => ρ = loc k X

variable (loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k))

/-- The ambiguous vertices in the order of the local canonization. -/
noncomputable def qOrder (ℓ : ℕ) : List (KVert G) :=
  List.ofFn fun i => qEnum G ℓ ((loc _ (qInst G ℓ))⁻¹ i)

/-- The branch list: the named vertices, then the ambiguous vertices. -/
noncomputable def branchList (ℓ : ℕ) : List (KVert G) := namedList G ℓ ++ qOrder G loc ℓ

/-- The traversal of the subtree at `v` of a rooted forest that visits the children in
nondecreasing order of their level ranks, equal ranks in increasing order of their numbers
(the order of a stable sort of the children lists). -/
def trav (F : Forest.RForest n) : ℕ → Fin n → List (Fin n)
  | 0, v => [v]
  | k + 1, v => v :: (((F.children v).sort (· ≤ ·)).mergeSort
      fun c d => decide (F.levelRank c ≤ F.levelRank d)).flatMap (trav F k)

/-- The traversals of the decorated trees at the core vertices (empty lists elsewhere). -/
noncomputable def trs : List (List ℕ) :=
  List.ofFn fun v => if v ∈ core G then (trav (decoForest G) n v).map Fin.val else []

open Classical in
/-- The arc that represents its kernel edge in the path list: for a nonloop the arc from the
earlier endpoint in the branch list `B`; for a loop the arc with the smaller word, and for
equal words the stored one. -/
noncomputable def pathChosen (B : List (KVert G)) (h : KHalf G) : Bool :=
  if (kernel G).vtx h ≠ (kernel G).head h then
    decide (B.idxOf ((kernel G).vtx h) < B.idxOf ((kernel G).head h))
  else decide (wordKey G h < wordKey G ((kernel G).opp h) ∨
    (wordKey G h = wordKey G ((kernel G).opp h) ∧ IsStored G h))

open Classical in
/-- The path list: the representing arcs, sorted by their path keys, equal keys in the order of
the arcs (a stable sort). -/
noncomputable def pathList (R : ℕ → List ℕ) (B : List (KVert G)) : List (KHalf G) :=
  ((arcs G R).filter (pathChosen G B)).mergeSort
    fun h h' => decide (pathKey G B h ≤ pathKey G B h')

end Encodings

end GraphLinear.KernelMachine
