import GraphLinear.Lists.Multiset
import GraphLinear.Routines.ListFamily
import GraphLinear.Structured.IncidenceGraph

/-!
# The tables computed by the stages of the dense branch

The functional layer of the dense branch: the lists and tables that its routines build from the
incidence rows of the working graph, stated on natural numbers and lists, the way the sorting
and ranking routines of the library produce them.

* `nbrFam`, `refineTab`: the colours of the marked neighbours of every vertex, and the dense
  rank of the pairs (old colour, shortlex rank of the sorted list): a refinement by a marked
  set.
* `posFam`: the positions, in a list `W` of vertices, of the neighbours of the vertices of a
  list `K`.
* `sigTab`: the dense rank of the pairs (colour, shortlex rank of a list) among the members of
  a family of lists: the new colours of a propagation step and the global colours of the
  residual completion.
* `stCode`: the code of a vertex in an enumeration of the active vertices.
-/

namespace GraphLinear.Dense

open Routines Structured

variable {n : ℕ}

/-- The incidence rows of a stored edge list, as a function of the vertex. -/
abbrev rowsN (es : List (Fin n × Fin n)) : ℕ → List ℕ :=
  Incidence.row (Incidence.half (Incidence.vals es))

/-- A colouring as a function on the natural numbers (`0` outside `[0, n)`). -/
def natFn (c : Fin n → ℕ) (x : ℕ) : ℕ := if h : x < n then c ⟨x, h⟩ else 0

/-- The indicator of a set of vertices as a function on the natural numbers. -/
def indFn (A : Finset (Fin n)) (x : ℕ) : ℕ :=
  if h : x < n then (if (⟨x, h⟩ : Fin n) ∈ A then 1 else 0) else 0

/-- Refinement by a marked set, on lists: the colours of the marked neighbours of every
vertex, in the order of its row. -/
def nbrFam (R : ℕ → List ℕ) (mark col : ℕ → ℕ) (n : ℕ) : List (List ℕ) :=
  (List.range n).map fun v => ((R v).filter fun u => mark u ≠ 0).map col

/-- Refinement by a marked set, on lists: the dense rank of the pair (old colour, rank of the
sorted list of the colours of the marked neighbours in the order of records lem::lists). -/
def refineTab (R : ℕ → List ℕ) (mark col : ℕ → ℕ) (n : ℕ) (v : ℕ) : ℕ :=
  rankBy (fun x => toLex (col x, lsRank ((nbrFam R mark col n).map Lists.msetSort) x))
    (List.range n) v

/-- The positions in the list `W` of the neighbours of the vertices of the list `K`, on lists;
every list is increasing. -/
def posFam (R : ℕ → List ℕ) (W K : List ℕ) : List (List ℕ) :=
  K.map fun x => (List.range W.length).filter fun i => decide (W.getD i 0 ∈ R x)

/-- The rank of the pair (colour, shortlex rank of the list) among the members of a family of
lists. -/
def sigTab (col : ℕ → ℕ) (ls : List (List ℕ)) (i : ℕ) : ℕ :=
  rankBy (fun x => toLex (col x, lsRank ls x)) (List.range ls.length) i

/-- The code of a vertex in the array of the active vertices: `0` when it is not in the list
`l`, and one more than its position otherwise. -/
def stCode (l : List ℕ) (x : ℕ) : ℕ := if x ∈ l then l.idxOf x + 1 else 0

@[simp] theorem length_nbrFam (R : ℕ → List ℕ) (mark col : ℕ → ℕ) (n : ℕ) :
    (nbrFam R mark col n).length = n := by
  simp [nbrFam]

@[simp] theorem length_posFam (R : ℕ → List ℕ) (W K : List ℕ) :
    (posFam R W K).length = K.length := by
  simp [posFam]

end GraphLinear.Dense
