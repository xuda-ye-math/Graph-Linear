import GraphLinear.Forest.Free
import GraphLinear.Lists.Shortlex
import GraphLinear.Necklace.Dihedral

/-!
# Cycles with attached trees

The collections of records lem::necklaces: disjoint cycles, each with a rooted tree attached at
every cycle vertex (the cycle vertices are the roots of the forest). The canonical word of a
cycle is the canonical dihedral word of the codes of its attached trees; a canonical traversal
lists the cycles in nondecreasing order of their canonical words (the order of records
lem::lists), each from a start and in a direction that realize its canonical word, every
attached tree by a canonical traversal. The admissible canonical labellings of a marked graph
that is such a collection are those read off its canonical traversals (`canonRel`).
-/

namespace GraphLinear.Necklace

/-- A collection of disjoint cycles, each with a rooted tree attached at every cycle vertex: the
cycle vertices are the roots of the forest. -/
structure Necklaces (N : ℕ) where
  /-- The cycles, each as a cyclic sequence of vertices. -/
  cycles : List (List (Fin N))
  /-- The attached trees. -/
  forest : Forest.RForest N

namespace Necklaces

variable {N : ℕ}

/-- Well formed: disjoint cycles of length at least `3`, the forest is acyclic and its roots are
exactly the cycle vertices. -/
def WellFormed (X : Necklaces N) : Prop :=
  X.cycles.flatten.Nodup ∧ (∀ c ∈ X.cycles, 3 ≤ c.length) ∧ X.forest.Acyclic ∧
    ∀ v, X.forest.parent v = none ↔ v ∈ X.cycles.flatten

/-- The marked graph: cycle edges between consecutive vertices and tree edges to parents. -/
def toMGraph (X : Necklaces N) : Forest.MGraph N :=
  ⟨SimpleGraph.fromRel (fun a b =>
      (∃ c ∈ X.cycles, (a, b) ∈ c.zip (c.rotate 1)) ∨ X.forest.parent a = some b),
    X.forest.mark⟩

/-- The canonical word of a cycle: the canonical dihedral word of the codes of its attached
trees. -/
def cycleCode (X : Necklaces N) (c : List (Fin N)) : List (List ℕ) :=
  dihedralMin (c.map X.forest.code)

/-- The multiset of canonical cycle words. -/
def codes (X : Necklaces N) : Multiset (List (List ℕ)) := (X.cycles.map X.cycleCode : List _)

/-- A canonical traversal of one cycle: a start and a direction realizing the canonical word,
then canonical traversals of the attached trees in that cyclic order. -/
def IsCycleTrav (X : Necklaces N) (c τ : List (Fin N)) : Prop :=
  ∃ (c' : List (Fin N)) (ts : List (List (Fin N))), DihedralEquiv c c' ∧
    c'.map X.forest.code = X.cycleCode c ∧ List.Forall₂ X.forest.IsCanonTrav c' ts ∧
    τ = ts.flatten

/-- A canonical traversal of the collection: the cycles in nondecreasing order of their canonical
words (the order of records lem::lists), each traversed canonically. -/
def IsTrav (X : Necklaces N) (τ : List (Fin N)) : Prop :=
  ∃ (cs : List (List (Fin N))) (ts : List (List (Fin N))), cs.Perm X.cycles ∧
    (cs.map fun c => Lists.shortlexKey (X.cycleCode c)).Pairwise (· ≤ ·) ∧
    List.Forall₂ X.IsCycleTrav cs ts ∧ τ = ts.flatten

/-- The admissible canonical labellings of a marked graph that is a collection of necklaces. -/
def canonRel (Y : Forest.MGraph N) (π : Equiv.Perm (Fin N)) : Prop :=
  ∃ X : Necklaces N, X.WellFormed ∧ X.toMGraph = Y ∧ ∃ τ, X.IsTrav τ ∧ Forest.TravLabels τ π

end Necklaces

end GraphLinear.Necklace
