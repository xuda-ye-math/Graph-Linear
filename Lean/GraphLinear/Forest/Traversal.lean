import GraphLinear.Forest.Rooted

/-!
# Canonical traversals of rooted forests

A canonical traversal of the subtree at `v` lists it in preorder, visiting the children in
nondecreasing order of their codes (records lem::forest); permuting tied children exchanges
identical consecutive subtrees. A canonical traversal of a forest lists its trees in
nondecreasing order of their root codes. The labelled forest read off a traversal records, for
each position, the mark and the position of the parent; the labelling read off a traversal
gives the vertex at position `i` the label `i`. The admissible canonical labellings of a rooted
forest are those read off its canonical traversals (`forestCanonRel`), a relation because of
ties.
-/

namespace GraphLinear.Forest

open Finset

namespace RForest

variable {N : ℕ}

/-- Canonical traversal with fuel: preorder, the children visited in nondecreasing code order. -/
def travAux (F : RForest N) : ℕ → Fin N → List (Fin N) → Prop
  | 0, _, _ => False
  | k + 1, v, τ => ∃ (cs : List (Fin N)) (ts : List (List (Fin N))),
      cs.Nodup ∧ (∀ c, c ∈ cs ↔ c ∈ F.children v) ∧ (cs.map F.code).Pairwise (· ≤ ·) ∧
      List.Forall₂ (F.travAux k) cs ts ∧ τ = v :: ts.flatten

/-- `τ` is a canonical traversal of the subtree at `v`; permuting tied children exchanges
identical consecutive subtrees. -/
def IsCanonTrav (F : RForest N) (v : Fin N) (τ : List (Fin N)) : Prop := F.travAux N v τ

/-- A canonical traversal of the trees at the roots `rs`, listed in nondecreasing order of their
codes. -/
def IsCanonTravOf (F : RForest N) (rs τ : List (Fin N)) : Prop :=
  (rs.map F.code).Pairwise (· ≤ ·) ∧
    ∃ ts : List (List (Fin N)), List.Forall₂ F.IsCanonTrav rs ts ∧ τ = ts.flatten

/-- A canonical traversal of the whole forest: the trees in nondecreasing order of root codes. -/
def IsCanonForestTrav (F : RForest N) (τ : List (Fin N)) : Prop :=
  ∃ rs : List (Fin N), rs.Nodup ∧ (∀ r, r ∈ rs ↔ r ∈ F.roots) ∧ F.IsCanonTravOf rs τ

/-- The labelled forest read off from a traversal: for each position its mark and the position
of its parent. -/
def labelled (F : RForest N) (τ : List (Fin N)) : List (ℕ × Option ℕ) :=
  τ.map (fun x => (F.mark x, (F.parent x).bind (fun p => τ.idxOf? p)))

end RForest

/-- The labelling read off from a traversal: the vertex at position `i` receives label `i`. -/
def TravLabels {N : ℕ} (τ : List (Fin N)) (π : Equiv.Perm (Fin N)) : Prop :=
  ∀ v : Fin N, τ[(π v : ℕ)]? = some v

/-- The admissible canonical labellings of a rooted forest. -/
def forestCanonRel {N : ℕ} (F : RForest N) (π : Equiv.Perm (Fin N)) : Prop :=
  F.Acyclic ∧ ∃ τ, F.IsCanonForestTrav τ ∧ TravLabels τ π

/-- A labelling read off a traversal sends every vertex to one of its positions. -/
theorem TravLabels.getElem?_eq {N : ℕ} {τ : List (Fin N)} {π : Equiv.Perm (Fin N)}
    (h : TravLabels τ π) (i : Fin N) : τ[(i : ℕ)]? = some (π⁻¹ i) := by
  simpa using h (π⁻¹ i)

end GraphLinear.Forest
