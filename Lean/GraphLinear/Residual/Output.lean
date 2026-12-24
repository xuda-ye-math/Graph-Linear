import GraphLinear.Canon.Coloured
import GraphLinear.Residual.Basic

/-!
# The completed labelling

The output of records prop::residual as a relation. The local instance of a component enumerated
by `ι` has the global colours as vertex colours and adjacency as pair colour; another
enumeration relabels it, and a global relabelling carried along the enumeration does not change
it (relocation). The record of a labelled local instance is its order, its edge count, its
vertex colours in label order and its edges as sorted pairs of labels. An admissible output
names the named vertices first, in their order, and then the components in nondecreasing order
of their records (the order of records lem::lists), each labelled by an admissible output of the
local canonization on its local instance. The colours of named vertices are never read.
-/

namespace GraphLinear.Residual

open Finset

variable {n : ℕ}

/-- The local instance of a component enumerated by `ι`: the global colours as vertex colours
and adjacency as the pair colour. -/
def localInstance (G : Graph n) [DecidableRel G.Adj] (I : Input n) {k : ℕ} (ι : Fin k → Fin n) :
    Coloured k :=
  ⟨fun a => sigRank G I (ι a), fun a b => if G.Adj (ι a) (ι b) then 1 else 0⟩

/-- The record of a labelled local instance: its order, its edge count, its vertex colours in
label order and its edges as sorted pairs of labels. -/
def localRecord {k : ℕ} (Y : Coloured k) : List ℕ :=
  let edges : List (List ℕ) := (List.finRange k).flatMap fun a =>
    (List.finRange k).filterMap fun b => if a < b ∧ Y.pc a b = 1 then some [a.val, b.val] else none
  k :: edges.length :: (List.ofFn Y.vc ++ edges.flatten)

/-- One component with an enumeration of its vertices and a local labelling. -/
structure Piece (n : ℕ) where
  /-- The order of the component. -/
  size : ℕ
  /-- The enumeration of its vertices. -/
  enum : Fin size → Fin n
  /-- The local labelling. -/
  label : Equiv.Perm (Fin size)

/-- The vertex set of a piece. -/
def Piece.support (p : Piece n) : Finset (Fin n) := univ.image p.enum

/-- The record of a piece. -/
def Piece.record (G : Graph n) [DecidableRel G.Adj] (I : Input n) (p : Piece n) : List ℕ :=
  localRecord (p.label • localInstance G I p.enum)

/-- The specification of the completed labelling as a relation: the named vertices first in
their order; then the components, in nondecreasing order of their records, each labelled by an
admissible output `lc` of the local canonization on its local instance. -/
def IsOutput (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop) (G : Graph n)
    [DecidableRel G.Adj] (I : Input n) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ ps : List (Piece n),
    (∀ p ∈ ps, Function.Injective p.enum) ∧ (ps.map Piece.support).Nodup ∧
    (∀ T, T ∈ components G I ↔ T ∈ ps.map Piece.support) ∧
    (∀ p ∈ ps, lc p.size (localInstance G I p.enum) p.label) ∧
    (ps.map fun p => Lists.shortlexKey (p.record G I)).Pairwise (· ≤ ·) ∧
    (∀ i (hi : i < I.names.length), (π I.names[i] : ℕ) = i) ∧
    ∀ t (ht : t < ps.length) (a : Fin ps[t].size),
      (π (ps[t].enum a) : ℕ) = I.names.length + ((ps.take t).map Piece.size).sum + ps[t].label a

/-- Relocation: the local instance does not see a global relabelling. -/
theorem localInstance_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) [DecidableRel G.Adj]
    [DecidableRel (σ • G).Adj] (I : Input n) {k : ℕ} (ι : Fin k → Fin n) :
    localInstance (σ • G) (σ • I) (fun a => σ (ι a)) = localInstance G I ι := by
  ext a
  · exact sigRank_smul σ G I (ι a)
  · rename_i b
    exact if_congr (smul_adj_apply σ G (ι a) (ι b)) rfl rfl

/-- Another enumeration of the same component relabels the local instance. -/
theorem localInstance_comp_perm (G : Graph n) [DecidableRel G.Adj] (I : Input n) {k : ℕ}
    (ι : Fin k → Fin n) (τ : Equiv.Perm (Fin k)) :
    localInstance G I (fun a => ι (τ a)) = τ⁻¹ • localInstance G I ι := rfl

end GraphLinear.Residual
