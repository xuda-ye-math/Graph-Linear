import GraphLinear.Pieces.Comps
import GraphLinear.Residual.Exists

/-!
# Canonical records for selected components: definitions

records lem::pieces. An instance is a zero-one matrix `E` on `Fin n` (with possible diagonal
entries), vertex colours `q` and a set `R` of vertices; its components are those of the
off-diagonal graph of `E` induced on `R` (loops are ignored), and each vertex carries its colour
and its diagonal bit (`loopCol`). The instance is encoded as an input of the residual
completion of the library (`Residual`): every vertex outside `R` is named, so the remaining
vertices are those of `R`. An admissible order (`IsOrder`) numbers `R` by the concatenation of
the components in nondecreasing order of their records (records lem::lists), each component
labelled by the local rule. Also: the selection of the components by their orders (`small`), the
component order histogram (`hist`) and the counted cost of the local calls (`calls`).
-/

namespace GraphLinear.Pieces

open Finset Blocks Components
open scoped Classical

variable {n : ℕ} {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}

/-- The graph of the off-diagonal ones of `E` inside `R` (records lem::pieces: "find the
components ignoring loops"). -/
def graph (E : Mat n) (R : Finset (Fin n)) : Graph n := inducedOn (offDiag E) R

/-- The colour of a vertex in its record: the global colour with the diagonal bit (records
lem::pieces: "keep the diagonal bits with the colours"). A strictly increasing function of the
pair `(q v, E v v)` in the lexicographic order. -/
def loopCol (E : Mat n) (q : Fin n → ℕ) (v : Fin n) : ℕ := 2 * q v + if E v v = true then 1 else 0

/-- The instance `(E, q, R)` of records lem::pieces as an input of the residual completion of the
library: every vertex outside `R` is named (their order and their labels are never used), and
the colours are `loopCol`. -/
noncomputable def input (E : Mat n) (q : Fin n → ℕ) (R : Finset (Fin n)) : Residual.Input n :=
  ⟨(univ \ R).sort (· ≤ ·), loopCol E q⟩

/-- records lem::pieces, the admissible lists of records: one piece (an enumeration and a local
labelling accepted by the local rule `lc`) for every component of `E[R]`, in nondecreasing order
of their records (order, edge count, colours with loop bits in label order, sorted edges; the
order of records lem::lists). -/
def IsRecords (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop) (E : Mat n)
    (q : Fin n → ℕ) (R : Finset (Fin n)) (ps : List (Residual.Piece n)) : Prop :=
  Residual.IsPieces lc (graph E R) (input E q R) ps ∧
    (ps.map fun p => Lists.shortlexKey (p.record (graph E R) (input E q R))).Pairwise (· ≤ ·)

/-- records lem::pieces as a pure labelling relation: `ρ v` is the position of `v ∈ R` in an
admissible concatenation order of the components of `E[R]` (positions `0, …, |R| - 1`; the
values of `ρ` outside `R` are not constrained). -/
def IsOrder (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop) (E : Mat n)
    (q : Fin n → ℕ) (R : Finset (Fin n)) (ρ : Fin n → ℕ) : Prop :=
  ∃ ps : List (Residual.Piece n), IsRecords lc E q R ps ∧
    ∀ t (ht : t < ps.length) (a : Fin ps[t].size),
      ρ (ps[t].enum a) = ((ps.take t).map Residual.Piece.size).sum + ps[t].label a

/-- The vertices of `S` whose component in `E[S]` has at most `m` vertices: a union of
components selected by their orders. -/
noncomputable def small (E : Mat n) (S : Finset (Fin n)) (m : ℕ) : Finset (Fin n) :=
  S.filter fun v => #(compAt (offDiag E) S v) ≤ m

/-- The component order histogram of `E[S]` (all components; it is tested before the general
calls). -/
noncomputable def hist (E : Mat n) (S : Finset (Fin n)) : Multiset ℕ :=
  (comps (offDiag E) S).val.map card

/-- The counted cost of the general calls of records lem::pieces: `∑_X fc |X|` over the
components `X` of `E[R]`. (The linear part `O(u + h)` is charged to the phase.) -/
noncomputable def calls (fc : ℕ → ℕ) (E : Mat n) (R : Finset (Fin n)) : ℕ :=
  ∑ T ∈ comps (offDiag E) R, fc #T

/-- Two position functions carry `(M, c)` on `S` and `(M', c')` on `S'` to the same labelled
structure: the same set of labels, and at equal labels equal colours and equal matrix entries
(the diagonal included). -/
def SameLabelled (π π' : Fin n → ℕ) (S S' : Finset (Fin n)) (M M' : Mat n)
    (c c' : Fin n → ℕ) : Prop :=
  S.image π = S'.image π' ∧
    ∀ x ∈ S, ∀ x' ∈ S', π x = π' x' →
      c x = c' x' ∧ ∀ y ∈ S, ∀ y' ∈ S', π y = π' y' → M x y = M' x' y'

/-- An isomorphism of two instances of records lem::pieces: a bijection carrying the selected
set, the colours and the matrix (with its diagonal) on the selected set. -/
structure IsIso (σ : Equiv.Perm (Fin n)) (E E' : Mat n) (q q' : Fin n → ℕ)
    (R R' : Finset (Fin n)) : Prop where
  set : R' = R.map σ.toEmbedding
  col : ∀ x ∈ R, q' (σ x) = q x
  mat : ∀ x ∈ R, ∀ y ∈ R, E' (σ x) (σ y) = E x y

/-! ### The encoding -/

/-- The vertices that are not named are those of `R`. -/
theorem rest_input (E : Mat n) (q : Fin n → ℕ) (R : Finset (Fin n)) :
    Residual.rest (input E q R) = R := by
  ext v
  simp [Residual.rest, input]

/-- The names of the encoded instance are distinct. -/
theorem nodup_names_input (E : Mat n) (q : Fin n → ℕ) (R : Finset (Fin n)) :
    (input E q R).names.Nodup := Finset.sort_nodup _ _

/-- Adjacency in the graph of the instance. -/
theorem graph_adj (E : Mat n) (R : Finset (Fin n)) (x y : Fin n) :
    (graph E R).Adj x y ↔ x ≠ y ∧ (E x y = true ∨ E y x = true) ∧ x ∈ R ∧ y ∈ R := by
  rw [graph, inducedOn_adj, Blocks.offDiag, SimpleGraph.fromRel_adj]
  tauto

/-- The components of the library's completion on the encoded instance are the components of
`E[R]`. -/
theorem components_input (E : Mat n) (q : Fin n → ℕ) (R : Finset (Fin n)) :
    Residual.components (graph E R) (input E q R) = comps (offDiag E) R := by
  rw [components_eq_comps, rest_input]
  have h : inducedOn (graph E R) R = inducedOn (offDiag E) R := by
    ext a c
    simp only [graph, inducedOn_adj]
    tauto
  have h2 : compAt (graph E R) R = compAt (offDiag E) R := by
    funext v
    ext w
    rw [mem_compAt_iff, mem_compAt_iff, h]
  rw [comps, comps, h2]

/-- The counted cost of the calls is the cost of the local calls of the library's completion. -/
theorem calls_eq_componentCost (fc : ℕ → ℕ) (E : Mat n) (q : Fin n → ℕ) (R : Finset (Fin n)) :
    calls fc E R = Residual.componentCost fc (graph E R) (input E q R) := by
  rw [Residual.componentCost, components_input, calls]

/-- The histogram is the histogram of the library's completion. -/
theorem hist_eq_histogram (E : Mat n) (q : Fin n → ℕ) (R : Finset (Fin n)) :
    hist E R = Residual.histogram (graph E R) (input E q R) := by
  rw [Residual.histogram, components_input, hist]

/-- An order of the instance gives an output of the library's completion and conversely: the
link with `Residual.IsOutput` (the named vertices come first there). -/
theorem isOrder_of_isOutput {E : Mat n} {q : Fin n → ℕ} {R : Finset (Fin n)}
    {π : Equiv.Perm (Fin n)} (h : Residual.IsOutput lc (graph E R) (input E q R) π) :
    IsOrder lc E q R fun v => (π v : ℕ) - (input E q R).names.length := by
  obtain ⟨ps, h1, h2, h3, h4, h5, -, h7⟩ := h
  refine ⟨ps, ⟨⟨h1, h2, h3, h4⟩, h5⟩, fun t ht a => ?_⟩
  have := h7 t ht a
  show (π (ps[t].enum a) : ℕ) - (input E q R).names.length = _
  omega

/-- records lem::pieces, existence: an admissible order exists as soon as the local rule accepts
a labelling of every local instance. -/
theorem exists_isOrder (hlc : ∀ k (Y : Coloured k), ∃ ρ, lc k Y ρ) (E : Mat n) (q : Fin n → ℕ)
    (R : Finset (Fin n)) : ∃ ρ, IsOrder lc E q R ρ := by
  obtain ⟨π, hπ⟩ := Residual.exists_isOutput hlc (graph E R) (nodup_names_input E q R)
  exact ⟨_, isOrder_of_isOutput hπ⟩

end GraphLinear.Pieces
