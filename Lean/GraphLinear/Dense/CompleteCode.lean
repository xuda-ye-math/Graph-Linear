import GraphLinear.Dense.Contracts
import GraphLinear.Routines.ListRank

/-!
# The program of the completion

`complete loc t a v d` (records prop::residual, steps 2 and 3), on the components left by
`compStage` (`Comps`): the remaining vertices component by component in the array `d + 12`
with the offsets of the components in `d + 13`, the global colours in `d + 10`, the marks of
the remaining vertices in `d + 4`, the names in `d + 3`.

1. Allocate the array `REC` (`d + 20`) of `B = 3 n + 2 m` cells for the records and the array
   `ROFF` (`d + 21`) of `N + 2` cells for their offsets.
2. For every component `j` (`compBody`), with its order `k` in `v + 119` and its offset `o`:
   the local index `LOC[T[i]] := i` (`idxLoop`, array `d + 11`); the vertex colours
   `e[i] := sigRank T[i]` (`vcLoop`, scoped array `e = d + 60`); the `k × k` table of the pair
   colours from the rows of the vertices of the component (`adjLoop`, scoped array `d + 61`);
   one call of `loc (v + 119) (d + 60)`, which writes the local labelling into the scoped array
   `d + 62`; the inverse labelling `INV` (scoped array `d + 26`) and the labels
   `LAB[T[i]]` of the vertices (`labLoop`, array `d + 5`); the record, written from the write
   pointer `p` (`v + 22`) on (`recWrite`), and its offset `ROFF[j] := p`.
3. `ROFF[N] := p`, `ROFF[N + 1] := B`: the records followed by the unused rest of `REC` form a
   family of `N + 1` lists; `listRankBody` ranks them (array `d + 22`), and `sortIdxProg`
   sorts the components by rank (array `d + 25`).
4. The labelling (`output`): the name number `i` gets `i`, and the vertex `x` of the component
   number `t` in sorted order gets `pos + LAB[x]`, where `pos` is the number of names plus the
   orders of the earlier components; array `d + 9`.

Variables `v + 20, …, v + 199` (the local routine gets `v + 120, …, v + 198`), arrays
`d + 5`, `d + 9`, `d + 11` and `d + 20, …, d + 99`.
-/

namespace GraphLinear.Dense.Complete

open Structured Routines

/-- `LOC[T[i]] := i` for the `k` vertices of the component at offset `o` (`v + 27`). -/
def idxLoop (t v d : ℕ) : Stmt :=
  forLoop (v + 30) (v + 119) (v + 31) (t + 4) <|
    .seq (.alu .add (v + 32) (v + 27) (v + 30)) <| .seq (.load (v + 33) (d + 12) (v + 32))
      (.store (d + 11) (v + 33) (v + 30))

/-- `e[i] := sigRank T[i]`: the vertex colours of the local instance. -/
def vcLoop (t v d : ℕ) : Stmt :=
  forLoop (v + 30) (v + 119) (v + 31) (t + 4) <|
    .seq (.alu .add (v + 32) (v + 27) (v + 30)) <| .seq (.load (v + 33) (d + 12) (v + 32)) <|
      .seq (.load (v + 34) (d + 10) (v + 33)) (.store (d + 60) (v + 30) (v + 34))

/-- One incidence `z` of the row of `T[i]`: if `z` remains, the cell `i k + LOC[z]` of the
table gets `1`. -/
def adjInner (t a v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 39) (v + 34) (v + 36)) <| .seq (.load (v + 39) (a + 2) (v + 39)) <|
    .seq (.load (v + 40) (d + 4) (v + 39)) <|
      .ite (v + 40) (.seq (.load (v + 40) (d + 11) (v + 39)) <|
        .seq (.alu .add (v + 40) (v + 38) (v + 40)) (.store (d + 61) (v + 40) (t + 4))) .skip

/-- The row of the vertex `T[i]`: its start `s` (`v + 34`), its degree (`v + 35`) and the base
`i k` (`v + 38`) of the row `i` of the table. -/
def adjRow (t a v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 32) (v + 27) (v + 30)) <| .seq (.load (v + 33) (d + 12) (v + 32)) <|
    .seq (.load (v + 34) (a + 3) (v + 33)) <| .seq (.alu .add (v + 35) (v + 33) (t + 4)) <|
    .seq (.load (v + 35) (a + 3) (v + 35)) <| .seq (.alu .sub (v + 35) (v + 35) (v + 34)) <|
    .seq (.alu .mul (v + 38) (v + 30) (v + 119)) <|
      forLoop (v + 36) (v + 35) (v + 37) (t + 4) (adjInner t a v d)

/-- The `k × k` table of the pair colours (array `d + 61`), from the rows of the vertices. -/
def adjLoop (t a v d : ℕ) : Stmt :=
  forLoop (v + 30) (v + 119) (v + 31) (t + 4) (adjRow t a v d)

/-- `INV[ρ i] := i` and `LAB[T[i]] := ρ i` for the local labelling `ρ` (array `d + 62`). -/
def labLoop (t v d : ℕ) : Stmt :=
  forLoop (v + 30) (v + 119) (v + 31) (t + 4) <|
    .seq (.load (v + 34) (d + 62) (v + 30)) <| .seq (.store (d + 26) (v + 34) (v + 30)) <|
    .seq (.alu .add (v + 32) (v + 27) (v + 30)) <| .seq (.load (v + 33) (d + 12) (v + 32))
      (.store (d + 5) (v + 33) (v + 34))

/-- Write the vertex colours in label order: `REC[q] := e[INV[a]]`, `q := q + 1`. -/
def recVcLoop (t v d : ℕ) : Stmt :=
  forLoop (v + 41) (v + 119) (v + 42) (t + 4) <|
    .seq (.load (v + 47) (d + 26) (v + 41)) <| .seq (.load (v + 47) (d + 60) (v + 47)) <|
      .seq (.store (d + 20) (v + 45) (v + 47)) (.alu .add (v + 45) (v + 45) (t + 4))

/-- The pair `(a, b)` of labels: if `a < b` and the cell `INV[a] k + INV[b]` of the table is
set, write `a, b` and count the edge. -/
def recEdgeInner (t v d : ℕ) : Stmt :=
  .seq (.alu .lt (v + 48) (v + 41) (v + 43)) <|
    .ite (v + 48)
      (.seq (.load (v + 47) (d + 26) (v + 43)) <| .seq (.alu .add (v + 47) (v + 38) (v + 47)) <|
        .seq (.load (v + 47) (d + 61) (v + 47)) <|
          .ite (v + 47)
            (.seq (.store (d + 20) (v + 45) (v + 41)) <|
              .seq (.alu .add (v + 45) (v + 45) (t + 4)) <|
              .seq (.store (d + 20) (v + 45) (v + 43)) <|
              .seq (.alu .add (v + 45) (v + 45) (t + 4)) (.alu .add (v + 46) (v + 46) (t + 4)))
            .skip)
      .skip

/-- The row `a` of the edges: the base `INV[a] k` (`v + 38`), then the pairs `(a, b)`. -/
def recEdgeRow (t v d : ℕ) : Stmt :=
  .seq (.load (v + 47) (d + 26) (v + 41)) <| .seq (.alu .mul (v + 38) (v + 47) (v + 119)) <|
    forLoop (v + 43) (v + 119) (v + 44) (t + 4) (recEdgeInner t v d)

/-- The edges of the record, row by row. -/
def recEdgeLoop (t v d : ℕ) : Stmt :=
  forLoop (v + 41) (v + 119) (v + 42) (t + 4) (recEdgeRow t v d)

/-- The record of the component `j` from the write pointer `p` (`v + 22`): `k`, `0`, the
colours, the edges; then the edge count at `p + 1`, `ROFF[j] := p` and `p :=` the end. -/
def recWrite (t v d : ℕ) : Stmt :=
  .seq (.const (v + 46) 0) <| .seq (.alu .mul (v + 45) (v + 22) (t + 4)) <|
    .seq (.store (d + 20) (v + 45) (v + 119)) <| .seq (.alu .add (v + 45) (v + 45) (t + 4)) <|
    .seq (.store (d + 20) (v + 45) (v + 46)) <| .seq (.alu .add (v + 45) (v + 45) (t + 4)) <|
    .seq (recVcLoop t v d) <| .seq (recEdgeLoop t v d) <|
    .seq (.alu .add (v + 47) (v + 22) (t + 4)) <| .seq (.store (d + 20) (v + 47) (v + 46)) <|
    .seq (.store (d + 21) (v + 23) (v + 22)) (.alu .mul (v + 22) (v + 45) (t + 4))

/-- The order `k` (`v + 119`) and the offset `o` (`v + 27`) of the component `j` (`v + 23`),
and `k²` (`v + 29`). -/
def compHead (t v d : ℕ) : Stmt :=
  .seq (.load (v + 27) (d + 13) (v + 23)) <| .seq (.alu .add (v + 28) (v + 23) (t + 4)) <|
    .seq (.load (v + 28) (d + 13) (v + 28)) <| .seq (.alu .sub (v + 119) (v + 28) (v + 27))
      (.alu .mul (v + 29) (v + 119) (v + 119))

/-- The component `j`: its local instance, one local call, its labels and its record. -/
def compBody (loc : ℕ → ℕ → Stmt) (t a v d : ℕ) : Stmt :=
  .seq (compHead t v d) <| .seq (idxLoop t v d) <|
    .scope (d + 60) (v + 119) <| .seq (vcLoop t v d) <|
    .scope (d + 61) (v + 29) <| .seq (adjLoop t a v d) <|
    .scope (d + 62) (v + 119) <| .seq (loc (v + 119) (d + 60)) <|
    .scope (d + 26) (v + 119) <| .seq (labLoop t v d) (recWrite t v d)

/-- The sizes: `B = 3 n + 2 m` (`v + 20`), `N + 2` (`v + 21`), and the pointer `p := 0`. -/
def compSetup (t v : ℕ) : Stmt :=
  .seq (.alu .add (v + 20) t t) <| .seq (.alu .add (v + 20) (v + 20) t) <|
    .seq (.alu .add (v + 20) (v + 20) (t + 1)) <| .seq (.alu .add (v + 21) (v + 9) (t + 4)) <|
    .seq (.alu .add (v + 21) (v + 21) (t + 4)) (.const (v + 22) 0)

/-- The last two offsets, `N + 1` (`v + 25`) and the alphabet `n + 2 m + 1` (`v + 26`). -/
def rankSetup (t v d : ℕ) : Stmt :=
  .seq (.store (d + 21) (v + 9) (v + 22)) <| .seq (.alu .add (v + 25) (v + 9) (t + 4)) <|
    .seq (.store (d + 21) (v + 25) (v + 20)) <| .seq (.alu .add (v + 26) t (t + 1))
      (.alu .add (v + 26) (v + 26) (t + 4))

/-- The names: `OUT[names[i]] := i`. -/
def outNames (t v d : ℕ) : Stmt :=
  forLoop (v + 86) (v + 6) (v + 87) (t + 4) <|
    .seq (.load (v + 88) (d + 3) (v + 86)) (.store (d + 9) (v + 88) (v + 86))

/-- The vertex `T[i]` of the current component: `OUT[T[i]] := pos + LAB[T[i]]`. -/
def outInner (v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 97) (v + 93) (v + 95)) <| .seq (.load (v + 97) (d + 12) (v + 97)) <|
    .seq (.load (v + 98) (d + 5) (v + 97)) <| .seq (.alu .add (v + 98) (v + 89) (v + 98))
      (.store (d + 9) (v + 97) (v + 98))

/-- The component number `q` in sorted order: its index `j`, offset `o`, order `k`; its
vertices; `pos := pos + k`. -/
def outComp (t v d : ℕ) : Stmt :=
  .seq (.load (v + 92) (d + 25) (v + 90)) <| .seq (.load (v + 93) (d + 13) (v + 92)) <|
    .seq (.alu .add (v + 94) (v + 92) (t + 4)) <| .seq (.load (v + 94) (d + 13) (v + 94)) <|
    .seq (.alu .sub (v + 94) (v + 94) (v + 93)) <|
    .seq (forLoop (v + 95) (v + 94) (v + 96) (t + 4) (outInner v d))
      (.alu .add (v + 89) (v + 89) (v + 94))

/-- The labelling: the names, then the components in sorted order. -/
def output (t v d : ℕ) : Stmt :=
  .seq (outNames t v d) <| .seq (.const (v + 89) 0) <| .seq (.alu .add (v + 89) (v + 89) (v + 6))
    (forLoop (v + 90) (v + 9) (v + 91) (t + 4) (outComp t v d))

/-- The ranks of the records and the sorted order of the components, then the labelling. -/
def rankOut (t v d : ℕ) : Stmt :=
  .seq (rankSetup t v d) <| .scope (d + 22) (v + 25) <|
    .seq (listRankBody (v + 60) (v + 25) (v + 20) (v + 26) (d + 21) (d + 20) (d + 30) (d + 22)) <|
      sortIdxProg (v + 80) (v + 9) (v + 25) (d + 22) (d + 23) (d + 24) (d + 25) (output t v d)

end Complete

open Structured Complete in
/-- **The completion** with the local canonization routine `loc`. -/
def complete (loc : ℕ → ℕ → Stmt) (t a v d : ℕ) : Stmt :=
  .seq (compSetup t v) <| .scope (d + 20) (v + 20) <| .scope (d + 21) (v + 21) <|
    .seq (forLoop (v + 23) (v + 9) (v + 24) (t + 4) (compBody loc t a v d)) (rankOut t v d)

end GraphLinear.Dense
