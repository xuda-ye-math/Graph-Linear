import GraphLinear.NamingMachine.Invariants
import GraphLinear.Routines.CountingSortRun
import GraphLinear.Routines.ListRank

/-!
# The code of the naming by sides on the word RAM

anchors def::sides (Algorithm name) and Algorithm batches as structured programs. The routines
that are given by their contracts are the fields of `Procs`; the rest is written code: the send
(`Procs.send`: four passes and the library routines `sortIdxProg`, twice, and `listRankBody`), a
round (`Procs.round`), the loop over the precomputed schedule (`Procs.roundLoop`), the threshold
test (`thresh`, with the constants `16` and `r₀ = 2^14` only), `Batches` (`Procs.batches`), a
side (`Procs.side`), the comparison of the compared data (`compare`) and the naming
(`Procs.naming`). The parameters are the bases `t`, `a` of the incidence lists, `v`, `d` of the
block and `vref`, `dref` of the compared data.
-/

namespace GraphLinear.NamingMachine

open Structured Routines
open Naming (r₀)

/-- The routines of the naming that are given by their contracts. -/
structure Procs where
  /-- `sidesPass t a v d`: the colours `sideOf X` into `d`, `VS` into `d + 20`, `|V₀|` into
  `v + 22`, `v + 6 := 0`, all marks `d + 4 := 1`, and the flag `v + 4 := OuterOK X`. -/
  sidesPass : ℕ → ℕ → ℕ → ℕ → Stmt
  /-- `sidePrep t a v d`: the side `S` (start in `v + 21`, `N` in `v + 20`): `A`, `B`, the
  ranking of `B` by the degree in `G[B]`, `B₀`, the ranking of `A` by the neighbours in `B₀`,
  `R`, `W`, `P` and the three tests; the flag `v + 4 := SizesOK ∧ CellsOK`; on success the
  state `⟨W, P⟩` (marks of `W` in `um`, the cells `P` in `QV`, `QO`). -/
  sidePrep : ℕ → ℕ → ℕ → ℕ → Stmt
  /-- `logPass t v`: `v + 26 := ⌊log₂ N⌋` by halving. -/
  logPass : ℕ → ℕ → Stmt
  /-- `powTab t v d`: `POW[k] := 2^k` for `k ≤ L`. -/
  powTab : ℕ → ℕ → ℕ → Stmt
  /-- `schedGen t v d`: the pairs of `schedule N` into `SCH`, their number into `v + 27`. -/
  schedGen : ℕ → ℕ → ℕ → Stmt
  /-- `prefixStep t v d`: `Prefix(Q, h, r)` with `(h, r)` in `v + 28`, `v + 29`: the parameter
  test, the supply, the shortage test and the cut; flag `v + 4 := 0` on a decline. -/
  prefixStep : ℕ → ℕ → ℕ → Stmt
  /-- `retire t a v d`: the vertices of the batch leave `U`, `v + 24 -= |S|`, the test
  `N ≤ 32 |U ∖ S|` into the flag, and the degree sum `D` of the batch into `v + 40`. -/
  retire : ℕ → ℕ → ℕ → ℕ → Stmt
  /-- `scanPairs t a v d`: the scan of the rows of the batch: the receivers `RV` (`d + 32`) in
  the order of their first incidence with their local index in `seen`, and the pairs
  (local index, cell index) in `PL` (`d + 30`), `PC` (`d + 31`); their numbers `nr`, `np` into
  `v + 41`, `v + 42`, and `nr + 1` into `v + 43`. -/
  scanPairs : ℕ → ℕ → ℕ → ℕ → Stmt
  /-- `buildFam t v d`: from the stable sort of the pairs by the local index (`OUT` in
  `d + 35`, block ends in `d + 34`): the family of the words `E` (`d + 36`) and its offsets
  `OFF` (`d + 37`). -/
  buildFam : ℕ → ℕ → ℕ → Stmt
  /-- `writeCells t v d`: from the sort of the receivers by the rank of their word (`OUT₂` in
  `d + 41`, block ends in `d + 40`): the new cells into `QV`, `QO`, their number into
  `v + 25`; then `seen` is cleared on `RV`. -/
  writeCells : ℕ → ℕ → ℕ → Stmt
  /-- `namesPass t v d`: the singleton cells, the test `N ≤ etaInv · |K|` into the flag; on
  success the names are appended to `d + 3` and unmarked in `d + 4`. -/
  namesPass : ℕ → ℕ → ℕ → Stmt
  /-- `clearSide t v d`: the marks `mB`, `mB0`, `um`, `seen` are cleared on the side. -/
  clearSide : ℕ → ℕ → ℕ → Stmt
  /-- `recordPass t a v d`: the compared data `|rest|`, `|E(J)|` into the cells `0`, `1` of
  the log `d + 7`. -/
  recordPass : ℕ → ℕ → ℕ → ℕ → Stmt

variable (P : Procs)

/-- **The send** (`Send(S)`), after a prefix: retire the batch and test the remaining unused
vertices; scan the rows of the batch into pairs; sort the pairs by the receiver; rank the words
(`listRankBody`, alphabet the number of cells of `S`); sort the receivers by the rank; write the
new cells. Variables `v + 40, …, v + 145` (`listRankBody` at `v + 120`, the sorts at `v + 140`),
arrays `d + 30, …, d + 41` and `d + 80, …, d + 99`. -/
def Procs.send (t a v d : ℕ) : Stmt :=
  .seq (P.retire t a v d) <|
  .ite (v + 4)
    (.scope (d + 30) (v + 40) <| .scope (d + 31) (v + 40) <| .scope (d + 32) (v + 40) <|
      .seq (P.scanPairs t a v d) <|
      sortIdxProg (v + 140) (v + 42) (v + 41) (d + 30) (d + 33) (d + 34) (d + 35) <|
      .scope (d + 36) (v + 42) <| .scope (d + 37) (v + 43) <|
      .seq (P.buildFam t v d) <|
      .scope (d + 38) (v + 41) <|
      .seq (listRankBody (v + 120) (v + 41) (v + 42) (v + 37) (d + 37) (d + 36) (d + 80)
        (d + 38)) <|
      sortIdxProg (v + 140) (v + 41) (v + 41) (d + 38) (d + 39) (d + 40) (d + 41) <|
      P.writeCells t v d)
    .skip

/-- The pair of round `k` (in `v + 31`): `h := SCH[2k]`, `r := SCH[2k+1]` into `v + 28`,
`v + 29`. -/
def loadPair (t v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 33) (v + 31) (v + 31)) <| .seq (.load (v + 28) (d + 28) (v + 33)) <|
    .seq (.alu .add (v + 34) (v + 33) (t + 4)) (.load (v + 29) (d + 28) (v + 34))

/-- **One round** of the loop over the schedule (round `k` in `v + 31`): unless the run has
declined, load the pair `(h, r) = SCH[2k], SCH[2k+1]`, `Prefix`, and `Send` unless the prefix
declined. -/
def Procs.round (t a v d : ℕ) : Stmt :=
  .ite (v + 4)
    (.seq (loadPair t v d) <| .seq (P.prefixStep t v d) <|
      .ite (v + 4) (P.send t a v d) .skip)
    .skip

/-- **The loop over the schedule**: the rounds `k = 0, …, len - 1` (`k` in `v + 31`, the loop
flag in `v + 32`, `len` in `v + 27`, the constant `1` in `t + 4`). -/
def Procs.roundLoop (t a v d : ℕ) : Stmt :=
  .seq (.const (v + 31) 0) <| .seq (.alu .lt (v + 32) (v + 31) (v + 27)) <|
  .loop (v + 32) <|
    .seq (P.round t a v d) <| .seq (.alu .add (v + 31) (v + 31) (t + 4)) <|
      .alu .lt (v + 32) (v + 31) (v + 27)

/-- The rounds and the names, after the tables. -/
def Procs.batchesRun (t a v d : ℕ) : Stmt :=
  .seq (P.roundLoop t a v d) (.ite (v + 4) (P.namesPass t v d) .skip)

/-- The threshold test `r₀ < ⌊L / 16⌋` (`L` in `v + 26`) into `v + 34`; only the constants
`16` and `r₀ = 2^14` occur. -/
def thresh (v : ℕ) : Stmt :=
  .seq (.const (v + 30) 16) <| .seq (.alu .div (v + 30) (v + 26) (v + 30)) <|
  .seq (.const (v + 33) r₀) (.alu .lt (v + 34) (v + 33) (v + 30))

/-- **`Batches(G, W, P, N)`** on the machine: `L = ⌊log₂ N⌋`; the threshold test
`r₀ < ⌊L / 16⌋` (only the constants `16` and `r₀ = 2^14` occur before it); after it, the table
of powers (`L + 1` cells) and the schedule (`2 L` cells), the rounds, and the names. -/
def Procs.batches (t a v d : ℕ) : Stmt :=
  .seq (P.logPass t v) <| .seq (thresh v) <|
  .ite (v + 34)
    (.seq (.alu .add (v + 30) (v + 26) (t + 4)) <| .scope (d + 27) (v + 30) <|
      .seq (P.powTab t v d) <|
      .seq (.alu .add (v + 30) (v + 26) (v + 26)) <| .scope (d + 28) (v + 30) <|
      .seq (P.schedGen t v d) <| P.batchesRun t a v d)
    (.const (v + 4) 0)

/-- The start of side `i` in `VS` into `v + 21`, its order `N` into `v + 20` and `N + 1` into
`v + 23` (`n` in `t`, `|V₀|` in `v + 22`, `1` in `t + 4`). -/
def sideSetup (i t v : ℕ) : Stmt :=
  if i = 0 then
    .seq (.const (v + 21) 0) <| .seq (.alu .mul (v + 20) (v + 22) (t + 4)) <|
      .alu .add (v + 23) (v + 20) (t + 4)
  else
    .seq (.alu .mul (v + 21) (v + 22) (t + 4)) <| .seq (.alu .sub (v + 20) t (v + 22)) <|
      .alu .add (v + 23) (v + 20) (t + 4)

/-- **One side** `S = V_i` (`Name`, the loop body over the two sides): the scopes of `QV`
(`N` cells) and `QO` (`N + 1` cells); the preparation of the side with its tests; `Batches`
if they pass; then the marks of the side are cleared. -/
def Procs.side (i t a v d : ℕ) : Stmt :=
  .seq (sideSetup i t v) <|
  .seq (.scope (d + 25) (v + 20) <| .scope (d + 26) (v + 23) <|
    .seq (P.sidePrep t a v d) <| .ite (v + 4) (P.batches t a v d) .skip) <|
  P.clearSide t v d

/-- **The comparison** of the compared data with those of the reference block:
`ok := (flag = flag_ref) ∧ (flag = 0 ∨ (d + 7)[1..2] = (dref + 7)[1..2])`. -/
def compare (v d vref dref : ℕ) : Stmt :=
  .seq (.alu .eq (v + 5) (v + 4) (vref + 4)) <|
  .ite (v + 5)
    (.ite (v + 4)
      (.seq (.const (v + 40) 1) <| .seq (.const (v + 41) 2) <|
        .seq (.load (v + 42) (d + 7) (v + 40)) <| .seq (.load (v + 43) (dref + 7) (v + 40)) <|
        .seq (.alu .eq (v + 44) (v + 42) (v + 43)) <|
        .seq (.load (v + 42) (d + 7) (v + 41)) <| .seq (.load (v + 43) (dref + 7) (v + 41)) <|
        .seq (.alu .eq (v + 45) (v + 42) (v + 43)) <|
        .alu .mul (v + 5) (v + 44) (v + 45))
      .skip)
    .skip

/-- The stages of the naming on the allocated arrays: the sides pass and the outer test, the
side `0`, the side `1` if the first one returned names, the compared data on success, and the
comparison. -/
def Procs.namingBody (t a v d vref dref : ℕ) : Stmt :=
  .seq (P.sidesPass t a v d) <|
  .seq (.ite (v + 4)
    (.seq (P.side 0 t a v d) <|
      .ite (v + 4)
        (.seq (P.side 1 t a v d) <| .ite (v + 4) (P.recordPass t a v d) .skip)
        .skip)
    .skip) <|
  compare v d vref dref

/-- **The naming by sides** (`Name(G)`, def::sides) inside the block of the dense branch: the
five arrays `VS`, `mB`, `mB0`, `um`, `seen` of `n` cells, and the stages. -/
def Procs.naming (t a v d vref dref : ℕ) : Stmt :=
  .scope (d + 20) t <| .scope (d + 21) t <| .scope (d + 22) t <| .scope (d + 23) t <|
    .scope (d + 24) t <| P.namingBody t a v d vref dref

end GraphLinear.NamingMachine
