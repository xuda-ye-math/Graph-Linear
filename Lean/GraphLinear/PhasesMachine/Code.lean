import GraphLinear.BlocksMachine.Contracts
import GraphLinear.Dense.Instances

/-!
# The code of the new second procedure on the word RAM

The routine `second Pr BP naming loc t a v d vref dref k` (the routine of
`DriverV2.SecondSpecV`): the scales and the block of the dense branch, the naming by sides with
its comparison; on a failed comparison it rejects, on a declined naming it continues; otherwise
the phases (components def::phases): the global colours `sigRank`, the capacity arrays, the
preparation, the start (three rounds and `Thin`) and the loop of the `b n` turns. A turn logs
and tests `(u_i, h_i)`, runs `Cut`, the components, the histogram with its test and the records
(the removed set as a local instance, its dense completion with one local call per component,
the placement into the labelling, the restriction to the survivors). The routines given by
their contracts are the fields of `Procs` (`prep`, `comps`, `hist`, `pieces`, `restrict`), of
the block operations (`BlocksMachine.Procs`), the naming and the local canonization `loc`; the
rest is written here.
-/

namespace GraphLinear.PhasesMachine

open Structured Routines BlocksMachine

/-- The routines of the phases given by their contracts. -/
structure Procs where
  /-- `prep t a v d`: the compact `J` on `V`, the compact colours, the active set, the names in
  the labelling, `off`, `pos`. -/
  prep : ℕ → ℕ → ℕ → ℕ → Stmt
  /-- `comps v d`: the components of the cut matrix ignoring loops (breadth-first search). -/
  comps : ℕ → ℕ → Stmt
  /-- `hist v d dref`: the sorted component orders written into the log and compared. -/
  hist : ℕ → ℕ → ℕ → Stmt
  /-- `pieces v d`: the removed set, the edge list and the colours of its local instance. -/
  pieces : ℕ → ℕ → Stmt
  /-- `restrict v d`: the restriction to the survivors, in place. -/
  restrict : ℕ → ℕ → Stmt

/-- **The log of `(u, h)`** at `pos`, compared with the reference log at the same position:
`ok := ok · [REF[pos] = u] · [REF[pos + 1] = h]`; `pos := pos + 2`. Ten operations. -/
def logAct (v d dref : ℕ) : Stmt :=
  .seq (.store (d + 100) (v + 200) (v + 1000)) <|
  .seq (.load (v + 205) (dref + 100) (v + 200)) <|
  .seq (.alu .eq (v + 206) (v + 205) (v + 1000)) <|
  .seq (.alu .mul (v + 5) (v + 5) (v + 206)) <|
  .seq (.alu .add (v + 200) (v + 200) (v + 204)) <|
  .seq (.store (d + 100) (v + 200) (v + 1001)) <|
  .seq (.load (v + 205) (dref + 100) (v + 200)) <|
  .seq (.alu .eq (v + 206) (v + 205) (v + 1001)) <|
  .seq (.alu .mul (v + 5) (v + 5) (v + 206)) <|
  .alu .add (v + 200) (v + 200) (v + 204)

/-- **The histogram of an empty phase**: the count `0` at `pos`, compared. Six operations. -/
def emptyHist (v d dref : ℕ) : Stmt :=
  .seq (.const (v + 207) 0) <|
  .seq (.store (d + 100) (v + 200) (v + 207)) <|
  .seq (.load (v + 205) (dref + 100) (v + 200)) <|
  .seq (.alu .eq (v + 206) (v + 205) (v + 207)) <|
  .seq (.alu .mul (v + 5) (v + 5) (v + 206)) <|
  .alu .add (v + 200) (v + 200) (v + 204)

/-- **The end of a turn**: `t := 2 t`, `i := i + 1`, the loop flag `[i < b n] · ok`. Four
operations. -/
def turnEnd (v : ℕ) : Stmt :=
  .seq (.alu .add (v + 1002) (v + 1002) (v + 1002)) <|
  .seq (.alu .add (v + 201) (v + 201) (v + 204)) <|
  .seq (.alu .lt (v + 203) (v + 201) v) <|
  .alu .mul (v + 203) (v + 203) (v + 5)

/-- **The placement of the removed vertices**: `OUT[ORIG[RL[b]]] := off + PI[b]` for `b < r`,
with `PI` the labelling `dR + 9 = d + 509` of the local run. At most `9 r + 4` operations. -/
def place (v d : ℕ) : Stmt :=
  forLoop (v + 1210) (v + 208) (v + 1211) (v + 204) <|
    .seq (.load (v + 1212) (d + 111) (v + 1210)) <|
    .seq (.load (v + 1213) (d + 101) (v + 1212)) <|
    .seq (.load (v + 1214) (d + 509) (v + 1210)) <|
    .seq (.alu .add (v + 1215) (v + 202) (v + 1214)) <|
    .store (d + 9) (v + 1213) (v + 1215)

/-- **The local run on the removed set** (order `r` in `v + 208`, `2 m_R` in `v + 209`, the
edge list in `EDG = d + 113`, the colours in `RCOL = d + 112`), with the local canonization
routine `loc`: the incidence lists of the local instance at `tR = v + 2000`, `aR = d + 400`
(`Incidence.build`), the scales and the block of the dense branch at `vR = v + 2200`,
`dR = d + 500` (`Dense.denseInit`, `Dense.denseAlloc`), the residual input without names
(`vR + 6 := 0`, the marks `1`, the colours), the components (`Dense.compStage`), the completion
with one local call per component (`Dense.complete`), and the placement into the labelling. -/
def localRun (loc : ℕ → ℕ → Stmt) (v d : ℕ) : Stmt :=
  .seq (.alu .mul (v + 2000) (v + 208) (v + 204)) <|
  .seq (.alu .mul (v + 2001) (v + 209) (v + 204)) <|
  .seq (.const (v + 2004) 1) <|
  .scope (d + 400) (v + 2001) <|
  .seq (forLoop (v + 1220) (v + 2001) (v + 1221) (v + 204)
    (.seq (.load (v + 1222) (d + 113) (v + 1220)) (.store (d + 400) (v + 1220) (v + 1222)))) <|
  Incidence.build (v + 2000) (d + 400) <|
  .seq (Dense.denseInit (v + 2000) (v + 2200)) <|
  Dense.denseAlloc (v + 2000) (v + 2200) (d + 500) <|
  .seq (.const (v + 2206) 0) <|
  .seq (Dense.fillArr (v + 2000) (v + 2200) (d + 504) 1) <|
  .seq (Dense.copyArr (v + 2000) (v + 2200) (d + 112) (d + 500)) <|
  .seq (Dense.compStage (v + 2000) (d + 400) (v + 2200) (d + 500)) <|
  .seq (Dense.complete loc (v + 2000) (d + 400) (v + 2200) (d + 500)) <|
  place v d

/-- **The records of a phase** after a passed histogram test: the removed set and its local
instance, the local run when it is not empty, the restriction to the survivors. -/
def records (Pr : Procs) (loc : ℕ → ℕ → Stmt) (v d : ℕ) : Stmt :=
  .seq (Pr.pieces v d) <|
  .seq (.ite (v + 208) (localRun loc v d) .skip) <|
  Pr.restrict v d

/-- **The work of a non-empty phase** after a passed test of `(u, h)`: `Cut` (stage block
`vS = v + 1000`, scratch `eS = d + 200`), the components, the histogram with its test, and the
records when the test passed. -/
def work (Pr : Procs) (BP : BlocksMachine.Procs) (loc : ℕ → ℕ → Stmt) (v d dref : ℕ) : Stmt :=
  .seq (cutStage BP (v + 1000) (d + 200) (d + 104) (d + 105) (d + 102) (d + 106) (d + 107)
    (d + 103)) <|
  .seq (Pr.comps v d) <|
  .seq (Pr.hist v d dref) <|
  .ite (v + 5) (records Pr loc v d) .skip

/-- **One turn of the phase loop** (phase `i`, `t = 2^i`): the log and test of `(u, h)`; if it
passed, the work of the phase, or the histogram of an empty phase; the end of the turn. -/
def turn (Pr : Procs) (BP : BlocksMachine.Procs) (loc : ℕ → ℕ → Stmt) (v d dref : ℕ) : Stmt :=
  .seq (logAct v d dref) <|
  .seq (.ite (v + 5) (.ite (v + 1000) (work Pr BP loc v d dref) (emptyHist v d dref)) .skip) <|
  turnEnd v

/-- **The start of the phases**: three rounds on the compact `J` (`COL → T1 → T2 → COLP`), then
`Thin` into the rows `OFFA`, `ADJA` with the kept colours into `COL`, and `h := ` its ones. -/
def startStage (BP : BlocksMachine.Procs) (v d : ℕ) : Stmt :=
  .seq (BP.roundStage (v + 1000) (d + 216) (d + 114) (d + 115) (d + 102) (d + 117)) <|
  .seq (BP.roundStage (v + 1000) (d + 216) (d + 114) (d + 115) (d + 117) (d + 118)) <|
  .seq (BP.roundStage (v + 1000) (d + 216) (d + 114) (d + 115) (d + 118) (d + 116)) <|
  .seq (thinStage BP (v + 1000) (d + 200) (d + 114) (d + 115) (d + 116) (d + 104) (d + 105)
    (d + 102)) <|
  .alu .mul (v + 1001) (v + 1003) (v + 204)

/-- The sizes of the capacity arrays: `1` in `v + 204`, `4 m`, `8 m`, `logCap n` in
`v + 210, v + 211, v + 212` (`n` in `t`, `2 m` in `t + 1`, `b n` in `v`). Nine operations. -/
def sizes (t v : ℕ) : Stmt :=
  .seq (.const (v + 204) 1) <|
  .seq (.alu .add (v + 210) (t + 1) (t + 1)) <|
  .seq (.alu .add (v + 211) (v + 210) (v + 210)) <|
  .seq (.alu .add (v + 212) v v) <| .seq (.alu .add (v + 212) (v + 212) v) <|
  .seq (.alu .add (v + 212) (v + 212) t) <| .seq (.alu .add (v + 212) (v + 212) t) <|
  .alu .add (v + 212) (v + 212) (v + 204)

/-- The capacity arrays with the variables that hold their sizes. -/
def capSizes (t v d : ℕ) : List (ℕ × ℕ) :=
  [(d + 100, v + 212), (d + 101, t), (d + 102, t), (d + 103, t), (d + 104, v + 3),
    (d + 105, v + 210), (d + 106, v + 3), (d + 107, v + 211), (d + 108, t), (d + 109, v + 3),
    (d + 110, t), (d + 111, t), (d + 112, t), (d + 113, v + 211), (d + 114, v + 3),
    (d + 115, t + 1), (d + 116, t), (d + 117, t), (d + 118, t)]

/-- The start of the loop: `t := 1`, `i := 0`, the loop flag `[0 < b n]`. -/
def loopInit (v : ℕ) : Stmt :=
  .seq (.const (v + 1002) 1) <| .seq (.const (v + 201) 0) <| .alu .lt (v + 203) (v + 201) v

/-- The body of the phases: the preparation, the start, the loop of the `b n` turns. -/
def phaseBody (Pr : Procs) (BP : BlocksMachine.Procs) (loc : ℕ → ℕ → Stmt) (t a v d dref : ℕ) :
    Stmt :=
  .seq (Pr.prep t a v d) <| .seq (startStage BP v d) <| .seq (loopInit v) <|
  .loop (v + 203) (turn Pr BP loc v d dref)

/-- **The phases** after a successful naming: the global colours `sigRank` (`Dense.compStage`
on the block of the naming), the capacity arrays, the body; the continuation `k` runs when every
test passed, inside the scopes; otherwise reject. -/
def phases (Pr : Procs) (BP : BlocksMachine.Procs) (loc : ℕ → ℕ → Stmt) (t a v d dref : ℕ)
    (k : Stmt) : Stmt :=
  .seq (Dense.compStage t a v d) <| .seq (sizes t v) <|
  scopes (capSizes t v d) <|
  .seq (phaseBody Pr BP loc t a v d dref) <| .ite (v + 5) k (reject (v + 14))

/-- **The new second procedure on the word RAM** (`second t a v d vref dref k`, the routine of
`DriverV2.SecondSpecV`): the scales and the block of the dense branch, the naming by sides with
its comparison (`ok` in `v + 5`); on a failed comparison reject; on a declined naming continue
(flag `0`); otherwise the phases. -/
def second (Pr : Procs) (BP : BlocksMachine.Procs)
    (naming : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) (loc : ℕ → ℕ → Stmt)
    (t a v d vref dref : ℕ) (k : Stmt) : Stmt :=
  .seq (Dense.denseInit t v) <| Dense.denseAlloc t v d <|
  .seq (naming t a v d vref dref) <|
  .ite (v + 5) (.ite (v + 4) (phases Pr BP loc t a v d dref k) k) (reject (v + 14))

end GraphLinear.PhasesMachine
