import GraphLinear.Structured.ForLoop
import GraphLinear.Structured.Scopes

/-!
# The program of the dense branch

The second procedure on the word RAM (refinement def::select, propagation def::steps, records
prop::residual), from the incidence lists of the working graph to the labelling array of the
residual completion, in recording mode and in comparison mode against the block of an earlier
run.

The routines of the stages are parameters (`Procs`): the scales, a refinement by a marked set,
the size test and the choice of the cells of the selection loop, the start and one step of the
propagation phase, the final naming, the components of the remaining vertices, and the
completion with a local canonization routine.

Written here: the allocation of the block (`denseAlloc`), filling and copying an array
(`fillArr`, `copyArr`), the selection phase (`selectPhase`: two full rounds, the start scale and
the loop of `selectRound`), the checks of the flag, of a size and of the histogram against the
compared data (`chkFlag`, `chkSize`, `chkHist`), the loop of the `b` steps (`propLoop`), the
part after the steps (`finalPart`), the stages on the allocated block (`denseBody`) and the
branch `dense`, which runs its continuation unless a check failed and rejects otherwise.

The compared data are read from the block `vref`, `dref`: the own block of the run when it
records, the block of the first graph when it compares.
-/

namespace GraphLinear.Dense

open Machine Structured

/-- The routines of the stages of the dense branch. The variables of the incidence lists have
the base `t` and their arrays the base `a`; the block of the branch has the variable base `v`
and the array base `d`. -/
structure Procs where
  /-- `denseInit t v`: the scales `b n`, `ℓ n`, `b n + 1`, `n + 1` into `v, …, v + 3`. -/
  denseInit : ℕ → ℕ → Stmt
  /-- `refineStage t a v e s mk o`: the refinement of the colouring in the array `s` by the set
  marked in the array `mk`, into the array `o`, with the scratch arrays `e, …, e + 59`. -/
  refineStage : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt
  /-- `sizeTest t v e s zv x`: the size test of the colouring in `s` at the scale in the variable
  `zv`, into the variable `x`, with the scratch array `e`. -/
  sizeTest : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt
  /-- `pickCells t a v e s zv mk x`: the choice of the cells of the colouring in `s` at the scale
  in `zv`: the success bit into `x` and the indicator of the selected set into `mk`, with the
  scratch arrays `e, e + 1, e + 2`. -/
  pickCells : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt
  /-- `initProp t v d`: the start of the propagation phase. -/
  initProp : ℕ → ℕ → ℕ → Stmt
  /-- `propStep t a v d`: one step of the propagation phase. -/
  propStep : ℕ → ℕ → ℕ → ℕ → Stmt
  /-- `finalStage t a v d`: the final naming. -/
  finalStage : ℕ → ℕ → ℕ → ℕ → Stmt
  /-- `compStage t a v d`: the global colours, the components of the remaining vertices and
  the table of their histogram. -/
  compStage : ℕ → ℕ → ℕ → ℕ → Stmt
  /-- `complete loc t a v d`: the completion, with the local canonization routine `loc`. -/
  complete : (ℕ → ℕ → Stmt) → ℕ → ℕ → ℕ → ℕ → Stmt

/-! ### The allocation of the block -/

/-- The allocation of the block: fourteen arrays, of `n` cells each except the sizes
(`b n + 1` cells), the table of the histogram and the offsets of the components (`n + 1`
cells). -/
def denseAlloc (t v d : ℕ) (k : Stmt) : Stmt :=
  .scope d t <| .scope (d + 1) t <| .scope (d + 2) t <| .scope (d + 3) t <|
  .scope (d + 4) t <| .scope (d + 5) t <| .scope (d + 6) t <| .scope (d + 7) (v + 2) <|
  .scope (d + 8) (v + 3) <| .scope (d + 9) t <| .scope (d + 10) t <| .scope (d + 11) t <|
  .scope (d + 12) t <| .scope (d + 13) (v + 3) k

/-- The arrays of the block, the most recent first. -/
def blockArrays (d : ℕ) : List ℕ :=
  [d + 13, d + 12, d + 11, d + 10, d + 9, d + 8, d + 7, d + 6, d + 5, d + 4, d + 3, d + 2, d + 1,
    d]

/-- The arrays of the block with the variables that hold their sizes. -/
def blockSizes (t v d : ℕ) : List (ℕ × ℕ) :=
  [(d, t), (d + 1, t), (d + 2, t), (d + 3, t), (d + 4, t), (d + 5, t), (d + 6, t),
    (d + 7, v + 2), (d + 8, v + 3), (d + 9, t), (d + 10, t), (d + 11, t), (d + 12, t),
    (d + 13, v + 3)]

theorem denseAlloc_eq (t v d : ℕ) (k : Stmt) :
    denseAlloc t v d k = scopes (blockSizes t v d) k := rfl

/-! ### The selection phase -/

/-- `A[i] := c` for `i < n` (`n` in the variable `t`, the constant `1` in `t + 4`). -/
def fillArr (t v A c : ℕ) : Stmt :=
  .seq (.const (v + 20) c) (forLoop (v + 21) t (v + 22) (t + 4) (.store A (v + 21) (v + 20)))

/-- `B[i] := A[i]` for `i < n` (`n` in the variable `t`, the constant `1` in `t + 4`). -/
def copyArr (t v A B : ℕ) : Stmt :=
  forLoop (v + 21) t (v + 22) (t + 4)
    (.seq (.load (v + 20) A (v + 21)) (.store B (v + 21) (v + 20)))

/-- `x := min a b`, with the flag `f` and the constant `1` in `one`. -/
def minStmt (x a b f one : ℕ) : Stmt :=
  .seq (.alu .lt f a b) (.ite f (.alu .mul x a one) (.alu .mul x b one))

/-- One round of the selection loop at the scale `z` (variable `v + 10`): the size test; on
success at the scale `n` the flag `v + 4` is set; otherwise the cells are chosen, the colouring
`d` is refined by the selected set into `d + 1` and copied back, and the scale is squared and
capped at `n`. The loop flag is `v + 12`. -/
def Procs.selectRound (R : Procs) (t a v d : ℕ) : Stmt :=
  .seq (R.sizeTest t v (d + 20) d (v + 10) (v + 11)) <|
  .ite (v + 11)
    (.seq (.alu .lt (v + 13) (v + 10) t) <|
      .ite (v + 13)
        (.seq (.alu .lt (v + 13) (t + 4) (v + 10)) <|
          .ite (v + 13)
            (.seq (R.pickCells t a v (d + 20) d (v + 10) (d + 2) (v + 11)) <|
              .ite (v + 11)
                (.seq (R.refineStage t a v (d + 20) d (d + 2) (d + 1)) <|
                  .seq (copyArr t v (d + 1) d) <|
                  .seq (.alu .mul (v + 13) (v + 10) (v + 10)) <|
                    minStmt (v + 10) t (v + 13) (v + 14) (t + 4))
                (.const (v + 12) 0))
            (.const (v + 12) 0))
        (.seq (.const (v + 4) 1) (.const (v + 12) 0)))
    (.const (v + 12) 0)

/-- The selection phase: two full rounds from the constant colouring (refinements by the whole
vertex set, `Refine.rounds_succ_eq_refineBy`), the start scale `min(n, ℓ⁶)`, and the selection
loop. -/
def Procs.selectPhase (R : Procs) (t a v d : ℕ) : Stmt :=
  .seq (fillArr t v d 0) <| .seq (fillArr t v (d + 2) 1) <|
  .seq (R.refineStage t a v (d + 20) d (d + 2) (d + 1)) <|
  .seq (R.refineStage t a v (d + 20) (d + 1) (d + 2) d) <|
  .seq (.alu .mul (v + 13) (v + 1) (v + 1)) <| .seq (.alu .mul (v + 13) (v + 13) (v + 1)) <|
  .seq (.alu .mul (v + 13) (v + 13) (v + 13)) <|
  .seq (minStmt (v + 10) t (v + 13) (v + 14) (t + 4)) <|
  .seq (.const (v + 4) 0) <| .seq (.const (v + 12) 1) <|
  .loop (v + 12) (R.selectRound t a v d)

/-! ### The checks against the compared data -/

/-- The check of the flag: `ok := (flag = the flag of the compared data)`. -/
def chkFlag (v vref : ℕ) : Stmt := .alu .eq (v + 5) (v + 4) (vref + 4)

/-- The check of a size: `ok := (the number of active vertices = the size of the compared data
at the step counter)`. -/
def chkSize (v dref : ℕ) : Stmt :=
  .seq (.load (v + 14) (dref + 7) (v + 8)) (.alu .eq (v + 5) (v + 14) (v + 7))

/-- One round of the check of the histogram: `ok := ok * (A[i] = B[i])`. -/
def chkHistRound (v d dref : ℕ) : Stmt :=
  .seq (.load (v + 20) (d + 8) (v + 21)) <| .seq (.load (v + 23) (dref + 8) (v + 21)) <|
    .seq (.alu .eq (v + 24) (v + 20) (v + 23)) (.alu .mul (v + 5) (v + 5) (v + 24))

/-- The check of the histogram: `ok := (the tables d + 8 and dref + 8 are equal)`, by a scan
of their `n + 1` cells. -/
def chkHist (t v d dref : ℕ) : Stmt :=
  .seq (.const (v + 5) 1) <| .seq (.alu .add (v + 25) t (t + 4)) <|
    forLoop (v + 21) (v + 25) (v + 22) (t + 4) (chkHistRound v d dref)

/-! ### The steps, the completion and the branch -/

/-- The loop of the `b` steps. Before step `k` the number of active vertices is stored in the
array of the sizes and checked against the compared data; a failed check ends the loop with
`ok = 0`. The loop flag is `v + 12`. -/
def Procs.propLoop (R : Procs) (t a v d dref : ℕ) : Stmt :=
  .seq (.alu .lt (v + 12) (v + 8) v) <|
  .loop (v + 12) <|
    .seq (.store (d + 7) (v + 8) (v + 7)) <| .seq (chkSize v dref) <|
    .ite (v + 5) (.seq (R.propStep t a v d) (.alu .lt (v + 12) (v + 8) v)) (.const (v + 12) 0)

/-- After the `b` steps: the last size is stored and checked; then the final naming, the
components, the check of the histogram and the completion. -/
def Procs.finalPart (R : Procs) (loc : ℕ → ℕ → Stmt) (t a v d dref : ℕ) : Stmt :=
  .seq (.store (d + 7) (v + 8) (v + 7)) <| .seq (chkSize v dref) <|
  .ite (v + 5)
    (.seq (R.finalStage t a v d) <| .seq (R.compStage t a v d) <|
      .seq (chkHist t v d dref) <| .ite (v + 5) (R.complete loc t a v d) .skip)
    .skip

/-- The stages of the branch on the allocated block: the selection phase and the check of the
flag; on success of both, the propagation steps with their checks and the residual completion.
At the end `ok` (the variable `v + 5`) is `0` exactly when a check failed. -/
def Procs.denseBody (R : Procs) (loc : ℕ → ℕ → Stmt) (t a v d vref dref : ℕ) : Stmt :=
  .seq (R.selectPhase t a v d) <| .seq (chkFlag v vref) <|
  .ite (v + 5)
    (.ite (v + 4)
      (.seq (R.initProp t v d) <| .seq (R.propLoop t a v d dref) <|
        .ite (v + 5) (R.finalPart loc t a v d dref) .skip)
      .skip)
    .skip

/-- **The dense branch.** Compute the scales, allocate the block, run the stages, and continue
with `k` unless a check against the compared data failed; then reject. With `vref = v` and
`dref = d` the run records its own data and never rejects. -/
def Procs.dense (R : Procs) (loc : ℕ → ℕ → Stmt) (t a v d vref dref : ℕ) (k : Stmt) : Stmt :=
  .seq (R.denseInit t v) <| denseAlloc t v d <|
    .seq (R.denseBody loc t a v d vref dref) (.ite (v + 5) k (reject (v + 14)))

end GraphLinear.Dense
