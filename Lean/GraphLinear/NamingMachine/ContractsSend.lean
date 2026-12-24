import GraphLinear.NamingMachine.ContractsSide
import GraphLinear.NamingMachine.SendLists
import GraphLinear.NamingMachine.Code

/-!
# The contracts of the passes of the send, of all routines and of the send

The four passes of the send (`RetireSpec`, `ScanPairsSpec`, `BuildFamSpec`, `WriteCellsSpec`),
the contracts of all routines given by their contracts (`Contracts`), and the contract of the
written send (`SendSpec`): after a prefix with the batch `S`, the send declines exactly when
`Send` declines; otherwise the new state is on the machine, `seen` is zero again, and the cost
is at most `500 (nq + sendWork X S)`.
-/

namespace GraphLinear.NamingMachine

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open Naming (sideOf sideSet schedule prefixCells sendWork)
open scoped Classical

variable {n : ℕ}

/-- The static facts read by the passes of a send: the incidence lists, the separation, the
word conditions, the edge list. -/
structure Inner (w t a v d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (σ : HState) :
    Prop where
  rows : HasRows t a n (Incidence.vals es) σ
  sep : Dense.Sep t a v d
  words : Dense.Words w n
  edges : IsEdgeList X es

/-- **The retirement** of the batch: for the eligible cells `j < jcut` (the test
`2^r |C| ≤ N` with `2^r` in `v + 38`; `13` per cell) and their vertices `x`: `um[x] := 0`,
`D += off[x+1] - off[x]` (`10` per vertex); `|U| -= |S|`; the test `N ≤ 32 |U ∖ S|` into the
flag. About `13 jcut + 10 |S| + 15` operations. -/
def RetireSpec (retire : ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t a v d n r N h r' : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (W : Finset (Fin n))
    (st : Naming.State n) (ls : CellsL n) (S : Naming.Cells n) (σ : HState),
    Ins w t a v d n X es r σ → BCtx v d N σ → StAtL v d st ls σ → Naming.Inv W st → N ≤ n →
    prefixCells N h r' st.Q = some S → PrefAt v N r' ls S σ →
    WP w (retire t a v d) (fun c τ => c ≤ 20 * (ls.length + Naming.size S + 2) ∧
      τ.var (v + 4) = (if (Naming.send X N st.U S).isSome then 1 else 0) ∧
      τ.arr (d + 23) =
        (List.ofFn fun x : Fin n => if x ∈ st.U \ Naming.verts S then 1 else 0) ∧
      τ.var (v + 24) = #(st.U \ Naming.verts S) ∧
      τ.var (v + 40) = ∑ x ∈ Naming.verts S, deg X x ∧
      Frm (fun x => x = v + 4 ∨ x = v + 24 ∨ v + 40 ≤ x ∧ x < v + 60) (· = d + 23) σ τ) σ

/-- **The scan of the rows of the batch** (`incidL`, `recvL`): for the cell `i` of `S`, every
sender `x` and every entry `y` of its row with `um[y] = 1`: if `seen[y] = 0` then
`seen[y] := nr + 1`, `RV[nr] := y`, `nr += 1`; then `PL[np] := seen[y] - 1`, `PC[np] := i`,
`np += 1` (`17` per entry, `8` per sender, `13` per cell scanned). About
`13 jcut + 8 |S| + 17 D + 10` operations; `nr ≤ np ≤ D` (`SendLinks.length_incidL_le`), so the
arrays of `D` cells suffice; `seen` is zero outside the receivers afterwards. The bounds `N ≤ n`
and `nq ≤ N` make the cell indices words: without them `2^w` empty eligible cells before a cell
with one sender force the index `2^w` into `PC`. -/
def ScanPairsSpec (scanPairs : ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t a v d n N r' : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (U : Finset (Fin n))
    (ls : CellsL n) (S : Naming.Cells n) (σ : HState), N ≤ n → ls.length ≤ N →
    Inner w t a v d n X es σ → σ.var (v + 20) = N → PrefAt v N r' ls S σ → WF ls →
    σ.var (v + 25) = ls.length →
    (σ.arr (d + 25)).take ls.flatten.length = cellVals ls →
    (σ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls) →
    σ.arr (d + 23) = (List.ofFn fun x : Fin n => if x ∈ U \ Naming.verts S then 1 else 0) →
    σ.arr (d + 24) = List.replicate n 0 →
    σ.var (v + 40) = ∑ x ∈ Naming.verts S, deg X x →
    (∀ i, 30 ≤ i → i ≤ 32 → (σ.arr (d + i)).length = σ.var (v + 40)) →
    WP w (scanPairs t a v d) (fun c τ =>
      c ≤ 30 * (ls.length + Naming.size S + σ.var (v + 40) + 1) ∧
      τ.var (v + 41) = (recvL (rowsOf es) (inSet (U \ Naming.verts S))
        (batchVals N r' ls (σ.var (v + 35)))).length ∧
      τ.var (v + 42) = (incidL (rowsOf es) (inSet (U \ Naming.verts S))
        (batchVals N r' ls (σ.var (v + 35)))).length ∧
      τ.var (v + 43) = τ.var (v + 41) + 1 ∧
      (τ.arr (d + 30)).take (τ.var (v + 42)) =
        pairLocs (rowsOf es) (inSet (U \ Naming.verts S)) (batchVals N r' ls (σ.var (v + 35))) ∧
      (τ.arr (d + 31)).take (τ.var (v + 42)) =
        (incidL (rowsOf es) (inSet (U \ Naming.verts S))
          (batchVals N r' ls (σ.var (v + 35)))).map Prod.snd ∧
      (τ.arr (d + 32)).take (τ.var (v + 41)) =
        recvL (rowsOf es) (inSet (U \ Naming.verts S)) (batchVals N r' ls (σ.var (v + 35))) ∧
      (∀ y, y < n → y ∉ recvL (rowsOf es) (inSet (U \ Naming.verts S))
          (batchVals N r' ls (σ.var (v + 35))) → (τ.arr (d + 24))[y]? = some 0) ∧
      Frm (fun x => v + 41 ≤ x ∧ x < v + 60) (fun B => B = d + 24 ∨ d + 30 ≤ B ∧ B ≤ d + 32)
        σ τ) σ

/-- **The family of the words** from the sort of the pairs by the local index (`OUT` in
`d + 35` is `sortIdx PL nr np`, the block ends in `d + 34`): `E[k] := PC[OUT[k]]` (`k < np`,
`6` each), `OFF[0] := 0`, `OFF[j + 1] := C[j]` (`j < nr`, `6` each). About
`6 np + 6 nr + 12` operations. With the lists of the scan the result is the family and its
offsets (`SendLinks.famL_flatten_eq`, `SendLinks.off_keyed_eq`). -/
def BuildFamSpec (buildFam : ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t v d nr np : ℕ) (PL PC : List ℕ) (σ : HState),
    σ.var (v + 41) = nr → σ.var (v + 42) = np → σ.var (t + 4) = 1 →
    (t + 5 ≤ v ∨ v + 200 ≤ t) → np + nr + 2 < 2 ^ w → (∀ k < np, PL.getD k 0 < nr) →
    σ.arr (d + 35) = sortIdx (fun k => PL.getD k 0) nr np →
    σ.arr (d + 34) =
      tab nr (fun c => Incidence.off (keyed (fun k => PL.getD k 0) (List.range np)) (c + 1)) →
    (σ.arr (d + 31)).take np = PC.take np → PC.length = np →
    (σ.arr (d + 36)).length = np → (σ.arr (d + 37)).length = nr + 1 →
    WP w (buildFam t v d) (fun c τ => c ≤ 10 * (np + nr + 2) ∧
      τ.arr (d + 36) = (sortIdx (fun k => PL.getD k 0) nr np).map (fun k => PC.getD k 0) ∧
      τ.arr (d + 37) =
        tab (nr + 1) (fun j => if j = 0 then 0 else
          Incidence.off (keyed (fun k => PL.getD k 0) (List.range np)) j) ∧
      Frm (fun x => v + 46 ≤ x ∧ x < v + 60) (fun B => B = d + 36 ∨ B = d + 37) σ τ) σ

/-- **The new cells** from the sort of the receivers by the rank of the word (`OUT₂` in `d + 41`
is `sortIdx RES nr nr`, the block ends in `d + 40`): `QV[k] := RV[OUT₂[k]]` (`k < nr`, `6`
each), the offsets of the nonempty blocks into `QO` and their number into `v + 25` (`10` per
rank); then `seen[RV[k]] := 0` (`k < nr`, `5` each). About `21 nr + 15` operations. -/
def WriteCellsSpec (writeCells : ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t v d n nr : ℕ) (RV RES : List ℕ) (σ : HState),
    σ.var (v + 41) = nr → σ.var (t + 4) = 1 → (t + 5 ≤ v ∨ v + 200 ≤ t) →
    nr + 2 < 2 ^ w → (∀ k < nr, RES.getD k 0 < nr) → RES.length = nr → RV.length = nr →
    (∀ y ∈ RV, y < n) → RV.Nodup →
    σ.arr (d + 38) = RES → (σ.arr (d + 32)).take nr = RV →
    σ.arr (d + 41) = sortIdx (fun k => RES.getD k 0) nr nr →
    σ.arr (d + 40) =
      tab nr (fun c => Incidence.off (keyed (fun k => RES.getD k 0) (List.range nr)) (c + 1)) →
    nr ≤ (σ.arr (d + 25)).length → nr + 1 ≤ (σ.arr (d + 26)).length →
    (σ.arr (d + 24)).length = n →
    (∀ y < n, y ∉ RV → (σ.arr (d + 24))[y]? = some 0) →
    WP w (writeCells t v d) (fun c τ => c ≤ 30 * nr + 20 ∧
      (∃ cl : List (List ℕ), cl = ((List.range nr).map fun k =>
          RV.filter fun y => RES.getD (RV.idxOf y) 0 = k).filter (· ≠ []) ∧
        τ.var (v + 25) = cl.length ∧
        (τ.arr (d + 25)).take nr = cl.flatten ∧
        (τ.arr (d + 26)).take (cl.length + 1) = tab (cl.length + 1) (offs cl)) ∧
      τ.arr (d + 24) = List.replicate n 0 ∧
      Frm (fun x => x = v + 25 ∨ v + 46 ≤ x ∧ x < v + 60)
        (fun B => B = d + 24 ∨ B = d + 25 ∨ B = d + 26) σ τ) σ

/-- The contracts of the routines of the naming. -/
structure Contracts (P : Procs) : Prop where
  sidesPass : SidesPassSpec P.sidesPass
  sidePrep : SidePrepSpec P.sidePrep
  logPass : LogPassSpec P.logPass
  powTab : PowTabSpec P.powTab
  schedGen : SchedGenSpec P.schedGen
  prefixStep : PrefixStepSpec P.prefixStep
  retire : RetireSpec P.retire
  scanPairs : ScanPairsSpec P.scanPairs
  buildFam : BuildFamSpec P.buildFam
  writeCells : WriteCellsSpec P.writeCells
  namesPass : NamesPassSpec P.namesPass
  clearSide : ClearSideSpec P.clearSide
  recordPass : RecordPassSpec P.recordPass

/-- **The contract of the send** (the written code `Procs.send`): after a prefix with the batch
`S`, the send declines exactly when `Send` declines; otherwise the new state is on the machine;
`seen` is zero again and `um` vanishes outside the unused set. With `D = ∑_{x ∈ S} deg x`,
`nr ≤ np ≤ D` and at most `nq` cells in `S`, the count is: retire `20 (nq + |S| + 2)`; scopes
`3 (D + 1)`; scan `30 (nq + |S| + D + 1)`; `sortIdxProg` `23 np + 7 nr + 18`; scopes
`np + nr + 3`; `buildFam` `10 (np + nr + 2)`; scope `nr + 1`; `listRankBody`
`161 (nr + np + nq + 1)`; `sortIdxProg` `30 nr + 18`; `writeCells` `30 nr + 20`; the test `1`:
in all at most `211 nq + 50 |S| + 468 D + 315 ≤ 500 (nq + sendWork X S)`. The peak of cells is
`44 D + 16 |S| + 20 ≤ 100 (n + m + 1)`. -/
def SendSpec (send : ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t a v d n r N h r' : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (W : Finset (Fin n))
    (st : Naming.State n) (ls : CellsL n) (S : Naming.Cells n) (σ : HState),
    Ins w t a v d n X es r σ → BCtx v d N σ → StAtL v d st ls σ → Naming.Inv W st →
    #W ≤ N → N ≤ n → σ.arr (d + 24) = List.replicate n 0 →
    prefixCells N h r' st.Q = some S → PrefAt v N r' ls S σ →
    WP w (send t a v d) (fun c τ => c ≤ 500 * (ls.length + sendWork X S) ∧
      τ.var (v + 4) = (if (Naming.send X N st.U S).isSome then 1 else 0) ∧
      (∀ st', Naming.send X N st.U S = some st' → StAt v d st' τ) ∧
      τ.arr (d + 24) = List.replicate n 0 ∧
      (∀ x : Fin n, x ∉ st.U → (τ.arr (d + 23))[x.val]? = some 0) ∧
      Frm (fun x => x = v + 4 ∨ x = v + 24 ∨ x = v + 25 ∨ v + 40 ≤ x ∧ x < v + 200)
        (fun B => d + 23 ≤ B ∧ B ≤ d + 26 ∨ d + 30 ≤ B ∧ B < d + 100) σ τ) σ

end GraphLinear.NamingMachine
