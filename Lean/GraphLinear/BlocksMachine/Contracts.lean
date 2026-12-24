import GraphLinear.BlocksMachine.Changes
import GraphLinear.BlocksMachine.Frames
import GraphLinear.Structured.ForLoop

/-!
# The routines of the operations on blocks, their contracts and the stages

`Procs` bundles five routines (one counting round on rows, one block change on a pair form, the
symmetrization of a pair form into rows, the row indices of the entries, the copy of a prefix)
and `Contracts` their contracts: plain statements with an explicit cost, the free cells they
need, the postcondition and the frame `Fr`. From any routines meeting the contracts the stages
`thinStage` (refinement def::thin) and `cutStage` (refinement def::cut) are built; their costs
are `thinCost u h = 2200 (u + h + 1)` and `cutCost t u h = (3200 t + 2200) (u + h + 1)`.
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured

/-! ## The routines and their contracts

**Layout.** A stage owns the variables `v, …, v + 199` and the scratch arrays `e, …, e + 79`.
Interface variables: `v` holds `u`, `v + 1` the number `h` of ones of the input, `v + 2` the
parameter `t` of `Cut`, `v + 3` receives the number of ones of the output. The stages use
`v + 5, …, v + 14` and their own scratch arrays `e, …, e + 15`; the routines below use the
variables `v + 40, …, v + 199` and the scratch arrays `e + 16, …, e + 79` (64 arrays). The
input and output arrays are named by the caller and lie outside `e, …, e + 79`.

The contracts are upper bounds on the number of structured operations, allocations and
zero-fillings included; every routine needs the capacity `σ.used + K (u + h + 1) < 2 ^ w` for
its peak of scratch cells, which also makes every value it writes a word (all values are
points, colours, counts or offsets, at most `max u (2 h)`). -/

/-- The routines of the operations on blocks (all plain statements, scratch arrays in scopes).
-/
structure Procs where
  /-- `roundStage v e OFF ADJ CI CO`: one counting round on the rows at `OFF`, `ADJ` from the
  colours in `CI`; the new colours into `CO`. -/
  roundStage : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt
  /-- `blockStage b v e nI S D Q nO S' D'`: the block change `blockMat b` with the cells of the
  colours in `Q` on the pair form `(nI, S, D)`; the result in pair form `(nO, S', D')`. -/
  blockStage : Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt
  /-- `symStage v e nI S D Q OFF' ADJ' hO`: the symmetrization by the order of the colours in
  `Q` of the pair form `(nI, S, D)`, rebuilt as rows at `OFF'`, `ADJ'`, with its number of ones
  in `hO`. -/
  symStage : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt
  /-- `rowIdx v OFF S`: the row index of every entry of the rows, into `S`. -/
  rowIdx : ℕ → ℕ → ℕ → Stmt
  /-- `copyPre v A B`: copy the first `u` cells of `A` into `B`. -/
  copyPre : ℕ → ℕ → ℕ → Stmt

/-- **One counting round on rows** (refinement def::blocks, lem::monotone: `O(u + h)`). From the
rows of `M` and colours `c` below `u`, the colours `round M univ c` (below `u`) into `CO`, in at
most `600 (u + h + 1)` operations. Realized by: exact copies of the prefixes of `OFF` and `ADJ`,
the colours of the entries, `sortWithinBody` (the sorted colour lists `colLists M c`),
`listRankBody` (their shortlex ranks), `denseRank2Prog` (the dense ranks of (old colour, shortlex
rank)), a copy into `CO`; the link is `round_eq_rankBy`. -/
def RoundSpec (roundStage : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w v e OFF ADJ CI CO u : ℕ) (M : Mat u) (c : Fin u → ℕ) (σ : HState),
    σ.var v = u → σ.var (v + 1) = onesOn M univ → RowsAt M OFF ADJ σ → ColAt c CI σ →
    (∀ x, c x < u) → u ≤ (σ.arr CO).length → CO ≠ OFF → CO ≠ ADJ → CO ≠ CI →
    (∀ B ∈ [OFF, ADJ, CI, CO], B < e ∨ e + 64 ≤ B) → Dead e 64 σ →
    σ.used + 64 * (u + onesOn M univ + 1) < 2 ^ w →
    WP w (roundStage v e OFF ADJ CI CO) (fun k τ => k ≤ 600 * (u + onesOn M univ + 1) ∧
      ColAt (round M univ c) CO τ ∧
      Fr (win v 40 200) (fun B => B = CO ∨ e ≤ B ∧ B < e + 64) σ τ) σ

/-- **One block change on rows** (refinement lem::thin, lem::cut: "bucket nonzero entries by row
and target cell"). From a pair form of `M` with `N = onesOn M univ` pairs and colours `q` below
`u`, a pair form of `blockMat b M q` (at most `N` pairs) into `S'`, `D'`, its count into `nO`,
in at most `300 (u + N + 1)` operations. Realized by: the cell sizes (a counting pass over `q`),
the cell lists (`sortIdxProg` by `q`), the keys `q(y)` of the pairs, `radix2Prog` by (row, cell
of the column), and one scan of the buckets: a bucket of `k` ones in a cell of size `s` is, for
`b = true`, complemented when `2 k ≥ s` by listing the cell against a stamp array (stamp = the
index of the bucket plus one, so nothing is cleared) and copied otherwise; for `b = false`
dropped when `k = s` and copied otherwise. The listed cells have at most `2 k` positions
(`card_complemented_le`), so the scan costs `O(u + N)`. -/
def BlockSpec (blockStage : Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w : ℕ) (b : Bool) (v e nI S D Q nO S' D' u : ℕ) (M : Mat u) (q : Fin u → ℕ)
    (σ : HState),
    σ.var v = u → PairsAt M nI S D σ → ColAt q Q σ → (∀ x, q x < u) →
    onesOn M univ ≤ (σ.arr S').length → onesOn M univ ≤ (σ.arr D').length →
    S' ≠ D' → S' ∉ [S, D, Q] → D' ∉ [S, D, Q] →
    (∀ B ∈ [S, D, Q, S', D'], B < e ∨ e + 64 ≤ B) →
    nO ≠ v → ¬ win v 40 200 nO → ¬ win v 40 200 nI → Dead e 64 σ →
    σ.used + 16 * (u + onesOn M univ + 1) < 2 ^ w →
    WP w (blockStage b v e nI S D Q nO S' D') (fun k τ => k ≤ 300 * (u + onesOn M univ + 1) ∧
      PairsAt (blockMat b M q) nO S' D' τ ∧
      Fr (fun x => x = nO ∨ win v 40 200 x) (fun B => B = S' ∨ B = D' ∨ e ≤ B ∧ B < e + 64)
        σ τ) σ

/-- **The symmetrization** (def::thin, def::cut step 3, lem::thin "choosing directions at most
doubles the weight"). From a pair form of `U` with `N` pairs and colours `c` below `u`, the rows
of `symBy c U` (at most `2 N` ones) into `OFF'`, `ADJ'` and their number of ones into `hO`, in
at most `300 (u + N + 1)` operations. Realized by: one pass writing `symPairs c P` (at most
`2 N` pairs) into two scratch arrays, `radix2Prog` by (row, column), the offsets by a counting
pass and the entries in sorted order. -/
def SymSpec (symStage : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w v e nI S D Q OFF' ADJ' hO u : ℕ) (U : Mat u) (c : Fin u → ℕ) (σ : HState),
    σ.var v = u → PairsAt U nI S D σ → ColAt c Q σ → (∀ x, c x < u) →
    u + 1 ≤ (σ.arr OFF').length → 2 * onesOn U univ ≤ (σ.arr ADJ').length →
    OFF' ≠ ADJ' → OFF' ∉ [S, D, Q] → ADJ' ∉ [S, D, Q] →
    (∀ B ∈ [S, D, Q, OFF', ADJ'], B < e ∨ e + 64 ≤ B) →
    hO ≠ v → ¬ win v 40 200 hO → ¬ win v 40 200 nI → Dead e 64 σ →
    σ.used + 16 * (u + onesOn U univ + 1) < 2 ^ w →
    WP w (symStage v e nI S D Q OFF' ADJ' hO) (fun k τ =>
      k ≤ 300 * (u + onesOn U univ + 1) ∧ RowsAt (symBy c U) OFF' ADJ' τ ∧
      τ.var hO = onesOn (symBy c U) univ ∧
      Fr (fun x => x = hO ∨ win v 40 200 x) (fun B => B = OFF' ∨ B = ADJ' ∨ e ≤ B ∧ B < e + 64)
        σ τ) σ

/-- **The row indices**: the first components of `rowPairs M` (the row of every entry) into
`S`, in at most `10 (u + h + 1)` operations. -/
def RowIdxSpec (rowIdx : ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w v OFF ADJ S u : ℕ) (M : Mat u) (σ : HState),
    σ.var v = u → σ.var (v + 1) = onesOn M univ → RowsAt M OFF ADJ σ →
    onesOn M univ ≤ (σ.arr S).length → S ≠ OFF → u + onesOn M univ + 2 < 2 ^ w →
    WP w (rowIdx v OFF S) (fun k τ => k ≤ 10 * (u + onesOn M univ + 1) ∧
      (rowPairs M).map Prod.fst <+: τ.arr S ∧ Fr (win v 40 200) (· = S) σ τ) σ

/-- **Copy of a prefix** of `u` cells, in at most `6 u + 6` operations. -/
def CopySpec (copyPre : ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w v A B u : ℕ) (l : List ℕ) (σ : HState),
    σ.var v = u → l.length = u → l <+: σ.arr A → u ≤ (σ.arr B).length → A ≠ B →
    u + 1 < 2 ^ w →
    WP w (copyPre v A B) (fun k τ => k ≤ 6 * u + 6 ∧ l <+: τ.arr B ∧
      Fr (win v 40 200) (· = B) σ τ) σ

/-- The contracts of the routines. -/
structure Contracts (R : Procs) : Prop where
  round : RoundSpec R.roundStage
  block : BlockSpec R.blockStage
  sym : SymSpec R.symStage
  rowIdx : RowIdxSpec R.rowIdx
  copy : CopySpec R.copyPre

/-! ## The stages `Thin` and `Cut` -/

/-- **Thin** (def::thin) on the rows of `J` at `OFF`, `ADJ` with the colours in `COL`: the rows
of `thin J univ c` into `OFF2`, `ADJ2`, their number of ones into `v + 3`, the kept colours
`roundsOn J univ c 2` into `COL2`. Scratch: `e` (`Q⁺`), `e + 1` (row indices of `J`), `e + 2`,
`e + 3` (the pairs of the first change, transposed), `e + 4`, `e + 5` (the pairs of the second
change). -/
def thinStage (R : Procs) (v e OFF ADJ COL OFF2 ADJ2 COL2 : ℕ) : Stmt :=
  .scope e v <| .scope (e + 1) (v + 1) <| .scope (e + 2) (v + 1) <| .scope (e + 3) (v + 1) <|
  .scope (e + 4) (v + 1) <| .scope (e + 5) (v + 1) <|
  .seq (R.roundStage v (e + 16) OFF ADJ COL e) <|
  .seq (R.roundStage v (e + 16) OFF ADJ e COL2) <|
  .seq (R.rowIdx v OFF (e + 1)) <|
  .seq (R.blockStage true v (e + 16) (v + 1) (e + 1) ADJ COL (v + 5) (e + 2) (e + 3)) <|
  .seq (R.blockStage true v (e + 16) (v + 5) (e + 3) (e + 2) e (v + 6) (e + 4) (e + 5)) <|
  R.symStage v (e + 16) (v + 6) (e + 4) (e + 5) COL2 OFF2 ADJ2 (v + 3)

/-- `k` rounds (`k` in the variable `lim`) on the rows at `OFF`, `ADJ`, on the colours in the
scratch array `e` (through `e + 1`); the loop counter `v + 10`, the flag `v + 12`, the constant
one in `v + 13`. -/
def roundsLoop (R : Procs) (v e OFF ADJ lim : ℕ) : Stmt :=
  forLoop (v + 10) lim (v + 12) (v + 13)
    (.seq (R.roundStage v (e + 16) OFF ADJ e (e + 1)) (R.copyPre v (e + 1) e))

/-- The rounds of **Cut**: the start colours from `COL` into `e`, `t` rounds (`t` in `v + 2`), the
snapshot `Q_t` into `e + 2`, `4 t` rounds, the snapshot `Q_{5t}` into `e + 3`, the last round
into `COL2`; then the continuation `k`. -/
def cutRounds (R : Procs) (v e OFF ADJ COL COL2 : ℕ) (k : Stmt) : Stmt :=
  .seq (R.copyPre v COL e) <|
  .seq (.const (v + 13) 1) <|
  .seq (roundsLoop R v e OFF ADJ (v + 2)) <|
  .seq (R.copyPre v e (e + 2)) <|
  .seq (.const (v + 11) 4) <| .seq (.alu .mul (v + 14) (v + 2) (v + 11)) <|
  .seq (roundsLoop R v e OFF ADJ (v + 14)) <|
  .seq (R.copyPre v e (e + 3)) <|
  .seq (R.roundStage v (e + 16) OFF ADJ e COL2) k

/-- The changes of **Cut**: the row indices into `e + 4`, the change of majority with the cells
of `Q_t` (in `e + 2`) into the pairs `e + 5, e + 6`, the clearing with the cells of `Q_{5t}` (in
`e + 3`) into the pairs `e + 7, e + 8`, the symmetrization by `Q_{5t+1}` (in `COL2`). -/
def cutChanges (R : Procs) (v e OFF ADJ COL2 OFF2 ADJ2 : ℕ) : Stmt :=
  .seq (R.rowIdx v OFF (e + 4)) <|
  .seq (R.blockStage true v (e + 16) (v + 1) (e + 4) ADJ (e + 2) (v + 5) (e + 5) (e + 6)) <|
  .seq (R.blockStage false v (e + 16) (v + 5) (e + 5) (e + 6) (e + 3) (v + 6) (e + 7) (e + 8)) <|
  R.symStage v (e + 16) (v + 6) (e + 7) (e + 8) COL2 OFF2 ADJ2 (v + 3)

/-- **Cut** (def::cut) on the rows of `A` at `OFF`, `ADJ` with the colours in `COL` and `t` in
`v + 2`: `5 t + 1` rounds (snapshots `Q_t` in `e + 2` and `Q_{5t}` in `e + 3`), the change of
majority with the cells of `Q_t`, the clearing with the cells of `Q_{5t}`, the symmetrization by
`Q_{5t+1}`; the rows of `cut A univ c t` into `OFF2`, `ADJ2`, their number of ones into `v + 3`,
the kept colours `roundsOn A univ c (5 t + 1)` into `COL2`. Scratch: `e`, `e + 1` (current and
next colours), `e + 2`, `e + 3` (snapshots), `e + 4` (row indices), `e + 5, …, e + 8` (pairs). -/
def cutStage (R : Procs) (v e OFF ADJ COL OFF2 ADJ2 COL2 : ℕ) : Stmt :=
  .scope e v <| .scope (e + 1) v <| .scope (e + 2) v <| .scope (e + 3) v <|
  .scope (e + 4) (v + 1) <| .scope (e + 5) (v + 1) <| .scope (e + 6) (v + 1) <|
  .scope (e + 7) (v + 1) <| .scope (e + 8) (v + 1) <|
  cutRounds R v e OFF ADJ COL COL2 (cutChanges R v e OFF ADJ COL2 OFF2 ADJ2)

/-- The cost of `thinStage` (refinement lem::thin, `O(u + h)`). -/
def thinCost (u h : ℕ) : ℕ := 2200 * (u + h + 1)

/-- The cost of `cutStage` (refinement lem::cut, `O(t (u + h))`). -/
def cutCost (t u h : ℕ) : ℕ := (3200 * t + 2200) * (u + h + 1)

theorem cutCost_le {t : ℕ} (ht : 1 ≤ t) (u h : ℕ) : cutCost t u h ≤ 5400 * t * (u + h + 1) := by
  unfold cutCost
  have : 3200 * t + 2200 ≤ 5400 * t := by omega
  calc (3200 * t + 2200) * (u + h + 1) ≤ 5400 * t * (u + h + 1) := Nat.mul_le_mul_right _ this

/-- The common hypotheses of the two stages: the instance and the arrays. -/
structure StagePre (v e OFF ADJ COL OFF2 ADJ2 COL2 : ℕ) {u : ℕ} (M : Mat u) (c : Fin u → ℕ)
    (σ : HState) : Prop where
  var_u : σ.var v = u
  var_h : σ.var (v + 1) = onesOn M univ
  rows : RowsAt M OFF ADJ σ
  col : ColAt c COL σ
  lt : ∀ x, c x < u
  off2 : u + 1 ≤ (σ.arr OFF2).length
  adj2 : 2 * onesOn M univ ≤ (σ.arr ADJ2).length
  col2 : u ≤ (σ.arr COL2).length
  nodup : [OFF, ADJ, COL, OFF2, ADJ2, COL2].Nodup
  out : ∀ B ∈ [OFF, ADJ, COL, OFF2, ADJ2, COL2], B < e ∨ e + 80 ≤ B
  dead : Dead e 80 σ

/-- The new colours of a round are below `u`. -/
theorem round_lt {u : ℕ} (M : Mat u) (c : Fin u → ℕ) (x : Fin u) : round M univ c x < u := by
  have h := round_lt_card M c (mem_univ x)
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- The colours after any number of rounds from colours below `u` are below `u`. -/
theorem roundsOn_lt {u : ℕ} (M : Mat u) {d : Fin u → ℕ} (hd : ∀ x, d x < u) (i : ℕ)
    (x : Fin u) : roundsOn M univ d i x < u := by
  cases i with
  | zero => exact hd x
  | succ i =>
    have h := roundsOn_succ_lt_card M d i (mem_univ x)
    rwa [Finset.card_univ, Fintype.card_fin] at h

end GraphLinear.BlocksMachine
