import GraphLinear.PhasesMachine.Invariants
import GraphLinear.PhasesMachine.Code

/-!
# The contracts of the routines of the phases

Every contract states its cost in structured operations (allocations and zero-fillings
included), the hypothesis on the free cells, which covers the peak of the scratch cells of the
routine and makes every value it writes a word (all values are points, colours, counts, offsets
or positions of the log, at most `max(u, 2 h, pos)`), the scratch arrays `d + 300, …, d + 399`
dead and empty before (`Dead`) and after (through the frame `Fr`, which keeps all lengths and
the live list), the postcondition and the frame. The costs are hand counts with the constants of
the library routines (about one operation per instruction and one per loop turn) and a margin.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Phases Scales Input Pilot
open scoped Classical

variable {n : ℕ}

/-- The components of a compact matrix ignoring loops, as lists: every component once, each
without repetition. -/
def IsCompList {u : ℕ} (E : Mat u) (Ts : List (List (Fin u))) : Prop :=
  (∀ T ∈ Ts, T.Nodup) ∧ (Ts.map List.toFinset).Nodup ∧
    ∀ T, T ∈ Components.comps (offDiag E) univ ↔ T ∈ Ts.map List.toFinset

/-- **The components in the block**: their number in `v + 214`, the points component by
component in `CL = d + 110`, the offsets in `COFF = d + 109`, the index of the component of
every point in `CID = d + 108`. -/
def CompsAt {u : ℕ} (v d : ℕ) (E : Mat u) (σ : HState) : Prop :=
  ∃ Ts : List (List (Fin u)), IsCompList E Ts ∧ σ.var (v + 214) = Ts.length ∧
    Ts.flatten.map Fin.val <+: σ.arr (d + 110) ∧
    tab (Ts.length + 1) (offs (Ts.map (List.map Fin.val))) <+: σ.arr (d + 109) ∧
    List.ofFn (fun a : Fin u => Ts.findIdx fun T => decide (a ∈ T)) <+: σ.arr (d + 108)

/-- The removed set of a compact cut matrix at the parameter `t`. -/
noncomputable def smallSet {u : ℕ} (E : Mat u) (t : ℕ) : Finset (Fin u) :=
  Pieces.small E univ (2 * t)

/-- The survivors. -/
noncomputable def survSet {u : ℕ} (E : Mat u) (t : ℕ) : Finset (Fin u) := univ \ smallSet E t

/-- **`comps`** (the components of the cut matrix ignoring the loops, by breadth-first search
over its rows): from the rows of a symmetric compact matrix `E` (`u` in `v + 1000`, its ones in
`v + 1003`) the components `CompsAt`, in at most `150 (u + h_E + 1)` operations, with
`20 (u + h_E + 1)` free cells. The symmetry is needed: the components are those of `offDiag E`,
which joins `x` and `y` when `E x y` or `E y x`, and a search over the rows sees only `E x y`.
Realizable by: a scope of `u` marks; a scan of the points `x < u`; an unmarked point opens a
component (its offset into `COFF`); `CL` itself is the queue (a head and a tail position); a
dequeued point reads its row through `OFFE`, `ADJE`, skips the entry equal to itself (a loop)
and appends every unmarked entry to `CL` with its component index in `CID`. Hand count: about
`35` operations per point and `16` per entry. -/
def CompsSpec (comps : ℕ → ℕ → Stmt) : Prop :=
  ∀ (w v d u : ℕ) (E : Mat u) (σ : HState),
    σ.var (v + 1000) = u → σ.var (v + 1003) = onesOn E univ → σ.var (v + 204) = 1 →
    IsSymmOn E univ → RowsAt E (d + 106) (d + 107) σ → u ≤ (σ.arr (d + 108)).length →
    u + 1 ≤ (σ.arr (d + 109)).length → u ≤ (σ.arr (d + 110)).length → Dead (d + 300) 100 σ →
    σ.used + 20 * (u + onesOn E univ + 1) < 2 ^ w →
    WP w (comps v d) (fun k τ => k ≤ 150 * (u + onesOn E univ + 1) ∧ CompsAt v d E τ ∧
      Fr (fun x => x = v + 214 ∨ win v 1200 1400 x)
        (fun B => B = d + 108 ∨ B = d + 109 ∨ B = d + 110 ∨ d + 300 ≤ B ∧ B < d + 400) σ τ) σ

/-- The words of the histogram: the number of components and their orders in increasing
order. -/
noncomputable def histWords {u : ℕ} (E : Mat u) : List ℕ :=
  Multiset.card (Pieces.hist E univ) :: (Pieces.hist E univ).sort (· ≤ ·)

/-- **`hist`** (records lem::pieces, "the component order histogram can be tested before the
general calls"; `DriverV2.dataWords`: the sorted list, not a table of `n + 1` cells): from the
components, the words `histWords E` written into the log at `pos` (`v + 200`), compared with
the reference log at the same position: `ok := ok · [REF holds them]`, `pos := pos + 1 + nc`;
at most `100 (u + 1)` operations. The log and the reference log have room for the words.
Realizable by: a scope of `nc ≤ u` keys holding the orders `COFF[k + 1] - COFF[k]` (values at
most `u`), `Routines.sortIdxProg` with the key bound `u + 1` (`23 nc + 7 (u + 1) + 18`
operations, `2 nc + u + 1` cells), and one pass that writes the count and then the keys in the
sorted order of the indices, comparing each word with the reference. Hand count:
`43 nc + 7 u + 50 ≤ 50 u + 50` operations, `3 nc + u + 1` cells. -/
def HistSpec (hist : ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w v d dref u : ℕ) (E : Mat u) (σ : HState),
    σ.var (v + 1000) = u → σ.var (v + 204) = 1 → CompsAt v d E σ →
    (dref = d ∨ dref + 2000 ≤ d ∨ d + 2000 ≤ dref) →
    σ.var (v + 200) + (histWords E).length ≤ (σ.arr (d + 100)).length →
    σ.var (v + 200) + (histWords E).length ≤ (σ.arr (dref + 100)).length →
    Dead (d + 300) 100 σ → σ.used + 10 * (u + 1) + σ.var (v + 200) < 2 ^ w →
    WP w (hist v d dref) (fun k τ => k ≤ 100 * (u + 1) ∧
      Wrote σ τ d (σ.var (v + 200)) (histWords E) ∧
      τ.var (v + 200) = σ.var (v + 200) + (histWords E).length ∧
      τ.var (v + 5) = σ.var (v + 5) *
        (if At (τ.arr (dref + 100)) (σ.var (v + 200)) (histWords E) then 1 else 0) ∧
      Fr (fun x => x = v + 5 ∨ x = v + 200 ∨ win v 1200 1400 x)
        (fun B => B = d + 100 ∨ d + 300 ≤ B ∧ B < d + 400) σ τ) σ

/-- **`pieces`** (records lem::pieces, the selection by order and the local instance): from the
rows of the symmetric cut matrix `E`, its components, the last colours `q` (`COL2`) and `t`
(`v + 1002`): the removed set `K = smallSet E t` (the points of the components of order at most
`2 t`) in increasing order into `RL = d + 111`, its order `r` into `v + 208`; the colours
`rcolOf` of its local instance (the dense ranks of `2 q + loop bit`, below `r`) into
`RCOL = d + 112`; an edge list of the graph of the off-diagonal ones of `E` on `K`, renumbered
`0, …, r - 1` in increasing order, into `EDG = d + 113`, its number of words `2 m_R` into
`v + 209`; in at most `250 (u + h_E + 1)` operations. Realizable by: a scope of `nc` flags
(order of the component at most `2 t`, from `COFF`; `2 t ≤ 4 t` is a word); a pass over the
points through `CID` writing `RL` and the renumbering table (`u` cells); a pass over the rows of
the removed points writing the pairs `(a, b)` of renumbered points with `x < y` (every edge once
since `E` is symmetric; an entry equal to its row is the loop bit); the keys `2 q + loop bit`
(below `2 u + 2`) and `Routines.denseRankProg` (`40 r + 7 (2 u + 2) + 25` operations); a copy of
the ranks into `RCOL`. Hand count: about `115` operations per point and `15` per entry; at most
`9 u + 2` scratch cells. -/
def PiecesSpec (pieces : ℕ → ℕ → Stmt) : Prop :=
  ∀ (w v d u t : ℕ) (E : Mat u) (q : Fin u → ℕ) (σ : HState),
    σ.var (v + 1000) = u → σ.var (v + 1002) = t → σ.var (v + 1003) = onesOn E univ →
    σ.var (v + 204) = 1 → IsSymmOn E univ → RowsAt E (d + 106) (d + 107) σ →
    CompsAt v d E σ → ColAt q (d + 103) σ → (∀ x, q x < u) →
    u ≤ (σ.arr (d + 111)).length → u ≤ (σ.arr (d + 112)).length →
    onesOn E univ ≤ (σ.arr (d + 113)).length → Dead (d + 300) 100 σ →
    σ.used + 20 * (u + onesOn E univ + 1) + 4 * t < 2 ^ w →
    WP w (pieces v d) (fun k τ => k ≤ 250 * (u + onesOn E univ + 1) ∧
      τ.var (v + 208) = #(smallSet E t) ∧
      List.ofFn (fun b : Fin #(smallSet E t) =>
        ((smallSet E t).orderEmbOfFin rfl b).val) <+: τ.arr (d + 111) ∧
      List.ofFn (rcolOf (compressMat E (smallSet E t) rfl)
        (compressCol q (smallSet E t) rfl)) <+: τ.arr (d + 112) ∧
      (∃ esR : List (Fin #(smallSet E t) × Fin #(smallSet E t)),
        IsEdgeList (Pieces.graph (compressMat E (smallSet E t) rfl) univ) esR ∧
        τ.var (v + 209) = 2 * esR.length ∧ flat (Incidence.vals esR) <+: τ.arr (d + 113)) ∧
      Fr (fun x => x = v + 208 ∨ x = v + 209 ∨ win v 1200 1400 x)
        (fun B => B = d + 111 ∨ B = d + 112 ∨ B = d + 113 ∨ d + 300 ≤ B ∧ B < d + 400) σ τ) σ

/-- **`restrict`** (`components def::phases` step 3, "restrict `A` and the colours to the
survivors, compressing colours in their previous order"): from the rows of the compact fixed
matrix `M` (`OFFA`, `ADJA`), the components of the cut matrix `E` (the survivors are the points
of the components of order more than `2 t`), the last colours `q` (`COL2`) and the active set
`o` (`ORIG`): in place, the rows of `compressMat M K` (drop the rows and the entries outside
`K`, renumber by the rank in `K`; `BlocksMachine.rowsOf_compress`), the colours := the dense
ranks of `q` on `K` (`COL`), the active set filtered (`ORIG`), `u := |K|`, `h :=` the ones of
the restriction, `off := off + r`; in at most `250 (u + h + 1)` operations (`COL` has room for
the `u` colours: the frame keeps the length of every array). Realizable by: a
flag per component (order more than `2 t`, from `COFF`); the renumbering table (`u` cells,
through `CID`); one pass over the rows with a left shift (the write positions never pass the
read positions; the start of the next row is kept in a variable before its offset is
overwritten); the keys `q` of the survivors and `Routines.denseRankProg` with the key bound `u`
for the dense ranks; one pass over `ORIG`. Hand count: about `105` operations per point and
`15` per entry; at most `7 u + 2` scratch cells. -/
def RestrictSpec (restrict : ℕ → ℕ → Stmt) : Prop :=
  ∀ (w v d u t : ℕ) (M E : Mat u) (q : Fin u → ℕ) (o : List ℕ) (σ : HState),
    σ.var (v + 1000) = u → σ.var (v + 1001) = onesOn M univ → σ.var (v + 1002) = t →
    σ.var (v + 204) = 1 → σ.var (v + 208) = #(smallSet E t) →
    RowsAt M (d + 104) (d + 105) σ → CompsAt v d E σ → ColAt q (d + 103) σ →
    (∀ x, q x < u) → o.length = u → o <+: σ.arr (d + 101) →
    u ≤ (σ.arr (d + 102)).length → Dead (d + 300) 100 σ →
    σ.used + 20 * (u + onesOn M univ + 1) + σ.var (v + 202) < 2 ^ w →
    WP w (restrict v d) (fun k τ => k ≤ 250 * (u + onesOn M univ + 1) ∧
      τ.var (v + 1000) = #(survSet E t) ∧
      τ.var (v + 1001) = onesOn (compressMat M (survSet E t) rfl) univ ∧
      RowsAt (compressMat M (survSet E t) rfl) (d + 104) (d + 105) τ ∧
      ColAt (fun b => Rank.rankIn ((survSet E t).image q)
        (q ((survSet E t).orderEmbOfFin rfl b))) (d + 102) τ ∧
      ((List.finRange u).filter (· ∈ survSet E t)).map (fun a : Fin u => o.getD a.val 0) <+:
        τ.arr (d + 101) ∧
      τ.var (v + 202) = σ.var (v + 202) + σ.var (v + 208) ∧
      Fr (fun x => x = v + 1000 ∨ x = v + 1001 ∨ x = v + 202 ∨ win v 1200 1400 x)
        (fun B => B = d + 101 ∨ B = d + 102 ∨ B = d + 104 ∨ B = d + 105 ∨
          d + 300 ≤ B ∧ B < d + 400) σ τ) σ

/-- **`prep`** (`components def::phases`, the input; the first part of the preparation): from
the incidence lists of `X`, the residual input `I` of the naming (`Dense.Named`) and the global
colours `sigRank` (`d + 10`, by `Dense.compStage`): the unnamed vertices `V` in increasing order
into `ORIG`, `u := |V|`; the rows of the compact `J` on `V` (`matJ`, every row sorted) into
`OFFJ`, `ADJJ`, `h := ` their ones; the compact colours `colJ V (sigRank X I)` into `COL`; the
positions of the names in the labelling (`π names[k] = k`), `off := |names|`, `pos := 0`; in at
most `600 (n + m + 1)` operations, with `40 (n + m + 1)` free cells. Realizable by: a pass over
the marks (`ORIG`, the colours from `d + 10` and the inverse table, `n` cells); a pass over the
incidence rows of the unnamed vertices keeping the unnamed neighbours renumbered (a scratch
family of at most `2 m` entries with its offsets); `Routines.sortWithinBody` (the rows sorted,
`55 L + 19 u + 7 n + 42` operations for `L ≤ 2 m` entries, `8 (u + L + n + 1)` cells) and a
copy into `OFFJ`, `ADJJ`; a pass over the names. Hand count: about `80 n + 170 m + 60`
operations and `19 n + 20 m + 10` cells. -/
def PrepSpec (prep : ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t a v d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (I : Residual.Input n)
    (σ : HState), IsEdgeList X es → I.names.Nodup → HasRows t a n (Incidence.vals es) σ →
    Dense.Named v d I σ →
    (∀ x ∈ Residual.rest I, (σ.arr (d + 10))[x.val]? = some (Residual.sigRank X I x)) →
    (t + 5 ≤ v ∨ v + 6000 ≤ t) → (a + 4 ≤ d ∨ d + 2000 ≤ a) → σ.var (v + 204) = 1 →
    (σ.arr (d + 9)).length = n → (σ.arr (d + 101)).length = n → (σ.arr (d + 102)).length = n →
    (σ.arr (d + 114)).length = n + 1 → (σ.arr (d + 115)).length = 2 * es.length →
    Dead (d + 300) 100 σ → σ.used + 40 * (n + es.length + 1) < 2 ^ w →
    WP w (prep t a v d) (fun k τ => k ≤ 600 * (n + es.length + 1) ∧
      τ.var (v + 1000) = #(Residual.rest I) ∧
      τ.var (v + 1001) = onesOn (matJ (Residual.restGraph X I) (Residual.rest I)) univ ∧
      RowsAt (matJ (Residual.restGraph X I) (Residual.rest I)) (d + 114) (d + 115) τ ∧
      ColAt (colJ (Residual.rest I) (Residual.sigRank X I)) (d + 102) τ ∧
      List.ofFn (fun a : Fin #(Residual.rest I) =>
        ((Residual.rest I).orderEmbOfFin rfl a).val) <+: τ.arr (d + 101) ∧
      (∀ k (hk : k < I.names.length), (τ.arr (d + 9))[(I.names[k]).val]? = some k) ∧
      τ.var (v + 202) = I.names.length ∧ τ.var (v + 200) = 0 ∧
      Fr (fun x => x = v + 200 ∨ x = v + 202 ∨ x = v + 1000 ∨ x = v + 1001 ∨
          win v 1200 1400 x)
        (fun B => B = d + 9 ∨ B = d + 101 ∨ B = d + 102 ∨ B = d + 114 ∨ B = d + 115 ∨
          d + 300 ≤ B ∧ B < d + 400) σ τ) σ

/-- The contracts of the routines of the phases. -/
structure Contracts (Pr : Procs) : Prop where
  prep : PrepSpec Pr.prep
  comps : CompsSpec Pr.comps
  hist : HistSpec Pr.hist
  pieces : PiecesSpec Pr.pieces
  restrict : RestrictSpec Pr.restrict

end GraphLinear.PhasesMachine
