import GraphLinear.NamingMachine.Invariants
import GraphLinear.Structured.Logic

/-!
# The contracts of the routines of the naming: the sides, the tables, the prefix and the names

The contracts of the routines of the naming outside the send, each with its cost in structured
operations, its word and capacity hypotheses (through `Ins`: `Dense.Words` and
`100 (n + m + 1)` free cells, or explicitly), its postcondition and its frame: the sides
(`SidesPassSpec`), the preparation of a side (`SidePrepSpec`), `⌊log₂ N⌋` (`LogPassSpec`), the
table of powers (`PowTabSpec`), the schedule (`SchedGenSpec`), the prefix (`PrefixStepSpec`),
the names (`NamesPassSpec`), the clearing of a side (`ClearSideSpec`) and the compared data
(`RecordPassSpec`). The docstring of each contract gives the plan of a program and its count.

No constant that is not a word is executed before the threshold test of `Batches`: before it
only small constants occur (`2`, `4`, `10`, `16`, `32` and `r₀ = 2^14`); the cell test
`2^r₀ |C| ≤ N` of a side compares `|C|` with `⌊N / 2^r₀⌋`, which is `0` when `⌊log₂ N⌋ < r₀`
and is computed with the constant `2^r₀ ≤ N` otherwise.
-/

namespace GraphLinear.NamingMachine

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open Naming (sideOf sideSet schedule prefixCells etaInv r₀)
open scoped Classical

variable {n : ℕ}

/-- The start of side `i` in `VS`. -/
noncomputable def sideStart (X : Graph n) (i : ℕ) : ℕ := if i = 0 then 0 else #(sideSet X 0)

/-- **The sides.** One pass over the vertices: the degree `off[x+1] - off[x]` modulo `2` into
`d` and the count of side `0` (`12 n + 5`); `VS` by `sortIdxProg` on the indices with the key
`d` and the alphabet `2` (`23 n + 32`, `sortIdx_sideTab`) copied into `d + 20` (`6 n + 3`);
`d + 4 := 1` (`6 n + 3`); `v + 6 := 0`; the outer test `n ≤ 4 min(|V₀|, |V₁|)` (`10`). In all
about `47 n + 60` operations and `2 n + 2` cells at the peak. -/
def SidesPassSpec (sidesPass : ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t a v d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (σ : HState),
    IsEdgeList X es → HasRows t a n (Incidence.vals es) σ → Dense.Sep t a v d →
    Dense.Words w n → (σ.arr d).length = n → (σ.arr (d + 4)).length = n →
    (σ.arr (d + 20)).length = n →
    (∀ i, 30 ≤ i → i < 100 → d + i ∉ σ.live ∧ σ.arr (d + i) = []) →
    σ.used + 100 * (n + es.length + 1) < 2 ^ w →
    WP w (sidesPass t a v d) (fun c τ => c ≤ 80 * (n + 1) ∧
      τ.arr d = sideTab X ∧ τ.arr (d + 20) = sideOrder X ∧ τ.var (v + 22) = #(sideSet X 0) ∧
      τ.var (v + 6) = 0 ∧ τ.arr (d + 4) = List.replicate n 1 ∧
      τ.var (v + 4) = (if Naming.OuterOK X then 1 else 0) ∧
      Frm (fun x => x = v + 4 ∨ x = v + 6 ∨ v + 22 ≤ x ∧ x < v + 200)
        (fun B => B = d ∨ B = d + 4 ∨ B = d + 20 ∨ d + 30 ≤ B ∧ B < d + 100) σ τ) σ

/-- **The preparation of a side** `S = V_i`, `N = |S|`, `D = ∑_{x ∈ S} deg x`. Plan: the cutoff
`c = ⌊N / 2^r₀⌋` (`⌊log₂ N⌋` by halving, then `c = 0` if it is below `r₀ = 2^14`, otherwise
`N / 2^r₀` with the constant `2^r₀ ≤ N`; `6 N + 10`); pass 1 over the rows of `S` counting the
entries of side `i`: `nbrCount G S` (`rowCount_eq`), the parity marks `mB`, the lists of `A`
and `B` (`14 (N + D)`); `SizesOK` (`10`); pass 2 over the rows of `B` counting `mB`: the key
`nbrCount G[B]` (`12 (|B| + D)`); `sortIdxProg` with the alphabet `N` (`23 |B| + 7 N + 18`);
the cells from the block ends (`keyCellsL`, `cellVals_keyCellsL`) with the test `|C| ≤ c` for
`B` (`8 N`); `B₀ = reach N 32` with the marks `mB0` (`reachL_toCells`, `8 N`); pass 3 over the
rows of `A` counting `mB0` (`12 (|A| + D)`); the sort, the cells and the test for `A`
(`23 |A| + 15 N + 30`); `R = reach N 32`, the remaining cells `P` written into `QV`, `QO`
(`6 N`); the marks `um` of `W` and `|W|` (`4 N`); the scopes of the scratch lists (`5 N`). In
all about `120 N + 40 D + 120` operations and at most `15 N + 10` cells. -/
def SidePrepSpec (sidePrep : ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t a v d n r i : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (σ : HState), i < 2 →
    Ins w t a v d n X es r σ → Clean d n σ →
    σ.var (v + 20) = #(sideSet X i) → σ.var (v + 21) = sideStart X i →
    σ.var (v + 23) = #(sideSet X i) + 1 →
    (σ.arr (d + 25)).length = #(sideSet X i) → (σ.arr (d + 26)).length = #(sideSet X i) + 1 →
    WP w (sidePrep t a v d) (fun c τ =>
      c ≤ 300 * (#(sideSet X i) + ∑ x ∈ sideSet X i, deg X x + 1) ∧
      τ.var (v + 4) =
        (if Naming.SizesOK X (sideSet X i) ∧ Naming.CellsOK X (sideSet X i) then 1 else 0) ∧
      CleanOff d n (sideSet X i) τ ∧
      (Naming.SizesOK X (sideSet X i) ∧ Naming.CellsOK X (sideSet X i) →
        StAt v d ⟨Naming.sideW X (sideSet X i), Naming.sideP X (sideSet X i)⟩ τ) ∧
      Frm (fun x => x = v + 4 ∨ x = v + 24 ∨ x = v + 25 ∨ v + 40 ≤ x ∧ x < v + 200)
        (fun B => d + 21 ≤ B ∧ B ≤ d + 26 ∨ d + 30 ≤ B ∧ B < d + 100) σ τ) σ

/-- **`⌊log₂ N⌋`** by halving (`x := N; k := 0; while 1 < x do x := x / 2; k := k + 1`):
about `6 (L + 1)` operations; only the constant `2` occurs. -/
def LogPassSpec (logPass : ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t v N : ℕ) (σ : HState), σ.var (v + 20) = N → σ.var (t + 4) = 1 →
    (t + 5 ≤ v ∨ v + 200 ≤ t) → N < 2 ^ w → 2 < 2 ^ w →
    WP w (logPass t v) (fun c τ => c ≤ 10 * (Nat.log 2 N + 1) ∧ τ.var (v + 26) = Nat.log 2 N ∧
      Frm (fun x => x = v + 26 ∨ v + 40 ≤ x ∧ x < v + 60) (fun _ => False) σ τ) σ

/-- **The table of powers** `POW[k] = 2^k`, `k ≤ L`, by doubling: a loop with a body of six
operations, about `6 (L + 1) + 5`. The values are at most `2^(L+1) ≤ 2 N`. -/
def PowTabSpec (powTab : ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t v d N : ℕ) (σ : HState), σ.var (v + 26) = Nat.log 2 N → σ.var (t + 4) = 1 →
    (t + 5 ≤ v ∨ v + 200 ≤ t) → 0 < N → 2 * N < 2 ^ w →
    (σ.arr (d + 27)).length = Nat.log 2 N + 1 →
    WP w (powTab t v d) (fun c τ => c ≤ 10 * (Nat.log 2 N + 2) ∧
      τ.arr (d + 27) = tab (Nat.log 2 N + 1) (2 ^ ·) ∧
      Frm (fun x => v + 40 ≤ x ∧ x < v + 60) (· = d + 27) σ τ) σ

/-- **The schedule** (`Naming.schedule`, def::schedule): the generator of `stageParams` with the
fuel `L` (`z := L / 16`; the first pair `(h₀, r₀)`; for each stage `i` the doubling
`dbl (h₀ + i, r)`, then `h₀ + i - 1` or, if `z ≤ r` after the doubling, `h₀ + 2 i` decreasing
updates `dec`, with truncated subtraction), the pairs pushed as `h, r` into `SCH`. At most `L`
pairs (`Naming.schedule_length`) and `L` stages: about `25 L + 20` operations. All values are at
most `2 L + 100` and the constants `h₀ = 40`, `20`, `16`, `r₀` are words. -/
def SchedGenSpec (schedGen : ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t v d N : ℕ) (σ : HState), σ.var (v + 20) = N → σ.var (v + 26) = Nat.log 2 N →
    r₀ < Nat.log 2 N / 16 → σ.var (t + 4) = 1 → (t + 5 ≤ v ∨ v + 200 ≤ t) →
    10 ^ 10 < 2 ^ w → 4 * Nat.log 2 N < 2 ^ w →
    (σ.arr (d + 28)).length = 2 * Nat.log 2 N →
    WP w (schedGen t v d) (fun c τ => c ≤ 40 * (Nat.log 2 N + 1) ∧
      τ.var (v + 27) = (schedule N).length ∧
      (τ.arr (d + 28)).take (2 * (schedule N).length) = schedVals N ∧
      Frm (fun x => x = v + 27 ∨ v + 40 ≤ x ∧ x < v + 60) (· = d + 28) σ τ) σ

/-- **`Prefix(Q, h, r)`** (`prefixL`, `cutL`): the parameter test `ParamOK` first, by
comparisons only (`h₀ ≤ h`, `h < r`, `r ≤ L / 8`), so that `POW[h]`, `POW[r]` are read in range
(`10`); one scan of the cells for the supply (`2^r |C| ≤ N`, a product below `n²`; `11` per
cell); the test `N ≤ 2^h · supply`; one scan for the cut `jcut` (`eligibleL_take_cutL`, `14`
per cell); `|S|`, the number of cells of `S` and `2^r` into `v + 36`, `v + 37`, `v + 38`. About
`25 nq + 25` operations, no array. -/
def PrefixStepSpec (prefixStep : ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t a v d n r N h r' : ℕ) (X : Graph n) (es : List (Fin n × Fin n))
    (st : Naming.State n) (ls : CellsL n) (σ : HState),
    Ins w t a v d n X es r σ → BCtx v d N σ → StAtL v d st ls σ → N ≤ n →
    σ.var (v + 28) = h → σ.var (v + 29) = r' →
    WP w (prefixStep t v d) (fun c τ => c ≤ 40 * (ls.length + 1) ∧
      τ.var (v + 4) = (if (prefixCells N h r' st.Q).isSome then 1 else 0) ∧
      (∀ S, prefixCells N h r' st.Q = some S → PrefAt v N r' ls S τ) ∧
      Frm (fun x => x = v + 4 ∨ v + 35 ≤ x ∧ x < v + 60) (fun _ => False) σ τ) σ

/-- **The names** (`namesL`, `names_toCells`): one scan of the cells counting the singletons
`k` (`9` per cell); the constant `etaInv` (a word: above the threshold `etaInv < N`,
`Naming.etaInv_lt_of_large`) and the test `N ≤ etaInv · k` (`etaInv · k ≤ N · n`); on success a
second scan appends the names to `d + 3` and sets their marks in `d + 4` to `0` (`13` per
cell). About `22 nq + 15` operations. -/
def NamesPassSpec (namesPass : ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t a v d n r N : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (st : Naming.State n)
    (ls : CellsL n) (K : List (Fin n)) (σ : HState),
    Ins w t a v d n X es r σ → BCtx v d N σ → StAtL v d st ls σ → NamesAt v d K σ → N ≤ n →
    (∀ x ∈ Naming.names st.Q, x ∉ K) → K.length + (Naming.names st.Q).length ≤ n →
    WP w (namesPass t v d) (fun c τ => c ≤ 30 * (ls.length + 1) ∧
      τ.var (v + 4) = (if N ≤ etaInv * (Naming.names st.Q).length then 1 else 0) ∧
      (N ≤ etaInv * (Naming.names st.Q).length → NamesAt v d (K ++ Naming.names st.Q) τ) ∧
      Frm (fun x => x = v + 4 ∨ x = v + 6 ∨ v + 40 ≤ x ∧ x < v + 60)
        (fun B => B = d + 3 ∨ B = d + 4) σ τ) σ

/-- **Clearing the marks of a side**: `mB, mB0, um, seen := 0` on the vertices of the side
(read from `VS` at the start `v + 21`). About `10 N + 6` operations. -/
def ClearSideSpec (clearSide : ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t a v d n r i : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (σ : HState), i < 2 →
    Ins w t a v d n X es r σ → σ.var (v + 20) = #(sideSet X i) →
    σ.var (v + 21) = sideStart X i → CleanOff d n (sideSet X i) σ →
    WP w (clearSide t v d) (fun c τ => c ≤ 20 * (#(sideSet X i) + 1) ∧ Clean d n τ ∧
      Frm (fun x => v + 40 ≤ x ∧ x < v + 60) (fun B => d + 21 ≤ B ∧ B ≤ d + 24) σ τ) σ

/-- **The compared data** (`rowCount_eq`, `Residual.card_rest_eq`, the degree sum inside the
remaining vertices is twice the number of edges of `J`): `(d + 7)[0] := 1`,
`(d + 7)[1] := n - (v + 6)`; one pass over the rows of the vertices with mark `1` counting the
entries with mark `1`, halved, into `(d + 7)[2]`. About `10 n + 12 m + 15` operations. The
three cells are the beginning of the recorded data of the second procedure
(`DriverV2.dataWords`). -/
def RecordPassSpec (recordPass : ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t a v d n r : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (K : List (Fin n))
    (σ : HState), Ins w t a v d n X es r σ → NamesAt v d K σ → K.Nodup →
    3 ≤ (σ.arr (d + 7)).length →
    WP w (recordPass t a v d) (fun c τ => c ≤ 20 * (n + 2 * es.length + 1) ∧
      (τ.arr (d + 7))[0]? = some 1 ∧ (τ.arr (d + 7))[1]? = some (n - K.length) ∧
      (τ.arr (d + 7))[2]? = some (edgeCount (Residual.restGraph X ⟨K, sideOf X⟩)) ∧
      Frm (fun x => v + 40 ≤ x ∧ x < v + 60) (· = d + 7) σ τ) σ

end GraphLinear.NamingMachine
