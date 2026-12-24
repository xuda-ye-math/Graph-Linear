import GraphLinear.Canon.Compare
import GraphLinear.Pilot.Code
import GraphLinear.Pilot.EdgeList
import GraphLinear.Pilot.Log

/-!
# The contracts of the routines of the pilot program

The pilot program is proved correct and fast from the contracts of its routines that are not
proved in the library: the two stages of a round of refinement and the canonical edge list,
which are parameters of the program (`Procs`), and three written routines. Each contract
states the cost of the routine, what it computes and its frame (`Structured.Ext`):

* `NbrListsSpec`: the sorted lists of neighbour colours, in `300 (n + m + 1)` operations;
* `RankSigsSpec`: the new colours `refineBy X c univ` from the sorted lists, in
  `600 (n + m + 1)` operations;
* `SortEdgesSpec`: the canonical edge words `canonPairs Π es`, in `300 (n + m + 1)`;
* `LogCellsSpec`: the check log `cellLog X` and the discreteness bit, in `30 (n + 1)`;
* `CheckLogsSpec`: the comparison of the check logs with the rejection, in `20 (n + 1)`;
* `DecideSpec`: the comparison of the canonical edge lists and the decision, in
  `20 (n + 2 m + 1)`.

`Contracts R` bundles them for the routines `R`. The costs are upper bounds in structured
operations; the word conditions are `4096 (n + m + 1) < 2 ^ w` and the capacity of the used
cells.
-/

namespace GraphLinear.Pilot

open Machine Input Structured Structured.Incidence Refine

/-- **The sorted lists of neighbour colours.** From the incidence lists of an edge list `es` of
`X` at the array base `a` and a colouring `c` below `n` in the array `s`, the routine writes into
the array `F` (of `2 m` cells) the concatenation of the sorted lists of the colours of the
neighbours of the vertices `0, …, n - 1`, in at most `300 (n + m + 1)` operations, changing only
the variables `t + 60, …, t + 89`, the array `F` and its scratch arrays `a + 21, …, a + 34`. -/
def NbrListsSpec (nbrLists : ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t a s F n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (c : Fin n → ℕ) (σ : HState),
    IsEdgeList X es → (∀ v, c v < n) → HasRows t a n (vals es) σ → σ.arr s = List.ofFn c →
    (σ.arr F).length = 2 * es.length → F ≠ s → (∀ i, 1 ≤ i → i ≤ 3 → F ≠ a + i) →
    (∀ i, 21 ≤ i → i < 35 → F ≠ a + i ∧ s ≠ a + i ∧ a + i ∉ σ.live) →
    σ.used + 128 * (n + es.length + 1) < 2 ^ w → 4096 * (n + es.length + 1) < 2 ^ w →
    WP w (nbrLists t a s F) (fun k τ => k ≤ 300 * (n + es.length + 1) ∧
      τ.arr F = (List.ofFn fun v => (nbrColours X c v).sort (· ≤ ·)).flatten ∧
      τ.inp = σ.inp ∧
      Ext (win t 60 90) (fun B => B = F ∨ a + 21 ≤ B ∧ B < a + 35) [] 0 σ τ) σ

/-- **The ranks of the signatures.** From a colouring `c` below `n` in the array `s`, the
concatenation of the sorted lists of neighbour colours in the array `F` and the incidence lists
(whose offsets are those of the lists), the routine writes into the array `d` (of `n` cells) the
new colours `refineBy X c univ`, in at most `600 (n + m + 1)` operations, changing only the
variables `t + 90, …, t + 119`, the array `d` and its scratch arrays `a + 35, …, a + 79`. -/
def RankSigsSpec (rankSigs : ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t a s F d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (c : Fin n → ℕ) (σ : HState),
    IsEdgeList X es → (∀ v, c v < n) → HasRows t a n (vals es) σ → σ.arr s = List.ofFn c →
    σ.arr F = (List.ofFn fun v => (nbrColours X c v).sort (· ≤ ·)).flatten →
    (σ.arr d).length = n → d ≠ s → d ≠ F → (∀ i, 1 ≤ i → i ≤ 3 → d ≠ a + i) →
    (∀ i, 35 ≤ i → i < 80 → d ≠ a + i ∧ s ≠ a + i ∧ F ≠ a + i ∧ a + i ∉ σ.live) →
    σ.used + 128 * (n + es.length + 1) < 2 ^ w → 4096 * (n + es.length + 1) < 2 ^ w →
    WP w (rankSigs t a s F d) (fun k τ => k ≤ 600 * (n + es.length + 1) ∧
      τ.arr d = List.ofFn (refineBy X c Finset.univ) ∧ τ.inp = σ.inp ∧
      Ext (win t 90 120) (fun B => B = d ∨ a + 35 ≤ B ∧ B < a + 80) [] 0 σ τ) σ

/-- **The canonical edge list.** With the stored edge words `flat es` in the array `a` and an
array `Π` of `n` words below `n` in `a + 4`, the routine allocates `L` (`a + 11`, `2 m` cells),
fills it with the words of `canonPairs Π es` (every edge renamed by `Π`, oriented as
`(min, max)`, sorted lexicographically) and runs its continuation, in at most
`300 (n + m + 1)` operations, changing only the variables `t + 120, …, t + 179`, the array `L`
and the scratch arrays `a + 80, …, a + 99`, which are released before the continuation. -/
def SortEdgesSpec (sortEdges : ℕ → ℕ → Stmt → Stmt) : Prop :=
  ∀ (w t a n : ℕ) (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
    Runs w (sortEdges t a)
      (fun σ => σ.var t = n ∧ σ.var (t + 1) = 2 * es.length ∧ σ.var (t + 4) = 1 ∧
        σ.arr a = flat es ∧ (σ.arr (a + 4)).length = n ∧ (∀ x ∈ σ.arr (a + 4), x < n) ∧
        a + 11 ∉ σ.live ∧ (∀ i, 80 ≤ i → i < 100 → a + i ∉ σ.live) ∧
        σ.used + 128 * (n + es.length + 1) < 2 ^ w ∧ 4096 * (n + es.length + 1) < 2 ^ w)
      (fun _ => False)
      (fun σ τ => τ.arr (a + 11) = flat (canonPairs (arrFun (σ.arr (a + 4))) es) ∧
        τ.inp = σ.inp ∧
        Ext (win t 120 180) (fun B => B = a + 11 ∨ a + 80 ≤ B ∧ B < a + 100) [a + 11]
          (2 * es.length) σ τ)
      (fun _ => 300 * (n + es.length + 1))

/-- **The check log.** With the colours after rounds one and two in `a + 8` and `a + 9`,
`logCells t a` allocates the check log `a + 10`, fills it with `cellLog X`, leaves the
discreteness bit in `t + 9` and runs its continuation, in at most `30 (n + 1)` operations. -/
def LogCellsSpec : Prop :=
  ∀ (w t a n : ℕ) (X : Graph n),
    Runs w (logCells t a)
      (fun σ => σ.var t = n ∧ σ.var (t + 4) = 1 ∧ σ.arr (a + 8) = List.ofFn (mrounds X 1) ∧
        σ.arr (a + 9) = List.ofFn (mrounds X 2) ∧ a + 10 ∉ σ.live ∧
        σ.used + 2 * n + 1 < 2 ^ w ∧ 4 * (n + 1) < 2 ^ w)
      (fun _ => False)
      (fun σ τ => τ.arr (a + 10) = cellLog X ∧ τ.var (t + 9) = discBit X ∧ τ.inp = σ.inp ∧
        Ext (fun x => x = t + 9 ∨ win t 10 20 x) (· = a + 10) [a + 10] (2 * n + 1) σ τ)
      (fun _ => 30 * (n + 1))

/-- **The check of the logs.** `checkLogs aG tH aH` compares the check logs in `aG + 10` and
`aH + 10` (both of `2 n + 1` words): it rejects exactly when they differ, and otherwise runs its
continuation; at most `20 (n + 1)` operations, changing only the variables
`tH + 40, …, tH + 59`. -/
def CheckLogsSpec : Prop :=
  ∀ (w aG tH aH n : ℕ),
    Runs w (checkLogs aG tH aH)
      (fun σ => σ.var tH = n ∧ σ.var (tH + 4) = 1 ∧ (σ.arr (aG + 10)).length = 2 * n + 1 ∧
        (σ.arr (aH + 10)).length = 2 * n + 1 ∧ 4 * (n + 1) < 2 ^ w)
      (fun σ => σ.arr (aG + 10) ≠ σ.arr (aH + 10))
      (fun σ τ => τ.inp = σ.inp ∧ Ext (win tH 40 60) (fun _ => False) [] 0 σ τ)
      (fun _ => 20 * (n + 1))

/-- **The decision.** With the numberings `Π_G = permWords πG` in `aG + 4` and
`Π_H = permWords πH` in `aH + 4` and the canonical edge words of equal lengths `2 m` in
`aG + 11` and `aH + 11`, `decide aG tH aH` writes `1` and the images of
`σ = π_G π_H⁻¹` (`Compare.witness`) if the canonical edge words are equal, and `0` otherwise, in
at most `20 (n + 2 m + 1)` operations. -/
def DecideSpec : Prop :=
  ∀ (w aG tH aH n : ℕ) (πG πH : Equiv.Perm (Fin n)) (σ : HState), aG + 13 ≤ aH →
    σ.var tH = n → σ.var (tH + 1) = (σ.arr (aG + 11)).length → σ.var (tH + 4) = 1 →
    (σ.arr (aH + 11)).length = (σ.arr (aG + 11)).length →
    σ.arr (aG + 4) = permWords πG → σ.arr (aH + 4) = permWords πH → aH + 12 ∉ σ.live →
    σ.used + n < 2 ^ w → 4 * (n + σ.var (tH + 1) + 1) < 2 ^ w →
    WP w (decide aG tH aH) (fun c τ => c ≤ 20 * (n + σ.var (tH + 1) + 1) ∧
      τ.out = σ.out ++ (if σ.arr (aG + 11) = σ.arr (aH + 11) then
        1 :: permWords (Compare.witness πG πH) else [0])) σ

/-- **The contracts of the routines of the pilot program**, for the routines `R`. -/
structure Contracts (R : Procs) : Prop where
  nbrLists : NbrListsSpec R.nbrLists
  rankSigs : RankSigsSpec R.rankSigs
  sortEdges : SortEdgesSpec R.sortEdges
  logCells : LogCellsSpec
  checkLogs : CheckLogsSpec
  decide : DecideSpec

end GraphLinear.Pilot
