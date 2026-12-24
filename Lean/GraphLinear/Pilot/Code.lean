import GraphLinear.Structured.ForLoop
import GraphLinear.Structured.Incidence
import GraphLinear.Structured.Runs

/-!
# The pilot program: layout and written routines

Every graph `X ∈ {G, H}` has a block of variables `t, …, t + 199` and a block of arrays
`a, …, a + 99`; `G` uses `t = 0, a = 0` and `H` uses `t = 200, a = 100`.

Variables of a block: `t` = `n`; `t + 1` = `2 m`; `t + 0, …, t + 11` the parser (`t + 2` the
capacity, `t + 3` the cutoff flag); `t + 2, …, t + 8` the incidence lists, `t + 4` the constant
`1`; `t + 9` the discreteness bit; `t + 10, …, t + 19` the check log (`logCells`);
`t + 20, …, t + 39` the numbering (`number`: the canonization of the tape program with `n` in
`t + 20` uses `t + 20, …, t + 30`); `t + 40, …, t + 59` the output and the comparison;
`t + 60, …, t + 119` a round of refinement (`t + 60, …, t + 89` the sorted lists of neighbour
colours, `t + 90, …, t + 119` the ranks); `t + 120, …, t + 179` the canonical edge list.

Arrays of a block: `a` the stored edge words; `a + 1, a + 2, a + 3` the incidence lists
(positions, entries, offsets); `a + 4` the numbering `Π`; `a + 6` the marks of the tape encoding
(empty when dead); `a + 7, a + 8, a + 9` the colours after rounds `0, 1, 2`; `a + 10` the check
log; `a + 11` the canonical edge words `L`; `a + 12` the inverse of `Π_H`; `a + 20, …, a + 79` a
round of refinement (`a + 20` the sorted lists of neighbour colours, `a + 21, …, a + 34` their
computation, `a + 35, …, a + 79` the ranks); `a + 80, …, a + 99` the canonical edge list.

This module defines `HasRows` (the incidence lists as left by `Incidence.build`), the record
`Procs` of the routines that are parameters of the program (the two stages of a round of
refinement and the canonical edge list), a round of refinement from its stages
(`Procs.refineRound`), and the code of the written routines: the check log (`logCells`), the
copy of the colours (`copyColours`), the output of the canonical part (`outCanon`), the check
of the logs (`checkLogs`) and the decision (`decide`).
-/

namespace GraphLinear.Pilot

open Machine Structured Structured.Incidence

/-! ### The incidence lists -/

/-- The incidence lists of `es` in the arrays `a + 1`, `a + 2` (entries) and `a + 3` (offsets),
with `n`, `2 m` and the constant `1` in the variables `t`, `t + 1`, `t + 4`, as left by
`build`. -/
structure HasRows (t a n : ℕ) (es : List (ℕ × ℕ)) (σ : HState) : Prop where
  var_n : σ.var t = n
  var_m2 : σ.var (t + 1) = 2 * es.length
  var_one : σ.var (t + 4) = 1
  offs : σ.arr (a + 3) = tab (n + 1) (off (half es))
  placed : Placed a n (half es) (half es) σ

theorem HasRows.congr {t a n : ℕ} {es : List (ℕ × ℕ)} {σ τ : HState} (h : HasRows t a n es σ)
    (h0 : τ.var t = σ.var t) (h1 : τ.var (t + 1) = σ.var (t + 1))
    (h4 : τ.var (t + 4) = σ.var (t + 4)) (a1 : τ.arr (a + 1) = σ.arr (a + 1))
    (a2 : τ.arr (a + 2) = σ.arr (a + 2)) (a3 : τ.arr (a + 3) = σ.arr (a + 3)) :
    HasRows t a n es τ where
  var_n := h0.trans h.var_n
  var_m2 := h1.trans h.var_m2
  var_one := h4.trans h.var_one
  offs := a3.trans h.offs
  placed := by
    have := h.placed
    unfold Placed at this ⊢
    rw [a1, a2]
    exact this

/-- The incidence lists are kept by a routine whose frame avoids them. -/
theorem HasRows.ext {t a n : ℕ} {es : List (ℕ × ℕ)} {σ τ : HState} {V As : ℕ → Prop}
    {new : List ℕ} {e : ℕ} (h : HasRows t a n es σ) (he : Ext V As new e σ τ) (h0 : ¬ V t)
    (h1 : ¬ V (t + 1)) (h4 : ¬ V (t + 4)) (a1 : ¬ As (a + 1)) (a2 : ¬ As (a + 2))
    (a3 : ¬ As (a + 3)) : HasRows t a n es τ :=
  h.congr (he.var _ h0) (he.var _ h1) (he.var _ h4) (he.arr _ a1) (he.arr _ a2) (he.arr _ a3)

theorem _root_.GraphLinear.Structured.Incidence.Built.hasRows {t a n : ℕ} {es : List (ℕ × ℕ)}
    {σ τ : HState} (h : Built t a n es σ τ)
    (h0 : σ.var t = n) (h1 : σ.var (t + 1) = 2 * es.length) : HasRows t a n es τ where
  var_n := (h.var t (by omega)).trans h0
  var_m2 := (h.var (t + 1) (by omega)).trans h1
  var_one := h.one
  offs := h.offs
  placed := h.placed

/-! ### The routines that are parameters of the program -/

/-- The routines of the pilot program that are parameters of the program; their contracts are
the fields of `Contracts`. -/
structure Procs where
  /-- The sorted lists of neighbour colours: from the incidence lists at the array base `a` and
  the colouring in the array `s`, write into the array `F` the concatenation of the sorted lists
  of the colours of the neighbours of the vertices `0, …, n - 1` (variables `t + 60, …, t + 89`,
  arrays `a + 21, …, a + 34`). -/
  nbrLists : ℕ → ℕ → ℕ → ℕ → Stmt
  /-- The ranks of the signatures: from the colouring in the array `s` and the sorted lists of
  neighbour colours in the array `F` (with the offsets of the incidence lists), write the new
  colours, the dense ranks of the pairs (old colour, shortlex rank of the list), into the array
  `d` (variables `t + 90, …, t + 119`, arrays `a + 35, …, a + 79`). -/
  rankSigs : ℕ → ℕ → ℕ → ℕ → ℕ → Stmt
  /-- The canonical edge list: allocate `L` (`a + 11`), fill it with the words of the stored
  edges renamed by `Π` (`a + 4`), oriented and sorted, and run the continuation (variables
  `t + 120, …, t + 179`, arrays `a + 80, …, a + 99`). -/
  sortEdges : ℕ → ℕ → Stmt → Stmt

/-- One round of colour refinement on the incidence lists at the array base `a`: the colours of
the colouring in the array `s` are refined into the array `d`, through the sorted lists of
neighbour colours in the scoped array `a + 20` of `2 m` cells (variables `t + 60, …, t + 119`,
arrays `a + 20, …, a + 79`). -/
def Procs.refineRound (R : Procs) (t a s d : ℕ) : Stmt :=
  .scope (a + 20) (t + 1) (.seq (R.nbrLists t a s (a + 20)) (R.rankSigs t a s (a + 20) d))

/-! ### The check log -/

/-- `LOG[C[i] + off] += 1` for the vertex `i` in `t + 11`. -/
def countOne (t a C off : ℕ) : Stmt :=
  .seq (.load (t + 13) C (t + 11)) <| .seq (.alu .add (t + 14) (t + 13) off) <|
    .seq (.load (t + 15) (a + 10) (t + 14)) <| .seq (.alu .add (t + 15) (t + 15) (t + 4))
      (.store (a + 10) (t + 14) (t + 15))

/-- Clear the discreteness bit when the cell of colour `i` (in `t + 11`) after round two has
more than one vertex. -/
def discOne (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 14) (t + 11) (t + 18)) <| .seq (.load (t + 15) (a + 10) (t + 14)) <|
    .seq (.alu .lt (t + 16) (t + 4) (t + 15)) (.ite (t + 16) (.const (t + 9) 0) .skip)

/-- Allocate the check log `a + 10` of `2 n + 1` cells and fill it with `cellLog X`: the counts
of the colours after rounds one (array `a + 8`) and two (array `a + 9`), and the discreteness
bit, which is also left in the variable `t + 9`; then run `k`. -/
def logCells (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.alu .add (t + 10) t t) <| .seq (.alu .add (t + 10) (t + 10) (t + 4)) <|
  .seq (.alu .add (t + 18) t (t + 4)) <| .seq (.const (t + 17) 0) <| .seq (.const (t + 9) 1) <|
  .scope (a + 10) (t + 10) <|
  .seq (forLoop (t + 11) t (t + 12) (t + 4) (countOne t a (a + 8) (t + 4))) <|
  .seq (forLoop (t + 11) t (t + 12) (t + 4) (countOne t a (a + 9) (t + 18))) <|
  .seq (forLoop (t + 11) t (t + 12) (t + 4) (discOne t a)) <|
  .seq (.store (a + 10) (t + 17) (t + 9)) k

/-! ### The numbering in the discrete case -/

/-- Copy the colours after round two (array `a + 9`) into `Π` (array `a + 4`). -/
def copyColours (t a : ℕ) : Stmt :=
  forLoop (t + 31) t (t + 32) (t + 4)
    (.seq (.load (t + 33) (a + 9) (t + 31)) (.store (a + 4) (t + 31) (t + 33)))

/-! ### Output of the canonical part -/

/-- Write the array `A` of length `σ.var len`. -/
def writeArr (t A len : ℕ) : Stmt :=
  forLoop (t + 40) len (t + 41) (t + 4) (.seq (.load (t + 42) A (t + 40)) (.write (t + 42)))

/-- Write `L` (array `a + 11`, `2 m` words), the marker `n` and `Π` (array `a + 4`): the words
`edgeWords K ++ permWords π`. -/
def outCanon (t a : ℕ) : Stmt :=
  .seq (writeArr t (a + 11) (t + 1)) <| .seq (.write t) (writeArr t (a + 4) t)

/-! ### The comparison on `H` -/

/-- Clear the flag `tH + 43` when the logs differ at the position in `tH + 40`. -/
def cmpOne (aG tH aH : ℕ) : Stmt :=
  .seq (.load (tH + 42) (aG + 10) (tH + 40)) <| .seq (.load (tH + 45) (aH + 10) (tH + 40)) <|
    .seq (.alu .eq (tH + 46) (tH + 42) (tH + 45)) (.ite (tH + 46) .skip (.const (tH + 43) 0))

/-- **The check.** Compare the check logs of `G` (`aG + 10`) and `H` (`aH + 10`), both of
`2 n + 1` words: on a difference reject, otherwise run `k`. -/
def checkLogs (aG tH aH : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (tH + 43) 1) <| .seq (.alu .add (tH + 44) tH tH) <|
  .seq (.alu .add (tH + 44) (tH + 44) (tH + 4)) <|
  .seq (forLoop (tH + 40) (tH + 44) (tH + 41) (tH + 4) (cmpOne aG tH aH)) <|
  .ite (tH + 43) k (reject (tH + 47))

/-- Clear the flag `tH + 43` when the canonical edge words differ at the position in
`tH + 40`. -/
def cmpL (aG tH aH : ℕ) : Stmt :=
  .seq (.load (tH + 42) (aG + 11) (tH + 40)) <| .seq (.load (tH + 45) (aH + 11) (tH + 40)) <|
    .seq (.alu .eq (tH + 46) (tH + 42) (tH + 45)) (.ite (tH + 46) .skip (.const (tH + 43) 0))

/-- `INV[Π_H[v]] := v` (array `aH + 12`). -/
def invertPi (tH aH : ℕ) : Stmt :=
  forLoop (tH + 40) tH (tH + 41) (tH + 4)
    (.seq (.load (tH + 42) (aH + 4) (tH + 40)) (.store (aH + 12) (tH + 42) (tH + 40)))

/-- Write `INV[Π_G[i]]` for `i < n`: the images of `σ = π_G π_H⁻¹`. -/
def writeWitness (aG tH aH : ℕ) : Stmt :=
  forLoop (tH + 40) tH (tH + 41) (tH + 4)
    (.seq (.load (tH + 42) (aG + 4) (tH + 40)) <| .seq (.load (tH + 45) (aH + 12) (tH + 42))
      (.write (tH + 45)))

/-- **The decision.** Compare the canonical edge words of `G` and `H` (`2 m` words each, in
`aG + 11` and `aH + 11`): if they are equal write `1` and the images of `σ = π_G π_H⁻¹`,
otherwise write `0`. -/
def decide (aG tH aH : ℕ) : Stmt :=
  .seq (.const (tH + 43) 1) <|
  .seq (forLoop (tH + 40) (tH + 1) (tH + 41) (tH + 4) (cmpL aG tH aH)) <|
  .ite (tH + 43)
    (.seq (.write (tH + 4)) (.scope (aH + 12) tH (.seq (invertPi tH aH) (writeWitness aG tH aH))))
    (reject (tH + 47))

end GraphLinear.Pilot
