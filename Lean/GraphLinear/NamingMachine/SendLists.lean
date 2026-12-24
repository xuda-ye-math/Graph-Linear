import GraphLinear.NamingMachine.Lists
import GraphLinear.Routines.SortSpec
import GraphLinear.Structured.IncidenceGraph

/-!
# The send of a batch on lists

Algorithm batches, `Send(S)`, in the form the machine computes it: the incidences of the batch
in the order of emission (`incidL`), the receivers in the order of their first incidence
(`recvL`), the family of their words (`famL`), the new cells as the classes of the shortlex rank
of the words (`classL`); the rows of an edge list (`rowsOf`) and the batch of a prefix as lists
of numbers (`batchVals`). `rowCount_eq`: counting the entries of a row in a set gives the number
of neighbours in it.

`SendLinks` states the links of these lists to the library: the words of the family are the
words `Naming.word` (`famL_eq`), the classes by rank are the ordered word classes
`Naming.wordClasses` (`classL_eq`), the receivers and incidences are bounded by the degree sum
(`length_incidL_le`), and the stable sort of the incidences by the receiver gives the family and
its offsets (`famL_flatten_eq`, `off_keyed_eq`).
-/

namespace GraphLinear.NamingMachine

open Finset Input Structured Routines GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- The rows of the incidence lists of an edge list. -/
abbrev rowsOf (es : List (Fin n × Fin n)) : ℕ → List ℕ :=
  Incidence.row (Incidence.half (Incidence.vals es))

/-- **Counting the entries of a row in a set gives the number of neighbours in the set.** -/
theorem rowCount_eq {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (Y : Finset (Fin n)) (x : Fin n) : rowCount (rowsOf es) (inSet Y) x = nbrCount X Y x := by
  have h := Incidence.isNeighbourRows_rowsOf hes x
  rw [rowCount, rowsOf, ← Incidence.map_val_rowsOf es x, List.filter_map, List.length_map]
  have e : (Incidence.rowsOf es x).filter (inSet Y ∘ Fin.val) =
      (Incidence.rowsOf es x).filter (fun y => decide (y ∈ Y)) :=
    List.filter_congr fun y _ => by simp [inSet, y.2]
  rw [e, ← List.toFinset_card_of_nodup (h.1.filter _), nbrCount]
  congr 1
  ext u
  simp [h.2, and_comm]

/-- The incidences of a batch: for the cell `i` of `Sl` (in order), every sender `x` of it (in
the order of the cell) and every entry `y` of the row of `x` that passes the test `inU`, the
pair `(y, i)`, in this order. -/
def incidL (R : ℕ → List ℕ) (inU : ℕ → Bool) (Sl : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range Sl.length).flatMap fun i =>
    (Sl.getD i []).flatMap fun x => ((R x).filter inU).map fun y => (y, i)

/-- The entries of a list in the order of their first occurrence. -/
def firstOcc : List ℕ → List ℕ
  | [] => []
  | y :: l => y :: firstOcc (l.filter (· ≠ y))
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (by
    simp only [List.length_unattach]
    exact (List.length_filter_le _ _).trans_eq List.length_attach)

/-- The receivers reached, in the order of their first incidence; the local index of a receiver
is its position. -/
def recvL (R : ℕ → List ℕ) (inU : ℕ → Bool) (Sl : List (List ℕ)) : List ℕ :=
  firstOcc ((incidL R inU Sl).map Prod.fst)

/-- The family of the words: the list `j` holds the cell indices of the incidences of the
receiver `j`, in the order of emission. -/
def famL (R : ℕ → List ℕ) (inU : ℕ → Bool) (Sl : List (List ℕ)) : List (List ℕ) :=
  (recvL R inU Sl).map fun y => ((incidL R inU Sl).filter fun p => p.1 = y).map Prod.snd

/-- The new cells: the receivers grouped by the shortlex rank of their word, in increasing order
of the rank, each in the order of the receivers. -/
def classL (R : ℕ → List ℕ) (inU : ℕ → Bool) (Sl : List (List ℕ)) : List (List ℕ) :=
  ((List.range (recvL R inU Sl).length).map fun k =>
    (recvL R inU Sl).filter fun y =>
      lsRank (famL R inU Sl) ((recvL R inU Sl).idxOf y) = k).filter (· ≠ [])

/-- A list of numbers as a set of vertices. -/
def vset (l : List ℕ) : Finset (Fin n) := univ.filter fun x => x.val ∈ l

/-- A list of numbers as a list of vertices (the entries below `n`). -/
def finL (l : List ℕ) : List (Fin n) := l.filterMap fun y => if h : y < n then some ⟨y, h⟩ else none

theorem map_val_finL {l : List ℕ} (h : ∀ y ∈ l, y < n) : (finL l : List (Fin n)).map Fin.val = l :=
  Incidence.map_val_filterMap h

theorem toFinset_finL {l : List ℕ} (h : ∀ y ∈ l, y < n) :
    (finL l : List (Fin n)).toFinset = vset l := by
  ext x
  simp only [List.mem_toFinset, vset, mem_filter, mem_univ, true_and]
  constructor
  · intro hx
    have := List.mem_map_of_mem (f := Fin.val) hx
    rwa [map_val_finL h] at this
  · intro hx
    rw [← map_val_finL h, List.mem_map] at hx
    obtain ⟨y, hy, e⟩ := hx
    rwa [Fin.ext e] at hy

/-- The batch of a prefix as lists of numbers: the eligible cells among the first `j` cells. -/
def batchVals (N r : ℕ) (ls : CellsL n) (j : ℕ) : List (List ℕ) :=
  (eligibleL N r (ls.take j)).map (·.map Fin.val)

/-- The local indices of the incidences, as the scan writes them. -/
def pairLocs (R : ℕ → List ℕ) (inU : ℕ → Bool) (Sl : List (List ℕ)) : List ℕ :=
  (incidL R inU Sl).map fun p => (recvL R inU Sl).idxOf p.1

/-- **The links of the send** to the library: the words of the family are the words of the
batch, the classes by rank are the ordered word classes of the remaining unused vertices, the
receivers and incidences are bounded by the degree sum of the batch, and the stable sort of the
incidences by the local index gives the concatenated family and its offsets. -/
structure SendLinks : Prop where
  /-- The words of the family are the words `Naming.word`. -/
  famL_eq : ∀ {n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}, IsEdgeList X es →
    ∀ {Sl : CellsL n}, WF Sl → ∀ (U : Finset (Fin n)) {j : ℕ},
      j < (recvL (rowsOf es) (inSet (U \ Naming.verts (toCells Sl)))
        (Sl.map (·.map Fin.val))).length →
      ∃ y : Fin n, (recvL (rowsOf es) (inSet (U \ Naming.verts (toCells Sl)))
          (Sl.map (·.map Fin.val)))[j]? = some y.val ∧
        (famL (rowsOf es) (inSet (U \ Naming.verts (toCells Sl)))
          (Sl.map (·.map Fin.val))).getD j [] = Naming.word X (toCells Sl) y
  /-- The classes by rank are the ordered word classes `Naming.wordClasses`. -/
  classL_eq : ∀ {n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}, IsEdgeList X es →
    ∀ {Sl : CellsL n}, WF Sl → ∀ U : Finset (Fin n),
      (classL (rowsOf es) (inSet (U \ Naming.verts (toCells Sl)))
          (Sl.map (·.map Fin.val))).map vset =
        Naming.wordClasses X (toCells Sl) (U \ Naming.verts (toCells Sl))
  /-- The receivers are at most the incidences, which are at most the degree sum. -/
  length_incidL_le : ∀ {n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}, IsEdgeList X es →
    ∀ (Sl : CellsL n) (inU : ℕ → Bool),
      (recvL (rowsOf es) inU (Sl.map (·.map Fin.val))).length ≤
        (incidL (rowsOf es) inU (Sl.map (·.map Fin.val))).length ∧
      (incidL (rowsOf es) inU (Sl.map (·.map Fin.val))).length ≤
        (Sl.flatten.map fun x => deg X x).sum
  /-- The stable sort of the incidences by the local index lists the cell indices of the
  family in order. -/
  famL_flatten_eq : ∀ (R : ℕ → List ℕ) (inU : ℕ → Bool) (Sl : List (List ℕ)),
    (sortIdx (fun k => (pairLocs R inU Sl).getD k 0) (recvL R inU Sl).length
        (incidL R inU Sl).length).map (fun k => ((incidL R inU Sl).map Prod.snd).getD k 0) =
      (famL R inU Sl).flatten
  /-- The block ends of the stable sort are the offsets of the family. -/
  off_keyed_eq : ∀ (R : ℕ → List ℕ) (inU : ℕ → Bool) (Sl : List (List ℕ)) (j : ℕ),
    Incidence.off (keyed (fun k => (pairLocs R inU Sl).getD k 0)
        (List.range (incidL R inU Sl).length)) j = offs (famL R inU Sl) j

end GraphLinear.NamingMachine
