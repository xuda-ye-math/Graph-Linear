import GraphLinear.KernelMachine.Stages

/-!
# The kernel procedure on the machine: the stages after the second test

The stages of the kernel branch that run when the procedure accepts, except the local
canonization (`KernelMachine.Local`), with their windows of variables and their costs
(`X = n + m + 1`, `u` the number of ambiguous vertices): `decoRanks` (`2000, …, 2299`;
`6000 X`), `words` (`2300, …, 2399`; `2000 X`), `records` (`2400, …, 2499`; `3000 X`), `small`
(`2500, …, 2599`; `3000 X + 20 (u + 1)²`), `positions` (`2700, …, 2719`; `40 X`), `treeTrav`
(`2720, …, 2799`; `600 X`), `pathSort` (`2800, …, 2899`; `600 X`), `cycBlock`
(`2900, …, 3199`; `(3 cS + regBound S + 4000) X` for a routine `S` of Shiloach's theorem with
the constant `cS`), `freeBlock` (`3200, …, 3499`; `8000 X`), `emit` (`3500, …, 3599`;
`100 X`).
-/

namespace GraphLinear.KernelMachine

open Finset Machine Structured Decomp HEGraph Kernel Routines

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (es : List (Fin n × Fin n)) (ℓ : ℕ)
  (loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k)) (R : Procs) (t a : ℕ)

/-- The shape of the stage `decoRanks`. -/
def decoRanksShape : Shape where
  needA := [1000, 1002]
  needV := [0, 4]
  giveA := [1021, 1022]
  vlo := 2000
  vhi := 2300
  scratch := sc

/-- **The ranks of the decorations** (`kernel prop::completion` step 2, `records lem::forest`):
the level ranks `1021` of the decoration forest, and the ranks `1022` of the decorated trees at
the core vertices among the core vertices (one more counting pass, since the roots of the
forest are the core vertices and the vertices of free trees). -/
def decoRanks : Stage where
  toShape := decoRanksShape
  prog := fun k _ => R.decoRanks t a k
  keep := 2 * n
  peak := 512 * (n + es.length + 1)
  cost := 6000 * (n + es.length + 1)

/-- The shape of the stage `words`. -/
def wordsShape : Shape where
  needA := [1005, 1006, 1007, 1008, 1009, 1022]
  needV := [0, 4, 1000, 1002]
  giveA := [1023, 1024, 1025]
  vlo := 2300
  vhi := 2400
  scratch := sc

/-- **The words** (`kernel prop::completion` step 2): the word of an arc is the list of the
ranks of its internal vertices; a loop stores the smaller of its two words. The list ranks
`1023` of the stored words, the flags `1024` of the arcs whose own word is the stored one and
the flags `1025` of the stored arcs (every arc between distinct vertices, one arc per
loop). -/
noncomputable def words : Stage where
  toShape := wordsShape
  prog := fun k _ => R.words t a k
  keep := 3 * (arcs G (rows es)).length
  peak := 512 * (n + es.length + 1)
  cost := 2000 * (n + es.length + 1)

/-- The shape of the stage `records`. -/
def recordsShape : Shape where
  needA := [1005, 1006, 1023, 1025]
  needV := [0, 4, 1000]
  giveA := [1026]
  vlo := 2400
  vhi := 2500
  scratch := sc

/-- **The records** (`kernel prop::completion` step 2): the arcs are sorted by their two
endpoints (radix sort), the word ranks of the stored arcs sorted within every group, and the
groups ranked as lists; the rank `0` is reserved for the empty record. The array `1026` holds,
for every arc, the rank of the record of its ordered pair of endpoints. -/
noncomputable def records : Stage where
  toShape := recordsShape
  prog := fun k _ => R.records t a k
  keep := (arcs G (rows es)).length
  peak := 512 * (n + es.length + 1)
  cost := 3000 * (n + es.length + 1)

/-- The shape of the stage `small`. -/
def smallShape : Shape where
  needA := [1005, 1006, 1016, 1017, 1018, 1020, 1022, 1026]
  needV := [0, 4, 1000, 1800, 1802]
  giveA := [1027, 1028]
  vlo := 2500
  vhi := 2600
  scratch := sc

/-- **The small relation** (`kernel prop::completion` step 3): for every ambiguous vertex the
list of its colour rank, its decoration rank and its nonempty records to the named vertices
(sorted by the position of the named vertex), ranked as lists: the vertex colours `1027`; and
the `u × u` table `1028` of the record ranks of the pairs of ambiguous vertices, filled from
the arcs (the empty record has rank `0`, the initial value of the table). -/
noncomputable def small : Stage where
  toShape := smallShape
  prog := fun k _ => R.small t a k
  keep := numAmbiguous G ℓ + numAmbiguous G ℓ * numAmbiguous G ℓ
  peak := 512 * (n + es.length + 1) + 2 * (numAmbiguous G ℓ + 1) ^ 2
  cost := 3000 * (n + es.length + 1) + 20 * (numAmbiguous G ℓ + 1) ^ 2

/-- The shape of the stage `positions`. -/
def positionsShape : Shape where
  needA := [1019, 1020, 1029]
  needV := [0, 4, 1800, 1802]
  giveA := [1030, 1031]
  vlo := 2700
  vhi := 2720

/-- **The branch list** (`kernel prop::completion` step 4): the named vertices in the order of
their colours, then the ambiguous vertices in the order of the local canonization; the
positions `1030` of the branch vertices and the list `1031`. -/
noncomputable def positions : Stage where
  toShape := positionsShape
  prog := fun k _ => R.positions t a k
  keep := n + (branchList G loc ℓ).length
  peak := 512 * (n + es.length + 1)
  cost := 40 * (n + es.length + 1)

/-- The shape of the stage `treeTrav`. -/
def treeTravShape : Shape where
  needA := [1000, 1002, 1021]
  needV := [0, 4]
  giveA := [1032, 1033]
  vlo := 2720
  vhi := 2800
  scratch := sc

/-- **The traversals of the decorated trees** (`kernel prop::completion` step 4,
`records lem::forest`): the children lists of the decoration forest, sorted by level rank with a
stable sort, and the traversal of the tree at every core vertex (`trav`); offsets `1032`,
entries `1033`. -/
noncomputable def treeTrav : Stage where
  toShape := treeTravShape
  prog := fun k _ => R.treeTrav t a k
  keep := n + 1 + (trs G).flatten.length
  peak := 512 * (n + es.length + 1)
  cost := 600 * (n + es.length + 1)

/-- The shape of the stage `pathSort`. -/
def pathSortShape : Shape where
  needA := [1005, 1006, 1007, 1023, 1024, 1025, 1030]
  needV := [0, 4, 1000, 1001]
  giveA := [1034]
  vlo := 2800
  vhi := 2900
  scratch := sc

/-- **The path list** (`kernel prop::completion` step 4): one arc for every kernel edge (from
the earlier endpoint; for a loop the arc with the smaller word), sorted by the positions of the
endpoints and the word rank with stable counting sorts; the list `1034` of arc indices. -/
noncomputable def pathSort : Stage where
  toShape := pathSortShape
  prog := fun k _ => R.pathSort t a k
  keep := (pathList G (rows es) (branchList G loc ℓ)).length
  peak := 512 * (n + es.length + 1)
  cost := 600 * (n + es.length + 1)

/-- The shape of the stage `cycBlock`. -/
def cycBlockShape : Shape where
  needA := [2, 3, 1000, 1002, 1003, 1021, 1022]
  needV := [0, 1, 4]
  giveA := [1035]
  giveV := [2900]
  vlo := 2900
  vhi := 3200
  scratch := sc

/-- **The block of the pure cycles** (`kernel prop::completion` step 4,
`records lem::necklaces`): every pure cycle is read along the cycle as the word of the ranks of
its decorated trees; the least rotation of the word and of its reversal (two calls of
Shiloach's routine `S` on the most recent array) give its dihedral minimum; the cycles are
sorted by these words (list ranks) and written from their least rotation, every cycle vertex
followed by its tree. The list `1035` holds the vertices of the pure cycles and of their trees
in an admissible order, the variable `2900` its length. -/
noncomputable def cycBlock (cS : ℕ) (S : Program) : Stage where
  toShape := cycBlockShape
  prog := fun k _ => R.cycBlock cS S t a k
  keep := #(cycPart G)
  peak := (cS + 512) * (n + es.length + 1)
  cost := (3 * cS + Program.regBound S + 4000) * (n + es.length + 1)

/-- The shape of the stage `freeBlock`. -/
def freeBlockShape : Shape where
  needA := [2, 3, 1003]
  needV := [0, 1, 4]
  giveA := [1036]
  giveV := [3200]
  vlo := 3200
  vhi := 3500
  scratch := sc

/-- **The block of the free trees** (`kernel prop::completion` step 4, `records lem::forest`):
the centres of the free trees by peeling leaves in rounds, the rooted codes by level ranks, the
trees in the order of their codes; the list `1036` of the vertices of the free trees in an
admissible order, the variable `3200` its length. -/
noncomputable def freeBlock : Stage where
  toShape := freeBlockShape
  prog := fun k _ => R.freeBlock t a k
  keep := #(freePart G)
  peak := 512 * (n + es.length + 1)
  cost := 8000 * (n + es.length + 1)

/-- The shape of the stage `emit`. -/
def emitShape : Shape where
  needA := [1008, 1009, 1031, 1032, 1033, 1034, 1035, 1036]
  needV := [0, 4, 1000, 1001, 2900, 3200]
  giveA := [1037]
  vlo := 3500
  vhi := 3600
  scratch := sc

/-- **The labelling** (`kernel prop::completion` step 4): the traversal is written in the order
branch list, attached trees of the branch vertices, suppressed paths in the order of the path
list (every internal vertex followed by its tree), pure cycles, free trees; the array `1037`
holds the position of every vertex in the traversal. -/
def emit : Stage where
  toShape := emitShape
  prog := fun k _ => R.emit t a k
  keep := n
  peak := 512 * (n + es.length + 1)
  cost := 100 * (n + es.length + 1)

end GraphLinear.KernelMachine
