import GraphLinear.KernelMachine.Tables
import GraphLinear.Routines.LeafCount

/-!
# The kernel procedure on the machine: the stages up to the second test

The kernel branch is a pipeline of stages (`Structured.Stage`). The programs of the stages
that are not written in the library are the fields of `Procs`; a stage is defined from its
program by its shape (the offsets of the arrays and variables it needs and gives, its window of
variables, its scratch arrays), the cells it keeps, the free cells it needs and its cost. With
`X = n + m + 1`, every stage needs at most `512 X` free cells.

The stages of this module, with their windows of variables and their costs:
`decompose` (`1000, …, 1199`; `1000 X`), `leaves` (`1200, …, 1219`; `20 X`), `firstTest`
(`1220, …, 1299`; `100 X + 100 (ℓ² + 1)`), `balls` (`1300, …, 1399`; `400 X`), `seedNames`
(`1400, …, 1699`; `8000 X`), `messages` (`1700, …, 1799`; `400 X`), `colours`
(`1800, …, 1999`; `3000 X`). The scratch arrays `1100, …, 1299` are shared by the stages, which
allocate and release them themselves.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Structured Decomp HEGraph Kernel Routines

/-- **The programs of the stages of the kernel branch** that are parameters of the branch. Each
takes the variable base, the array base and its continuation; the block of the pure cycles also
takes the constant and the routine of Shiloach's theorem. -/
structure Procs where
  /-- The decomposition. -/
  decompose : ℕ → ℕ → Stmt → Stmt
  /-- The first test. -/
  firstTest : ℕ → ℕ → Stmt → Stmt
  /-- The balls of the candidates. -/
  balls : ℕ → ℕ → Stmt → Stmt
  /-- The names of the seeds. -/
  seedNames : ℕ → ℕ → Stmt → Stmt
  /-- The messages. -/
  messages : ℕ → ℕ → Stmt → Stmt
  /-- The colours. -/
  colours : ℕ → ℕ → Stmt → Stmt
  /-- The ranks of the decorations. -/
  decoRanks : ℕ → ℕ → Stmt → Stmt
  /-- The words. -/
  words : ℕ → ℕ → Stmt → Stmt
  /-- The records. -/
  records : ℕ → ℕ → Stmt → Stmt
  /-- The small relation. -/
  small : ℕ → ℕ → Stmt → Stmt
  /-- The branch list. -/
  positions : ℕ → ℕ → Stmt → Stmt
  /-- The traversals of the decorated trees. -/
  treeTrav : ℕ → ℕ → Stmt → Stmt
  /-- The path list. -/
  pathSort : ℕ → ℕ → Stmt → Stmt
  /-- The block of the pure cycles. -/
  cycBlock : ℕ → Program → ℕ → ℕ → Stmt → Stmt
  /-- The block of the free trees. -/
  freeBlock : ℕ → ℕ → Stmt → Stmt
  /-- The labelling. -/
  emit : ℕ → ℕ → Stmt → Stmt

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (es : List (Fin n × Fin n)) (ℓ : ℕ)
  (R : Procs) (t a : ℕ)

/-- The offsets of the scratch arrays shared by the stages. -/
def sc : List ℕ := List.range' 1100 200

/-- The shape of the stage `decompose`. -/
def decomposeShape : Shape where
  needA := [2, 3]
  needV := [0, 1, 4]
  giveA := [1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009]
  giveV := [1000, 1001, 1002]
  vlo := 1000
  vhi := 1200
  scratch := sc

/-- **The decomposition** (`kernel lem::decomposition`). Peeling to the 2-core with attachments,
then for every dart at a branch vertex the walk through the vertices of core degree two up to
the next branch vertex (`trace`), the numbering of the kernel arcs, the kinds of the vertices
and the parents of the decoration forest (`dparOf`). Arrays: `1000` core degrees, `1001` branch
flags, `1002` decoration parents, `1003` kinds, `1004` offsets of the kernel incidence lists,
`1005` tails, `1006` heads and `1007` opposite arcs of the kernel arcs, `1008` offsets and
`1009` entries of the lists of internal vertices. Variables: `1000` the number of kernel arcs,
`1001` the number of branch vertices, `1002` the total length of the lists of internal
vertices. -/
noncomputable def decompose : Stage where
  toShape := decomposeShape
  prog := fun k _ => R.decompose t a k
  keep := 5 * n + 4 * (arcs G (rows es)).length + 2 + (ints G (rows es)).flatten.length
  peak := 512 * (n + es.length + 1)
  cost := 1000 * (n + es.length + 1)

/-- The shape of the stage `leaves`. -/
def leavesShape : Shape where
  needA := [2, 3]
  needV := [0, 1, 4]
  giveA := [1010]
  vlo := 1200
  vhi := 1220

/-- The program of the stage `leaves`, with its continuation: `n` and the constant one are
copied into the window of `Peel.leafCounts`. -/
def leavesP (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (t + 1201) 0) <| .seq (.alu .add (t + 1200) t (t + 1201)) <|
    .seq (.const (t + 1202) 1) <| Peel.leafCounts (t + 1200) (a + 1010) (a + 3) (a + 2) k

/-- **The leaf counts** (`kernel def::seeds`): the array `1010` of the numbers of neighbours of
degree one. -/
def leaves : Stage where
  toShape := leavesShape
  prog := fun k _ => leavesP t a k
  keep := n
  peak := 512 * (n + es.length + 1)
  cost := 20 * (n + es.length + 1)

/-- The shape of the stage `firstTest`. -/
def firstTestShape : Shape where
  needA := [1000, 1001, 1010]
  needV := [0, 4, 999]
  giveA := [1011]
  giveV := [1220, 1221, 1222]
  vlo := 1220
  vhi := 1300
  scratch := sc

/-- **The first test** (`kernel def::seeds`, `prop::completion` step 1): the sorted list `1011`
of the candidates, their number in the variable `1220`, the maximum degree of the kernel in
`1221` and the bit of the first test `N* (1 + Δ) ^ (3 r + 2) ≤ n` in `1222`, by a product capped
at `n + 1` (`capProd`; a factor is multiplied in only when the product stays at most `n`, which
a division decides, so that no number above `n + 1` is formed). -/
noncomputable def firstTest : Stage where
  toShape := firstTestShape
  prog := fun k _ => R.firstTest t a k
  keep := numCandidates G ℓ
  peak := 512 * (n + es.length + 1)
  cost := 100 * (n + es.length + 1) + 100 * (ℓ ^ 2 + 1)

/-- The shape of the stage `balls`. -/
def ballsShape : Shape where
  needA := [1001, 1004, 1005, 1006, 1007, 1011]
  needV := [0, 4, 999, 1000, 1220, 1221]
  giveA := [1012]
  vlo := 1300
  vhi := 1400
  scratch := sc

/-- **The balls of the candidates** (`kernel prop::completion` step 1): for every candidate a
search of its ball of radius `3 r` in the kernel with one array of timestamps, scanning the
arcs that leave the boundary (`treeBall`); the flags `1012` of the retained candidates. When the
first test passes, the unfoldings of depth `3 r` of the candidates have at most `n` arcs in
all, which bounds the work. -/
def balls : Stage where
  toShape := ballsShape
  prog := fun k _ => R.balls t a k
  keep := n
  peak := 512 * (n + es.length + 1)
  cost := 400 * (n + es.length + 1)

/-- The shape of the stage `seedNames`. -/
def seedNamesShape : Shape where
  needA := [1001, 1004, 1005, 1006, 1007, 1010, 1011, 1012]
  needV := [0, 4, 999, 1000, 1220]
  giveA := [1013]
  giveV := [1400]
  vlo := 1400
  vhi := 1700
  scratch := sc

/-- **The seed names** (`kernel def::seeds`): the unfoldings of depth `r` of the retained
candidates are copied into one rooted forest (at most `n` nodes when the first test passes,
marks from the leaf counts) and ranked level by level; a seed is a retained candidate whose
rank at depth zero occurs once, and its name is the dense rank of that rank among the seeds.
The array `1013` holds the name plus one at the seeds and zero elsewhere, the variable `1400`
the number of seeds. -/
def seedNames : Stage where
  toShape := seedNamesShape
  prog := fun k _ => R.seedNames t a k
  keep := n
  peak := 512 * (n + es.length + 1)
  cost := 8000 * (n + es.length + 1)

/-- The shape of the stage `messages`. -/
def messagesShape : Shape where
  needA := [1001, 1004, 1005, 1006, 1007, 1013]
  needV := [0, 4, 999, 1000, 1400]
  giveA := [1014, 1015]
  vlo := 1700
  vhi := 1800
  scratch := sc

/-- **The messages** (`kernel lem::queue`): one pass with a first-in first-out queue over the
kernel arcs, the seeds enqueued in increasing order of their names, lengths capped at
`R = ℓ ^ 8`; every vertex forwards the first message that arrives to all its other arcs and the
second one to the arc on which the first arrived. The arrays `1014` and `1015` hold the length
and the seed name of the message of every arc (`0, 0` for a missing message). -/
noncomputable def messages : Stage where
  toShape := messagesShape
  prog := fun k _ => R.messages t a k
  keep := 2 * (arcs G (rows es)).length
  peak := 512 * (n + es.length + 1)
  cost := 400 * (n + es.length + 1)

/-- The shape of the stage `colours`. -/
def coloursShape : Shape where
  needA := [1001, 1004, 1005, 1006, 1007, 1013, 1014, 1015]
  needV := [0, 4, 999, 1000, 1001, 1400]
  giveA := [1016, 1017, 1018, 1019, 1020]
  giveV := [1800, 1801, 1802]
  vlo := 1800
  vhi := 2000
  scratch := sc

/-- **The colours** (`kernel def::messages`, `def::trial`): for every branch vertex the two least
messages arriving on its arcs, the ranks `1016` of the colours (list ranks of the flattened
colours, then dense ranks with the seed flag), the flags `1017` of the vertices whose colour
occurs twice, the positions `1018` and the list `1019` of the named vertices in the order of
their colours, the list `1020` of the ambiguous vertices. Variables: `1800` the number `u` of
ambiguous vertices, `1801` the bit of the second test `u ≤ 2 ^ ℓ ^ 10` (decided by doubling a
power at most `ℓ ^ 10` times while it is below `u`), `1802` the number of named vertices. -/
noncomputable def colours : Stage where
  toShape := coloursShape
  prog := fun k _ => R.colours t a k
  keep := 3 * n + (namedList G ℓ).length + numAmbiguous G ℓ
  peak := 512 * (n + es.length + 1)
  cost := 3000 * (n + es.length + 1)

end GraphLinear.KernelMachine
