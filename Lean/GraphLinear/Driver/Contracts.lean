import GraphLinear.Components.Dense
import GraphLinear.Driver.Frames
import GraphLinear.Kernel.Accept
import GraphLinear.Kernel.Output
import GraphLinear.Pilot.Code
import GraphLinear.Propagation.Active
import GraphLinear.Structured.IncidenceGraph

/-!
# The routines of the two branches and their contracts

The driver of the combined algorithm (`linear def::algorithm`) is parametric in the routines
of its two branches, the kernel procedure and the second procedure. `Procs` is the record of
these routines and `Contracts` the record of their contracts; the driver is proved correct and
fast from the contracts alone.

Both procedures work on the incidence lists of the working graph `X`, at a variable base `t` and
an array base `a` (`Pilot.HasRows`), and leave the words of a labelling in an array.

The kernel procedure owns the variables `t + 990, …, t + 2999` and the arrays
`a + 1000, …, a + 1999`. It has three entries:

* `kernel t a k kN` on the first graph: when the procedure declines it runs `kN`; when it
  accepts it runs `k` with a labelling `π`, `Kernel.kernelRel … X π`, in the array `a + 1037`
  and the number `u` of ambiguous kernel vertices in the variable `t + 1500` (`KernelSpec`);
* `kernelCmp t a k` on the second graph when the first graph was accepted, with the number `U`
  of the first graph in the variable `t + 998`: it rejects when the procedure declines or
  `u ≠ U`, before any local canonization (`KernelCmpSpec`);
* `kernelTest t a k` on the second graph when the first graph was declined: it rejects when
  the procedure accepts and runs `k` otherwise (`KernelTestSpec`).

The second procedure owns a block of variables `v, …, v + 199` and of arrays `d, …, d + 99`.
`second t a v d vref dref k` runs `k` with the success flag of the selection in the variable
`v + 4` and, on success, a labelling `π`, `Propagation.SecondOutput … X π`, in the array
`d + 9`. With `vref = v` and `dref = d` it records the data of its run in its block
(`SecondSpec`); otherwise it compares its run with the data recorded in the block `vref`,
`dref` by a run on a first graph and rejects at the first difference (`SecondCmpSpec`). The
recorded data are described by a predicate `Log` on states, which depends on the block only
(`Contracts.log_congr`).

The costs are `K (n + m + 1)` plus `K f A j u` when the kernel procedure accepts, and
`K (c + 1)` for the counted cost `c = Components.denseCount A j X` of the second procedure; in
the comparison mode they are the same expressions for the first graph. The word length `w` is
at least `κ₀ b(n)`, the canonizer of the local instances is `C w`, and each routine needs and
keeps at most `(n + 2) ^ e₀` cells.
-/

namespace GraphLinear.Driver

open Machine Input Structured Structured.Incidence Scales Pilot
open scoped Classical

variable {n : ℕ}

/-- The routines of the two branches of the combined algorithm. Their contracts are the fields
of `Contracts`. -/
structure Procs where
  /-- The kernel procedure on the first graph, with the continuations of acceptance and of
  decline. -/
  kernel : ℕ → ℕ → Stmt → Stmt → Stmt
  /-- The kernel procedure on the second graph after an accepted first graph. -/
  kernelCmp : ℕ → ℕ → Stmt → Stmt
  /-- The tests of the kernel procedure on the second graph after a declined first graph. -/
  kernelTest : ℕ → ℕ → Stmt → Stmt
  /-- The second procedure `second t a v d vref dref k`: selection, propagation and the
  residual completion on the block `v`, `d`, compared with the block `vref`, `dref`. -/
  second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt

/-- The state in which a branch starts: the incidence lists of `es` at the bases `t`, `a`, the
arrays of the branch (the set `As`) dead and empty, `c` free cells, a blank tape and the head
at the origin. -/
structure Ready (w t a n : ℕ) (es : List (ℕ × ℕ)) (As : ℕ → Prop) (c : ℕ) (σ : HState) :
    Prop where
  rows : HasRows t a n es σ
  fresh : ∀ B, As B → B ∉ σ.live ∧ σ.arr B = []
  cap : σ.used + c < 2 ^ w
  tape : σ.tape = fun _ => false
  head : σ.head = 0

/-- The counted work of the kernel procedure beyond its linear part: `f A j u` for the local
canonization on the `u` ambiguous kernel vertices when the procedure accepts. -/
noncomputable def kernelWork (A j : ℕ) (X : Graph n) : ℕ :=
  if Kernel.KernelAccepts X (ℓ n) then f A j (Kernel.numAmbiguous X (ℓ n)) else 0

/-- The state in which the kernel procedure runs the continuation of acceptance: the words of
an admissible labelling in the array `a + 1037`, the number of ambiguous kernel vertices in the
variable `t + 1500`, and the frame of the procedure. -/
structure KernelPost (C : Relations.GraphCanonizer) (t a : ℕ) (X : Graph n) (c : ℕ)
    (σ τ : HState) : Prop where
  out : ∃ π : Equiv.Perm (Fin n),
    Kernel.kernelRel (Kernel.localCanonRel C) (ℓ n) X π ∧ τ.arr (a + 1037) = permWords π
  ambig : τ.var (t + 1500) = Kernel.numAmbiguous X (ℓ n)
  grows : Grows (win t 990 3000) (fun B => a + 1000 ≤ B ∧ B < a + 2000) c σ τ

/-- **The kernel procedure on the first graph.** From the incidence lists of an edge list of
`X`: if the procedure declines `X`, the continuation of decline runs, with the incidence lists
intact; if it accepts, the continuation of acceptance runs in a state described by
`KernelPost`. The cost is at most `K (n + m + 1)`, plus `K f A j u` on acceptance. -/
def KernelSpec (kernel : ℕ → ℕ → Stmt → Stmt → Stmt) (C : ℕ → Relations.GraphCanonizer)
    (A j K κ₀ e₀ : ℕ) : Prop :=
  ∀ (w t a n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)), IsEdgeList X es → κ₀ * b n ≤ w →
    Runs2 w (kernel t a)
      (Ready w t a n (vals es) (fun B => a + 1000 ≤ B ∧ B < a + 2000) ((n + 2) ^ e₀))
      (fun _ => ¬ Kernel.KernelAccepts X (ℓ n))
      (KernelPost (C w) t a X ((n + 2) ^ e₀))
      (Grows (win t 990 3000) (fun B => a + 1000 ≤ B ∧ B < a + 2000) ((n + 2) ^ e₀))
      (fun _ => K * (n + es.length + 1 + kernelWork A j X))

/-- **The kernel procedure in the comparison mode**, after an accepted first graph with `U`
ambiguous kernel vertices (in the variable `t + 998`). The routine rejects exactly when the
procedure declines `X` or the number of ambiguous kernel vertices of `X` is not `U`; otherwise
it runs its continuation with the words of an admissible labelling in the array `a + 1037`.
The cost is at most `K (n + m + 1 + f A j U)`, whatever `X` is. -/
def KernelCmpSpec (kernelCmp : ℕ → ℕ → Stmt → Stmt) (C : ℕ → Relations.GraphCanonizer)
    (A j K κ₀ e₀ : ℕ) : Prop :=
  ∀ (w t a n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (U : ℕ), IsEdgeList X es →
    κ₀ * b n ≤ w →
    Runs w (kernelCmp t a)
      (fun σ => Ready w t a n (vals es) (fun B => a + 1000 ≤ B ∧ B < a + 2000)
        ((n + 2) ^ e₀) σ ∧ σ.var (t + 998) = U)
      (fun _ => ¬ Kernel.KernelAccepts X (ℓ n) ∨ Kernel.numAmbiguous X (ℓ n) ≠ U)
      (KernelPost (C w) t a X ((n + 2) ^ e₀))
      (fun _ => K * (n + es.length + 1 + f A j U))

/-- **The tests of the kernel procedure**, after a declined first graph. The routine rejects
exactly when the procedure accepts `X`; otherwise it runs its continuation, with the incidence
lists intact. The cost is at most `K (n + m + 1)`. -/
def KernelTestSpec (kernelTest : ℕ → ℕ → Stmt → Stmt) (K κ₀ e₀ : ℕ) : Prop :=
  ∀ (w t a n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)), IsEdgeList X es → κ₀ * b n ≤ w →
    Runs w (kernelTest t a)
      (Ready w t a n (vals es) (fun B => a + 1000 ≤ B ∧ B < a + 2000) ((n + 2) ^ e₀))
      (fun _ => Kernel.KernelAccepts X (ℓ n))
      (Grows (win t 990 3000) (fun B => a + 1000 ≤ B ∧ B < a + 2000) ((n + 2) ^ e₀))
      (fun _ => K * (n + es.length + 1))

/-- The predicates on states that describe the data recorded by a run of the second procedure
on a graph: `Log w v d n X σ` for the word length `w` and the block `v`, `d`. -/
abbrev LogPred : Type := ∀ (_w _v _d n : ℕ), Graph n → HState → Prop

/-- The state in which the second procedure runs its continuation: the success flag of the
selection in the variable `v + 4`, on success the words of an admissible labelling in the array
`d + 9`, the recorded data of the run, and the frame of the procedure. -/
structure SecondPost (C : Relations.GraphCanonizer) (Log : LogPred) (w v d : ℕ) (X : Graph n)
    (c : ℕ) (σ τ : HState) : Prop where
  flag : τ.var (v + 4) = if (Refine.selection X).isSome then 1 else 0
  out : (Refine.selection X).isSome → ∃ π : Equiv.Perm (Fin n),
    Propagation.SecondOutput C X π ∧ τ.arr (d + 9) = permWords π
  log : Log w v d n X τ
  grows : Grows (win v 0 200) (fun B => d ≤ B ∧ B < d + 100) c σ τ

/-- **The second procedure on the first graph.** From the incidence lists of an edge list of
`X` and a block separated from them, the routine runs its continuation in a state described by
`SecondPost`; it does not reject. The cost is at most `K (c + 1)` for the counted cost
`c = Components.denseCount A j X`. -/
def SecondSpec (second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt)
    (C : ℕ → Relations.GraphCanonizer) (Log : LogPred) (A j K κ₀ e₀ : ℕ) : Prop :=
  ∀ (w t a v d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)), IsEdgeList X es →
    κ₀ * b n ≤ w → (t + 5 ≤ v ∨ v + 200 ≤ t) → (a + 4 ≤ d ∨ d + 100 ≤ a) →
    Runs w (second t a v d v d)
      (Ready w t a n (vals es) (fun B => d ≤ B ∧ B < d + 100) ((n + 2) ^ e₀))
      (fun _ => False)
      (SecondPost (C w) Log w v d X ((n + 2) ^ e₀))
      (fun _ => K * (Components.denseCount A j X + 1))

/-- **The second procedure in the comparison mode**, on a graph `Y` with as many edges as the
first graph `X`, whose recorded data are in the block `vX`, `dX`. There is a condition on the
two graphs, which fails for isomorphic graphs, such that the routine rejects exactly when it
holds; when it does not hold, the selection succeeds on `Y` exactly when it succeeds on `X`, and
the continuation runs in a state described by `SecondPost`. The cost is at most `K (c + 1)`
for the counted cost `c` of the first graph, whatever `Y` is. -/
def SecondCmpSpec (second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt)
    (C : ℕ → Relations.GraphCanonizer) (Log : LogPred) (A j K κ₀ e₀ : ℕ) : Prop :=
  ∀ (n : ℕ) (X Y : Graph n), ∃ D : Prop, (D → ¬ Nonempty (X ≃g Y)) ∧
    (¬ D → ((Refine.selection Y).isSome ↔ (Refine.selection X).isSome)) ∧
    ∀ (w t a v d vX dX : ℕ) (es : List (Fin n × Fin n)), IsEdgeList Y es →
      edgeCount Y = edgeCount X → κ₀ * b n ≤ w → (t + 5 ≤ v ∨ v + 200 ≤ t) →
      (a + 4 ≤ d ∨ d + 100 ≤ a) → (vX + 200 ≤ v ∨ v + 200 ≤ vX) →
      (dX + 100 ≤ d ∨ d + 100 ≤ dX) →
      Runs w (second t a v d vX dX)
        (fun σ => Ready w t a n (vals es) (fun B => d ≤ B ∧ B < d + 100) ((n + 2) ^ e₀) σ ∧
          Log w vX dX n X σ)
        (fun _ => D)
        (SecondPost (C w) Log w v d Y ((n + 2) ^ e₀))
        (fun _ => K * (Components.denseCount A j X + 1))

/-- **The contracts of the routines of the two branches**, for the routines `R`, the canonizer
`C w` of the local instances on words of `w` bits, the recorded data `Log` of the second
procedure, the constants `A`, `j` of the canonization bound, the cost factor `K`, the word
length factor `κ₀` and the exponent `e₀` of the cells. -/
structure Contracts (R : Procs) (C : ℕ → Relations.GraphCanonizer) (Log : LogPred)
    (A j K κ₀ e₀ : ℕ) : Prop where
  kernel : KernelSpec R.kernel C A j K κ₀ e₀
  kernelCmp : KernelCmpSpec R.kernelCmp C A j K κ₀ e₀
  kernelTest : KernelTestSpec R.kernelTest K κ₀ e₀
  second : SecondSpec R.second C Log A j K κ₀ e₀
  secondCmp : SecondCmpSpec R.second C Log A j K κ₀ e₀
  /-- The recorded data depend only on the variables and the arrays of their block. -/
  log_congr : ∀ (w v d n : ℕ) (X : Graph n) (σ τ : HState), Log w v d n X σ →
    (∀ x, v ≤ x → x < v + 200 → τ.var x = σ.var x) →
    (∀ B, d ≤ B → B < d + 100 → τ.arr B = σ.arr B) → Log w v d n X τ

end GraphLinear.Driver
