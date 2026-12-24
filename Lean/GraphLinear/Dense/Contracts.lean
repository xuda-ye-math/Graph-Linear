import GraphLinear.Dense.Code
import GraphLinear.Dense.Invariants
import GraphLinear.Refine.Cost
import GraphLinear.Refine.RefineBy

/-!
# The contracts of the stage routines of the dense branch

The dense branch is proved correct and fast from the contracts of its stage routines. Each
contract states the cost of the routine in structured operations, what it computes and its
frame. The costs are upper bounds:

* `DenseInitSpec`: the scales, `20 (b + 1)`;
* `FillArrSpec`, `CopyArrSpec`: `6 n + 6`;
* `RefineStageSpec`: the refinement `refineBy X c A` by a marked set, `600 (n + ∑_{x ∈ A} deg x
  + 1)` (refinement lem::cost: the work is charged to the degrees of the selected vertices);
* `SizeTestSpec`: `30 (n + 1)`; `PickCellsSpec`: `60 (n + 1)`;
* `SelectPhaseSpec`: the selection phase, `10000 (n ℓ + m + 1)` on every input;
* `ChkHistSpec`: `10 (n + 2)`; `InitPropSpec`: `20 (n + 1)`;
* `PropStepSpec`: one step, `600` times the counted work `stepWork` of propagation lem::active;
* `FinalStageSpec`: the final naming, `100 (|S_{b-1}| + 1)`;
* `CompStageSpec`: the global colours and the residual components, `800 (n + m + 1)`;
* `CompleteSpec`: the completion, `1200 (n + m + 1)` and for every residual component `T` the
  cost `compCost Fl |T|` of its local instance and its local call;
* `LocalSpec`: what the branch needs from the local canonization routine.

`Contracts R` bundles the contracts of the routines `R`; the contracts of the written routines
`fillArr`, `copyArr` and `chkHist` are proved in `Dense/Glue.lean`.
-/

namespace GraphLinear.Dense

open Finset Scales Input Structured Refine Propagation Pilot Routines
open scoped Classical

/-- **The scales.** `v := b n`, `v + 1 := ℓ n`, `v + 2 := b n + 1`, `v + 3 := n + 1`, in at
most `20 (b n + 1)` operations, changing only the variables `v, …, v + 19`. -/
def DenseInitSpec (denseInit : ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t v n : ℕ) (σ : HState), σ.var t = n → σ.var (t + 4) = 1 →
    (t + 5 ≤ v ∨ v + 200 ≤ t) → 4 * (n + 2) < 2 ^ w →
    WP w (denseInit t v) (fun c τ => c ≤ 20 * (b n + 1) ∧ τ.var v = b n ∧
      τ.var (v + 1) = ℓ n ∧ τ.var (v + 2) = b n + 1 ∧ τ.var (v + 3) = n + 1 ∧
      τ.inp = σ.inp ∧ Ext (win v 0 20) (fun _ => False) [] 0 σ τ) σ

/-- **Filling an array** of `n` cells with the constant `c`, in at most `6 n + 6` operations,
with the scratch variables `v + 20, …, v + 29`. -/
def FillArrSpec (fillArr : ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t v A c n : ℕ) (σ : HState), σ.var t = n → σ.var (t + 4) = 1 →
    (t + 5 ≤ v ∨ v + 200 ≤ t) → (σ.arr A).length = n → n + c + 1 < 2 ^ w →
    WP w (fillArr t v A c) (fun k τ => k ≤ 6 * n + 6 ∧ τ.arr A = List.replicate n c ∧
      τ.inp = σ.inp ∧ Ext (win v 20 30) (· = A) [] 0 σ τ) σ

/-- **Copying an array** `A` of `n` cells into the array `B`, in at most `6 n + 6` operations,
with the scratch variables `v + 20, …, v + 29`. -/
def CopyArrSpec (copyArr : ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t v A B n : ℕ) (σ : HState), σ.var t = n → σ.var (t + 4) = 1 →
    (t + 5 ≤ v ∨ v + 200 ≤ t) → (σ.arr A).length = n → (σ.arr B).length = n → A ≠ B →
    n + 1 < 2 ^ w →
    WP w (copyArr t v A B) (fun k τ => k ≤ 6 * n + 6 ∧ τ.arr B = σ.arr A ∧
      τ.inp = σ.inp ∧ Ext (win v 20 30) (· = B) [] 0 σ τ) σ

/-- **Refinement by a marked set.** With a colouring `c` below `n` in the array `s` and the
indicator of a set `A` of vertices in the array `mk`, the array `o` receives the colours
`refineBy X c A`, in at most `600 (n + ∑_{x ∈ A} deg x + 1)` operations: only the rows of the
marked vertices are read (refinement lem::cost). Scratch variables `v + 20, …, v + 79`, scratch
arrays `e, …, e + 59`, and `64 (n + ∑_{x ∈ A} deg x + 1)` free cells. The number `2 m` of the
entries of the rows is a word: the entries are addressed by computed words, and the array that
holds them need not be live. -/
def RefineStageSpec (refineStage : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t a v e s mk o n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (c : Fin n → ℕ)
    (A : Finset (Fin n)) (σ : HState), IsEdgeList X es → (∀ x, c x < n) →
    HasRows t a n (Incidence.vals es) σ → (t + 5 ≤ v ∨ v + 200 ≤ t) →
    σ.arr s = List.ofFn c →
    σ.arr mk = List.ofFn (fun x : Fin n => if x ∈ A then 1 else 0) →
    (σ.arr o).length = n → [s, mk, o].Nodup →
    (∀ B ∈ [s, mk, o], (B < a + 1 ∨ a + 3 < B) ∧ (B < e ∨ e + 60 ≤ B)) →
    (e + 60 ≤ a + 1 ∨ a + 3 < e) → (∀ i, i < 60 → e + i ∉ σ.live) →
    σ.used + 64 * (n + ∑ x ∈ A, deg X x + 1) < 2 ^ w → 2 * es.length < 2 ^ w →
    WP w (refineStage t a v e s mk o) (fun k τ =>
      k ≤ 600 * (n + ∑ x ∈ A, deg X x + 1) ∧ τ.arr o = List.ofFn (refineBy X c A) ∧
      τ.inp = σ.inp ∧
      Ext (win v 20 80) (fun B => B = o ∨ e ≤ B ∧ B < e + 60) [] 0 σ τ) σ

/-- **The size test** of the colouring `c` (in the array `s`) at the scale `z ≤ n` (in the
variable `zv`): the variable `x` receives the bit of `SizeTest c z`, in at most `30 (n + 1)`
operations. Scratch variables `v + 20, …, v + 39`, scratch array `e`. -/
def SizeTestSpec (sizeTest : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t v e s zv x n z : ℕ) (c : Fin n → ℕ) (σ : HState), (∀ u, c u < n) →
    σ.var t = n → σ.var (t + 4) = 1 → (t + 5 ≤ v ∨ v + 200 ≤ t) →
    σ.arr s = List.ofFn c → σ.var zv = z → z ≤ n → (zv < v + 20 ∨ v + 40 ≤ zv) →
    (x < v + 20 ∨ v + 40 ≤ x) → s ≠ e → e ∉ σ.live → σ.used + n + 1 < 2 ^ w → Words w n →
    WP w (sizeTest t v e s zv x) (fun k τ => k ≤ 30 * (n + 1) ∧
      τ.var x = (if SizeTest c z then 1 else 0) ∧ τ.inp = σ.inp ∧
      Ext (fun y => y = x ∨ win v 20 40 y) (· = e) [] 0 σ τ) σ

/-- **The choice of the cells** (def::select, step 1) of a colouring `c` below `n` that refines
the degree partition, at the scale `z ≤ n`: the variable `x` receives the bit of
`(selectCells X c z).isSome`, and on success the array `mk` holds the indicator of the selected
set; in at most `60 (n + 1)` operations. The array `mk` keeps its length in both cases. Scratch
variables `v + 20, …, v + 49`, scratch arrays `e, e + 1, e + 2`. -/
def PickCellsSpec (pickCells : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t a v e s zv mk x n z : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (c : Fin n → ℕ)
    (σ : HState), IsEdgeList X es → (∀ u, c u < n) → Refines c (rounds X 1) →
    HasRows t a n (Incidence.vals es) σ → (t + 5 ≤ v ∨ v + 200 ≤ t) →
    σ.var (v + 1) = ℓ n → σ.arr s = List.ofFn c → σ.var zv = z → z ≤ n →
    (σ.arr mk).length = n → s ≠ mk → (zv < v + 20 ∨ v + 50 ≤ zv) →
    (x < v + 20 ∨ v + 50 ≤ x) →
    (∀ B ∈ [s, mk], (B < a + 1 ∨ a + 3 < B) ∧ (B < e ∨ e + 3 ≤ B)) →
    (∀ i, i < 3 → e + i ∉ σ.live) → σ.used + 3 * (n + 1) < 2 ^ w → Words w n →
    WP w (pickCells t a v e s zv mk x) (fun k τ => k ≤ 60 * (n + 1) ∧
      τ.var x = (if (selectCells X c z).isSome then 1 else 0) ∧
      (∀ A, selectCells X c z = some A →
        τ.arr mk = List.ofFn fun u : Fin n => if u ∈ A then 1 else 0) ∧
      (τ.arr mk).length = n ∧ τ.inp = σ.inp ∧
      Ext (fun y => y = x ∨ win v 20 50 y) (fun B => B = mk ∨ e ≤ B ∧ B < e + 3) [] 0 σ τ) σ

/-- **The selection phase** computes the outcome `selection X` of the selection loop in at most
`10000 (n ℓ + m + 1)` operations on every input, failures included (refinement lem::cost): the
loop performs at most `ℓ + 1` size tests, every restricted round costs
`O(n + ∑_{x ∈ A} deg x + 1)`, and the degree sums add up to at most `8 m`. -/
def SelectPhaseSpec (R : Procs) : Prop :=
  ∀ (w M t a v d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (σ : HState),
    IsEdgeList X es → Words w n → Env w M t a v d n (Incidence.vals es) σ →
    WP w (R.selectPhase t a v d) (fun k τ => k ≤ 10000 * (n * ℓ n + es.length + 1) ∧
      Selected v d X τ ∧ Fr 4 False v d σ τ) σ

/-- **The check of the histogram**: `ok := (the tables d + 8 and dref + 8 are equal)`, by a
scan of the `n + 1` cells in at most `10 (n + 2)` operations. Scratch variables
`v + 20, …, v + 29`. -/
def ChkHistSpec (chkHist : ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w t v d dref n : ℕ) (σ : HState), σ.var t = n → σ.var (t + 4) = 1 →
    (t + 5 ≤ v ∨ v + 200 ≤ t) → (σ.arr (d + 8)).length = n + 1 →
    (σ.arr (dref + 8)).length = n + 1 → n + 2 < 2 ^ w →
    WP w (chkHist t v d dref) (fun k τ => k ≤ 10 * (n + 2) ∧
      τ.var (v + 5) = (if σ.arr (d + 8) = σ.arr (dref + 8) then 1 else 0) ∧ τ.inp = σ.inp ∧
      Ext (fun y => y = v + 5 ∨ win v 20 30 y) (fun _ => False) [] 0 σ τ) σ

/-- **The start of the propagation phase** from the selection colouring in the array `d`: no
names, every vertex active in the order `0, …, n - 1` with its colour and the code `x + 1`, the
step counter `0`; in at most `20 (n + 1)` operations. -/
def InitPropSpec (initProp : ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w M t a v d n : ℕ) (X : Graph n) (es : List (ℕ × ℕ)) (c : Fin n → ℕ) (σ : HState),
    (∀ x, c x < n) → Env w M t a v d n es σ → σ.arr d = List.ofFn c →
    WP w (initProp t v d) (fun k τ => k ≤ 20 * (n + 1) ∧ PropAt v d X c 0 τ ∧
      Fr 6 False v d σ τ) σ

/-- **One step of the propagation phase**, from the state `k < b n` to the state `k + 1`
(`Propagation.step`), in at most `600 (1 + |S_{k-1}| + ∑_{x ∈ A_k} deg x)` operations, the
counted work `stepWork` of propagation lem::active. Scratch variables `v + 20, …, v + 119`,
scratch arrays `d + 20, …, d + 99`. The phase has `b n` steps, so the step counter `k + 1`
is a word. -/
def PropStepSpec (propStep : ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w M t a v d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (c : Fin n → ℕ) (k : ℕ)
    (σ : HState), IsEdgeList X es → (∀ x, c x < n) →
    Env w M t a v d n (Incidence.vals es) σ → PropAt v d X c k σ → k < b n →
    WP w (propStep t a v d) (fun cost τ => cost ≤ 600 * stepWork X c k ∧
      PropAt v d X c (k + 1) τ ∧ Fr 6 False v d σ τ) σ

/-- **The final naming** (`Propagation.finish`) from the state `b`: it gives the input
`residualInput X c` of the residual completion, in at most `100 (|S_{b-1}| + 1)` operations.
Scratch variables `v + 20, …, v + 59`, scratch arrays `d + 20, …, d + 29`. -/
def FinalStageSpec (finalStage : ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w M t a v d n : ℕ) (X : Graph n) (es : List (ℕ × ℕ)) (c : Fin n → ℕ) (σ : HState),
    (∀ x, c x < n) → Env w M t a v d n es σ → PropAt v d X c (b n) σ →
    WP w (finalStage t a v d) (fun cost τ => cost ≤ 100 * (#(Sset X c (b n)) + 1) ∧
      Named v d (residualInput X c) τ ∧ Fr 6 False v d σ τ) σ

/-- **The components of the remaining vertices** (records prop::residual, step 1), for an
input `I` given by the names, the marks and the colours: the global colours `sigRank`, the
components of the graph induced on the remaining vertices, stored component by component with
their offsets, and the table of the histogram; in at most `800 (n + m + 1)` operations. Scratch
variables `v + 20, …, v + 139`, scratch arrays `d + 20, …, d + 99`. -/
def CompStageSpec (compStage : ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w M t a v d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (I : Residual.Input n)
    (σ : HState), IsEdgeList X es → I.names.Nodup → Residual.ColoursIn I →
    Env w M t a v d n (Incidence.vals es) σ → Named v d I σ →
    WP w (compStage t a v d) (fun cost τ => cost ≤ 800 * (n + es.length + 1) ∧
      Comps v d X I τ ∧ Fr 6 False v d σ τ) σ

/-- **The contract of the local canonization** needed by the branch, on words of `w` bits for
structures of order at most `n` with vertex colours below `n` and pair colours `0`, `1`. With
the order `k` in the variable `x`, the vertex colours in the array `e` (`k` cells), the pair
colours in the array `e + 1` (`k²` cells, the pair `(i, j)` at `i k + j`), an array `e + 2` of
`k` cells, the arrays `e + 3, …, e + 39` dead and empty, a blank tape with the head at `0` and
`M` free cells, the routine `loc x e` writes the images of `Relations.localCanon C Y` into
`e + 2` in at most `Fl k` operations and leaves the tape blank. Scratch variables
`x + 1, …, x + 79`, scratch arrays `e + 3, …, e + 39`. -/
def LocalSpec (w n : ℕ) (C : Relations.GraphCanonizer) (Fl : ℕ → ℕ) (M : ℕ)
    (loc : ℕ → ℕ → Stmt) : Prop :=
  ∀ (x e k : ℕ) (Y : Coloured k) (σ : HState), k ≤ n → (∀ i, Y.vc i < n) →
    (∀ i j, Y.pc i j ≤ 1) → σ.var x = k → σ.arr e = tab k (Relations.vcN Y) →
    σ.arr (e + 1) = tab (k * k) (fun i => Relations.pcN Y (i / k) (i % k)) →
    (σ.arr (e + 2)).length = k →
    (∀ i, 3 ≤ i → i < 40 → e + i ∉ σ.live ∧ σ.arr (e + i) = []) →
    (σ.tape = fun _ => false) → σ.head = 0 → σ.used + M < 2 ^ w →
    WP w (loc x e) (fun c τ => c ≤ Fl k ∧
      τ.arr (e + 2) = permWords (Relations.localCanon C Y) ∧ τ.inp = σ.inp ∧
      Ext (win x 1 80) (fun B => e + 2 ≤ B ∧ B < e + 40) [] 0 σ τ) σ

/-- **The completion** (records prop::residual, steps 2 and 3) with the local routine `loc`:
for every component its local instance, one call of `loc` and its record; then the components
in the order of their records and the labelling. It costs at most `1200 (n + m + 1)`
operations and, for every component `T`, the cost `Fl |T| + 50 (|T|² + 1)` of its local
instance and its local call; it keeps the table of the histogram. Scratch variables
`v + 20, …, v + 199`, scratch arrays `d + 20, …, d + 99`. -/
def CompleteSpec (complete : (ℕ → ℕ → Stmt) → ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w M t a v d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n))
    (C : Relations.GraphCanonizer) (Fl : ℕ → ℕ) (loc : ℕ → ℕ → Stmt) (I : Residual.Input n)
    (σ : HState), LocalSpec w n C Fl M loc → IsEdgeList X es → I.names.Nodup →
    Env w M t a v d n (Incidence.vals es) σ → Comps v d X I σ →
    WP w (complete loc t a v d) (fun cost τ =>
      cost ≤ 1200 * (n + es.length + 1) + Residual.componentCost (compCost Fl) X I ∧
      (∃ π : Equiv.Perm (Fin n),
        Residual.IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y) X I π ∧
          τ.arr (d + 9) = permWords π) ∧
      τ.arr (d + 8) = σ.arr (d + 8) ∧ Fr 6 False v d σ τ) σ

/-- The contracts of the stage routines of the dense branch. -/
structure Contracts (R : Procs) : Prop where
  denseInit : DenseInitSpec R.denseInit
  refineStage : RefineStageSpec R.refineStage
  sizeTest : SizeTestSpec R.sizeTest
  pickCells : PickCellsSpec R.pickCells
  selectPhase : SelectPhaseSpec R
  initProp : InitPropSpec R.initProp
  propStep : PropStepSpec R.propStep
  finalStage : FinalStageSpec R.finalStage
  compStage : CompStageSpec R.compStage
  complete : CompleteSpec R.complete

end GraphLinear.Dense
