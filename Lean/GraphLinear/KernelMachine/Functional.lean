import GraphLinear.KernelMachine.Tables

/-!
# The kernel procedure on the machine: the functional layer

The pure functions on numbers and lists that the stages of the kernel branch evaluate. A stage
is proved in two independent parts: its program computes the pure function (program logic), and
the pure function is the value of the kernel specification (mathematics).

* `nextCore`, `trace`: the walk from a dart at a branch vertex through the vertices of core
  degree two, which lists the internal vertices of a suppressed path and finds its head and its
  opposite arc;
* `hangs`, `dparOf`, `forestOf`: the parents of the decoration forest from the attachments of
  the peeling, and the rooted forest of a table of parents and marks
  (`decoForest_eq_forestOf`);
* `capProd`: the product capped at a bound, which decides the first test without large numbers
  (`firstTest_iff_capProd`);
* `layer`, `treeBall`: the arcs at a given depth of the unfolding at a vertex and the test of
  the tree balls;
* `IsMsgTable`: the equation of the messages on numbered arcs;
* the restoration: `isQList_qOrder`, `branchList_nodup`, `isKernelTrav_emit` (the traversal
  written by the last stage is a traversal of the kernel procedure), `travLabels_of_idxOf`.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Decomp HEGraph Kernel

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- A function on the vertices as a function on the numbers (`0` from `n` on). -/
def ext0 (f : Fin n → ℕ) (v : ℕ) : ℕ := if h : v < n then f ⟨v, h⟩ else 0

/-- The value of a function on the kernel arcs at the arc of index `j`. -/
noncomputable def anum (R : ℕ → List ℕ) (f : KHalf G → ℕ) (j : ℕ) : ℕ :=
  (atab G R f)[j]?.getD 0

/-- The indices of the kernel arcs with tail `v`: the kernel incidence list of `v`. -/
noncomputable def kout (R : ℕ → List ℕ) (v : ℕ) : List ℕ :=
  (List.range (arcs G R).length).filter fun j => anum G R (fun h => h.1.fst.val) j = v

/-! ### The suppressed paths (`decompose`) -/

/-- The core neighbour of `w` other than `v`, for a vertex `w` of core degree two. -/
def nextCore (R : ℕ → List ℕ) (cd : ℕ → ℕ) (v w : ℕ) : ℕ :=
  ((R w).filter fun x => cd x ≠ 0 ∧ x ≠ v).headD 0

/-- The walk from the dart `(v, w)` through the vertices of core degree two: the list of these
vertices, the vertex at which the walk stops and the vertex before it. -/
def trace (R : ℕ → List ℕ) (cd : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ × ℕ × ℕ
  | 0, v, w => ([], w, v)
  | f + 1, v, w =>
    if cd w = 2 then ((w :: (trace R cd f w (nextCore R cd v w)).1),
      (trace R cd f w (nextCore R cd v w)).2)
    else ([], w, v)

/-! ### The decoration forest -/

/-- The chain of attachments from `v` reaches the core within the given number of steps. -/
def hangs (par cd : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, v => decide (cd v ≠ 0)
  | f + 1, v => decide (cd v ≠ 0) || (decide (par v ≠ 0) && hangs par cd f (par v - 1))

/-- The parent in the decoration forest from the attachments of the peeling: the attachment of
an exterior vertex whose chain of attachments reaches the core, `0` otherwise. -/
def dparOf (par cd : ℕ → ℕ) (N v : ℕ) : ℕ :=
  if cd v = 0 ∧ hangs par cd N v = true then par v else 0

/-- The rooted forest given by a table of parents (`u + 1` for the parent `u`, `0` at a root)
and a table of marks. -/
def forestOf (N : ℕ) (par mark : ℕ → ℕ) : Forest.RForest N :=
  ⟨fun v => if h : 0 < par v ∧ par v - 1 < N then some ⟨par v - 1, h.2⟩ else none,
    fun v => mark v⟩


theorem ext0_val (f : Fin n → ℕ) (v : Fin n) : ext0 f v = f v := by
  simp [ext0]

/-- The decoration forest is the forest of the table of decoration parents, with the mark `1`
everywhere. -/
theorem decoForest_eq_forestOf : decoForest G = forestOf n (ext0 (dpar G)) fun _ => 1 := by
  refine Forest.RForest.ext (funext fun v => ?_) (funext fun v => rfl)
  have key : ∀ x : Option (Fin n), x =
      if h : 0 < (x.elim 0 fun u => u.val + 1) ∧ (x.elim 0 fun u => u.val + 1) - 1 < n then
        some ⟨(x.elim 0 fun u => u.val + 1) - 1, h.2⟩ else none := by
    rintro (_ | u)
    · simp
    · simp [u.2]
  simpa only [forestOf, ext0_val, dpar] using key ((decoForest G).parent v)

/-! ### The first test (`firstTest`) -/

/-- The product `N * b ^ e` capped at `c`, by `e` capped multiplications. -/
def capProd (c N b : ℕ) : ℕ → ℕ
  | 0 => min c N
  | e + 1 => min c (capProd c N b e * b)

theorem capProd_eq {c N b : ℕ} (hb : 1 ≤ b) : ∀ e, capProd c N b e = min c (N * b ^ e)
  | 0 => by simp [capProd]
  | e + 1 => by
    rw [capProd, capProd_eq hb e, pow_succ, ← mul_assoc]
    rcases le_total c (N * b ^ e) with h | h
    · rw [min_eq_left h, min_eq_left (Nat.le_mul_of_pos_right c hb),
        min_eq_left (h.trans (Nat.le_mul_of_pos_right _ hb))]
    · rw [min_eq_right h]

/-- **The capped product decides the first test.** -/
theorem firstTest_iff_capProd (ℓ : ℕ) :
    FirstTest G ℓ ↔ capProd (n + 1) (numCandidates G ℓ) (1 + kernelMaxDegree G)
      (3 * seedRadius ℓ + 2) ≤ n := by
  rw [firstTest_iff, capProd_eq (by omega), Fintype.card_fin]
  omega

/-! ### The balls (`balls`) -/

/-- The arcs at depth `i` of the unfolding at `x`, for the incidence lists `out`, the heads `hd`
and the opposite arcs `op`. -/
def layer (out : ℕ → List ℕ) (hd op : ℕ → ℕ) (x : ℕ) : ℕ → List ℕ
  | 0 => out x
  | i + 1 => (layer out hd op x i).flatMap fun j => (out (hd j)).filter (· ≠ op j)

/-- The test of the ball of radius `d` at `x`: the heads of the arcs of depths below `d` are
distinct and different from `x`, and no arc of depth `d` (the arcs that leave the boundary) ends
at one of them or at `x`. -/
def treeBall (out : ℕ → List ℕ) (hd op : ℕ → ℕ) (x d : ℕ) : Bool :=
  decide ((x :: (List.range d).flatMap fun i => (layer out hd op x i).map hd).Nodup) &&
    (layer out hd op x d).all fun j =>
      decide (hd j ∉ x :: (List.range d).flatMap fun i => (layer out hd op x i).map hd)

/-! ### The messages (`messages`) -/

/-- The numeric form of the equation of the messages (`kernel def::messages`), for `A` arcs
with tails `tl`, heads `hd`, opposite arcs `op`, the names plus one of the seeds in `sn` and the
cap `R`: an arc at a seed carries the length `1` and the name of the seed; any other arc
carries the least pair among the messages of length below `R` that arrive at its tail on the
other arcs, with one more step, and no message (`0, 0`) if there is none. -/
def IsMsgTable (A R : ℕ) (tl hd op sn len nm : ℕ → ℕ) : Prop :=
  ∀ j < A,
    if sn (tl j) ≠ 0 then len j = 1 ∧ nm j = sn (tl j) - 1
    else if ∀ i < A, hd i = tl j → i ≠ op j → len i = 0 ∨ R ≤ len i then len j = 0 ∧ nm j = 0
    else ∃ i < A, hd i = tl j ∧ i ≠ op j ∧ len i ≠ 0 ∧ len i < R ∧
      len j = len i + 1 ∧ nm j = nm i ∧
      ∀ i' < A, hd i' = tl j → i' ≠ op j → len i' ≠ 0 → len i' < R →
        toLex (len i, nm i) ≤ toLex (len i', nm i')


/-! ### The restoration -/

variable (loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k))

/-- The ambiguous vertices in the order of the local canonization form an admissible order of
`Q`. -/
theorem isQList_qOrder (ℓ : ℕ) : IsQList G (lcOf loc) ℓ (qOrder G loc ℓ) := by
  refine ⟨_, qEnum G ℓ, loc _ (qInst G ℓ),
    fun i j h => ((ambiguousSet G ℓ).orderEmbOfFin rfl).injective h, fun x => ?_, rfl, rfl⟩
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (ambiguousSet G ℓ) rfl]
  rfl

/-- The branch list lists every kernel vertex once. -/
theorem branchList_nodup (ℓ : ℕ) :
    (branchList G loc ℓ).Nodup ∧ ∀ x, x ∈ branchList G loc ℓ :=
  branchList_spec (isNamedList_namedList G ℓ) (isQList_qOrder G loc ℓ)

/-- **The traversal written by the last stage is a traversal of the kernel procedure**, for
canonical traversals of the decorated trees, an admissible path list `P` and any admissible
blocks of the pure cycles and of the free trees. -/
theorem isKernelTrav_emit (ℓ : ℕ) {tr : Fin n → List (Fin n)} {P : List (KHalf G)}
    {Lc Lf : List (Fin n)} (hT : ∀ v ∈ core G, (decoForest G).IsCanonTrav v (tr v))
    (hP : IsPathList G (branchList G loc ℓ) P)
    (hc : IsPartBlock G (fun _ => Necklace.Necklaces.canonRel) (cycPart G) Lc)
    (hf : IsPartBlock G (fun _ => Forest.freeForestCanonRel) (freePart G) Lf) :
    IsKernelTrav G (lcOf loc) ℓ
      ((branchList G loc ℓ).map Subtype.val ++
        ((branchList G loc ℓ).map fun b => (tr b.1).tail).flatten ++
        (P.map fun h => ((interior G h).map tr).flatten).flatten ++ Lc ++ Lf) :=
  ⟨namedList G ℓ, qOrder G loc ℓ, isNamedList_namedList G ℓ, isQList_qOrder G loc ℓ,
    tr, P, Lc, Lf, hT, hP, hc, hf, rfl⟩

/-- The positions in a traversal that lists every vertex once are the labels read off the
traversal. -/
theorem travLabels_of_idxOf {τ : List (Fin n)} (hτ : ∀ v, v ∈ τ) (π : Equiv.Perm (Fin n))
    (hπ : ∀ v, (π v : ℕ) = τ.idxOf v) : Forest.TravLabels τ π := by
  intro v
  rw [hπ v]
  exact List.getElem?_idxOf (hτ v)

/-- The relation of the local canonization of a graph canonizer. -/
theorem lcOf_localCanon (C : Relations.GraphCanonizer) :
    lcOf (fun _ X => Relations.localCanon C X) = localCanonRel C := rfl

end GraphLinear.KernelMachine
