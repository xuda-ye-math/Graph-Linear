import GraphLinear.Basic
import GraphLinear.HEGraph.DisjointCycles
import GraphLinear.Kernel.Seeds
import GraphLinear.Scales
import GraphLinear.Seeds.Bits

/-!
# The failure events of `seeds thm::sparse`

Two properties of a half-edge multigraph with bits: `TypesDistinct` (the marked radius-`r` balls
at the centres of tree balls of radius `a` are pairwise non-isomorphic, `seeds lem::distinct`) and
`ReachBits` (every branch at the centre of a tree ball of radius `4R` has a bit `true` at
distance exactly `R`, `seeds lem::reach`). The failure events of the kernel procedure on a graph:
some naming injective on the seeds is declined (`Declines`), the first test fails, there are many
candidates, two marked types repeat, a branch has no candidate at distance `R`, and many kernel
vertices have no tree ball of radius `4R`. Invariance of the two properties under isomorphisms
and two facts on tree balls close the file.
-/

namespace GraphLinear

open Finset Scales Decomp Kernel HEGraph

namespace HEGraph

/-- A ball inside a tree ball is a tree ball. -/
theorem IsTreeBall.of_mem_ball {V H : Type*} [DecidableEq V] [Fintype H] (X : HEGraph V H)
    {v x : V} {A B a : ℕ} (hv : X.IsTreeBall v A) (hx : x ∈ X.ball v B) (hle : B + a ≤ A) :
    X.IsTreeBall x a :=
  fun c hc hin => hv c hc fun h hh =>
    X.ball_mono v hle (X.ball_subset_ball hx (hin h hh))

end HEGraph

namespace Seeds

/-- The marks are the bits of the threshold `1`. -/
theorem markOf_eq_bitsOf {B : Type*} (d : B → ℕ) : markOf d = bitsOf 1 d := by
  funext x
  simp [markOf, bitsOf, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

/-! ### Two properties of a half-edge multigraph with bits -/

section Props

variable {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]

/-- The marked radius-`r` balls at the centres of tree balls of radius `a` are pairwise
non-isomorphic. -/
def TypesDistinct (X : HEGraph V H) (σ : V → Bool) (r a : ℕ) : Prop :=
  ∀ u v, u ≠ v → X.IsTreeBall u a → X.IsTreeBall v a → ¬ X.MarkedBallIso σ u v r

/-- Finding names: at every centre of a tree ball of radius `4R`, every branch has a vertex with
bit `true` at distance exactly `R` (the end of a nonbacktracking walk of length `R` starting with
the arc of the branch). -/
def ReachBits (X : HEGraph V H) (σ : V → Bool) (R : ℕ) : Prop :=
  ∀ v, X.IsTreeBall v (4 * R) → ∀ a, X.vtx a = v → ∃ (w : List H) (x : V), w.length = R ∧
    w.head? = some a ∧ X.IsNonbacktracking w ∧ X.WalkFromTo v w x ∧ σ x = true

omit [DecidableEq H] in
/-- With distinct types all retained candidates are seeds (`seedsOf_eq_retainedOf`). -/
theorem seedsOf_eq_of_typesDistinct (X : HEGraph V H) (d : V → ℕ) (ℓ' : ℕ)
    (h : TypesDistinct X (markOf d) (seedRadius ℓ') (3 * seedRadius ℓ')) :
    X.seedsOf d ℓ' = X.retainedOf d ℓ' :=
  X.seedsOf_eq_retainedOf d ℓ' fun _ hu _ hv huv =>
    h _ _ huv ((X.mem_retainedOf d ℓ').mp hu).2 ((X.mem_retainedOf d ℓ').mp hv).2

section Iso

variable {W K : Type*} [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K]
variable {X : HEGraph V H} {Y : HEGraph W K} (φ : X.Iso Y)

omit [Fintype V] [DecidableEq H] [Fintype W] [DecidableEq K] in
/-- Distinct types are invariant under isomorphisms that keep the bits. -/
theorem _root_.GraphLinear.HEGraph.Iso.typesDistinct_iff {σ : V → Bool} {σ' : W → Bool}
    (hσ : ∀ v, σ' (φ.vmap v) = σ v)
    (r a : ℕ) : TypesDistinct Y σ' r a ↔ TypesDistinct X σ r a := by
  constructor
  · intro h u v huv hu hv hiso
    exact h (φ.vmap u) (φ.vmap v) (φ.vmap.injective.ne huv) (φ.isTreeBall_iff.mpr hu)
      (φ.isTreeBall_iff.mpr hv) ((φ.markedBallIso_iff hσ).mpr hiso)
  · intro h u v huv hu hv hiso
    obtain ⟨u₀, rfl⟩ := φ.vmap.surjective u
    obtain ⟨v₀, rfl⟩ := φ.vmap.surjective v
    exact h u₀ v₀ (fun e => huv (e ▸ rfl)) (φ.isTreeBall_iff.mp hu) (φ.isTreeBall_iff.mp hv)
      ((φ.markedBallIso_iff hσ).mp hiso)

omit [Fintype V] [DecidableEq H] [Fintype W] [DecidableEq K] in
/-- Bits at distance `R` in every branch are carried along isomorphisms that keep the bits. -/
theorem ReachBits.of_iso {σ : V → Bool} {σ' : W → Bool} (hσ : ∀ v, σ' (φ.vmap v) = σ v)
    {R : ℕ} (h : ReachBits X σ R) : ReachBits Y σ' R := by
  intro v hv a ha
  obtain ⟨v₀, rfl⟩ := φ.vmap.surjective v
  obtain ⟨a₀, rfl⟩ := φ.hmap.surjective a
  have ha₀ : X.vtx a₀ = v₀ := by
    rw [φ.vtx_hmap] at ha
    exact φ.vmap.injective ha
  obtain ⟨w, x, hlen, hhead, hnb, hw, hx⟩ := h v₀ (φ.isTreeBall_iff.mp hv) a₀ ha₀
  refine ⟨w.map φ.hmap, φ.vmap x, by simp [hlen], ?_, φ.isNonbacktracking_map_iff.mpr hnb,
    φ.walkFromTo_map_iff.mpr hw, by rw [hσ]; exact hx⟩
  rw [List.head?_map, hhead]
  rfl

omit [Fintype V] [DecidableEq H] [Fintype W] [DecidableEq K] in
/-- Bits at distance `R` in every branch are invariant under isomorphisms that keep the bits. -/
theorem _root_.GraphLinear.HEGraph.Iso.reachBits_iff {σ : V → Bool} {σ' : W → Bool}
    (hσ : ∀ v, σ' (φ.vmap v) = σ v)
    (R : ℕ) : ReachBits Y σ' R ↔ ReachBits X σ R := by
  refine ⟨fun h => ReachBits.of_iso φ.symm (fun y => ?_) h, ReachBits.of_iso φ hσ⟩
  rw [← hσ]
  exact congrArg σ' (φ.vmap.apply_symm_apply y)

end Iso

end Props

/-! ### The failure events -/

open scoped Classical

/-- Some naming injective on the seeds is declined by the kernel procedure. -/
def Declines (n : ℕ) : Set (Graph n) :=
  {G | ∃ nm : KVert G → ℕ, Set.InjOn nm (seeds G (ℓ n)) ∧ ¬ KernelAcceptsWith G (ℓ n) nm}

/-- The first test fails. -/
def FirstFails (n : ℕ) : Set (Graph n) := {G | ¬ FirstTest G (ℓ n)}

/-- There are many candidates: `N* (1 + L)^(3r+2) > n`. -/
def ManyCandidates (j n : ℕ) : Set (Graph n) :=
  {G | n < numCandidates G (ℓ n) * (1 + L j n) ^ (3 * seedRadius (ℓ n) + 2)}

/-- Two kernel vertices with tree balls of radius `3r` have isomorphic marked radius-`r` balls. -/
def TypesRepeat (n : ℕ) : Set (Graph n) :=
  {G | ¬ TypesDistinct (kernel G) (mark G) (seedRadius (ℓ n)) (3 * seedRadius (ℓ n))}

/-- Some branch at the centre of a tree ball of radius `4R` has no candidate at distance `R`. -/
def NamesMissing (n : ℕ) : Set (Graph n) :=
  {G | ¬ ReachBits (kernel G) (fun x => bitsOf (leafThreshold (ℓ n)) (kLeafCount G) x)
    (messageRadius (ℓ n))}

/-- More than `exp (C₁ ℓ⁹)` kernel vertices have no tree ball of radius `4R`. -/
def ManyNonTree (C₁ : ℝ) (n : ℕ) : Set (Graph n) :=
  {G | Real.exp (C₁ * (ℓ n : ℝ) ^ 9) < (kernel G).badCount (4 * messageRadius (ℓ n))}

/-- The kernel has at most `n` vertices and at most `n²` arcs. -/
theorem card_kernel_le {n : ℕ} (G : Graph n) :
    Fintype.card (KVert G) ≤ n ∧ Fintype.card (KHalf G) ≤ n ^ 2 := by
  refine ⟨(Fintype.card_subtype_le _).trans (by simp), (Fintype.card_subtype_le _).trans ?_⟩
  calc Fintype.card (coreGraph G).Dart ≤ Fintype.card (Fin n × Fin n) :=
        Fintype.card_le_of_injective (fun d => d.toProd) fun d d' h => SimpleGraph.Dart.ext _ _ h
    _ = n ^ 2 := by simp [sq]

end Seeds

end GraphLinear
