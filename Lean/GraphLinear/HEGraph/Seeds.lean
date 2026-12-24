import GraphLinear.HEGraph.Ball
import GraphLinear.HEGraph.Messages

/-!
# Candidates, seeds and acceptance on a half-edge multigraph

The parameters of the kernel procedure (`kernel def::seeds`) are `r = ℓ²`, `s = ℓ⁵`, `R = ℓ⁸` and
`U* = 2^(ℓ¹⁰)`. For a half-edge multigraph `X` with leaf counts `d₁`, the candidates are the
vertices with at least `s` leaves; the first test is `N* (1 + Δ)^(3r + 2) ≤ n`; the retained
candidates are those whose radius-`3r` ball is a tree ball; the seeds are the retained candidates
whose marked rooted radius-`r` ball is isomorphic to that of no other retained candidate.
Acceptance for a naming of the seeds adds the second test `|Q| ≤ U*` (`kernel def::trial`). These
objects depend only on `(X, d₁, n, ℓ)`, so that the kernel of a graph is one instance and the
pairing model another.
-/

namespace GraphLinear

namespace Kernel

/-- The seed radius `r = ℓ²`. -/
def seedRadius (ℓ : ℕ) : ℕ := ℓ ^ 2

/-- The candidate threshold `s = ℓ⁵`. -/
def leafThreshold (ℓ : ℕ) : ℕ := ℓ ^ 5

/-- The message radius `R = ℓ⁸`. -/
def messageRadius (ℓ : ℕ) : ℕ := ℓ ^ 8

/-- The bound `U* = 2^(ℓ¹⁰)` of the second test. -/
def ambiguityCap (ℓ : ℕ) : ℕ := 2 ^ ℓ ^ 10

end Kernel

namespace HEGraph

open Finset Kernel

variable {V H : Type*} (X : HEGraph V H) [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
variable (d1 : V → ℕ) (n ℓ : ℕ)

/-- The mark of a vertex for the leaf counts `d1`: whether it has a leaf. -/
def markOf (d1 : V → ℕ) (v : V) : Bool := decide (0 < d1 v)

/-- The candidates for the leaf counts `d1`: the vertices with at least `s = ℓ⁵` leaves. -/
def candidatesOf (d1 : V → ℕ) (ℓ : ℕ) : Finset V :=
  univ.filter fun v => leafThreshold ℓ ≤ d1 v

/-- The first test on `n` vertices: `N* (1 + Δ)^(3r + 2) ≤ n`. -/
def FirstTestOf : Prop :=
  #(candidatesOf d1 ℓ) * (1 + X.maxDegree) ^ (3 * seedRadius ℓ + 2) ≤ n

open scoped Classical in
/-- The retained candidates: those whose radius-`3r` ball is a tree ball. -/
noncomputable def retainedOf : Finset V :=
  (candidatesOf d1 ℓ).filter fun v => X.IsTreeBall v (3 * seedRadius ℓ)

open scoped Classical in
/-- The seeds: the retained candidates whose marked rooted radius-`r` ball is isomorphic to that of
no other retained candidate. -/
noncomputable def seedsOf : Finset V :=
  (X.retainedOf d1 ℓ).filter fun v =>
    ∀ w ∈ X.retainedOf d1 ℓ, X.MarkedBallIso (markOf d1) v w (seedRadius ℓ) → w = v

/-- Acceptance for a naming `nm` of the seeds: the first test and the second test `|Q| ≤ U*`, where
`Q` is the set of ambiguous vertices for the messages of radius `R = ℓ⁸`. -/
def AcceptsWithOf (nm : V → ℕ) : Prop :=
  X.FirstTestOf d1 n ℓ ∧ #(X.ambiguous (X.seedsOf d1 ℓ) nm (messageRadius ℓ)) ≤ ambiguityCap ℓ

omit [DecidableEq V] in
@[simp] theorem mem_candidatesOf {v : V} : v ∈ candidatesOf d1 ℓ ↔ leafThreshold ℓ ≤ d1 v := by
  simp [candidatesOf]

omit [DecidableEq H] in
theorem mem_retainedOf {v : V} :
    v ∈ X.retainedOf d1 ℓ ↔ v ∈ candidatesOf d1 ℓ ∧ X.IsTreeBall v (3 * seedRadius ℓ) := by
  classical
  unfold retainedOf
  exact mem_filter

omit [DecidableEq H] in
theorem mem_seedsOf {v : V} :
    v ∈ X.seedsOf d1 ℓ ↔ v ∈ X.retainedOf d1 ℓ ∧
      ∀ w ∈ X.retainedOf d1 ℓ, X.MarkedBallIso (markOf d1) v w (seedRadius ℓ) → w = v := by
  classical
  unfold seedsOf
  exact mem_filter

omit [DecidableEq H] in
theorem retainedOf_subset : X.retainedOf d1 ℓ ⊆ candidatesOf d1 ℓ := fun _ hv =>
  ((X.mem_retainedOf d1 ℓ).mp hv).1

omit [DecidableEq H] in
theorem seedsOf_subset : X.seedsOf d1 ℓ ⊆ X.retainedOf d1 ℓ := fun _ hv =>
  ((X.mem_seedsOf d1 ℓ).mp hv).1

omit [DecidableEq H] in
/-- When the retained candidates have pairwise non-isomorphic marked balls, all of them are
seeds (`seeds lem::distinct`). -/
theorem seedsOf_eq_retainedOf
    (h : ∀ v ∈ X.retainedOf d1 ℓ, ∀ w ∈ X.retainedOf d1 ℓ, v ≠ w →
      ¬ X.MarkedBallIso (markOf d1) v w (seedRadius ℓ)) :
    X.seedsOf d1 ℓ = X.retainedOf d1 ℓ := by
  refine Subset.antisymm (X.seedsOf_subset d1 ℓ) fun v hv => ?_
  refine (X.mem_seedsOf d1 ℓ).mpr ⟨hv, fun w hw hiso => ?_⟩
  by_contra hne
  exact h v hv w hw (Ne.symm hne) hiso

omit [DecidableEq H] in
/-- Without candidates the first test passes. -/
theorem firstTestOf_of_candidatesOf_eq_empty (h : candidatesOf d1 ℓ = ∅) :
    X.FirstTestOf d1 n ℓ := by
  simp [FirstTestOf, h]

/-! ### Invariance under isomorphisms -/

section Iso

variable {X d1} {W K : Type*} [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K]
variable {Y : HEGraph W K} {d1' : W → ℕ} (φ : X.Iso Y) (hd : ∀ v, d1' (φ.vmap v) = d1 v)
include φ hd

omit [DecidableEq V] [Fintype H] [DecidableEq H] [DecidableEq W] [Fintype K] [DecidableEq K] in
theorem Iso.mem_candidatesOf {v : V} :
    φ.vmap v ∈ candidatesOf d1' ℓ ↔ v ∈ candidatesOf d1 ℓ := by
  rw [HEGraph.mem_candidatesOf, HEGraph.mem_candidatesOf, hd]

omit [DecidableEq V] [Fintype H] [DecidableEq H] [DecidableEq W] [Fintype K] [DecidableEq K] in
/-- Isomorphisms that keep the leaf counts keep the numbers of candidates. -/
theorem Iso.card_candidatesOf : #(candidatesOf d1' ℓ) = #(candidatesOf d1 ℓ) :=
  (card_equiv φ.vmap fun _ => (φ.mem_candidatesOf ℓ hd).symm).symm

omit [DecidableEq H] [DecidableEq K] in
/-- Isomorphisms that keep the leaf counts keep the first test. -/
theorem Iso.firstTestOf_iff : Y.FirstTestOf d1' n ℓ ↔ X.FirstTestOf d1 n ℓ := by
  rw [FirstTestOf, FirstTestOf, φ.card_candidatesOf ℓ hd, φ.maxDegree_eq]

omit [DecidableEq H] [DecidableEq K] in
theorem Iso.mem_retainedOf {v : V} :
    φ.vmap v ∈ Y.retainedOf d1' ℓ ↔ v ∈ X.retainedOf d1 ℓ := by
  rw [HEGraph.mem_retainedOf, HEGraph.mem_retainedOf, φ.mem_candidatesOf ℓ hd, φ.isTreeBall_iff]

omit [DecidableEq H] [DecidableEq K] in
theorem Iso.mem_seedsOf {v : V} :
    φ.vmap v ∈ Y.seedsOf d1' ℓ ↔ v ∈ X.seedsOf d1 ℓ := by
  have hmark : ∀ v, markOf d1' (φ.vmap v) = markOf d1 v := fun v => by simp [markOf, hd]
  rw [HEGraph.mem_seedsOf, HEGraph.mem_seedsOf, φ.mem_retainedOf ℓ hd]
  refine and_congr Iff.rfl ⟨fun h w hw hiso => ?_, fun h w hw hiso => ?_⟩
  · exact φ.vmap.injective (h _ ((φ.mem_retainedOf ℓ hd).mpr hw)
      ((φ.markedBallIso_iff hmark).mpr hiso))
  · rw [← φ.vmap.apply_symm_apply w] at hw hiso ⊢
    rw [h _ ((φ.mem_retainedOf ℓ hd).mp hw) ((φ.markedBallIso_iff hmark).mp hiso)]

omit [DecidableEq H] [DecidableEq K] in
/-- Isomorphisms that keep the leaf counts and the names keep acceptance. -/
theorem Iso.acceptsWithOf_iff {nm : V → ℕ} {nm' : W → ℕ} (hnm : ∀ v, nm' (φ.vmap v) = nm v) :
    Y.AcceptsWithOf d1' n ℓ nm' ↔ X.AcceptsWithOf d1 n ℓ nm := by
  rw [AcceptsWithOf, AcceptsWithOf, φ.firstTestOf_iff n ℓ hd]
  refine and_congr Iff.rfl ?_
  rw [← card_equiv φ.vmap fun v =>
    (φ.mem_ambiguous (fun v => φ.mem_seedsOf ℓ hd) hnm (messageRadius ℓ) v).symm]

end Iso

end HEGraph

end GraphLinear
