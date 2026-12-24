import GraphLinear.Canon.Basic
import GraphLinear.Input.Format
import GraphLinear.Propagation.Ranges
import GraphLinear.Random.Ranges
import GraphLinear.Refine.Select
import GraphLinear.Relations.Canonizer
import GraphLinear.Seeds.Events

/-!
# The two procedures of the combined algorithm as the top level uses them

The combined algorithm of `linear def::algorithm` runs the kernel procedure on the working graph
and, when that procedure declines, the second procedure (selection, propagation and the residual
completion, with the canonization of the whole graph when the selection fails). The assembly of
the main theorem uses each procedure only through a few objects and a few of their properties.
This module collects them in two structures:

* `KernelSide`: acceptance, the number `u` of ambiguous kernel vertices and the relation of the
  admissible outputs of the kernel procedure, with their invariance, the two bounds on `u`, the
  canonicity of the output (`kernel prop::completion`) and the link to the event of
  `seeds thm::sparse`;
* `DenseSide`: the relation of the admissible outputs of the second procedure, the good event
  and the counted cost of `components thm::dense`, with canonicity (`propagation lem::active`),
  the invariance and the two bounds of the counted cost.

The two probability statements about the procedures are `SeedsFacts j` (`seeds thm::sparse`) and
`DenseFacts Sec j` (`components thm::dense`). Every statement of the top level is proved for
arbitrary values of these structures, so it does not depend on how the procedures are defined.
-/

namespace GraphLinear.Linear

open Scales GraphLinear.Random Input

/-- The kernel procedure (`kernel def::trial`, `prop::completion`) on graphs on `[n]`, as the top
level uses it: acceptance (both tests pass), the number `u = |Q|` of kernel vertices whose colour
class is not a singleton, and for each canonizer `C` of the local instance the relation of the
admissible outputs, together with the properties below. -/
structure KernelSide where
  /-- The kernel procedure accepts the graph. -/
  accepts : ∀ {n : ℕ}, Graph n → Prop
  /-- The number `u = |Q|` of ambiguous kernel vertices. -/
  ambig : ∀ {n : ℕ}, Graph n → ℕ
  /-- The admissible outputs of the kernel procedure with the canonizer `C`: the numberings that
  the procedure may return on an accepted graph. -/
  output : Relations.GraphCanonizer → ∀ {n : ℕ}, Graph n → Equiv.Perm (Fin n) → Prop
  /-- Acceptance is an isomorphism invariant. -/
  accepts_iso : ∀ {n : ℕ} {G G' : Graph n}, G ≃g G' → (accepts G' ↔ accepts G)
  /-- The number `u` is an isomorphism invariant. -/
  ambig_iso : ∀ {n : ℕ} {G G' : Graph n}, G ≃g G' → ambig G' = ambig G
  /-- The second test: on acceptance `u ≤ U* = 2 ^ ℓ ^ 10`. -/
  ambig_le_cap : ∀ {n : ℕ} (G : Graph n), accepts G → ambig G ≤ Kernel.ambiguityCap (ℓ n)
  /-- The ambiguous vertices are vertices of the graph: `u ≤ n`. -/
  ambig_le : ∀ {n : ℕ} (G : Graph n), ambig G ≤ n
  /-- `kernel prop::completion`: all admissible outputs on isomorphic graphs give the same
  labelled graph. -/
  canonical : ∀ (C : Relations.GraphCanonizer) (n : ℕ), IsCanonicalRel (output C (n := n))
  /-- On acceptance there is an admissible output. -/
  exists_output : ∀ (C : Relations.GraphCanonizer) {n : ℕ} (G : Graph n), accepts G →
    ∃ π, output C G π
  /-- A graph that the procedure declines is declined for some naming that is injective on the
  seeds: it lies in the event of `seeds thm::sparse`. -/
  declines : ∀ {n : ℕ} (G : Graph n), ¬ accepts G → G ∈ Seeds.Declines n

/-- The second procedure (`propagation def::steps`, `lem::active`, `components thm::dense`) on
graphs on `[n]`, as the top level uses it: for each canonizer `C` the relation of the admissible
outputs (on a failed selection, the canonization of the whole graph), and for the constants `A`,
`j` of the canonization bound `f A j` the good event of `thm::dense` and the counted cost of the
procedure, together with the properties below. -/
structure DenseSide where
  /-- The admissible outputs of the second procedure with the canonizer `C`. -/
  output : Relations.GraphCanonizer → ∀ {n : ℕ}, Graph n → Equiv.Perm (Fin n) → Prop
  /-- The good event of `components thm::dense` for the constants `A`, `j`. -/
  good : ℕ → ℕ → ∀ {n : ℕ}, Graph n → Prop
  /-- The counted cost of the second procedure for the constants `A`, `j`: `n ℓ + m` for the
  selection phase, then the sizes of the active sets and the cost `∑_T f A j |T|` of the local
  calls when the selection succeeds, or `f A j n` for the call on the whole graph when it
  fails. -/
  count : ℕ → ℕ → ∀ {n : ℕ}, Graph n → ℕ
  /-- `propagation lem::active`: all admissible outputs on isomorphic graphs give the same
  labelled graph. -/
  canonical : ∀ (C : Relations.GraphCanonizer) (n : ℕ), IsCanonicalRel (output C (n := n))
  /-- There is an admissible output on every graph. -/
  exists_output : ∀ (C : Relations.GraphCanonizer) {n : ℕ} (G : Graph n), ∃ τ, output C G τ
  /-- On a failed selection the only admissible output is the canonization of the whole graph. -/
  output_of_none : ∀ (C : Relations.GraphCanonizer) {n : ℕ} (G : Graph n)
    (τ : Equiv.Perm (Fin n)), Refine.selection G = none → (output C G τ ↔ τ = C.canon n G)
  /-- The counted cost is an isomorphism invariant. -/
  count_iso : ∀ (A j : ℕ) {n : ℕ} {G G' : Graph n}, G ≃g G' → count A j G' = count A j G
  /-- The counted cost on a failed selection: `n ℓ + m + f A j n`. -/
  count_of_none : ∀ (A j : ℕ) {n : ℕ} (G : Graph n), Refine.selection G = none →
    count A j G = n * ℓ n + edgeCount G + f A j n
  /-- `components thm::dense`: on the good event the counted cost is at most `5 (n + m)`. -/
  count_le_of_good : ∀ (A j : ℕ) {n : ℕ} (G : Graph n), good A j G →
    count A j G ≤ 5 * (n + edgeCount G)
  /-- `components thm::dense`, the worst case: the counted cost is at most `f (A + 4) j n` on
  every graph. -/
  count_le_f : ∀ (A : ℕ) {j : ℕ}, 1 ≤ j → ∀ {n : ℕ} (G : Graph n), count A j G ≤ f (A + 4) j n

/-- `seeds thm::sparse` for the exponent `j`: uniformly on the sparse range `0 ≤ n p ≤ D ℓ`, the
kernel procedure declines some naming injective on the seeds only with negligible
probability. -/
structure SeedsFacts (j : ℕ) : Prop where
  /-- The probability of the event `Seeds.Declines n` is negligible on the sparse range. -/
  sparse : Negligible j (SparseRange D) fun n p => prob n p (Seeds.Declines n)

/-- `components thm::dense` for the exponent `j`: uniformly on the dense range `n p ≥ D ℓ`,
`p ≤ 3/4`, the good event of the second procedure fails only with negligible probability, for
every constant `A`. -/
structure DenseFacts (Sec : DenseSide) (j : ℕ) : Prop where
  /-- The probability that the good event fails is negligible on the dense range. -/
  dense : ∀ A : ℕ, Negligible j Propagation.DenseRange fun n p =>
    prob n p {G : Graph n | ¬ Sec.good A j G}

end GraphLinear.Linear
