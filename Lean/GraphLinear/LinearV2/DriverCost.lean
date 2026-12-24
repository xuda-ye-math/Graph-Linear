import GraphLinear.Driver.Contracts
import GraphLinear.LinearV2.Cost

/-!
# The driver side of the new algorithm: the labelling cost and the second branch

The deterministic bookkeeping of the driver of the new algorithm, in the shapes of
`Driver/Cost.lean` and `Driver/Contracts.lean`:

* `labelCost K A j G = (3 K + 20) · countedCost A j G` bounds the cost of the labelling phase in
  each of the four branches (`cost_shortcut`, `cost_kernel`, `cost_second`, `cost_whole`); the
  extra `K (n + m + 1)` against `Driver.labelCost` pays the two counting rounds of the shortcut,
  which run on every graph;
* the contracts of the routine of the second procedure for an abstract `SecondSide`
  (`SecondPost`, `SecondSpec`, `SecondCmpSpec`): the flag of the naming, an admissible output on
  success, the recorded data, and the cost `K (c + 1)` for the counted cost `c` of the first
  graph, in both modes.
-/

namespace GraphLinear.LinearV2

open Scales GraphLinear.Random Input
open Linear (KernelSide work)

variable {n : ℕ} (Ker : KernelSide) (Sec : SecondSide)

section Cost

variable {A A' A₀ K j : ℕ} {G : Graph n}

/-- The bound of the cost of the labelling phase: `3 K + 20` times the counted cost. -/
noncomputable def labelCost (K A j : ℕ) (G : Graph n) : ℕ :=
  (3 * K + 20) * countedCost Ker Sec A j G

/-- The linear part of the driver is paid by the counted cost. -/
theorem linear_le_labelCost (K A j : ℕ) (G : Graph n) :
    (K + 20) * (n + edgeCount G + 1) ≤ labelCost Ker Sec K A j G :=
  Nat.mul_le_mul (by omega) (le_countedCost Ker Sec A j G)

/-- The labelling phase when the shortcut succeeds: the two rounds, of cost `K (n + m + 1)`. -/
theorem cost_shortcut (K A j : ℕ) (G : Graph n) :
    K * (n + edgeCount G + 1) + 6 * n + 8 ≤ labelCost Ker Sec K A j G := by
  have h := linear_le_labelCost Ker Sec K A j G
  have e : (K + 20) * (n + edgeCount G + 1) =
      K * (n + edgeCount G + 1) + 20 * (n + edgeCount G + 1) := by ring
  omega

/-- The labelling phase when the shortcut fails and the kernel procedure accepts the working
graph: the two rounds and the kernel procedure with its local call. -/
theorem cost_kernel (hA : A ≤ A') (hs : ¬ Shortcut G) (hacc : Ker.accepts (work G)) :
    K * (n + edgeCount G + 1) +
        K * (n + edgeCount (work G) + 1 + f A j (Ker.ambig (work G))) + 6 * n + 8 ≤
      labelCost Ker Sec K A' j G := by
  have hm := Linear.edgeCount_work_le G
  have h1 := f_mono_A j (Ker.ambig (work G)) hA
  rw [labelCost, countedCost_of_not_shortcut Ker Sec A' j hs,
    branchCost_of_accepts Ker Sec A' j hacc]
  set s := n + edgeCount G + 1 + f A' j (Ker.ambig (work G)) with hs'
  have h2 := Nat.mul_le_mul_left K (show n + edgeCount G + 1 ≤ s by omega)
  have h3 := Nat.mul_le_mul_left K
    (show n + edgeCount (work G) + 1 + f A j (Ker.ambig (work G)) ≤ s by omega)
  have e : (3 * K + 20) * s = 3 * (K * s) + 20 * s := by ring
  rw [e]
  omega

/-- The labelling phase when the shortcut fails, the kernel procedure declines and the naming
succeeds: the two rounds, the tests of the kernel procedure and the second procedure. -/
theorem cost_second (hA : A ≤ A') (hs : ¬ Shortcut G) (hd : ¬ Ker.accepts (work G)) :
    K * (n + edgeCount G + 1) + K * (n + edgeCount (work G) + 1) +
        K * (Sec.count A j (work G) + 1) + 6 * n + 8 ≤ labelCost Ker Sec K A' j G := by
  have hm := Linear.edgeCount_work_le G
  have h1 := Sec.count_mono j hA (work G)
  rw [labelCost, countedCost_of_not_shortcut Ker Sec A' j hs,
    branchCost_of_not_accepts Ker Sec A' j hd]
  set s := n + edgeCount G + 1 + Sec.count A' j (work G) with hs'
  have h2 := Nat.mul_le_mul_left K (show n + edgeCount G + 1 ≤ s by omega)
  have h3 := Nat.mul_le_mul_left K (show n + edgeCount (work G) + 1 ≤ s by omega)
  have h4 := Nat.mul_le_mul_left K (show Sec.count A j (work G) + 1 ≤ s by omega)
  have e : (3 * K + 20) * s = 3 * (K * s) + 20 * s := by ring
  rw [e]
  omega

/-- The labelling phase when the shortcut fails, the kernel procedure declines and the naming
fails: the canonization of the whole working graph, of cost `T + R + 21 n² + 29 n + 10 m + 26`
with `T ≤ f A₀ j n` (the figures of `Driver.cost_whole`), is absorbed by the term `f A' j n`
that the counted cost of the second procedure contains on a failed naming
(`SecondSide.le_count_of_fails`). -/
theorem cost_whole (hA : A ≤ A') {R : ℕ}
    (hfb : ∀ u, 50 * (u + 1) ^ 2 + f A₀ j u + R ≤ f A' j u) (hs : ¬ Shortcut G)
    (hd : ¬ Ker.accepts (work G)) (hfail : Sec.fails (work G)) {T : ℕ} (hT : T ≤ f A₀ j n) :
    K * (n + edgeCount G + 1) + K * (n + edgeCount (work G) + 1) +
        K * (Sec.count A j (work G) + 1) +
        (T + R + 21 * n * n + 29 * n + 10 * edgeCount (work G) + 26) + 6 * n + 10 ≤
      labelCost Ker Sec K A' j G := by
  have hm := Linear.edgeCount_work_le G
  have h1 := Sec.count_mono j hA (work G)
  have h4 := Sec.le_count_of_fails A' j (work G) hfail
  have h5 := hfb n
  have e5 : 50 * (n + 1) ^ 2 = 50 * (n * n) + 100 * n + 50 := by ring
  have e6 : 21 * n * n = 21 * (n * n) := by ring
  rw [labelCost, countedCost_of_not_shortcut Ker Sec A' j hs,
    branchCost_of_not_accepts Ker Sec A' j hd]
  set s := n + edgeCount G + 1 + Sec.count A' j (work G) with hs'
  have h2 := Nat.mul_le_mul_left K (show n + edgeCount G + 1 ≤ s by omega)
  have h3 := Nat.mul_le_mul_left K (show n + edgeCount (work G) + 1 ≤ s by omega)
  have h6 := Nat.mul_le_mul_left K (show Sec.count A j (work G) + 1 ≤ s by omega)
  have e : (3 * K + 20) * s = 3 * (K * s) + 20 * s := by ring
  rw [e]
  omega

end Cost

section Stage

open Structured Structured.Incidence Pilot
open scoped Classical

/-- The state in which the second procedure runs its continuation: the success flag of the
naming in the variable `v + 4` (`1` exactly when the naming does not fail), on success the words
of an admissible labelling in the array `d + 9`, the recorded data of the run, and the frame of
the procedure (the block sizes of `Driver.SecondPost`). -/
structure SecondPost (C : Relations.GraphCanonizer) (Log : Driver.LogPred) (w v d : ℕ)
    (X : Graph n) (c : ℕ) (σ τ : HState) : Prop where
  /-- The success flag of the naming. -/
  flag : τ.var (v + 4) = if Sec.fails X then 0 else 1
  /-- On success, the words of an admissible output. -/
  out : ¬ Sec.fails X → ∃ π : Equiv.Perm (Fin n),
    Sec.output C X π ∧ τ.arr (d + 9) = permWords π
  /-- The recorded data of the run. -/
  log : Log w v d n X τ
  /-- The frame of the procedure. -/
  grows : Driver.Grows (win v 0 200) (fun B => d ≤ B ∧ B < d + 100) c σ τ

/-- **The second procedure on the first graph**: from the incidence lists of an edge list of the
working graph `X`, the routine runs its continuation in a state described by `SecondPost`; it
does not reject. The cost is at most `K (c + 1)` for the counted cost `c = Sec.count A j X`. -/
def SecondSpec (second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt)
    (C : ℕ → Relations.GraphCanonizer) (Log : Driver.LogPred) (A j K κ₀ e₀ : ℕ) : Prop :=
  ∀ (w t a v d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)), IsEdgeList X es →
    κ₀ * b n ≤ w → (t + 5 ≤ v ∨ v + 200 ≤ t) → (a + 4 ≤ d ∨ d + 100 ≤ a) →
    Runs w (second t a v d v d)
      (Driver.Ready w t a n (vals es) (fun B => d ≤ B ∧ B < d + 100) ((n + 2) ^ e₀))
      (fun _ => False)
      (SecondPost Sec (C w) Log w v d X ((n + 2) ^ e₀))
      (fun _ => K * (Sec.count A j X + 1))

/-- **The second procedure in the comparison mode**, on a graph `Y` with as many edges as the
first graph `X`, whose recorded data are in the block `vX`, `dX`. There is a condition on the
two graphs, which fails for isomorphic graphs, such that the routine rejects exactly when it
holds; when it does not hold, the naming fails on `Y` exactly when it fails on `X`, and the
continuation runs in a state described by `SecondPost`. The cost is at most `K (c + 1)` for the
counted cost `c` of the first graph, whatever `Y` is (`linear prop::excess`, step 3; the checks
of `linear def::algorithm`: the flag of the naming, `(|V(J)|, |E(J)|)`, before each phase the
active order and the number of ones, the histogram of the component orders before the component
calls). -/
def SecondCmpSpec (second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt)
    (C : ℕ → Relations.GraphCanonizer) (Log : Driver.LogPred) (A j K κ₀ e₀ : ℕ) : Prop :=
  ∀ (n : ℕ) (X Y : Graph n), ∃ D : Prop, (D → ¬ Nonempty (X ≃g Y)) ∧
    (¬ D → (Sec.fails Y ↔ Sec.fails X)) ∧
    ∀ (w t a v d vX dX : ℕ) (es : List (Fin n × Fin n)), IsEdgeList Y es →
      edgeCount Y = edgeCount X → κ₀ * b n ≤ w → (t + 5 ≤ v ∨ v + 200 ≤ t) →
      (a + 4 ≤ d ∨ d + 100 ≤ a) → (vX + 200 ≤ v ∨ v + 200 ≤ vX) →
      (dX + 100 ≤ d ∨ d + 100 ≤ dX) →
      Runs w (second t a v d vX dX)
        (fun σ => Driver.Ready w t a n (vals es) (fun B => d ≤ B ∧ B < d + 100)
          ((n + 2) ^ e₀) σ ∧ Log w vX dX n X σ)
        (fun _ => D)
        (SecondPost Sec (C w) Log w v d Y ((n + 2) ^ e₀))
        (fun _ => K * (Sec.count A j X + 1))

end Stage

end GraphLinear.LinearV2
