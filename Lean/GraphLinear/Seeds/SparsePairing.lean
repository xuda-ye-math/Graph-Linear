import GraphLinear.Pairing.Balls
import GraphLinear.Pairing.Small
import GraphLinear.Seeds.Sparse

/-!
# Success on the sparse range from the pairing library

`seeds thm::sparse` with its three hypotheses supplied by the pairing library: `pairing lem::small`
(1) and (2) are proved (`Pairing.small_accepts`, `Pairing.small_maxDegree`), and
`pairing prop::balls` holds under the open steps `Pairing.PairingSteps` of that library.
-/

namespace GraphLinear.Seeds

open Scales GraphLinear.Random Kernel

/-- `seeds thm::sparse` with the pairing results: under the open steps of `seeds.md` and of
`pairing.md`, uniformly over `0 ≤ np ≤ Dℓ` the kernel procedure declines some naming injective on
the seeds only with negligible probability. -/
theorem SeedsSteps.sparse_of_pairing (hS : SeedsSteps) (hP : Pairing.PairingSteps) (j : ℕ)
    {D : ℝ} (hD : 0 < D) : Negligible j (SparseRange D) fun n p => prob n p (Declines n) :=
  hS.sparse j hD (Pairing.small_accepts j) (Pairing.small_maxDegree j D) (Pairing.balls hP j D)

end GraphLinear.Seeds
