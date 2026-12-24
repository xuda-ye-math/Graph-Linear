import GraphLinear.Pairing.Main
import GraphLinear.Seeds.BitsLaw
import GraphLinear.Seeds.CandProb
import GraphLinear.Seeds.Colours
import GraphLinear.Seeds.CountsLaw
import GraphLinear.Seeds.Estimates
import GraphLinear.Seeds.ExposureLaw
import GraphLinear.Seeds.Finner
import GraphLinear.Seeds.LevelWalks
import GraphLinear.Seeds.NearArcs
import GraphLinear.Seeds.SparsePairing
import GraphLinear.Seeds.TypeStep

/-!
# The sparse estimate

The steps of `seeds.md` (the conditional law of the leaf attachments given the revealed graph,
the inequality for products of functions of stars, the comparison of the occupancy with
independent Poisson bits, the first test, the mass of a marked type, distinct types, the reach
of the messages and the location of a vertex by its colour) are proved in their own modules.
This module collects them into the step structures and states `seeds thm::sparse` without
hypotheses: throughout the sparse range, the event that the kernel procedure declines for some
naming injective on the seeds is negligible.
-/

namespace GraphLinear.Seeds

open Scales GraphLinear.Random Kernel

/-- The step of `seeds lem::isolated` holds. -/
theorem isolatedSteps : IsolatedSteps := ⟨expect_prod_le_of_cover⟩

/-- The steps of `seeds lem::occupancy` hold. -/
theorem occupancySteps : OccupancySteps :=
  ⟨condProb_counts_eq, condProb_bits_le_ratio, candProb_bounds⟩

/-- The step of `seeds lem::first` holds. -/
theorem firstSteps : FirstSteps := ⟨first_asymptotics⟩

/-- The steps of `seeds lem::type` hold. -/
theorem typeSteps : TypeSteps := ⟨bernProd_levelCount_eq, arcType_step, rootType_step⟩

/-- The steps of `seeds lem::distinct` hold. -/
theorem distinctSteps : DistinctSteps := ⟨exists_away_arcs, distinct_asymptotics⟩

/-- The steps of `seeds lem::reach` hold. -/
theorem reachSteps : ReachSteps := ⟨exists_ends, reach_asymptotics⟩

/-- All steps of the sparse estimate hold. -/
theorem seedsSteps : SeedsSteps :=
  ⟨exposureSteps, isolatedSteps, occupancySteps, firstSteps, typeSteps, distinctSteps,
    reachSteps, locateSteps⟩

/-- **`seeds thm::sparse`.** Throughout the sparse range `n p ≤ D ℓ`, the event that the kernel
procedure declines for some naming that is injective on the seeds is negligible. -/
theorem declines_negligible (j : ℕ) {D : ℝ} (hD : 0 < D) :
    Negligible j (SparseRange D) fun n p => prob n p (Declines n) :=
  seedsSteps.sparse_of_pairing Pairing.pairingSteps j hD

end GraphLinear.Seeds
