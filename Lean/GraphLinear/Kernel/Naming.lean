import GraphLinear.Canon.Rank
import GraphLinear.HEGraph.NodeCode
import GraphLinear.Kernel.Seeds

/-!
# The concrete naming of the seeds

The type of a kernel vertex (`kernel def::seeds`) is the rooted code of its marked unfolding of
radius `r = ℓ²` in the kernel (`ballCode`); on retained candidates equal types are isomorphic
marked balls. The seeds receive consecutive names by the order of their types (`seedName`, the
dense rank of the type among the types of the seeds, starting at `0`). The messages, the colours
`χ`, the set `Q` and `u = |Q|` of the procedure are those of the half-edge multigraph layer for
this naming.
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The type of a kernel vertex (`kernel def::seeds`): the records code of its marked rooted
unfolding of depth `r = ℓ²` in `J`, the mark being `1` when the vertex has a neighbour of
degree one in `G`. On retained candidates it decides marked ball isomorphism. -/
noncomputable def ballCode (ℓ : ℕ) (x : KVert G) : List ℕ :=
  (kernel G).nodeCode (fun y => (mark G y).toNat) (seedRadius ℓ) x

/-- The seed names (`kernel def::seeds`, "consecutive names by the order of their types"): the
dense rank of the type among the types of the seeds, in the lexicographic order of codes. The
names of the seeds are `0, …, |seeds| - 1` (`seedName_image`). -/
noncomputable def seedName (ℓ : ℕ) (x : KVert G) : ℕ :=
  Rank.rankIn ((seeds G ℓ).image (ballCode G ℓ)) (ballCode G ℓ x)

/-- On retained candidates equal types are isomorphic marked balls of radius `r`. -/
theorem ballCode_eq_iff {ℓ : ℕ} {x y : KVert G} (hx : x ∈ retained G ℓ) (hy : y ∈ retained G ℓ) :
    ballCode G ℓ x = ballCode G ℓ y ↔ (kernel G).MarkedBallIso (mark G) x y (seedRadius ℓ) := by
  have hr : seedRadius ℓ ≤ 3 * seedRadius ℓ := by omega
  exact (kernel G).nodeCode_eq_iff_markedBallIso (mark G)
    ((((kernel G).mem_retainedOf _ ℓ).mp hx).2.mono _ hr)
    ((((kernel G).mem_retainedOf _ ℓ).mp hy).2.mono _ hr)

/-- The types of the seeds are pairwise distinct. -/
theorem ballCode_injOn (ℓ : ℕ) : Set.InjOn (ballCode G ℓ) (seeds G ℓ) := by
  intro x hx y hy hxy
  have hx' := ((kernel G).mem_seedsOf _ ℓ).mp hx
  have hy' := ((kernel G).mem_seedsOf _ ℓ).mp hy
  exact (hx'.2 y hy'.1 ((ballCode_eq_iff G hx'.1 hy'.1).mp hxy)).symm

/-- The names are injective on the seeds. -/
theorem seedName_injOn (ℓ : ℕ) : Set.InjOn (seedName G ℓ) (seeds G ℓ) := by
  intro x hx y hy hxy
  exact ballCode_injOn G ℓ hx hy ((Rank.rankIn_inj (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy)).mp hxy)

/-- The names follow the lexicographic order of the types. -/
theorem seedName_lt_iff {ℓ : ℕ} {x : KVert G} (hx : x ∈ seeds G ℓ) (y : KVert G) :
    seedName G ℓ x < seedName G ℓ y ↔ ballCode G ℓ x < ballCode G ℓ y :=
  Rank.rankIn_lt_rankIn_iff (mem_image_of_mem _ hx)

/-- The names of the seeds are `0, …, |seeds| - 1`. -/
theorem seedName_image (ℓ : ℕ) : (seeds G ℓ).image (seedName G ℓ) = range #(seeds G ℓ) := by
  have h := Rank.image_rankIn ((seeds G ℓ).image (ballCode G ℓ))
  rw [image_image, card_image_of_injOn (ballCode_injOn G ℓ)] at h
  exact h

/-- The messages of the procedure. -/
noncomputable def msg (ℓ : ℕ) : KHalf G → Msg := msgWith G ℓ (seedName G ℓ)

/-- The colours `χ` of the procedure. -/
noncomputable def chi (ℓ : ℕ) : KVert G → Colour := chiWith G ℓ (seedName G ℓ)

/-- The set `Q` of the procedure: the kernel vertices whose colour class has more than one
vertex. -/
noncomputable def ambiguousSet (ℓ : ℕ) : Finset (KVert G) := ambiguousWith G ℓ (seedName G ℓ)

/-- `u = |Q|`. -/
noncomputable def numAmbiguous (ℓ : ℕ) : ℕ := #(ambiguousSet G ℓ)

/-- Seeds are coloured by their names and lie outside `Q`. -/
theorem seeds_disjoint_ambiguousSet (ℓ : ℕ) : Disjoint (seeds G ℓ) (ambiguousSet G ℓ) :=
  seeds_disjoint_ambiguousWith G ℓ (seedName_injOn G ℓ)

/-- A vertex lies in `Q` exactly when another vertex has the same colour. -/
theorem mem_ambiguousSet {ℓ : ℕ} {x : KVert G} :
    x ∈ ambiguousSet G ℓ ↔ ∃ y, y ≠ x ∧ chi G ℓ y = chi G ℓ x :=
  (kernel G).mem_ambiguous _ _

end GraphLinear.Kernel
