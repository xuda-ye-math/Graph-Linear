import GraphLinear.Random.NegligibleOr
import GraphLinear.Seeds.Distinct
import GraphLinear.Seeds.First
import GraphLinear.Seeds.Locate
import GraphLinear.Seeds.Reach

/-!
# Success on the sparse range (`seeds thm::sparse`)

Uniformly over `0 ≤ np ≤ Dℓ`, the kernel procedure declines some naming injective on the seeds
only with negligible probability. On the small range this is `pairing lem::small` (1); on the
middle range a declined naming forces one of four failure events (the first test fails, two
marked types repeat, a branch has no candidate at distance `R`, or more than `exp(C₁ ℓ⁹) ≤ U*`
kernel vertices have no tree ball of radius `4R`), each negligible by `seeds lem::first`,
`lem::distinct`, `lem::reach` and `pairing prop::balls`. The three pairing results are hypotheses
in the form in which the pairing library states them; the open steps of `seeds.md` are collected
in `SeedsSteps`. Only the probability part is here: the time bound and the exactness are kernel
`prop::completion` and the machine.
-/

namespace GraphLinear.Seeds

open Finset Real Scales GraphLinear.Random Decomp Kernel HEGraph
open scoped Classical

/-- The open steps of `seeds.md`, one structure per lemma. -/
structure SeedsSteps : Prop where
  exposure : ExposureSteps
  isolated : IsolatedSteps
  occupancy : OccupancySteps
  first : FirstSteps
  types : TypeSteps
  distinct : DistinctSteps
  reach : ReachSteps
  locate : LocateSteps

/-- `seeds thm::sparse`, deterministic assembly for a graph (`acceptsWithOf_of_good` for the
kernel of `G` with the leaf counts). -/
theorem LocateSteps.kernelAcceptsWith_of_good (hL : LocateSteps) {n : ℕ} (G : Graph n)
    (ℓ' : ℕ) (nm : KVert G → ℕ) (hnm : Set.InjOn nm (seeds G ℓ')) (h1 : FirstTest G ℓ')
    (h2 : TypesDistinct (kernel G) (mark G) (seedRadius ℓ') (3 * seedRadius ℓ'))
    (h3 : ReachBits (kernel G) (fun x => bitsOf (leafThreshold ℓ') (kLeafCount G) x)
      (messageRadius ℓ'))
    (h4 : (kernel G).badCount (4 * messageRadius ℓ') ≤ ambiguityCap ℓ') :
    KernelAcceptsWith G ℓ' nm :=
  hL.acceptsWithOf_of_good (kernel G) (three_le_kernel_degree G) (kLeafCount G) _ ℓ' nm hnm h1
    h2 h3 h4

/-- `seeds thm::sparse`, the balls step: `exp(C₁ ℓ⁹) ≤ U* = 2^(ℓ¹⁰)` for large `n`
(`ℓ ≥ C₁/ln 2`). -/
theorem exp_le_ambiguityCap (C₁ : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, exp (C₁ * (ℓ n : ℝ) ^ 9) ≤ (ambiguityCap (ℓ n) : ℝ) := by
  obtain ⟨N, hN⟩ := exists_le_ℓ ⌈C₁ / log 2⌉₊
  refine ⟨N, fun n hn => ?_⟩
  have hl : C₁ / log 2 ≤ ℓ n := (Nat.le_ceil _).trans (by exact_mod_cast hN n hn)
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hC : C₁ ≤ ℓ n * log 2 := by rwa [div_le_iff₀ hlog] at hl
  have h9 : (0 : ℝ) ≤ (ℓ n : ℝ) ^ 9 := by positivity
  unfold ambiguityCap
  rw [Nat.cast_pow, Nat.cast_ofNat, ← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_nat_mul,
    exp_le_exp]
  push_cast
  nlinarith

/-- `seeds lem::reach` (as in the outline): on the middle range, outside a negligible event every
kernel vertex with a tree ball of radius `4R` has a colour unique in the whole kernel, for every
naming injective on the seeds. Assembled from `distinct`, `reach_prob` and
`not_mem_ambiguous_of_good`; the first test is not needed, since the seeds are defined without
it. -/
theorem SeedsSteps.reach_unique (hS : SeedsSteps) (j : ℕ) {D : ℝ} (hD : 0 < D) :
    Negligible j (Middle D) fun n p => prob n p {G : Graph n | ∃ nm : KVert G → ℕ,
      Set.InjOn nm (seeds G (ℓ n)) ∧ ∃ v : KVert G,
        (kernel G).IsTreeBall v (4 * messageRadius (ℓ n)) ∧ v ∈ ambiguousWith G (ℓ n) nm} := by
  refine ((hS.distinct.distinct hS.types hS.exposure hS.isolated hS.occupancy j hD).add
    (hS.reach.reach_prob hS.exposure hS.isolated hS.occupancy j hD)).mono 0
    fun n _ p hp => ?_
  refine (prob_mono hp.2.1 hp.2.2.1 fun G hG => ?_).trans (prob_union_le hp.2.1 hp.2.2.1 _ _)
  obtain ⟨nm, hnm, v, htree, hv⟩ := hG
  by_contra hc
  simp only [Set.mem_union, not_or] at hc
  exact hS.locate.not_mem_ambiguous_of_good (kernel G) (three_le_kernel_degree G) (kLeafCount G)
    (ℓ n) nm hnm (not_not.mp hc.1) (not_not.mp hc.2) htree hv

/-- `seeds thm::sparse`, the union of the failure events: once `exp (C₁ ℓ⁹) ≤ U*`, a declined
naming injective on the seeds forces one of the four failure events
(`kernelAcceptsWith_of_good`). -/
theorem LocateSteps.declines_subset (hL : LocateSteps) (C₁ : ℝ) {n : ℕ}
    (hn : exp (C₁ * (ℓ n : ℝ) ^ 9) ≤ (ambiguityCap (ℓ n) : ℝ)) :
    Declines n ⊆ ((FirstFails n ∪ TypesRepeat n) ∪ NamesMissing n) ∪ ManyNonTree C₁ n := by
  rintro G ⟨nm, hnm, hna⟩
  by_contra hc
  simp only [Set.mem_union, not_or] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  refine hna (hL.kernelAcceptsWith_of_good G (ℓ n) nm hnm (not_not.mp c1) (not_not.mp c2)
    (not_not.mp c3) ?_)
  have c4' : ((kernel G).badCount (4 * messageRadius (ℓ n)) : ℝ) ≤ exp (C₁ * (ℓ n : ℝ) ^ 9) :=
    not_lt.mp c4
  exact_mod_cast c4'.trans hn

/-- `seeds thm::sparse` (the paper's `prop:sparse`; the probability part of `seeds thm::sparse`):
uniformly over `0 ≤ np ≤ Dℓ`, the kernel procedure declines some naming injective on the seeds
only with negligible probability. Assembled from `pairing lem::small` (both parts) and
`pairing prop::balls` (the hypotheses `hsmall`, `hdeg`, `hballs`, in the form of
`Pairing.small_accepts`, `Pairing.small_maxDegree` and `Pairing.balls`) with `first`, `distinct`,
`reach_prob` and the deterministic `kernelAcceptsWith_of_good`, by a union bound of unconditional
bounds. -/
theorem SeedsSteps.sparse (hS : SeedsSteps) (j : ℕ) {D : ℝ} (hD : 0 < D)
    (hsmall : Negligible j (fun n p => SmallRange n p) fun n p =>
      prob n p {G | ¬ ∀ nm : KVert G → ℕ, KernelAcceptsWith G (ℓ n) nm})
    (hdeg : Negligible j (SparseRange D) fun n p =>
      prob n p {G | ∃ v, L j n < (G.neighborSet v).ncard})
    (hballs : ∃ C₁ : ℝ, 0 < C₁ ∧ Negligible j (SparseRange D) fun n p =>
      prob n p {G | exp (C₁ * (ℓ n : ℝ) ^ 9) < (kernel G).badCount (4 * messageRadius (ℓ n))}) :
    Negligible j (SparseRange D) fun n p => prob n p (Declines n) := by
  obtain ⟨C₁, -, hB⟩ := hballs
  obtain ⟨N₀, hN₀⟩ := exp_le_ambiguityCap C₁
  have hB' : Negligible j (Middle D) fun n p => prob n p (ManyNonTree C₁ n) :=
    hB.mono_range fun n p hp => hp.2
  have hmid : Negligible j (Middle D) fun n p => prob n p (Declines n) := by
    have h4 := (((hS.first.first hS.exposure hS.isolated hS.occupancy j hD hdeg).add
      (hS.distinct.distinct hS.types hS.exposure hS.isolated hS.occupancy j hD)).add
      (hS.reach.reach_prob hS.exposure hS.isolated hS.occupancy j hD)).add hB'
    refine h4.mono N₀ fun n hn p hp => ?_
    have hp0 := hp.2.1
    have hp1 := hp.2.2.1
    calc prob n p (Declines n)
        ≤ prob n p (((FirstFails n ∪ TypesRepeat n) ∪ NamesMissing n) ∪ ManyNonTree C₁ n) :=
          prob_mono hp0 hp1 (hS.locate.declines_subset C₁ (hN₀ n hn))
      _ ≤ prob n p ((FirstFails n ∪ TypesRepeat n) ∪ NamesMissing n) +
            prob n p (ManyNonTree C₁ n) := prob_union_le hp0 hp1 _ _
      _ ≤ (prob n p (FirstFails n ∪ TypesRepeat n) + prob n p (NamesMissing n)) +
            prob n p (ManyNonTree C₁ n) := by
          gcongr
          exact prob_union_le hp0 hp1 _ _
      _ ≤ ((prob n p (FirstFails n) + prob n p (TypesRepeat n)) + prob n p (NamesMissing n)) +
            prob n p (ManyNonTree C₁ n) := by
          gcongr
          exact prob_union_le hp0 hp1 _ _
  have htiny : Negligible j (fun n p => SmallRange n p) fun n p => prob n p (Declines n) :=
    hsmall.mono 0 fun n _ p hp =>
      prob_mono hp.1 hp.2.1 fun G ⟨nm, _, h⟩ h' => h (h' nm)
  exact Negligible.sparseRange_of htiny hmid

/-- `seeds thm::sparse` for any acceptance notion implied by acceptance for every naming injective
on the seeds (for the concrete naming of the kernel procedure: the predicate `P` of acceptance
with that naming, and `hP` the fact that it is implied). -/
theorem SeedsSteps.sparse_of_forall (hS : SeedsSteps) (j : ℕ) {D : ℝ} (hD : 0 < D)
    (hsmall : Negligible j (fun n p => SmallRange n p) fun n p =>
      prob n p {G | ¬ ∀ nm : KVert G → ℕ, KernelAcceptsWith G (ℓ n) nm})
    (hdeg : Negligible j (SparseRange D) fun n p =>
      prob n p {G | ∃ v, L j n < (G.neighborSet v).ncard})
    (hballs : ∃ C₁ : ℝ, 0 < C₁ ∧ Negligible j (SparseRange D) fun n p =>
      prob n p {G | exp (C₁ * (ℓ n : ℝ) ^ 9) < (kernel G).badCount (4 * messageRadius (ℓ n))})
    (P : ∀ n, Graph n → Prop)
    (hP : ∀ n (G : Graph n), (∀ nm : KVert G → ℕ, Set.InjOn nm (seeds G (ℓ n)) →
      KernelAcceptsWith G (ℓ n) nm) → P n G) :
    Negligible j (SparseRange D) fun n p => prob n p {G | ¬ P n G} :=
  (hS.sparse j hD hsmall hdeg hballs).mono 0 fun n _ p hp =>
    prob_mono hp.1 hp.2.1 fun G hG => by
      by_contra h
      exact hG (hP n G fun nm hnm => by_contra fun h' => h ⟨nm, hnm, h'⟩)

end GraphLinear.Seeds
