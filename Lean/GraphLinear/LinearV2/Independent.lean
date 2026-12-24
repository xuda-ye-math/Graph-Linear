import GraphLinear.Active.Active
import GraphLinear.Active.Marked
import GraphLinear.DriverV2.Main

/-!
# The second procedure on independent edges (`components thm::independent`)

The counted cost of the second procedure on `X` is `n + m + phaseCount` on the residual graph
when the naming succeeds and contains `f_A(n)` when it declines. The event
`Transfer.Fails (CostBound A j K) n` contains the decline and, on success, the failure of the
cost bound of `components prop::marked` for the residual graph; outside it the counted cost is
at most `(K + 1) (n + m)` (`bad_subset_fails`). The transfer gives the probability statement
(`independent`, `independent_negligible`), and with `components lem::active` the hypothesis
`IndepFacts` of the two main theorems (`indepFacts`). The decline of the naming lies inside
every event that `IndepFacts` bounds (`sides_negligible_of_indepFacts`), so its probability must
be negligible. The two main theorems follow from the decline of the sides, the transfer and the
routines of the machine (`theorem1_indep`, `theorem2_indep`, `main_theorems_indep`).
-/

namespace GraphLinear

open Finset

namespace Independent

open Scales Random Samples Phases Active Marked Transfer Input
open scoped Classical

variable {n : ℕ}

/-- **The hypothesis taken from `lem::active`**, for the exponent `j` and a side condition `R`
("fix `a > 0`"): for every coefficient `a` there are a rate `c > 0`, a constant `K` and a
threshold `N₀` (all three depend on `a` and `j` only) such that for `n ≥ N₀` and every graph
`J` on `[n]` with every vertex set, except with probability `exp (-c L)` over the four mark
sets, simultaneously for all colourings that respect the marks and satisfy `R`, the property
`Active.ActiveBound a j K` holds. With `R` trivial this is `Active.active` for every `a`
(`activeHyp_of_markedBound`). -/
def ActiveHyp (R : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop) (j : ℕ) : Prop :=
  ∀ a : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ K N₀ : ℕ, MarkedOn R j (ActiveBound a j K) c N₀

/-- `lem::active` without a side condition gives the hypothesis with every side condition. -/
theorem activeHyp_of_markedBound {j : ℕ}
    (h : ∀ a : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ K N₀ : ℕ,
      Transfer.MarkedBound j (ActiveBound a j K) c N₀)
    (R : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop) : ActiveHyp R j := by
  intro a
  obtain ⟨c, hc, K, N₀, hb⟩ := h a
  exact ⟨c, hc, K, N₀, hb.on R⟩

/-- `thm::independent`, "since `w ≤ n + m`": the residual graph has at most as many edges as
the graph. -/
theorem edgeCount_restGraph_le (G : Graph n) (I : Residual.Input n) :
    edgeCount (Residual.restGraph G I) ≤ edgeCount G := by
  unfold edgeCount
  refine Set.ncard_le_ncard (SimpleGraph.edgeSet_subset_edgeSet.2 fun a b h => ?_)
    (Set.toFinite _)
  exact ((Residual.restGraph_adj G I a b).1 h).1

/-- `thm::independent`, the deterministic step: on a successful naming, the cost bound of
`prop::marked` for the residual graph with its initial colours bounds the counted cost of the
second procedure by `(K + 1) (n + m)`. -/
theorem count_le_of_costBound {A j K : ℕ} {X : Graph n} {I : Residual.Input n}
    (hI : Naming.sides X = some I)
    (hQ : CostBound A j K n (Residual.restGraph X I) (Residual.rest I)
      (Residual.sigRank X I)) :
    indepCount A j sidesRule X ≤ (K + 1) * (n + edgeCount X) := by
  rw [sides_count_of_sides A j hI]
  have h1 : phaseCount (f A j) (matOf X I) (stateOf X I) ≤
      K * (n + edgeCount (Residual.restGraph X I)) := hQ
  have h2 : K * (n + edgeCount (Residual.restGraph X I)) ≤ K * (n + edgeCount X) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (edgeCount_restGraph_le X I) _)
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- `thm::independent`, the event: a decline of the naming, or a counted cost above
`(K + 1) (n + m)`, lies in the event of the transfer for the property of `prop::marked`. -/
theorem bad_subset_fails (A j K n : ℕ) :
    {X : Graph n | Naming.sides X = none ∨
      (K + 1) * (n + edgeCount X) < indepCount A j sidesRule X} ⊆
      Fails (CostBound A j K) n := by
  rintro X hX I hI hQ
  rcases hX with h | h
  · rw [hI] at h
    exact Option.some_ne_none _ h
  · exact absurd (count_le_of_costBound hI hQ) (not_le.2 h)

/-- **`components thm::independent`, the probability statement**, in explicit form.
Let `j ≥ 1`. From `lem::active` (for a side condition `R` that the output of the naming
always satisfies) and the transfer: there is `D₀ > 0`, which does not depend on `A`, such that
for every constant `A` of the exact routine there is `K`, which depends on `(A, j)` only
(`K = 5 + f_A(2) + 2 K_a` with the constant `K_a` of `lem::active` at `a = 3^j A + 2`), such
that for every `D ≥ D₀` there are `c' > 0` and `N₀`, depending on `(A, j, D)`, such that for
all `n ≥ N₀` and all laws with independent edges of probabilities in `[D / n, 1 - D / n]`, the
event "the naming declines, or the counted cost of the second procedure exceeds `K (n + m)`"
has probability at most `exp (-c' b^(j+2))`. -/
theorem independent {j : ℕ} (hj : 1 ≤ j)
    {R : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop}
    (hR : ∀ (n : ℕ) (G : Graph n) (I : Residual.Input n), Naming.sides G = some I →
      R n (Residual.restGraph G I) (Residual.rest I) (Residual.sigRank G I))
    (hact : ActiveHyp R j) (htr : TransferOn j) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ A : ℕ, ∃ K : ℕ, ∀ D, D₀ ≤ D → ∃ c' : ℝ, 0 < c' ∧
      ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ pe : Sym2 (Fin n) → ℝ, HetRange D n pe →
        hetProb pe {X : Graph n | Naming.sides X = none ∨
          K * (n + edgeCount X) < indepCount A j sidesRule X} ≤
          Real.exp (-c' * (b n : ℝ) ^ (j + 2)) := by
  obtain ⟨D₀, hD₀⟩ := htr
  refine ⟨max D₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun A => ?_⟩
  obtain ⟨c, hc, K, N₁, hK⟩ := hact (3 ^ j * A + 2)
  refine ⟨4 + f A j 2 + 2 * K + 1, fun D hD => ?_⟩
  obtain ⟨c', hc', N₀, hN⟩ := hD₀ D ((le_max_left _ _).trans hD) R
    (CostBound A j (4 + f A j 2 + 2 * K)) hR c hc ⟨N₁, marked_on A hj hK⟩
  refine ⟨c', hc', N₀, fun n hn pe hpe => ?_⟩
  have hp := hpe.isProbs (le_trans zero_le_one ((le_max_right _ _).trans hD))
  exact (hetProb_mono hp (bad_subset_fails A j _ n)).trans (hN n hn pe hpe)

/-- **`components thm::independent`, the probability statement** as a negligible family: for
every `A` there is `K` such that for every `D ≥ D₀` the event "the
naming declines, or the counted cost exceeds `K (n + m)`" is negligible, uniformly over the
laws with independent edges of probabilities in `[D / n, 1 - D / n]`. -/
theorem independent_negligible {j : ℕ} (hj : 1 ≤ j)
    {R : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop}
    (hR : ∀ (n : ℕ) (G : Graph n) (I : Residual.Input n), Naming.sides G = some I →
      R n (Residual.restGraph G I) (Residual.rest I) (Residual.sigRank G I))
    (hact : ActiveHyp R j) (htr : TransferOn j) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ A : ℕ, ∃ K : ℕ, ∀ D, D₀ ≤ D →
      Negligible j (IndepRange D) fun n pe =>
        hetProb (pe n) {X : Graph n | Naming.sides X = none ∨
          K * (n + edgeCount X) < indepCount A j sidesRule X} := by
  obtain ⟨D₀, hD₀, h⟩ := independent hj hR hact htr
  refine ⟨D₀, hD₀, fun A => ?_⟩
  obtain ⟨K, hK⟩ := h A
  refine ⟨K, fun D hD => ?_⟩
  obtain ⟨c', hc', N₀, hN⟩ := hK D hD
  exact negligible_of_forall_het (S := fun n => {X : Graph n | Naming.sides X = none ∨
    K * (n + edgeCount X) < indepCount A j sidesRule X}) ⟨c', hc', N₀, hN⟩

/-- **`components thm::independent`, the deterministic guarantees** (a) to (d), collected
from the library of the phases, for every order `n`, every canonizer `C` of the local
instances and the constants `A`, `j ≥ 1` of its bound: (a) all admissible outputs on isomorphic
graphs give the same labelled graph, and an admissible output exists on every graph; (b) two
graphs are isomorphic exactly when their compared data (the decline flag and the tests of
`def::phases`) agree and their labelled graphs are equal; (c) the counted cost is at most
`f_{A+4}(n)` on every graph; (d) the counted cost of a run on a second graph with the same
number of edges, compared with the data of the first, is at most the counted cost of the
first. -/
theorem independent_deterministic (C : Relations.GraphCanonizer) (A : ℕ) {j : ℕ} (hj : 1 ≤ j)
    (n : ℕ) :
    IsCanonicalRel (IndepOutput sidesRule C (n := n)) ∧
    (∀ G : Graph n, ∃ τ, IndepOutput sidesRule C G τ) ∧
    (∀ (G H : Graph n) (πG πH : Equiv.Perm (Fin n)), IndepOutput sidesRule C G πG →
      IndepOutput sidesRule C H πH →
      ((∃ σ : Equiv.Perm (Fin n), σ • G = H) ↔
        dataOf sidesRule G = dataOf sidesRule H ∧ πG • G = πH • H)) ∧
    (∀ G : Graph n, indepCount A j sidesRule G ≤ f (A + 4) j n) ∧
    (∀ G H : Graph n, edgeCount H = edgeCount G →
      cmpCount A j sidesRule (dataOf sidesRule G) H ≤ indepCount A j sidesRule G) :=
  ⟨sides_canonical C n, fun G => sides_exists_output C G,
    fun _ _ _ _ hG hH => indep_exact_tests sidesRule C hG hH,
    fun G => sides_count_le_f A hj G, fun _ _ hm => cmpCount_le A j sidesRule hm⟩

/-- `thm::independent`, "the time, including comparison subject to the same tests": outside the
event of `independent`, the run on every second graph `H` with the same number of edges,
compared with the data of the run on `X` (`Phases.cmpCount`), also costs at most `K (n + m)`.
So the event "the naming declines, or the run on `X`, or a compared run on some `H` with
`m(H) = m(X)`, costs more than `K (n + m)`" is the event of `independent`. -/
theorem cmp_bad_eq (A j K n : ℕ) :
    {X : Graph n | Naming.sides X = none ∨
        K * (n + edgeCount X) < indepCount A j sidesRule X ∨
        ∃ H : Graph n, edgeCount H = edgeCount X ∧
          K * (n + edgeCount X) < cmpCount A j sidesRule (dataOf sidesRule X) H} =
      {X : Graph n | Naming.sides X = none ∨
        K * (n + edgeCount X) < indepCount A j sidesRule X} := by
  ext X
  constructor
  · rintro (h | h | ⟨H, hm, h⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (lt_of_lt_of_le h (cmpCount_le A j sidesRule hm))
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **Why the decline of the naming must be negligible.** On a decline the counted cost
contains the call on the whole graph, `f_A(n)`, which is not linear: for `A = 3`, `j ≥ 1` and
`n ≥ K`, the decline event lies inside the event "the counted cost exceeds `K (n + m)`" that
`IndepFacts` bounds. -/
theorem decline_subset_bad {j : ℕ} (hj : 1 ≤ j) {K : ℝ} {n : ℕ} (hn : K ≤ n) :
    {X : Graph n | Naming.sides X = none} ⊆
      {X : Graph n | K * ((n : ℝ) + edgeCount X) < (indepCount 3 j sidesRule X : ℝ)} := by
  intro X hX
  have h1 : n + edgeCount X + f 3 j n ≤ indepCount 3 j sidesRule X :=
    sides_le_count_of_fails 3 j X hX
  have h2 : (n + 2) ^ 3 ≤ f 3 j n := add_two_pow_le_f 3 n hj
  have h3 := edgeCount_le_sq X
  have h4 : n * (n + edgeCount X) < indepCount 3 j sidesRule X := by
    have e : (n + 2) ^ 3 = n * (n + n * n) + (5 * n ^ 2 + 12 * n + 8) := by ring
    have h5 : n * (n + edgeCount X) ≤ n * (n + n * n) := Nat.mul_le_mul_left _ (by omega)
    omega
  have h6 : K * ((n : ℝ) + edgeCount X) ≤ (n : ℝ) * ((n : ℝ) + edgeCount X) :=
    mul_le_mul_of_nonneg_right hn (by positivity)
  have h7 : (n : ℝ) * ((n : ℝ) + edgeCount X) < (indepCount 3 j sidesRule X : ℝ) := by
    exact_mod_cast h4
  exact lt_of_le_of_lt h6 h7

/-- **The hypothesis on the naming is necessary**: `IndepFacts secondSide j` implies that the
decline of the naming by sides is negligible on its range. -/
theorem sides_negligible_of_indepFacts {j : ℕ} (hj : 1 ≤ j)
    (h : LinearV2.IndepFacts LinearV2.secondSide j) :
    ∃ D : ℝ, 0 < D ∧ Negligible j (IndepRange D) fun n pe =>
      hetProb (pe n) {X : Graph n | Naming.sides X = none} := by
  obtain ⟨D, K, hD, hneg⟩ := h.indep 3
  obtain ⟨N, hN⟩ := exists_nat_ge K
  refine ⟨D, hD, hneg.mono N fun n hn pe hpe => ?_⟩
  have hKn : K ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  exact hetProb_mono (HetRange.isProbs hpe hD.le) (decline_subset_bad hj hKn)

/-! ## The hypothesis `IndepFacts` of the two main theorems -/

/-- **`components thm::independent` as the top level uses it** (the hypothesis `IndepFacts` of
the two main theorems), for a side condition `R` that the output of the naming always
satisfies. The hypotheses: `lem::active` (`hact`), the decline of the sides (`hsides`, the
conclusion of `Anchors.sides_decline`) and the transfer (`htr`, the statement of
`Transfer.transfer_on`). In `∀ A, ∃ D K, 0 < D ∧ Negligible j (IndepRange D) …` the constant
`D` does not depend on `A`; `K` and the rate and the threshold of `Negligible` depend on
`(A, j)`. -/
theorem indepFacts_on {R : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop}
    (hR : ∀ (n : ℕ) (G : Graph n) (I : Residual.Input n), Naming.sides G = some I →
      R n (Residual.restGraph G I) (Residual.rest I) (Residual.sigRank G I))
    (hact : ∀ j, 3 ≤ j → ActiveHyp R j)
    (hsides : ∀ j, 3 ≤ j → SidesDecline j)
    (htr : ∀ j, 3 ≤ j → SidesDecline j → TransferOn j) :
    ∀ j, 3 ≤ j → LinearV2.IndepFacts LinearV2.secondSide j := by
  intro j hj
  obtain ⟨D₀, hD₀, h⟩ := independent (by omega) hR (hact j hj) (htr j hj (hsides j hj))
  refine ⟨fun A => ?_⟩
  obtain ⟨K, hK⟩ := h A
  obtain ⟨c', hc', N₀, hN⟩ := hK D₀ le_rfl
  refine ⟨D₀, K, hD₀, negligible_of_forall_het (S := fun n => {X : Graph n |
    (K : ℝ) * ((n : ℝ) + edgeCount X) < (LinearV2.secondSide.count A j X : ℝ)})
    ⟨c', hc', N₀, fun n hn pe hpe => ?_⟩⟩
  refine le_trans (hetProb_mono (hpe.isProbs hD₀.le) ?_) (hN n hn pe hpe)
  intro X hX
  refine Or.inr ?_
  have hX' : (K : ℝ) * ((n : ℝ) + edgeCount X) < (indepCount A j sidesRule X : ℝ) := hX
  exact_mod_cast hX'

/-- **`components thm::independent` as the hypothesis `IndepFacts` of the two main theorems**,
from `lem::active` in the shape of its export (no side condition, `hact`), the decline of the
sides (`hsides`) and the transfer (`htr`). -/
theorem indepFacts_of_active
    (hact : ∀ j, 3 ≤ j → ∀ a : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ K N₀ : ℕ,
      Transfer.MarkedBound j (ActiveBound a j K) c N₀)
    (hsides : ∀ j, 3 ≤ j → SidesDecline j)
    (htr : ∀ j, 3 ≤ j → SidesDecline j → TransferOn j) :
    ∀ j, 3 ≤ j → LinearV2.IndepFacts LinearV2.secondSide j :=
  indepFacts_on (R := fun _ _ _ _ => True) (fun _ _ _ _ => trivial)
    (fun j hj => activeHyp_of_markedBound (hact j hj) _) hsides htr

/-- **The export: `components thm::independent` as the hypothesis `IndepFacts` of the two main
theorems**, with `components lem::active` (`Active.active`) discharged. The two hypotheses are
the decline of the sides (`hsides`: the conclusion of `anchors lem::success`, `SidesDecline j`)
and the transfer (`htr`: `anchors prop::transfer` with a side condition, `TransferOn j`, from
the decline of the sides). -/
theorem indepFacts (hsides : ∀ j, 3 ≤ j → SidesDecline j)
    (htr : ∀ j, 3 ≤ j → SidesDecline j → TransferOn j) :
    ∀ j, 3 ≤ j → LinearV2.IndepFacts LinearV2.secondSide j :=
  indepFacts_of_active Active.active_hyp hsides htr

end Independent

/-! ## The two main theorems

`LinearV2.theorem1_second` and `LinearV2.theorem2_second` with `IndepFacts` discharged: besides
the decline of the sides and the transfer only the machine contract is left
(`theorem1_indep`, `theorem2_indep`). Through `DriverV2.main_theorems_of_contracts` the machine
contract is replaced by the contracts of the stages of the kernel branch and the routine of the
second procedure (`main_theorems_indep`). -/

namespace LinearV2

open Scales GraphLinear.Random Input Machine Bounds External

/-- **Theorem 1 with the new second procedure**, from a program with the machine contract, the
decline of the sides and the transfer. -/
theorem theorem1_indep
    (hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → WiebkingHyp A j →
      ShiloachHyp → ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
        MachineContract Linear.kernelSide secondSide fmt κ P A' j K₀)
    (hsides : ∀ j, 3 ≤ j → Transfer.SidesDecline j)
    (htr : ∀ j, 3 ≤ j → Transfer.SidesDecline j → Transfer.TransferOn j)
    (fmt : Format) (A j : ℕ) (hj : 3 ≤ j) (hW : WiebkingHyp A j) (hSh : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧
      (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K) ∧ ∃ C : ℝ, JointBounds fmt κ P C :=
  theorem1_second hmachine (Independent.indepFacts hsides htr) fmt A j hj hW hSh

/-- **Theorem 2 with the new second procedure**, from a program with the machine contract, the
decline of the sides and the transfer. -/
theorem theorem2_indep
    (hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → WiebkingHyp A j →
      ShiloachHyp → ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
        MachineContract Linear.kernelSide secondSide fmt κ P A' j K₀)
    (hsides : ∀ j, 3 ≤ j → Transfer.SidesDecline j)
    (htr : ∀ j, 3 ≤ j → Transfer.SidesDecline j → Transfer.TransferOn j)
    (fmt : Format) (hW : ∃ A j, WiebkingHyp A j) (hSh : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧ JointBounds fmt κ P C ∧
      IndepBounds fmt κ P C D ∧ TemplateBounds fmt κ P C D :=
  theorem2_second hmachine (Independent.indepFacts hsides htr) fmt hW hSh

/-- **Both main theorems of the new algorithm** for given stage programs `Rk` of the kernel
branch that satisfy their contracts, from the routine of the new second procedure
(`DriverV2.SecondHyp secondSide`), the decline of the sides and the transfer. Theorem 1: under
the two external hypotheses, for every grammar, one program that is exact, has the worst-case
bound, the bounds of `linear thm::uniform` for a constant `K > 0` and the joint bounds for a
constant `C`. Theorem 2: one program that is exact, with the joint bounds and the bounds for
independent edges with probabilities in `[D/n, 1 - D/n]` and for the template laws, for
constants `C` and `D > 0`. -/
theorem main_theorems_indep {Rk : KernelMachine.Procs} (hC : KernelMachine.Contracts Rk)
    (h2 : ∀ A j : ℕ, 3 ≤ j → DriverV2.SecondHyp secondSide A j)
    (hsides : ∀ j, 3 ≤ j → Transfer.SidesDecline j)
    (htr : ∀ j, 3 ≤ j → Transfer.SidesDecline j → Transfer.TransferOn j) :
    (∀ (fmt : Format) (A j : ℕ), 3 ≤ j → WiebkingHyp A j → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧
        (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K) ∧
        ∃ C : ℝ, JointBounds fmt κ P C) ∧
    (∀ fmt : Format, (∃ A j, WiebkingHyp A j) → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧
        JointBounds fmt κ P C ∧ IndepBounds fmt κ P C D ∧ TemplateBounds fmt κ P C D) :=
  DriverV2.main_theorems_of_contracts hC h2 (Independent.indepFacts hsides htr)

end LinearV2

end GraphLinear
