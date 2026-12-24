import GraphLinear.Phases.Worst
import GraphLinear.Phases.Exists

/-!
# The data compared on a second graph and the cost of the compared run

components def::phases: "Test the active order and number of ones in the restricted `A` before
each phase. Compare the entire component order histogram in `E` before any component calls. Also
compare the initial order of `J` and edge count before starting." components lem::order: the
cost on either input subject to the tests is bounded with sizes taken from the first input.
The data of a run (`dataOf`: the decline flag, the sizes of `J`, and per phase `(u, h)` and the
histogram) are isomorphism invariants, so differing data refute isomorphism
(`not_iso_of_dataOf_ne`); the run on a second graph compared with the data of a first run and
stopped at the first failed test costs at most the counted cost of the first run (`cmpCount_le`).
-/

namespace GraphLinear.Phases

open Finset Blocks Components Scales
open scoped Classical

variable {n : ℕ}

/-! ### Definitions -/

/-- The data of a successful run of the second procedure that a run on a second graph is
compared with (components def::phases: "Test the active order and number of ones in the
restricted `A` before each phase. Compare the entire component order histogram in `E` before any
component calls. Also compare the initial order of `J` and edge count before starting."). The
decline flag is the constructor of `Option RunData` (`dataOf`). -/
structure RunData where
  /-- The order and the edge count of `J`. -/
  size : ℕ × ℕ
  /-- The active order `u` and the number `h` of ones of `A` inside the active set, before
  phase `i`. -/
  act : ℕ → ℕ × ℕ
  /-- The component order histogram of `E_i` on the active set of phase `i` (all components). -/
  hist : ℕ → Multiset ℕ

/-- The work of phase `i` read from the data: `t (u + h)`. -/
def RunData.work (d : RunData) (i : ℕ) : ℕ := 2 ^ i * ((d.act i).1 + (d.act i).2)

/-- The cost of the general calls of phase `i` read from the data: `fc k` for every recorded
component of order `k ≤ 2 t`. -/
def RunData.calls (d : RunData) (fc : ℕ → ℕ) (i : ℕ) : ℕ :=
  (((d.hist i).filter (· ≤ 2 * 2 ^ i)).map fc).sum

/-- The counted cost of `B` phases read from the data. -/
def RunData.cost (d : RunData) (fc : ℕ → ℕ) (B : ℕ) : ℕ :=
  ∑ i ∈ range B, (d.work i + d.calls fc i)

/-- The data of the phases on the coloured matrix `(A, s₀)`, with the recorded sizes `sz`. -/
noncomputable def phaseData (sz : ℕ × ℕ) (A : Mat n) (s₀ : State n) : RunData :=
  ⟨sz, fun i => (#(actAt A s₀ i), onesOn A (actAt A s₀ i)), histAt A s₀⟩

/-- **The compared data of the run on `G`**: `none` when the naming declines; otherwise the
order and the edge count of `J`, and for every phase the pair `(u, h)` and the histogram. -/
noncomputable def dataOf (N : NamingRule) (G : Graph n) : Option RunData :=
  (N.sides G).map fun I =>
    phaseData (#(Residual.rest I), Input.edgeCount (Residual.restGraph G I)) (matOf G I)
      (stateOf G I)

/-- The run on `(A, s₀)` passes the tests against the data `d` up to the test before the work
of phase `i`: the pairs `(u, h)` of the phases `≤ i` and the histograms of the phases `< i`
agree. -/
def PassAct (d : RunData) (A : Mat n) (s₀ : State n) (i : ℕ) : Prop :=
  (∀ i' ≤ i, d.act i' = (#(actAt A s₀ i'), onesOn A (actAt A s₀ i'))) ∧
    ∀ i' < i, d.hist i' = histAt A s₀ i'

/-- The run passes the tests up to the histogram test of phase `i` (the test before its general
calls). -/
def PassHist (d : RunData) (A : Mat n) (s₀ : State n) (i : ℕ) : Prop :=
  PassAct d A s₀ i ∧ d.hist i = histAt A s₀ i

/-- The counted cost of the phases on `(A, s₀)` when the run is compared with the data `d` and
stops at the first failed test: the work of phase `i` is done only if the tests before it
passed, and its general calls only if also its histogram agrees. -/
noncomputable def cmpPhaseCount (fc : ℕ → ℕ) (d : RunData) (A : Mat n) (s₀ : State n) : ℕ :=
  ∑ i ∈ range (b n), ((if PassAct d A s₀ i then phaseWork A s₀ i else 0) +
    if PassHist d A s₀ i then phaseCalls fc A s₀ i else 0)

/-- The cost after the naming of a run on `H` compared with the data of a first run
(thm::independent: "Compare the decline flag before any whole-input exact call on the second
input"): the whole-graph call only if both runs decline; nothing if the flags differ or the
sizes of `J` differ; otherwise the compared phases. -/
noncomputable def cmpBranch (a j : ℕ) (H : Graph n) :
    Option RunData → Option (Residual.Input n) → ℕ
  | none, none => f a j n
  | some d, some I =>
      if d.size = (#(Residual.rest I), Input.edgeCount (Residual.restGraph H I)) then
        cmpPhaseCount (f a j) d (matOf H I) (stateOf H I)
      else 0
  | none, some _ => 0
  | some _, none => 0

/-- **The counted cost of the run of the second procedure on a second graph `H`, compared with
the data `d` of a first run.** -/
noncomputable def cmpCount (a j : ℕ) (N : NamingRule) (d : Option RunData) (H : Graph n) : ℕ :=
  n + Input.edgeCount H + cmpBranch a j H d (N.sides H)

/-- The bound read from the data alone. -/
def dataCount (a j n : ℕ) (d : Option RunData) : ℕ :=
  d.elim (f a j n) fun d => d.cost (f a j) (b n)

/-! ### The cost on the second graph is bounded by data of the first -/

/-- The data of a run give its counted cost. -/
theorem phaseData_cost (fc : ℕ → ℕ) (sz : ℕ × ℕ) (A : Mat n) (s₀ : State n) :
    (phaseData sz A s₀).cost fc (b n) = phaseCount fc A s₀ := by
  unfold RunData.cost phaseCount
  refine sum_congr rfl fun i _ => ?_
  rw [phaseCalls_eq_hist]
  rfl

/-- **components lem::order, the cost on a second input**: whatever the second coloured matrix
is, the counted cost of its compared run is at most the cost read from the data of the first
run: the work of a phase is done only after its pair `(u, h)` was found equal to the recorded
one, and the general calls are made only after the whole histogram was found equal to the
recorded one, while their cost is a function of the histogram (`phaseCalls_eq_hist`). -/
theorem cmpPhaseCount_le (fc : ℕ → ℕ) (d : RunData) (A : Mat n) (s₀ : State n) :
    cmpPhaseCount fc d A s₀ ≤ d.cost fc (b n) := by
  unfold cmpPhaseCount RunData.cost
  refine sum_le_sum fun i _ => Nat.add_le_add ?_ ?_
  · split_ifs with h
    · refine le_of_eq ?_
      unfold RunData.work phaseWork
      rw [h.1 i le_rfl]
    · exact Nat.zero_le _
  · split_ifs with h
    · refine le_of_eq ?_
      rw [phaseCalls_eq_hist, RunData.calls, h.2]
    · exact Nat.zero_le _

/-- A run compared with its own data passes every test. -/
theorem cmpPhaseCount_self (fc : ℕ → ℕ) (sz : ℕ × ℕ) (A : Mat n) (s₀ : State n) :
    cmpPhaseCount fc (phaseData sz A s₀) A s₀ = phaseCount fc A s₀ := by
  unfold cmpPhaseCount phaseCount
  refine sum_congr rfl fun i _ => ?_
  have h1 : PassAct (phaseData sz A s₀) A s₀ i := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h2 : PassHist (phaseData sz A s₀) A s₀ i := ⟨h1, rfl⟩
  simp only [h1, h2, ↓reduceIte]

/-- The compared branch after two successful namings with equal sizes of `J`. -/
theorem cmpBranch_some_some (a j : ℕ) (H : Graph n) (d : RunData) (I : Residual.Input n) :
    cmpBranch a j H (some d) (some I) =
      if d.size = (#(Residual.rest I), Input.edgeCount (Residual.restGraph H I)) then
        cmpPhaseCount (f a j) d (matOf H I) (stateOf H I)
      else 0 := rfl

/-- The compared branch is bounded by the data. -/
theorem cmpBranch_le (a j : ℕ) (H : Graph n) (d : Option RunData)
    (o : Option (Residual.Input n)) : cmpBranch a j H d o ≤ dataCount a j n d := by
  rcases d with _ | d <;> rcases o with _ | I
  · exact le_rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · rw [cmpBranch_some_some]
    split_ifs
    · exact cmpPhaseCount_le _ _ _ _
    · exact Nat.zero_le _

/-- **components thm::independent, the cost of the comparison**: on every second graph `H` and
for every recorded data `d`, the counted cost of the compared run is at most `n + m(H)` plus the
bound read from the data. -/
theorem cmpCount_le_data (a j : ℕ) (N : NamingRule) (d : Option RunData) (H : Graph n) :
    cmpCount a j N d H ≤ n + Input.edgeCount H + dataCount a j n d :=
  Nat.add_le_add_left (cmpBranch_le a j H d (N.sides H)) _

/-- The data of a declined graph. -/
theorem dataOf_of_fails (N : NamingRule) {G : Graph n} (h : Fails N G) :
    dataOf N G = none := by
  unfold Fails at h
  simp [dataOf, h]

/-- The data of a successful naming. -/
theorem dataOf_of_sides (N : NamingRule) {G : Graph n} {I : Residual.Input n}
    (h : N.sides G = some I) :
    dataOf N G = some (phaseData (#(Residual.rest I), Input.edgeCount (Residual.restGraph G I))
      (matOf G I) (stateOf G I)) := by
  simp [dataOf, h]

/-- The sizes of `J` in the compared data are the order and the edge count of the unnamed
part. -/
theorem map_size_dataOf (N : NamingRule) (G : Graph n) :
    (dataOf N G).map RunData.size =
      (N.sides G).map fun I =>
        (#(Residual.rest I), Input.edgeCount (Residual.restGraph G I)) := by
  rcases hI : N.sides G with _ | I
  · rw [dataOf_of_fails N hI]
    rfl
  · rw [dataOf_of_sides N hI]
    rfl

/-- The decline flag is part of the compared data. -/
theorem dataOf_eq_none_iff (N : NamingRule) (G : Graph n) :
    dataOf N G = none ↔ Fails N G := by
  simp [dataOf, Fails]

/-- The bound read from the data of a graph is the part of its counted cost after the naming. -/
theorem dataCount_dataOf (a j : ℕ) (N : NamingRule) (G : Graph n) :
    dataCount a j n (dataOf N G) = restCount a j N G := by
  unfold restCount
  rcases hI : N.sides G with _ | I
  · rw [dataOf_of_fails N hI]
    rfl
  · rw [dataOf_of_sides N hI]
    exact phaseData_cost (f a j) _ _ _

/-- **components thm::independent, "the tests transfer the deterministic cost bound of the
first input to the second"**: the counted cost of the compared run on a second graph `H` with
as many edges as `G` (the orders and the edge counts are compared first, model
lem::exact_comparison) is at most the counted cost of the run on `G`. No hypothesis on `H`. -/
theorem cmpCount_le (a j : ℕ) (N : NamingRule) {G H : Graph n}
    (hm : Input.edgeCount H = Input.edgeCount G) :
    cmpCount a j N (dataOf N G) H ≤ indepCount a j N G := by
  refine (cmpCount_le_data a j N _ H).trans (le_of_eq ?_)
  rw [hm, dataCount_dataOf, indepCount]

/-- A run compared with its own data costs the counted cost. -/
theorem cmpCount_self (a j : ℕ) (N : NamingRule) (G : Graph n) :
    cmpCount a j N (dataOf N G) G = indepCount a j N G := by
  rcases hI : N.sides G with _ | I
  · rw [indepCount_of_fails a j N hI, cmpCount, dataOf_of_fails N hI, hI]
    rfl
  · rw [indepCount_of_sides a j N hI, cmpCount, dataOf_of_sides N hI, hI, cmpBranch_some_some,
      cmpPhaseCount_self]
    split_ifs with hh
    · rfl
    · exact absurd rfl hh

/-- The worst case of the compared run on any second graph (components thm::independent,
"including comparison"). -/
theorem cmpCount_le_f (a : ℕ) {j : ℕ} (hj : 1 ≤ j) (N : NamingRule) (G H : Graph n) :
    cmpCount a j N (dataOf N G) H ≤ f (a + 4) j n := by
  refine (cmpCount_le_data a j N _ H).trans ?_
  rw [dataCount_dataOf]
  exact (worst_arith (Input.edgeCount_le_sq H) (one_le_f a j n) (restCount_le a j N G)).trans
    (add_two_pow_mul_f_le a 4 n hj)

/-! ### The compared data are isomorphism invariants -/

/-- The data of the phases of a copy. -/
theorem IsCopy.phaseData_eq {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n}
    (h : IsCopy σ A A' s₀ s₀') (sz : ℕ × ℕ) : phaseData sz A' s₀' = phaseData sz A s₀ := by
  have e1 : (fun i => (#(actAt A' s₀' i), onesOn A' (actAt A' s₀' i))) =
      fun i => (#(actAt A s₀ i), onesOn A (actAt A s₀ i)) :=
    funext fun i => by rw [h.card_actAt_eq, h.onesOn_actAt_eq]
  have e2 : histAt A' s₀' = histAt A s₀ := funext h.histAt_eq
  unfold phaseData
  rw [e1, e2]

/-- **The compared data are invariant under relabelling.** -/
theorem dataOf_smul (N : NamingRule) (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    dataOf N (σ • G) = dataOf N G := by
  have hs := N.sides_smul σ G
  rcases hI : N.sides G with _ | I
  · rw [hI] at hs
    have hs' : N.sides (σ • G) = none := hs
    rw [dataOf_of_fails N hI, dataOf_of_fails N hs']
  · rw [hI] at hs
    have hs' : N.sides (σ • G) = some (σ • I) := hs
    rw [dataOf_of_sides N hI, dataOf_of_sides N hs', (isCopy_matOf σ G I).phaseData_eq,
      Residual.rest_smul, card_map, Residual.restGraph_smul,
      ← Input.edgeCount_iso (smulIso σ (Residual.restGraph G I))]

/-- **The compared data are isomorphism invariants.** -/
theorem dataOf_iso (N : NamingRule) {G G' : Graph n} (φ : G ≃g G') :
    dataOf N G' = dataOf N G := by
  rw [← φ.toEquiv_smul]
  exact dataOf_smul N _ G

/-- **Soundness of the tests**: a second graph whose data differ from those of `G` (the decline
flag, the sizes of `J`, a pair `(u, h)` or a histogram) is not isomorphic to `G`. -/
theorem not_iso_of_dataOf_ne (N : NamingRule) {G H : Graph n} (h : dataOf N G ≠ dataOf N H) :
    ¬ Nonempty (G ≃g H) := by
  rintro ⟨φ⟩
  exact h (dataOf_iso N φ).symm

/-- **components thm::independent, exact comparison with the tests**: for admissible outputs
on two graphs, the graphs are isomorphic exactly when the compared data agree (the decline flag
and the tests of def::phases) and the labelled graphs are equal. -/
theorem indep_exact_tests (N : NamingRule) (C : Relations.GraphCanonizer) {G H : Graph n}
    {πG πH : Equiv.Perm (Fin n)} (hG : IndepOutput N C G πG) (hH : IndepOutput N C H πH) :
    (∃ σ : Equiv.Perm (Fin n), σ • G = H) ↔ dataOf N G = dataOf N H ∧ πG • G = πH • H := by
  constructor
  · intro h
    refine ⟨?_, (indep_exact N C hG hH).1 h⟩
    obtain ⟨σ, hσ⟩ := h
    rw [← hσ, dataOf_smul]
  · exact fun h => (indep_exact N C hG hH).2 h.2

end GraphLinear.Phases
