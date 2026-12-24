import GraphLinear.Propagation.Active
import GraphLinear.Propagation.Compare

/-!
# The compared data and the cost bound of the dense branch

The run of the second procedure on a graph leaves three data that a run on a second graph is
compared with (`RefData`, `refOf`): the success flag of the selection, the sizes `|S_{k-1}|` of
the active sets before the steps `k = 0, …, b` and the final naming, and the number of residual
components of each order. They are isomorphism invariants, so a run that differs from the data
of `G` (`Differ`) is a run on a graph that is not isomorphic to `G` (`not_iso_of_differ`).

The sizes are the sums of the entries of the record `propRecord` of propagation lem::active, and
they are all that the time bound uses: the cost bound `refCost` of a run against the compared
data charges the propagation steps to the recorded sizes and the local calls to the recorded
components (`compCost`). Against its own data the bound is linear in the counted quantities of
lem::active (`refCost_refOf_le`).
-/

namespace GraphLinear.Dense

open Finset Scales Input Refine Propagation
open scoped Classical

variable {n : ℕ}

/-- The data of a run of the second procedure that a later run on a second graph is compared
with: the success flag of the selection (the flag of `selectionRecord`), the sizes `|S_{k-1}|`
of the active sets before the steps `k = 0, …, b` (the sums of the entries of `propRecord`), and
the number of residual components of each order (the table of `Residual.histogram`). -/
structure RefData where
  /-- The selection succeeded. -/
  flag : Bool
  /-- The size of the active set of the state `k`. -/
  size : ℕ → ℕ
  /-- The number of residual components of each order. -/
  hist : ℕ → ℕ

/-- The compared data of the run on `X`. -/
noncomputable def refOf (X : Graph n) : RefData where
  flag := (selection X).isSome
  size k := #(Sset X (colOrZero X) k)
  hist i := (Residual.histogram X (propInput X)).count i

/-- The run on `X` differs from the compared data `R`: the flags differ, or the selection
succeeds on `X` and the size of an active set or the number of components of some order
differs. The comparison rejects exactly in this case. -/
def Differ (X : Graph n) (R : RefData) : Prop :=
  (selection X).isSome ≠ R.flag ∨ ∃ c, selection X = some c ∧
    ((∃ k ≤ b n, #(Sset X c k) ≠ R.size k) ∨
      ∃ i ≤ n, (Residual.histogram X (residualInput X c)).count i ≠ R.hist i)

theorem colOrZero_of_eq_some {X : Graph n} {c : Fin n → ℕ} (h : selection X = some c) :
    colOrZero X = c := by
  simp [colOrZero, h]

theorem propInput_of_eq_some {X : Graph n} {c : Fin n → ℕ} (h : selection X = some c) :
    propInput X = residualInput X c := by
  rw [propInput, colOrZero_of_eq_some h]

/-- A run does not differ from its own data. -/
theorem not_differ_refOf (X : Graph n) : ¬ Differ X (refOf X) := by
  rintro (h | ⟨c, hc, ⟨k, -, hk⟩ | ⟨i, -, hi⟩⟩)
  · exact h rfl
  · exact hk (by simp [refOf, colOrZero_of_eq_some hc])
  · exact hi (by simp [refOf, propInput_of_eq_some hc])

/-- Soundness of the rejection: the compared data are isomorphism invariants, so a run that
differs from the data of `G` is a run on a graph that is not isomorphic to `G`. -/
theorem not_iso_of_differ {G H : Graph n} (h : Differ H (refOf G)) : ¬ Nonempty (G ≃g H) := by
  rintro ⟨φ⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), σ • G = H := ⟨φ.toEquiv, φ.toEquiv_smul⟩
  clear φ
  subst hσ
  rcases h with h | ⟨c', hc', ⟨k, -, hk⟩ | ⟨i, -, hi⟩⟩
  · refine h ?_
    show (selection (σ • G)).isSome = (selection G).isSome
    rw [selection_iso (smulIso σ G), Option.isSome_map]
  · refine hk ?_
    show #(Sset (σ • G) c' k) = #(Sset G (colOrZero G) k)
    rw [← colOrZero_of_eq_some hc',
      Sset_iso (smulIso σ G) (fun v => colOrZero_smul σ G v) k, card_map]
  · refine hi ?_
    show (Residual.histogram (σ • G) (residualInput (σ • G) c')).count i =
      (Residual.histogram G (propInput G)).count i
    rw [← propInput_of_eq_some hc', histogram_propInput_smul]

/-- The cost of one residual component of order `k`: the local canonization and the work on its
`k × k` instance. -/
def compCost (Fl : ℕ → ℕ) (k : ℕ) : ℕ := Fl k + 50 * (k * k + 1)

/-- The cost bound of a run against the compared data `R`, with the constant `K`:
`K (n ℓ + m + b + 1)`, and when `R` records a successful selection `700 ∑_{k ≤ b} |S_{k-1}|`
and the cost `Fc` of every recorded component. -/
noncomputable def refCostK (K : ℕ) (Fc : ℕ → ℕ) (R : RefData) (n m : ℕ) : ℕ :=
  K * (n * ℓ n + m + b n + 1) +
    if R.flag then 700 * ∑ k ∈ range (b n + 1), R.size k + ∑ i ∈ range (n + 1), R.hist i * Fc i
    else 0

/-- The cost bound of the branch. -/
noncomputable def refCost (Fc : ℕ → ℕ) (R : RefData) (n m : ℕ) : ℕ := refCostK 16000 Fc R n m

/-- The cost of the local calls is read from the table of the histogram: every component has
at most `n` vertices. -/
theorem componentCost_eq_sum_count (Fc : ℕ → ℕ) (X : Graph n) (I : Residual.Input n) :
    Residual.componentCost Fc X I =
      ∑ i ∈ range (n + 1), (Residual.histogram X I).count i * Fc i := by
  rw [componentCost_eq_histogram, Finset.sum_multiset_map_count]
  simp only [smul_eq_mul]
  refine sum_subset (fun i hi => ?_) (fun i _ hi => ?_)
  · rw [Multiset.mem_toFinset, Residual.histogram, Multiset.mem_map] at hi
    obtain ⟨T, -, rfl⟩ := hi
    exact mem_range.2 (Nat.lt_succ_of_le ((card_le_univ T).trans_eq (Fintype.card_fin n)))
  · rw [Multiset.mem_toFinset] at hi
    rw [Multiset.count_eq_zero_of_notMem hi, zero_mul]

/-- The sizes of the active sets before the steps `0, …, b` add up to at most twice the active
sum. -/
theorem sum_card_Sset_le (X : Graph n) (c : Fin n → ℕ) :
    ∑ k ∈ range (b n + 1), #(Sset X c k) ≤ 2 * activeSum X c := by
  rw [sum_range_succ, activeSum]
  have hb := one_le_b n
  have h1 : #(Sset X c (b n)) ≤ #(Sset X c (b n - 1)) :=
    card_le_card (Sset_antitone X c (Nat.sub_le _ _))
  have h2 : #(Sset X c (b n - 1)) ≤ ∑ k ∈ range (b n), #(Sset X c k) :=
    single_le_sum (f := fun k => #(Sset X c k)) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega))
  omega

/-- The cost bound of a run against its own data, in the counted quantities of
`propagation lem::active`. -/
theorem refCost_refOf_le (Fc : ℕ → ℕ) (X : Graph n) (m : ℕ) :
    refCost Fc (refOf X) n m ≤ 16000 * (n * ℓ n + m + b n + 1) +
      (selection X).elim 0 fun c => 1400 * activeSum X c + componentCostOf Fc X c := by
  rw [refCost, refCostK]
  cases hsel : selection X with
  | none => simp [refOf, hsel]
  | some c =>
    have h1 := sum_card_Sset_le X c
    have h2 := componentCost_eq_sum_count Fc X (residualInput X c)
    simp only [refOf, hsel, Option.isSome_some, ↓reduceIte, colOrZero_of_eq_some hsel,
      propInput_of_eq_some hsel, Option.elim_some, componentCostOf]
    omega

/-- On success of the selection an admissible output of the residual completion is an
admissible output of the second procedure. -/
theorem secondOutput_of_isOutput {C : Relations.GraphCanonizer} {X : Graph n} {c : Fin n → ℕ}
    (hsel : selection X = some c) {π : Equiv.Perm (Fin n)}
    (h : Residual.IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y) X (residualInput X c) π) :
    SecondOutput C X π :=
  Or.inl ⟨by simp [hsel], by rwa [propInput_of_eq_some hsel]⟩

end GraphLinear.Dense
