import GraphLinear.Input.Format
import GraphLinear.Refine.RefineBy
import GraphLinear.Scales

/-!
# The selection loop

refinement def::select. The selection phase starts from two full rounds at the scale
`min(n, ℓ⁶)`. At a scale `z < n` it tests that at most `δ n` vertices lie in cells larger than
`n / z`, accumulates whole eligible cells (size at most `n / z`, degrees at most `4m / n`) in
increasing order of colour until their union `A` has at least `n / ℓ` vertices, refines by `A`
and squares the scale, capped at `n`. It succeeds when the size test passes at the scale `n`.
Thresholds are integer comparisons: `|C| ≤ n / z` is `z |C| ≤ n`, `deg v ≤ 4m / n` is
`n deg v ≤ 4m`, `|A| ≥ n / ℓ` is `n ≤ ℓ |A|`, and the size test `t ≤ δ n` with `δ = 10⁻¹⁰` is
`10¹⁰ t ≤ n`. On success at most `δ n` vertices lie in nonsingleton cells, on every input.
-/

namespace GraphLinear.Refine

open Finset Scales

variable {n : ℕ}

/-! ### The size test, eligible cells and the selection loop -/

/-- The number of vertices in cells of size greater than `n / z`. -/
def bigCellMass (c : Fin n → ℕ) (z : ℕ) : ℕ := #(univ.filter (fun v => n < z * #(cellAt c v)))

/-- The size test at scale `z`: at most `δ n = n / 10¹⁰` vertices lie in cells of size greater
than `n / z`. -/
def SizeTest (c : Fin n → ℕ) (z : ℕ) : Prop := 10 ^ 10 * bigCellMass c z ≤ n

instance (c : Fin n → ℕ) (z : ℕ) : Decidable (SizeTest c z) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The cell of colour `k` may be selected at scale `z`: its size is at most `n / z` and the
degrees of its vertices are at most `4m / n`, where `m` is the number of edges. Once `c` refines
the degree partition the degree is common to the cell. -/
def Eligible (G : Graph n) (c : Fin n → ℕ) (z k : ℕ) : Prop :=
  z * #(cell c k) ≤ n ∧ ∀ v ∈ cell c k, n * deg G v ≤ 4 * Input.edgeCount G

/-- Accumulate whole cells in the given order and stop as soon as the union `A` satisfies
`n ≤ ℓ' * |A|`; `none` when the list is exhausted first. -/
def accumulate (n ℓ' : ℕ) : List (Finset (Fin n)) → Finset (Fin n) → Option (Finset (Fin n))
  | [], _ => none
  | C :: Cs, acc =>
    if n ≤ ℓ' * #(acc ∪ C) then some (acc ∪ C) else accumulate n ℓ' Cs (acc ∪ C)

open Classical in
/-- def::select, step 1: take the eligible cells in increasing order of colour and stop as soon
as their union has at least `n / ℓ` vertices. -/
noncomputable def selectCells (G : Graph n) (c : Fin n → ℕ) (z : ℕ) :
    Option (Finset (Fin n)) :=
  accumulate n (ℓ n) (((colours c).filter (fun k => decide (Eligible G c z k))).map (cell c)) ∅

/-- The selection loop from the colouring `c` at scale `z`. The first component is the outcome
(`none` on failure), the second lists the restricted rounds performed, each as (scale,
colouring before the round, selected set). The branch `z ≤ 1` is never reached from the start
scale; it makes the loop terminate. -/
noncomputable def selectFrom (G : Graph n) (c : Fin n → ℕ) (z : ℕ) :
    Option (Fin n → ℕ) × List (ℕ × (Fin n → ℕ) × Finset (Fin n)) :=
  if ¬ SizeTest c z then (none, [])
  else if _h : n ≤ z then (some c, [])
  else if _h' : z ≤ 1 then (none, [])
  else
    match selectCells G c z with
    | none => (none, [])
    | some A =>
      let r := selectFrom G (refineBy G c A) (min n (z ^ 2))
      (r.1, (z, c, A) :: r.2)
termination_by n - z
decreasing_by
  have h2 : z * 2 ≤ z ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left z (by omega)
  omega

/-- The start scale `min(n, ℓ⁶)`. -/
def startScale (n : ℕ) : ℕ := min n (ℓ n ^ 6)

/-- The whole selection phase on `G`: two full rounds, then the loop from the start scale. -/
noncomputable def selectRun (G : Graph n) :
    Option (Fin n → ℕ) × List (ℕ × (Fin n → ℕ) × Finset (Fin n)) :=
  selectFrom G (rounds G 2) (startScale n)

/-- The outcome of the selection phase: the final colouring, or `none` on failure. -/
noncomputable def selection (G : Graph n) : Option (Fin n → ℕ) := (selectRun G).1

/-- The restricted rounds of the selection phase: (scale, colouring, selected set). -/
noncomputable def selectionSteps (G : Graph n) : List (ℕ × (Fin n → ℕ) × Finset (Fin n)) :=
  (selectRun G).2

/-- The record of the selection phase: the success flag and the sizes of the cells of the final
colouring in increasing order of colour (empty on failure). -/
noncomputable def selectionRecord (G : Graph n) : Bool × List ℕ :=
  match selection G with
  | none => (false, [])
  | some c => (true, cellSizeList c)

/-! ### Unfolding the loop -/

section Unfold

variable {G : Graph n} {c : Fin n → ℕ} {z : ℕ}

theorem selectFrom_of_not_sizeTest (hT : ¬ SizeTest c z) : selectFrom G c z = (none, []) := by
  conv_lhs => rw [selectFrom]
  rw [ite_eq_left hT]

theorem selectFrom_of_le (hT : SizeTest c z) (hz : n ≤ z) : selectFrom G c z = (some c, []) := by
  conv_lhs => rw [selectFrom]
  rw [ite_eq_right (not_not.2 hT), dite_eq_left hz]

theorem selectFrom_of_le_one (hT : SizeTest c z) (hz : ¬ n ≤ z) (hz1 : z ≤ 1) :
    selectFrom G c z = (none, []) := by
  conv_lhs => rw [selectFrom]
  rw [ite_eq_right (not_not.2 hT), dite_eq_right hz, dite_eq_left hz1]

theorem selectFrom_of_selectCells_none (hT : SizeTest c z) (hz : ¬ n ≤ z) (hz1 : ¬ z ≤ 1)
    (hA : selectCells G c z = none) : selectFrom G c z = (none, []) := by
  conv_lhs => rw [selectFrom]
  rw [ite_eq_right (not_not.2 hT), dite_eq_right hz, dite_eq_right hz1, hA]

theorem selectFrom_of_selectCells_some (hT : SizeTest c z) (hz : ¬ n ≤ z) (hz1 : ¬ z ≤ 1)
    {A : Finset (Fin n)} (hA : selectCells G c z = some A) :
    selectFrom G c z = ((selectFrom G (refineBy G c A) (min n (z ^ 2))).1,
      (z, c, A) :: (selectFrom G (refineBy G c A) (min n (z ^ 2))).2) := by
  conv_lhs => rw [selectFrom]
  rw [ite_eq_right (not_not.2 hT), dite_eq_right hz, dite_eq_right hz1, hA]

end Unfold

/-! ### The size test -/

/-- The size test read as an integer division, which keeps the compared numbers below `n`. -/
theorem sizeTest_iff_le_div (c : Fin n → ℕ) (z : ℕ) :
    SizeTest c z ↔ bigCellMass c z ≤ n / 10 ^ 10 := by
  rw [SizeTest, Nat.le_div_iff_mul_le (by norm_num), mul_comm]

/-- The vertices in big cells, counted cell by cell: the sum of the sizes of the cells larger
than `n / z`. -/
theorem bigCellMass_eq_sum (c : Fin n → ℕ) (z : ℕ) :
    bigCellMass c z = ∑ k ∈ (univ.image c).filter (fun k => n < z * #(cell c k)), #(cell c k) := by
  rw [bigCellMass, card_eq_sum_card_image c]
  have himage : (univ.filter (fun v => n < z * #(cellAt c v))).image c =
      (univ.image c).filter (fun k => n < z * #(cell c k)) := by
    ext k
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, rfl⟩, hv⟩
    · rintro ⟨⟨v, rfl⟩, hv⟩
      exact ⟨v, hv, rfl⟩
  rw [himage]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨-, hbig⟩ := mem_filter.1 hk
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_cell]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  show n < z * #(cell c (c v))
  rw [h]
  exact hbig

/-- The number of vertices in big cells grows with the scale. -/
theorem bigCellMass_mono (c : Fin n → ℕ) {z z' : ℕ} (h : z ≤ z') :
    bigCellMass c z ≤ bigCellMass c z' :=
  card_le_card fun v hv => by
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact lt_of_lt_of_le hv (Nat.mul_le_mul_right _ h)

/-- The vertices in big cells are those outside a set `A`, plus at most `|A|`. -/
theorem bigCellMass_le_add (c : Fin n → ℕ) (z : ℕ) (A : Finset (Fin n)) :
    bigCellMass c z ≤ #(univ.filter (fun v => v ∉ A ∧ n < z * #(cellAt c v))) + #A := by
  refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
  rw [mem_union]
  by_cases hvA : v ∈ A
  · exact Or.inr hvA
  · exact Or.inl (mem_filter.2 ⟨mem_univ _, hvA, (mem_filter.1 hv).2⟩)

/-- A failed size test leaves more than `δ n` vertices in big cells. -/
theorem lt_bigCellMass_of_not_sizeTest {c : Fin n → ℕ} {z : ℕ} (hT : ¬ SizeTest c z) :
    δ * n < bigCellMass c z := by
  have h : n < 10 ^ 10 * bigCellMass c z := not_le.1 hT
  have h' : (n : ℝ) < 10 ^ 10 * bigCellMass c z := by exact_mod_cast h
  rw [show δ = 1 / 10 ^ 10 from rfl, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
  linarith

/-- At the scale `n` the vertices in big cells are the nonsingletons. -/
theorem bigCellMass_self (c : Fin n → ℕ) : bigCellMass c n = #(nonsingletons c) := by
  rw [bigCellMass, nonsingletons]
  congr 1
  exact filter_congr fun v _ => lt_mul_iff_one_lt_right v.pos

/-- def::select: at `z = n` the size test counts exactly the vertices in nonsingleton cells. -/
theorem sizeTest_self_iff (c : Fin n → ℕ) :
    SizeTest c n ↔ 10 ^ 10 * #(nonsingletons c) ≤ n := by
  rw [SizeTest, bigCellMass_self]

/-! ### Outcome of the loop -/

/-- On success the outcome passes the size test at the scale `n` and refines the colouring the
loop started from. -/
theorem selectFrom_fst_eq_some (G : Graph n) (c : Fin n → ℕ) (z : ℕ) {d : Fin n → ℕ}
    (h : (selectFrom G c z).1 = some d) : SizeTest d n ∧ Refines d c := by
  by_cases hT : SizeTest c z
  · by_cases hnz : n ≤ z
    · rw [selectFrom_of_le hT hnz, Option.some.injEq] at h
      subst h
      refine ⟨?_, Refines.refl _⟩
      exact le_trans (Nat.mul_le_mul_left _ (bigCellMass_mono _ hnz)) hT
    · by_cases hz1 : z ≤ 1
      · rw [selectFrom_of_le_one hT hnz hz1] at h
        exact absurd h (by simp)
      · cases hA : selectCells G c z with
        | none =>
          rw [selectFrom_of_selectCells_none hT hnz hz1 hA] at h
          exact absurd h (by simp)
        | some A =>
          rw [selectFrom_of_selectCells_some hT hnz hz1 hA] at h
          have ih := selectFrom_fst_eq_some G (refineBy G c A) (min n (z ^ 2)) h
          exact ⟨ih.1, ih.2.trans (refineBy_refines G c A)⟩
  · rw [selectFrom_of_not_sizeTest hT] at h
    exact absurd h (by simp)
termination_by n - z
decreasing_by
  have h2 : z * 2 ≤ z ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left z (by omega)
  omega

/-- def::select / thm::selection: on success at most `δ n` vertices lie in nonsingleton cells.
This holds on every input. -/
theorem selection_nonsingletons {G : Graph n} {c : Fin n → ℕ} (h : selection G = some c) :
    10 ^ 10 * #(nonsingletons c) ≤ n :=
  (sizeTest_self_iff c).1 (selectFrom_fst_eq_some G _ _ h).1

/-- The same in real form: `|nonsingletons| ≤ δ n`. -/
theorem selection_nonsingletons_real {G : Graph n} {c : Fin n → ℕ}
    (h : selection G = some c) : (#(nonsingletons c) : ℝ) ≤ δ * n := by
  have h1 := selection_nonsingletons h
  have h2 : (10 : ℝ) ^ 10 * #(nonsingletons c) ≤ n := by exact_mod_cast h1
  have h3 : (0 : ℝ) < 10 ^ 10 := by positivity
  rw [show δ = 1 / 10 ^ 10 from rfl, one_div, inv_mul_eq_div, le_div_iff₀ h3]
  linarith

/-- The final colouring refines the colouring after two rounds. -/
theorem selection_refines {G : Graph n} {c : Fin n → ℕ} (h : selection G = some c) :
    Refines c (rounds G 2) :=
  (selectFrom_fst_eq_some G _ _ h).2

/-- For `n ≤ 1` the phase succeeds at once with the two-round colouring (def::select: the case
`n ≤ 1` is handled directly). -/
theorem selection_of_le_one (G : Graph n) (hn : n ≤ 1) : selection G = some (rounds G 2) := by
  have h64 : 1 ≤ ℓ n ^ 6 := Nat.one_le_pow _ _ (by have := two_le_ℓ n; omega)
  have hs : startScale n = n := min_eq_left (hn.trans h64)
  have hT : SizeTest (rounds G 2) n := by
    rw [sizeTest_self_iff]
    have h0 : nonsingletons (rounds G 2) = ∅ := by
      refine filter_false_of_mem fun v _ h2 => ?_
      have h3 : #(cellAt (rounds G 2) v) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
      omega
    rw [h0, card_empty]
    omega
  rw [selection, selectRun, hs, selectFrom_of_le hT le_rfl]

end GraphLinear.Refine
