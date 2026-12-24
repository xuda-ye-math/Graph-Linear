import GraphLinear.Phases.Count
import GraphLinear.Blocks.AdjMat

/-!
# The weight of the active set of a phase

`components lem::active` bounds the weight `∑_{x ∈ S_i} (1 + d_A(x))` of the active set `S_i`
of phase `i`, with the degrees in the fixed matrix `A` on the whole first active set (`weight`,
`weightAt`). The weight bounds the counted cost of a phase (`components prop::marked`):
`phaseWork ≤ t · weight` and `phaseCalls ≤ weight · f(2t)` (`phaseWork_le_weight`,
`phaseCalls_le_weight`); before the first phase it is at most `n + 4 |E(J)|`
(`weightAt_zero_le`). `ActiveBound a j K` is the property that `lem::active` gives for every
colouring that respects the marks.
-/

namespace GraphLinear

open Finset

namespace Active

open Blocks Components Scales Phases

variable {n : ℕ}

/-- **The weight of the active set of phase `i`** (the quantity that `components lem::active`
bounds): `∑_{x ∈ S_i} (1 + d_A(x))`, where `S_i = Phases.actAt A s₀ i` is the active set before
phase `i` (the set remaining after the parameter `t = 2 ^ (i - 1)` when `i ≥ 1`) and the degrees
are those of the fixed matrix `A` on the whole first active set `s₀.act` ("degrees are measured
in the fixed `A` on all of `J`"). -/
noncomputable def weight (A : Mat n) (s₀ : State n) (i : ℕ) : ℕ :=
  ∑ x ∈ actAt A s₀ i, (1 + mdegOn A s₀.act x)

/-- The weight of the active set of phase `i` of the phases of the coloured graph `(J, V, c₀)`:
`A = Phases.startMat J V c₀ = Thin(J, P)` and the first state is `(V, P⁺⁺)`. -/
noncomputable def weightAt (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) (i : ℕ) : ℕ :=
  weight (startMat J V c₀) (start J V c₀) i

/-- **The property of `components lem::active`** for the coefficient `a` and the constant `K`,
in the shape of the hypothesis of `anchors prop::transfer` (a property of a graph on `[n]` with
an active set and a colouring): for every phase `i` the weight of the set that remains after the
parameter `t = 2 ^ i` is at most `K w / f_a(t)`, `w = n + |E(J)|`. -/
def ActiveBound (a j K : ℕ) (n : ℕ) (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) : Prop :=
  ∀ i, weightAt J V c₀ (i + 1) * f a j (2 ^ i) ≤ K * (n + Input.edgeCount J)

/-- The weight of a phase counts its active vertices. -/
theorem card_actAt_le_weight (A : Mat n) (s₀ : State n) (i : ℕ) :
    #(actAt A s₀ i) ≤ weight A s₀ i := by
  unfold weight
  rw [card_eq_sum_ones]
  exact sum_le_sum fun x _ => Nat.le_add_right 1 _

/-- The weight of a phase bounds `u + h`: the active order plus the number of ones of `A` inside
the active set (a row inside the active set is part of the row inside the first active set). -/
theorem card_add_onesOn_le_weight (A : Mat n) (s₀ : State n) (i : ℕ) :
    #(actAt A s₀ i) + onesOn A (actAt A s₀ i) ≤ weight A s₀ i := by
  unfold weight onesOn
  rw [sum_add_distrib, ← card_eq_sum_ones]
  exact Nat.add_le_add_left
    (sum_le_sum fun x _ => card_le_card (rowOn_mono A (actAt_subset A s₀ i) x)) _

/-- **How the weight bounds the work of a phase** (`components prop::marked`: "at `t ≥ 2`, the
starting `u + h` is bounded by the weight left at `t / 2`"): `phaseWork ≤ t · weight`. -/
theorem phaseWork_le_weight (A : Mat n) (s₀ : State n) (i : ℕ) :
    phaseWork A s₀ i ≤ 2 ^ i * weight A s₀ i :=
  Nat.mul_le_mul_left _ (card_add_onesOn_le_weight A s₀ i)

/-- **How the weight bounds the general calls of a phase** (`components prop::marked`: "the
general calls together cost at most `u f(2t)`"): `phaseCalls ≤ weight · fc (2 t)`. -/
theorem phaseCalls_le_weight {fc : ℕ → ℕ} (hf : Monotone fc) (A : Mat n) (s₀ : State n)
    (i : ℕ) : phaseCalls fc A s₀ i ≤ weight A s₀ i * fc (2 * 2 ^ i) :=
  (phaseCalls_le hf A s₀ i).trans (Nat.mul_le_mul_right _
    ((card_le_card (removedAt_subset A s₀ i)).trans (card_actAt_le_weight A s₀ i)))

/-- The weights decrease along the phases. -/
theorem weight_succ_le (A : Mat n) (s₀ : State n) (i : ℕ) :
    weight A s₀ (i + 1) ≤ weight A s₀ i :=
  sum_le_sum_of_subset (actAt_succ_subset A s₀ i)

/-- The weight of the first phase (`components prop::marked`: "the first phase has linear
weight"): `u + h ≤ n + 4 |E(J)|`, since `Thin` at most doubles the ones (refinement
lem::thin). -/
theorem weightAt_zero_le (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) :
    weightAt J V c₀ 0 ≤ n + 4 * Input.edgeCount J := by
  have h1 : weightAt J V c₀ 0 = #V + onesOn (startMat J V c₀) V := by
    unfold weightAt weight onesOn
    rw [sum_add_distrib, ← card_eq_sum_ones]
    rfl
  have h2 : onesOn (startMat J V c₀) V ≤ 2 * onesOn (adjMat J) V := onesOn_thin_le _ _ _
  have h3 : onesOn (adjMat J) V ≤ onesOn (adjMat J) univ := by
    rw [onesOn_eq_between, onesOn_eq_between, between_eq_sum_row, between_eq_sum_row]
    exact (sum_le_sum fun x _ => card_le_card (rowOn_mono _ (subset_univ V) x)).trans
      (sum_le_sum_of_subset (subset_univ V))
  have h4 := onesOn_adjMat_univ J
  have h5 : #V ≤ n := by simpa using card_le_univ V
  omega

/-- The property for the phases in the terms of `weight` (unfolding). -/
theorem activeBound_iff {a j K : ℕ} {J : Graph n} {V : Finset (Fin n)} {c₀ : Fin n → ℕ} :
    ActiveBound a j K n J V c₀ ↔ ∀ i, weight (startMat J V c₀) (start J V c₀) (i + 1) *
      f a j (2 ^ i) ≤ K * (n + Input.edgeCount J) :=
  Iff.rfl

/-- The property is weaker for a larger constant. -/
theorem ActiveBound.mono_const {a j K K' : ℕ} {J : Graph n} {V : Finset (Fin n)}
    {c₀ : Fin n → ℕ} (h : ActiveBound a j K n J V c₀) (hK : K ≤ K') :
    ActiveBound a j K' n J V c₀ :=
  fun i => (h i).trans (Nat.mul_le_mul_right _ hK)

/-- The property is weaker for a smaller coefficient. -/
theorem ActiveBound.mono_coeff {a a' j K : ℕ} {J : Graph n} {V : Finset (Fin n)}
    {c₀ : Fin n → ℕ} (h : ActiveBound a j K n J V c₀) (ha : a' ≤ a) :
    ActiveBound a' j K n J V c₀ :=
  fun i => (Nat.mul_le_mul_left _ (f_mono_A j (2 ^ i) ha)).trans (h i)

end Active

end GraphLinear
