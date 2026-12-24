import GraphLinear.Active.Weight
import GraphLinear.Disparity.Weights
import GraphLinear.Transfer.MarkedOn

/-!
# Linear work under the four samples (`components prop::marked`)

The deterministic part (steps M1 to M3): the cost of phase `i` is at most its starting weight
times `2^i + f(2 · 2^i)` (`phase_le_weight`); `(2t + f_A(4t)) · 2t ≤ 2 f_a(t)` for `t = 2^i` and
`a = 3^j A + 2` (`gain`); hence, if the weight left after every phase with parameter `t` is at
most `W / f_a(t)`, phase `i + 1` costs at most `W / 2^i` (`phase_succ_le`) and all phases
together at most `weight + |S₀| f_A(2) + 2 W` (`phaseCount_le_of_weight`). With the property of
`components lem::active` at the coefficient `3^j A + 2` this is the cost bound `CostBound`
(`costBound_of_activeBound`), and the probability statement on the marked graph follows with the
rate and the threshold of `lem::active` (`marked`, `marked_on`, `exists_marked`).
-/

namespace GraphLinear

open Finset

namespace Marked

open Blocks Scales Samples Phases Active

variable {n : ℕ}

/-- `components lem::order` with step M2: the cost of phase `i` is at most its starting weight
times `t + f(2t)`, `t = 2 ^ i`. -/
theorem phase_le_weight {fc : ℕ → ℕ} (hf : Monotone fc) (A : Mat n) (s₀ : State n) (i : ℕ) :
    phaseWork A s₀ i + phaseCalls fc A s₀ i ≤ weight A s₀ i * (2 ^ i + fc (2 * 2 ^ i)) := by
  have h1 := phaseWork_le_weight A s₀ i
  have h2 := phaseCalls_le_weight hf A s₀ i
  rw [Nat.mul_add]
  rw [Nat.mul_comm] at h1
  exact Nat.add_le_add h1 h2

/-- Step M3, the polynomial factor: `2 t ≤ f_1(t)` at `t = 2 ^ i`, because
`b (2 ^ i) ≥ i + 1`. -/
theorem two_pow_succ_le_f {j : ℕ} (hj : 1 ≤ j) (i : ℕ) : 2 ^ (i + 1) ≤ f 1 j (2 ^ i) := by
  have h1 : i < b (2 ^ i) := lt_b_of_two_pow_le le_rfl
  have h2 : b (2 ^ i) ≤ b (2 ^ i) ^ j := by
    calc b (2 ^ i) = b (2 ^ i) ^ 1 := (pow_one _).symm
      _ ≤ b (2 ^ i) ^ j := Nat.pow_le_pow_right (one_le_b _) hj
  unfold f
  refine Nat.pow_le_pow_right two_pos ?_
  rw [one_mul]
  exact h1.trans_le h2

/-- **Step M3, the gain of a phase** (the series of `prop::marked`): with `t = 2 ^ i`,
`(2 t + f_A(4 t)) · 2 t ≤ 2 f_a(t)` for the coefficient `a = 3^j A + 2`. So the weight
`W / f_a(t)` left after the phase with parameter `t` makes the next phase, whose parameter is
`2 t`, cost at most `W / t`: the terms `(2t + f(4t)) / f_a(t)` of the series of the outline are
at most `1 / t`. -/
theorem gain (A : ℕ) {j : ℕ} (hj : 1 ≤ j) (i : ℕ) :
    (2 ^ (i + 1) + f A j (2 * 2 ^ (i + 1))) * 2 ^ (i + 1) ≤
      2 * f (3 ^ j * A + 2) j (2 ^ i) := by
  have h1 := two_pow_succ_le_f hj i
  have h2 : f A j (2 * 2 ^ (i + 1)) ≤ f (3 ^ j * A) j (2 ^ i) := by
    have e : 2 * 2 ^ (i + 1) = 4 * 2 ^ i := by ring
    rw [e]
    exact Disparity.Weights.f_four_mul_le A j _
  have h3 : f 1 j (2 ^ i) ≤ f (3 ^ j * A + 1) j (2 ^ i) :=
    f_mono_A j _ (Nat.le_add_left 1 _)
  have h4 : f (3 ^ j * A) j (2 ^ i) ≤ f (3 ^ j * A + 1) j (2 ^ i) :=
    f_mono_A j _ (Nat.le_succ _)
  calc (2 ^ (i + 1) + f A j (2 * 2 ^ (i + 1))) * 2 ^ (i + 1)
      ≤ (2 * f (3 ^ j * A + 1) j (2 ^ i)) * f 1 j (2 ^ i) :=
        Nat.mul_le_mul (by omega) h1
    _ = 2 * f (3 ^ j * A + 2) j (2 ^ i) := by rw [Nat.mul_assoc, f_mul_f]

/-- Steps M2 and M3 for one phase, in naturals: if the weight left after the phase with
parameter `t = 2 ^ i` is at most `W / f_a(t)`, `a = 3^j A + 2`, then the cost of phase `i + 1`
times `2 ^ i` is at most `W`. -/
theorem phase_succ_mul_le (A' : ℕ) {j : ℕ} (hj : 1 ≤ j) (A : Mat n) (s₀ : State n) {W : ℕ}
    (i : ℕ) (hw : weight A s₀ (i + 1) * f (3 ^ j * A' + 2) j (2 ^ i) ≤ W) :
    (phaseWork A s₀ (i + 1) + phaseCalls (f A' j) A s₀ (i + 1)) * 2 ^ i ≤ W := by
  have h1 := phase_le_weight (f_mono A' j) A s₀ (i + 1)
  have h2 := gain A' hj i
  have h3 : (phaseWork A s₀ (i + 1) + phaseCalls (f A' j) A s₀ (i + 1)) * 2 ^ (i + 1) ≤
      2 * W := by
    calc (phaseWork A s₀ (i + 1) + phaseCalls (f A' j) A s₀ (i + 1)) * 2 ^ (i + 1)
        ≤ weight A s₀ (i + 1) * (2 ^ (i + 1) + f A' j (2 * 2 ^ (i + 1))) *
            2 ^ (i + 1) := Nat.mul_le_mul_right _ h1
      _ = weight A s₀ (i + 1) *
            ((2 ^ (i + 1) + f A' j (2 * 2 ^ (i + 1))) * 2 ^ (i + 1)) := Nat.mul_assoc _ _ _
      _ ≤ weight A s₀ (i + 1) * (2 * f (3 ^ j * A' + 2) j (2 ^ i)) :=
          Nat.mul_le_mul_left _ h2
      _ = 2 * (weight A s₀ (i + 1) * f (3 ^ j * A' + 2) j (2 ^ i)) := by ring
      _ ≤ 2 * W := Nat.mul_le_mul_left _ hw
  rw [pow_succ, ← Nat.mul_assoc] at h3
  omega

/-- Steps M2 and M3 for one phase: under the hypothesis of `phase_succ_mul_le`, phase `i + 1`
costs at most `W / 2 ^ i`. -/
theorem phase_succ_le (A' : ℕ) {j : ℕ} (hj : 1 ≤ j) (A : Mat n) (s₀ : State n) {W : ℕ}
    (i : ℕ) (hw : weight A s₀ (i + 1) * f (3 ^ j * A' + 2) j (2 ^ i) ≤ W) :
    ((phaseWork A s₀ (i + 1) + phaseCalls (f A' j) A s₀ (i + 1) : ℕ) : ℝ) ≤
      (W : ℝ) * (1 / 2) ^ i := by
  have h := phase_succ_mul_le A' hj A s₀ i hw
  have h' : ((phaseWork A s₀ (i + 1) + phaseCalls (f A' j) A s₀ (i + 1) : ℕ) : ℝ) *
      (2 : ℝ) ^ i ≤ (W : ℝ) := by
    exact_mod_cast h
  have hp : (0 : ℝ) < 2 ^ i := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hp]
  exact h'

/-- **`prop::marked`, the sum over the phases** (steps M1 to M3), for any matrix and first
state: if the weight left after every phase with parameter `t = 2 ^ i` is at most
`W / f_a(t)`, `a = 3^j A + 2`, then the counted cost of the phases with the general calls
bounded by `f_A` is at most the first weight, plus `f_A(2)` for every vertex (the general calls
of the first phase), plus `2 W` (the geometric series `∑ W / 2^i`). -/
theorem phaseCount_le_of_weight (A' : ℕ) {j : ℕ} (hj : 1 ≤ j) (A : Mat n) (s₀ : State n)
    {W : ℕ} (hw : ∀ i : ℕ, weight A s₀ (i + 1) * f (3 ^ j * A' + 2) j (2 ^ i) ≤ W) :
    phaseCount (f A' j) A s₀ ≤ weight A s₀ 0 + #s₀.act * f A' j 2 + 2 * W := by
  obtain ⟨k, hk⟩ : ∃ k, b n = k + 1 := ⟨b n - 1, by have := one_le_b n; omega⟩
  -- the first phase
  have h0 : phaseWork A s₀ 0 + phaseCalls (f A' j) A s₀ 0 ≤
      weight A s₀ 0 + #s₀.act * f A' j 2 := by
    have h1 : phaseWork A s₀ 0 ≤ weight A s₀ 0 := by
      have := phaseWork_le_weight A s₀ 0
      rwa [pow_zero, one_mul] at this
    have h2 : phaseCalls (f A' j) A s₀ 0 ≤ #s₀.act * f A' j 2 := by
      have := phaseCalls_le (f_mono A' j) A s₀ 0
      rw [pow_zero, mul_one] at this
      exact this.trans (Nat.mul_le_mul_right _ (card_le_card (removedAt_subset A s₀ 0)))
    exact Nat.add_le_add h1 h2
  -- the later phases
  have hs : ∑ i ∈ range k,
      (phaseWork A s₀ (i + 1) + phaseCalls (f A' j) A s₀ (i + 1)) ≤ 2 * W := by
    have h1 : ((∑ i ∈ range k,
        (phaseWork A s₀ (i + 1) + phaseCalls (f A' j) A s₀ (i + 1)) : ℕ) : ℝ) ≤
        ∑ i ∈ range k, (W : ℝ) * (1 / 2 : ℝ) ^ i := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun i _ => phase_succ_le A' hj A s₀ i (hw i)
    have h2 : ∑ i ∈ range k, (W : ℝ) * (1 / 2 : ℝ) ^ i ≤ 2 * W := by
      rw [← mul_sum]
      have h3 := sum_geometric_two_le k
      have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast h1.trans h2
  unfold phaseCount
  rw [hk, sum_range_succ']
  omega

/-- **The property of `prop::marked`** given to the transfer: the counted cost of the phases
on the graph `J` with the vertex set `V` and the initial colours `c₀`, with the general calls
bounded by `f_A`, is at most `K (n + |E(J)|)`. -/
def CostBound (A j K : ℕ) (n : ℕ) (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) : Prop :=
  phaseCount (f A j) (startMat J V c₀) (start J V c₀) ≤ K * (n + Input.edgeCount J)

/-- A larger constant is a weaker property. -/
theorem CostBound.mono {A j K K' : ℕ} {n : ℕ} {J : Graph n} {V : Finset (Fin n)}
    {c₀ : Fin n → ℕ} (h : CostBound A j K n J V c₀) (hK : K ≤ K') :
    CostBound A j K' n J V c₀ :=
  le_trans h (Nat.mul_le_mul_right _ hK)

/-- **`prop::marked`, the deterministic statement** (steps M1 to M3): if for every phase the
weight left after the phase with parameter `t = 2 ^ i` is at most `K (n + |E(J)|) / f_a(t)`
with `a = 3^j A + 2` (the property of `lem::active`), then the counted cost of the phases is at
most `(4 + f_A(2) + 2 K) (n + |E(J)|)`: at most `n + 4 |E(J)|` for the work and `n f_A(2)` for
the general calls of the first phase, and `2 K (n + |E(J)|)` for all later phases. -/
theorem costBound_of_activeBound (A : ℕ) {j : ℕ} (hj : 1 ≤ j) {K : ℕ} {J : Graph n}
    {V : Finset (Fin n)} {c₀ : Fin n → ℕ} (h : ActiveBound (3 ^ j * A + 2) j K n J V c₀) :
    CostBound A j (4 + f A j 2 + 2 * K) n J V c₀ := by
  unfold CostBound
  have h1 := phaseCount_le_of_weight A hj (startMat J V c₀) (start J V c₀) h
  have h2 : weight (startMat J V c₀) (start J V c₀) 0 ≤ n + 4 * Input.edgeCount J :=
    weightAt_zero_le J V c₀
  have h3 : #(start J V c₀).act ≤ n := by simpa using card_le_univ (start J V c₀).act
  have h4 : #(start J V c₀).act * f A j 2 ≤ n * f A j 2 := Nat.mul_le_mul_right _ h3
  have e : (4 + f A j 2 + 2 * K) * (n + Input.edgeCount J) =
      (n + 4 * Input.edgeCount J) + n * f A j 2 + 2 * (K * (n + Input.edgeCount J)) +
        (3 * n + f A j 2 * Input.edgeCount J) := by ring
  rw [e]
  omega

/-! ## The probability on the marked graph -/

open Transfer

/-- **`components prop::marked`** with a side condition, in the shape of the hypothesis of
`anchors prop::transfer` with a side condition (`Transfer.TransferOn`). -/
theorem marked_on (A : ℕ) {j : ℕ} (hj : 1 ≤ j)
    {R : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop} {K : ℕ} {c : ℝ} {N₀ : ℕ}
    (h : MarkedOn R j (ActiveBound (3 ^ j * A + 2) j K) c N₀) :
    MarkedOn R j (CostBound A j (4 + f A j 2 + 2 * K)) c N₀ :=
  h.mono fun _ _ _ _ _ hq => costBound_of_activeBound A hj hq

/-- **`components prop::marked`** in the shape `Transfer.MarkedBound` (the hypothesis of
`anchors prop::transfer`): from `lem::active` at the coefficient `3^j A + 2`, the property
`CostBound A j (4 + f_A(2) + 2 K)` holds on the marked graph except with probability
`exp (-c L)`, with the rate and the threshold of `lem::active`. -/
theorem marked (A : ℕ) {j : ℕ} (hj : 1 ≤ j) {K : ℕ} {c : ℝ} {N₀ : ℕ}
    (h : Transfer.MarkedBound j (ActiveBound (3 ^ j * A + 2) j K) c N₀) :
    Transfer.MarkedBound j (CostBound A j (4 + f A j 2 + 2 * K)) c N₀ :=
  h.mono fun _ _ _ _ hq => costBound_of_activeBound A hj hq

/-- **`components prop::marked`** in the quantifier order of the outline: for every `A` (the
constant of the exact routine) and `j ≥ 1` there are a rate `c > 0`, a constant `K` and a
threshold `N₁`, depending on `(A, j)` only, such that for all `n ≥ N₁` and every graph `J` on
`[n]` with every vertex set, except with probability `exp (-c L)` over the marks, the counted
cost of the phases is at most `K (n + |E(J)|)` simultaneously for all colourings respecting the
marks. The input is `lem::active` for the single coefficient `3^j A + 2`. -/
theorem exists_marked (A : ℕ) {j : ℕ} (hj : 1 ≤ j)
    (hact : ∃ c : ℝ, 0 < c ∧ ∃ K N₀ : ℕ,
      Transfer.MarkedBound j (ActiveBound (3 ^ j * A + 2) j K) c N₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ K N₁ : ℕ, ∀ n, N₁ ≤ n → ∀ (J : Graph n) (V : Finset (Fin n)),
      markProb {M : Marks n | ∃ c₀, Respects V M c₀ ∧
        K * (n + Input.edgeCount J) <
          phaseCount (f A j) (startMat J V c₀) (start J V c₀)} ≤
        Real.exp (-c * (L j n : ℝ)) := by
  obtain ⟨c, hc, K, N₀, h⟩ := hact
  refine ⟨c, hc, 4 + f A j 2 + 2 * K, N₀, fun n hn J V => ?_⟩
  refine le_trans (markProb_mono ?_) (marked A hj h n hn J V)
  rintro M ⟨c₀, h1, h2⟩
  exact ⟨c₀, h1, not_le.2 h2⟩

end Marked

end GraphLinear
