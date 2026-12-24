import GraphLinear.Phases.Count
import GraphLinear.Input.Facts

/-!
# The worst case of the counted cost

components lem::order: "there are `O(1 + log n)` phases with `O(n)` maximum parameter, and at
most `n` component calls"; components thm::independent: "the deterministic worst-case time is
`exp(O(b^j))`". On every graph the counted cost of the second procedure is at most
`f (a + 4) j n` for `j ≥ 1` (`indepCount_le_f`): at most `b n ≤ n + 2` phases, each with work at
most `n (n + n²)`, at most `n` general calls of cost at most `f a j n`, `m ≤ n²`, and
`n + n² + (n + 2) n (n + n²) + (n + 1) ≤ (n + 2)⁴`.
-/

namespace GraphLinear.Phases

open Finset Blocks Components Scales
open scoped Classical

variable {n : ℕ}

/-! ### The worst case (components lem::order: "there are `O(1 + log n)` phases with `O(n)`
maximum parameter, and at most `n` component calls"; thm::independent (c)) -/

/-- lem::order, worst case: a phase with an active vertex has parameter at most `n`. -/
theorem two_pow_le_of_nonempty (A : Mat n) (s₀ : State n) {i : ℕ}
    (h : (actAt A s₀ i).Nonempty) : 2 ^ i ≤ n := by
  have hcard : ∀ k, #(actAt A s₀ k) ≤ n := fun k => (card_le_univ _).trans (by simp)
  cases i with
  | zero =>
    have h1 := card_pos.2 h
    have h2 := hcard 0
    rw [pow_zero]
    omega
  | succ k =>
    have h1 := lt_card_actAt A s₀ k h
    have h2 := hcard k
    rw [pow_succ]
    omega

/-- lem::order, worst case: the work of a phase is at most `n (n + n²)`. -/
theorem phaseWork_le (A : Mat n) (s₀ : State n) (i : ℕ) :
    phaseWork A s₀ i ≤ n * (n + n * n) := by
  by_cases h : (actAt A s₀ i).Nonempty
  · have h1 := two_pow_le_of_nonempty A s₀ h
    have h2 : #(actAt A s₀ i) ≤ n := (card_le_univ _).trans (by simp)
    have h3 := onesOn_le_sq A (actAt A s₀ i)
    have h4 : #(actAt A s₀ i) * #(actAt A s₀ i) ≤ n * n := Nat.mul_le_mul h2 h2
    unfold phaseWork
    exact Nat.mul_le_mul h1 (by omega)
  · rw [not_nonempty_iff_eq_empty] at h
    rw [phaseWork_of_empty h]
    exact Nat.zero_le _

/-- lem::order, worst case: the general calls of all phases cost at most `n fc(n)` (the
removed sets are disjoint, so there are at most `n` components). -/
theorem sum_phaseCalls_le {fc : ℕ → ℕ} (hf : Monotone fc) (A : Mat n) (s₀ : State n) :
    ∑ i ∈ range (b n), phaseCalls fc A s₀ i ≤ n * fc n := by
  calc ∑ i ∈ range (b n), phaseCalls fc A s₀ i
      ≤ ∑ i ∈ range (b n), #(removedAt A s₀ i) * fc n :=
        sum_le_sum fun i _ => Pieces.calls_le_card hf _ _
    _ = #(s₀.act \ actAt A s₀ (b n)) * fc n := by rw [← sum_mul, card_sdiff_actAt]
    _ ≤ n * fc n := Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp))

/-- lem::order, the worst case of the phases. -/
theorem phaseCount_le {fc : ℕ → ℕ} (hf : Monotone fc) (A : Mat n) (s₀ : State n) :
    phaseCount fc A s₀ ≤ b n * (n * (n + n * n)) + n * fc n := by
  unfold phaseCount
  rw [sum_add_distrib]
  have h1 : ∑ i ∈ range (b n), phaseWork A s₀ i ≤ b n * (n * (n + n * n)) := by
    calc ∑ i ∈ range (b n), phaseWork A s₀ i ≤ ∑ _i ∈ range (b n), n * (n + n * n) :=
          sum_le_sum fun i _ => phaseWork_le A s₀ i
      _ = b n * (n * (n + n * n)) := by rw [sum_const, card_range, smul_eq_mul]
  have h2 := sum_phaseCalls_le hf A s₀
  omega

/-- The number of phases is at most `n + 2`. -/
theorem b_le_add_two (n : ℕ) : b n ≤ n + 2 := by
  have h := two_pow_b_sub_one_lt n
  have h' : b n - 1 < 2 ^ (b n - 1) := Nat.lt_two_pow_self
  have := one_le_b n
  omega

/-- The arithmetic of the worst case: `n + m + X ≤ (n + 2)⁴ F` for `m ≤ n²`, `F ≥ 1` and
`X ≤ (n + 2) n (n + n²) + (n + 1) F`. -/
theorem worst_arith {n m F X : ℕ} (hm : m ≤ n * n) (hF : 1 ≤ F)
    (hX : X ≤ (n + 2) * (n * (n + n * n)) + (n + 1) * F) : n + m + X ≤ (n + 2) ^ 4 * F := by
  have key : n + n * n + (n + 2) * (n * (n + n * n)) + (n + 1) ≤ (n + 2) ^ 4 := by
    have h : (n + 2) ^ 4 = (n + n * n + (n + 2) * (n * (n + n * n)) + (n + 1)) +
        (5 * n ^ 3 + 21 * n ^ 2 + 30 * n + 15) := by ring
    rw [h]
    exact Nat.le_add_right _ _
  have h1 : (n + n * n + (n + 2) * (n * (n + n * n))) * 1 ≤
      (n + n * n + (n + 2) * (n * (n + n * n))) * F := Nat.mul_le_mul_left _ hF
  have h2 : (n + n * n + (n + 2) * (n * (n + n * n)) + (n + 1)) * F ≤ (n + 2) ^ 4 * F :=
    Nat.mul_le_mul_right _ key
  have h3 : (n + n * n + (n + 2) * (n * (n + n * n)) + (n + 1)) * F =
      (n + n * n + (n + 2) * (n * (n + n * n))) * F + (n + 1) * F := by ring
  omega

/-- The worst case of the part after the naming. -/
theorem restCount_le (a j : ℕ) (N : NamingRule) (G : Graph n) :
    restCount a j N G ≤ (n + 2) * (n * (n + n * n)) + (n + 1) * f a j n := by
  rcases hI : N.sides G with _ | I
  · rw [restCount_of_fails a j N hI]
    have h : 1 * f a j n ≤ (n + 1) * f a j n := Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [restCount_of_sides a j N hI]
    have h2 := phaseCount_le (f_mono a j) (matOf G I) (stateOf G I)
    have h3 : b n * (n * (n + n * n)) ≤ (n + 2) * (n * (n + n * n)) :=
      Nat.mul_le_mul_right _ (b_le_add_two n)
    have h4 : n * f a j n ≤ (n + 1) * f a j n := Nat.mul_le_mul_right _ (by omega)
    omega

/-- **components thm::independent, the worst case**: on every graph the counted cost of the
second procedure is at most `f (a + 4) j n = 2 ^ ((a + 4) b ^ j)` (`n + m + (n + 2) n (n + n²) +
(n + 1) f ≤ (n + 2)⁴ f`). -/
theorem indepCount_le_f (a : ℕ) {j : ℕ} (hj : 1 ≤ j) (N : NamingRule) (G : Graph n) :
    indepCount a j N G ≤ f (a + 4) j n :=
  (worst_arith (Input.edgeCount_le_sq G) (one_le_f a j n) (restCount_le a j N G)).trans
    (add_two_pow_mul_f_le a 4 n hj)

end GraphLinear.Phases
