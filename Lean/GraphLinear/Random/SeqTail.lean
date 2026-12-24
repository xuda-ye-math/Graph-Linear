import GraphLinear.Random.Weights

/-!
# Sequential bounds for a finite weight

Tools that replace independence under a weight known only through conditional bounds
(`propagation def::reservoir`): if each event `E k` has weight at most `β` inside the
intersection of the earlier events, the intersection of `m` events has weight at most `β^m`
(`wprob_iInter_le_pow`); if each event has conditional weight at least `q` given any pattern
of the earlier events, then at most `m q / 2` of them occur with weight at most
`exp (-m q / 8)` (`wprob_occurN_le_of_seq`: the number of events dominates a binomial
variable, without coupling).
-/

namespace GraphLinear

open Finset

namespace Random

section Sequential

variable {α : Type*} [Fintype α]

/-- **The sequential product bound**, abstract form: if each event `E k` has weight at most
`β` times the weight of the intersection of the earlier events, inside that intersection,
then the intersection of the first `m` events has weight at most `β^m` times the total. -/
theorem wprob_iInter_le_pow {w : α → ℝ} (m : ℕ) (E : ℕ → Set α) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ k < m, wprob w (E k ∩ ⋂ j ∈ Finset.range k, E j) ≤
      β * wprob w (⋂ j ∈ Finset.range k, E j)) :
    wprob w (⋂ j ∈ Finset.range m, E j) ≤ β ^ m * ∑ x, w x := by
  induction m with
  | zero => simp [wprob_univ]
  | succ m ih =>
    have h1 := h m (Nat.lt_succ_self m)
    have h2 := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    have e : (⋂ j ∈ Finset.range (m + 1), E j) = E m ∩ ⋂ j ∈ Finset.range m, E j := by
      rw [Finset.range_add_one, Finset.set_biInter_insert]
    rw [e, pow_succ]
    calc wprob w (E m ∩ ⋂ j ∈ Finset.range m, E j)
        ≤ β * wprob w (⋂ j ∈ Finset.range m, E j) := h1
      _ ≤ β * (β ^ m * ∑ x, w x) := mul_le_mul_of_nonneg_left h2 hβ
      _ = β ^ m * β * ∑ x, w x := by ring

open Classical in
/-- The number of the events `E 0, …, E (m - 1)` that occur at `x`. -/
noncomputable def occurN (E : ℕ → Set α) (m : ℕ) (x : α) : ℕ :=
  #((Finset.range m).filter fun k => x ∈ E k)

/-- The earlier events have the pattern `T`: for `j < k`, `E j` occurs iff `j ∈ T`. -/
def patternSet (E : ℕ → Set α) (k : ℕ) (T : Finset ℕ) : Set α :=
  {x | ∀ j < k, (x ∈ E j ↔ j ∈ T)}

omit [Fintype α] in
open Classical in
private theorem occurN_succ (E : ℕ → Set α) (m : ℕ) (x : α) :
    occurN E (m + 1) x = occurN E m x + if x ∈ E m then 1 else 0 := by
  unfold occurN
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

omit [Fintype α] in
open Classical in
private theorem mem_patternSet_iff (E : ℕ → Set α) (m : ℕ) {T : Finset ℕ}
    (hT : T ⊆ range m) (x : α) :
    x ∈ patternSet E m T ↔ T = (range m).filter (fun k => x ∈ E k) := by
  constructor
  · intro hx
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · intro hj
      have hjm := mem_range.1 (hT hj)
      exact ⟨hjm, (hx j hjm).2 hj⟩
    · rintro ⟨hjm, hjE⟩
      exact (hx j hjm).1 hjE
  · rintro rfl j hj
    simp [hj]

omit [Fintype α] in
open Classical in
private theorem half_pow_occurN_eq (E : ℕ → Set α) (m : ℕ) (x : α) :
    (1 / 2 : ℝ) ^ occurN E m x =
      ∑ T ∈ (range m).powerset, (1 / 2 : ℝ) ^ #T * (patternSet E m T).indicator 1 x := by
  rw [Finset.sum_eq_single ((range m).filter fun k => x ∈ E k)]
  · have hx : x ∈ patternSet E m ((range m).filter fun k => x ∈ E k) :=
      (mem_patternSet_iff E m (filter_subset _ _) x).2 rfl
    simp [hx, occurN]
  · intro T hT hne
    have hx : x ∉ patternSet E m T :=
      fun hx => hne ((mem_patternSet_iff E m (mem_powerset.1 hT) x).1 hx)
    simp [hx]
  · intro h
    exact absurd (mem_powerset.2 (filter_subset _ _)) h

private theorem sum_half_pow_mul (w : α → ℝ) (E : ℕ → Set α) (m : ℕ) (g : α → ℝ) :
    ∑ x, w x * ((1 / 2 : ℝ) ^ occurN E m x * g x) =
      ∑ T ∈ (range m).powerset,
        (1 / 2 : ℝ) ^ #T * ∑ x, w x * ((patternSet E m T).indicator 1 x * g x) := by
  calc ∑ x, w x * ((1 / 2 : ℝ) ^ occurN E m x * g x)
      = ∑ x, ∑ T ∈ (range m).powerset,
          (1 / 2 : ℝ) ^ #T * (w x * ((patternSet E m T).indicator 1 x * g x)) := by
        refine sum_congr rfl fun x _ => ?_
        rw [half_pow_occurN_eq E m x, sum_mul, mul_sum]
        exact sum_congr rfl fun T _ => by ring
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun T _ => (mul_sum _ _ _).symm

private theorem sum_half_pow_occurN_le {w : α → ℝ} (m : ℕ)
    (E : ℕ → Set α) {q : ℝ} (hq1 : q ≤ 1)
    (h : ∀ k < m, ∀ T : Finset ℕ,
      q * wprob w (patternSet E k T) ≤ wprob w (E k ∩ patternSet E k T)) :
    ∑ x, w x * (1 / 2 : ℝ) ^ occurN E m x ≤ (1 - q / 2) ^ m * ∑ x, w x := by
  induction m with
  | zero => simp [occurN]
  | succ m ih =>
    have ih' := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    set A := ∑ x, w x * (1 / 2 : ℝ) ^ occurN E m x with hA
    set B := ∑ x, w x * ((1 / 2 : ℝ) ^ occurN E m x * (E m).indicator 1 x) with hB
    have e1 : ∑ x, w x * (1 / 2 : ℝ) ^ occurN E (m + 1) x = A - B / 2 := by
      rw [hA, hB, sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      classical
      by_cases hx : x ∈ E m
      · simp only [occurN_succ, hx, ↓reduceIte, pow_succ, Set.indicator_of_mem, Pi.one_apply]
        ring
      · simp only [occurN_succ, hx, ↓reduceIte, add_zero, Set.indicator_of_notMem hx]
        ring
    have eA : A = ∑ T ∈ (range m).powerset, (1 / 2 : ℝ) ^ #T * wprob w (patternSet E m T) := by
      have := sum_half_pow_mul w E m (fun _ => 1)
      simp only [mul_one] at this
      rw [hA, this]
      rfl
    have eB : B = ∑ T ∈ (range m).powerset,
        (1 / 2 : ℝ) ^ #T * wprob w (E m ∩ patternSet E m T) := by
      rw [hB, sum_half_pow_mul w E m]
      refine sum_congr rfl fun T _ => ?_
      congr 1
      unfold wprob
      refine sum_congr rfl fun x _ => ?_
      by_cases h1 : x ∈ E m <;> by_cases h2 : x ∈ patternSet E m T <;> simp [h1, h2]
    have hqAB : q * A ≤ B := by
      rw [eA, eB, mul_sum]
      refine sum_le_sum fun T _ => ?_
      have := h m (Nat.lt_succ_self m) T
      calc q * ((1 / 2 : ℝ) ^ #T * wprob w (patternSet E m T))
          = (1 / 2 : ℝ) ^ #T * (q * wprob w (patternSet E m T)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    have hq2 : 0 ≤ 1 - q / 2 := by linarith
    rw [e1, pow_succ]
    calc A - B / 2 ≤ A - q * A / 2 := by linarith
      _ = (1 - q / 2) * A := by ring
      _ ≤ (1 - q / 2) * ((1 - q / 2) ^ m * ∑ x, w x) := mul_le_mul_of_nonneg_left ih' hq2
      _ = (1 - q / 2) ^ m * (1 - q / 2) * ∑ x, w x := by ring

set_option linter.unusedVariables false in
/-- The sequential lower tail, step (a) (the exponential moment): if every event `E k`,
`k < m`, has conditional weight at least `q` given any pattern of the earlier events, then
`∑ w(x) 2^(-N(x)) ≤ (1 - q/2)^m ∑ w`, where `N` is the number of the events that occur.
(Induction on `m`, peeling the last event.) The hypotheses `hw` and `0 ≤ q` are not needed;
they are kept for the common shape with `wprob_occurN_le_of_seq`. -/
theorem wexpect_exp_neg_occurN_le {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (m : ℕ) (E : ℕ → Set α)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : ∀ k < m, ∀ T : Finset ℕ,
      q * wprob w (patternSet E k T) ≤ wprob w (E k ∩ patternSet E k T)) :
    wexpect w (fun x => Real.exp (-(Real.log 2 * occurN E m x))) ≤
      (1 - q / 2) ^ m * ∑ x, w x := by
  have hexp : ∀ x, Real.exp (-(Real.log 2 * occurN E m x)) = (1 / 2 : ℝ) ^ occurN E m x :=
    fun x => by
      rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
  unfold wexpect
  simp_rw [hexp]
  exact sum_half_pow_occurN_le m E hq1 h

/-- **The sequential lower tail**, abstract form ("dominates a binomial variable under
conditional bounds", without coupling): if every event
`E k`, `k < m`, has conditional weight at least `q` given any pattern of the earlier events,
then at most `m q / 2` of the events occur with weight at most `exp (-m q / 8)` times the
total. (Markov's inequality for `2^(-N)`: the bound is `exp (-(1 - ln 2) m q / 2)` and
`(1 - ln 2) / 2 > 1/8`.) -/
theorem wprob_occurN_le_of_seq {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (m : ℕ) (E : ℕ → Set α)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : ∀ k < m, ∀ T : Finset ℕ,
      q * wprob w (patternSet E k T) ≤ wprob w (E k ∩ patternSet E k T)) :
    wprob w {x | (occurN E m x : ℝ) ≤ m * q / 2} ≤ Real.exp (-(m * q) / 8) * ∑ x, w x := by
  have hsum : 0 ≤ ∑ x, w x := Finset.sum_nonneg fun x _ => hw x
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 ≤ 3 / 4 := by
    have := Real.log_two_lt_d9
    linarith
  have hmq : 0 ≤ (m : ℝ) * q := mul_nonneg (Nat.cast_nonneg m) hq0
  have hsub : {x | (occurN E m x : ℝ) ≤ m * q / 2} ⊆
      {x | -(Real.log 2 * (m * q / 2)) ≤ -(Real.log 2 * occurN E m x)} := by
    intro x hx
    have hx' : (occurN E m x : ℝ) ≤ m * q / 2 := hx
    show -(Real.log 2 * (m * q / 2)) ≤ -(Real.log 2 * occurN E m x)
    exact neg_le_neg (mul_le_mul_of_nonneg_left hx' hl2.le)
  refine (wprob_mono hw hsub).trans ?_
  refine (wprob_le_exp_mul_wexpect_exp hw (fun x => -(Real.log 2 * occurN E m x))
    (-(Real.log 2 * (m * q / 2)))).trans ?_
  have hmgf := wexpect_exp_neg_occurN_le hw m E hq0 hq1 h
  have hpow : (1 - q / 2) ^ m ≤ Real.exp (-(m * q / 2)) := by
    have h1 : 1 - q / 2 ≤ Real.exp (-(q / 2)) := by
      have := Real.add_one_le_exp (-(q / 2))
      linarith
    have h2 : (0 : ℝ) ≤ 1 - q / 2 := by linarith
    calc (1 - q / 2) ^ m ≤ Real.exp (-(q / 2)) ^ m := pow_le_pow_left₀ h2 h1 m
      _ = Real.exp (-(m * q / 2)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  calc Real.exp (- -(Real.log 2 * (m * q / 2))) *
        wexpect w (fun x => Real.exp (-(Real.log 2 * occurN E m x)))
      ≤ Real.exp (- -(Real.log 2 * (m * q / 2))) * ((1 - q / 2) ^ m * ∑ x, w x) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ ≤ Real.exp (- -(Real.log 2 * (m * q / 2))) * (Real.exp (-(m * q / 2)) * ∑ x, w x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hsum) (Real.exp_pos _).le
    _ = Real.exp (- -(Real.log 2 * (m * q / 2)) + -(m * q / 2)) * ∑ x, w x := by
        rw [Real.exp_add]
        ring
    _ ≤ Real.exp (-(m * q) / 8) * ∑ x, w x := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hsum
        nlinarith

end Sequential

end Random

end GraphLinear
