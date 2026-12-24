import GraphLinear.Trials.Cond

/-!
# Exposure for an arbitrary weight

The device of `Trials/Cond.lean` for a weight `w` on the outcomes that need not be a product:
`fibreSum s g x` is the sum of `g` over the outcomes that agree with `x` outside `s`, and the
conditional weight of an event `E` given the trials outside `s` is the ratio of
`fibreSum s (w · 1_E) x` and `fibreSum s w x`. A bound on this ratio for every configuration of
the other trials bounds the weight of `E` inside every event that does not depend on the trials
of `s` (`wprob_inter_le_of_fibre`, `wprob_inter_ge_of_fibre`); for the product weight the ratio
is the conditional expectation (`fibreSum_weight_mul`, `prob_inter_le_of_condExpect`).
-/

namespace GraphLinear

open Finset

namespace Trials

open Random Cond

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The sum of `g` over the outcomes that agree with `x` outside `s`: for a weight `w`, the
conditional weight of an event `E` given the trials outside `s` is the ratio of
`fibreSum s (w · 1_E) x` and `fibreSum s w x`. -/
noncomputable def fibreSum (s : Finset ι) (g : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ y : ι → Bool, if (∀ i, i ∉ s → y i = x i) then g y else 0

/-- The fibre sum is a sum over the trials of `s`. -/
theorem fibreSum_eq (s : Finset ι) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    fibreSum s g x = ∑ z : {i // i ∈ s} → Bool, g ((split s).symm (z, fun i => x i)) := by
  unfold fibreSum
  exact sum_fibre s x g

/-- Fubini for the fibres: summing the fibre sums over an event that does not depend on the
trials of `s` counts every outcome of the event `2^|s|` times. -/
theorem sum_indicator_mul_fibreSum (s : Finset ι) {A : Set (ι → Bool)}
    (hA : DetBy (↑s)ᶜ (· ∈ A)) (g : (ι → Bool) → ℝ) :
    ∑ x, A.indicator 1 x * fibreSum s g x = 2 ^ #s * ∑ y, A.indicator 1 y * g y := by
  rw [sum_split s (fun x => A.indicator 1 x * fibreSum s g x),
    sum_split s (fun y => A.indicator 1 y * g y)]
  have hA' : ∀ (z z' : {i // i ∈ s} → Bool) (u : {i // i ∉ s} → Bool),
      A.indicator (1 : (ι → Bool) → ℝ) ((split s).symm (z', u)) =
        A.indicator 1 ((split s).symm (z, u)) := by
    intro z z' u
    have hm : ((split s).symm (z', u) ∈ A) = ((split s).symm (z, u) ∈ A) :=
      hA _ _ fun i hi => by
        rw [split_symm_not_mem s z' u ⟨i, hi⟩, split_symm_not_mem s z u ⟨i, hi⟩]
    by_cases h : (split s).symm (z, u) ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hm ▸ h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hm ▸ h'))]
  have e1 : ∀ (z' : {i // i ∈ s} → Bool) (u : {i // i ∉ s} → Bool),
      A.indicator 1 ((split s).symm (z', u)) * fibreSum s g ((split s).symm (z', u)) =
        ∑ z : {i // i ∈ s} → Bool,
          A.indicator 1 ((split s).symm (z, u)) * g ((split s).symm (z, u)) := by
    intro z' u
    rw [fibreSum_eq, split_symm_snd, mul_sum]
    exact sum_congr rfl fun z _ => by rw [hA' z z' u]
  rw [sum_congr rfl fun z' _ => sum_congr rfl fun u _ => e1 z' u, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul, sum_comm]
  push_cast
  rfl

/-- For the product weight the fibre sums are the conditional expectations, up to the weight of
the trials outside `s`. -/
theorem fibreSum_weight_mul (θ : ι → ℝ) (s : Finset ι) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    fibreSum s (fun y => weight θ y * g y) x =
      (∏ i ∈ sᶜ, if x i then θ i else 1 - θ i) * condExpect θ s g x := by
  have hc : (∏ i ∈ sᶜ, if x i then θ i else 1 - θ i) =
      weight (fun i : {i // i ∉ s} => θ i) (fun i => x i) := by
    unfold weight
    exact prod_subtype sᶜ (fun i => mem_compl) fun i => if x i then θ i else 1 - θ i
  rw [fibreSum_eq, condExpect_eq, mul_sum, hc]
  refine sum_congr rfl fun z _ => ?_
  rw [weight_split]
  ring

/-- The fibre of one trial. -/
theorem fibreSum_singleton (i : ι) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    fibreSum {i} g x = g (Function.update x i false) + g (Function.update x i true) := by
  unfold fibreSum
  exact sum_fibre_singleton i x g

/-- **Exposure for an arbitrary weight, upper bound**: if for every configuration of the
trials outside `s` the conditional weight of `E` is at most `β`, then the part of `E` inside
an event `A` that does not depend on the trials of `s` has weight at most `β w(A)`. -/
theorem wprob_inter_le_of_fibre {w : (ι → Bool) → ℝ} (s : Finset ι) {A E : Set (ι → Bool)}
    (hA : DetBy (↑s)ᶜ (· ∈ A)) {β : ℝ}
    (h : ∀ x ∈ A, fibreSum s (fun y => w y * E.indicator 1 y) x ≤ β * fibreSum s w x) :
    wprob w (E ∩ A) ≤ β * wprob w A := by
  have h2 : (0 : ℝ) < 2 ^ #s := by positivity
  have e1 : (2 : ℝ) ^ #s * wprob w (E ∩ A) =
      ∑ x, A.indicator 1 x * fibreSum s (fun y => w y * E.indicator 1 y) x := by
    rw [sum_indicator_mul_fibreSum s hA]
    congr 1
    unfold wprob
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : y ∈ E <;> by_cases h3 : y ∈ A <;> simp [h1, h3]
  have e2 : (2 : ℝ) ^ #s * wprob w A = ∑ x, A.indicator 1 x * fibreSum s w x := by
    rw [sum_indicator_mul_fibreSum s hA]
    congr 1
    unfold wprob
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  have e3 : ∑ x, A.indicator 1 x * fibreSum s (fun y => w y * E.indicator 1 y) x ≤
      ∑ x, A.indicator 1 x * (β * fibreSum s w x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ A
    · have e : A.indicator (1 : (ι → Bool) → ℝ) x = 1 := by simp [hx]
      rw [e, one_mul, one_mul]
      exact h x hx
    · have e : A.indicator (1 : (ι → Bool) → ℝ) x = 0 := by simp [hx]
      rw [e, zero_mul, zero_mul]
  have e4 : ∑ x, A.indicator 1 x * (β * fibreSum s w x) = β * (2 ^ #s * wprob w A) := by
    rw [e2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h5 : (2 : ℝ) ^ #s * wprob w (E ∩ A) ≤ 2 ^ #s * (β * wprob w A) := by
    rw [e1]
    exact e3.trans (e4.trans_le (le_of_eq (by ring)))
  exact le_of_mul_le_mul_left h5 h2

/-- **Exposure for an arbitrary weight, lower bound**: if for every configuration of the
trials outside `s` the conditional weight of `E` is at least `q`, then the part of `E` inside
an event `A` that does not depend on the trials of `s` has weight at least `q w(A)`. -/
theorem wprob_inter_ge_of_fibre {w : (ι → Bool) → ℝ} (s : Finset ι) {A E : Set (ι → Bool)}
    (hA : DetBy (↑s)ᶜ (· ∈ A)) {q : ℝ}
    (h : ∀ x ∈ A, q * fibreSum s w x ≤ fibreSum s (fun y => w y * E.indicator 1 y) x) :
    q * wprob w A ≤ wprob w (E ∩ A) := by
  have h2 : (0 : ℝ) < 2 ^ #s := by positivity
  have e1 : (2 : ℝ) ^ #s * wprob w (E ∩ A) =
      ∑ x, A.indicator 1 x * fibreSum s (fun y => w y * E.indicator 1 y) x := by
    rw [sum_indicator_mul_fibreSum s hA]
    congr 1
    unfold wprob
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : y ∈ E <;> by_cases h3 : y ∈ A <;> simp [h1, h3]
  have e2 : (2 : ℝ) ^ #s * wprob w A = ∑ x, A.indicator 1 x * fibreSum s w x := by
    rw [sum_indicator_mul_fibreSum s hA]
    congr 1
    unfold wprob
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  have e3 : ∑ x, A.indicator 1 x * (q * fibreSum s w x) ≤
      ∑ x, A.indicator 1 x * fibreSum s (fun y => w y * E.indicator 1 y) x := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ A
    · have e : A.indicator (1 : (ι → Bool) → ℝ) x = 1 := by simp [hx]
      rw [e, one_mul, one_mul]
      exact h x hx
    · have e : A.indicator (1 : (ι → Bool) → ℝ) x = 0 := by simp [hx]
      rw [e, zero_mul, zero_mul]
  have e4 : ∑ x, A.indicator 1 x * (q * fibreSum s w x) = q * (2 ^ #s * wprob w A) := by
    rw [e2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h5 : (2 : ℝ) ^ #s * (q * wprob w A) ≤ 2 ^ #s * wprob w (E ∩ A) := by
    rw [e1]
    exact (le_of_eq (by rw [e4]; ring)).trans e3
  exact le_of_mul_le_mul_left h5 h2

/-- **Exposure with a fixed set of free positions**: if, for every configuration of the
trials outside `s`, the conditional probability of `E` is at most `ε`, then the part of `E`
inside an event `A` that does not depend on the trials of `s` has probability at most
`ε Pr(A)`. -/
theorem prob_inter_le_of_condExpect {θ : ι → ℝ} (hθ : IsRates θ) (s : Finset ι)
    {A E : Set (ι → Bool)} (hA : DetBy (↑s)ᶜ (· ∈ A)) {ε : ℝ}
    (h : ∀ x ∈ A, condExpect θ s (E.indicator 1) x ≤ ε) :
    prob θ (E ∩ A) ≤ ε * prob θ A := by
  refine wprob_inter_le_of_fibre s hA fun x hx => ?_
  have hP : 0 ≤ ∏ i ∈ sᶜ, (if x i then θ i else 1 - θ i) :=
    Finset.prod_nonneg fun i _ => by
      split_ifs
      · exact (hθ i).1
      · linarith [(hθ i).2]
  have e1 := fibreSum_weight_mul θ s (E.indicator 1) x
  have e2 := fibreSum_weight_mul θ s (fun _ => (1 : ℝ)) x
  simp only [mul_one, condExpect_const] at e2
  rw [e1, e2, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h x hx) hP

end Trials

end GraphLinear
