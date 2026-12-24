import GraphLinear.Trials.FibreRules

/-!
# Patched outcomes and the split by a choice in relative form

`patch s x y` is the outcome `y` on the trials of `s` and `x` on the other trials; the
conditional expectation given the trials outside `s` is the expectation of the patched function
(`condExpect_eq_expect_patch`). `prob_le_of_choice_rel` splits an event by the value of a choice
whose events may depend on the free trials of the choice: a relative bound on the conditional
probabilities of every good value bounds the whole event.
-/

namespace GraphLinear

open Finset

namespace Trials

open Random

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The outcome `y` on the trials of `s` and `x` on the other trials. -/
def patch (s : Finset ι) (x y : ι → Bool) : ι → Bool := fun i => if i ∈ s then y i else x i

omit [Fintype ι] in
theorem patch_of_mem {s : Finset ι} (x y : ι → Bool) {i : ι} (hi : i ∈ s) :
    patch s x y i = y i := by simp [patch, hi]

omit [Fintype ι] in
theorem patch_of_not_mem {s : Finset ι} (x y : ι → Bool) {i : ι} (hi : i ∉ s) :
    patch s x y i = x i := by simp [patch, hi]

/-- The conditional expectation given the trials outside `s` is the expectation of the
function patched with the given outside: once the other trials are fixed, only the trials of
`s` are random. -/
theorem condExpect_eq_expect_patch (θ : ι → ℝ) (s : Finset ι) (g : (ι → Bool) → ℝ)
    (x : ι → Bool) : condExpect θ s g x = expect θ (fun y => g (patch s x y)) := by
  have h1 : condExpect θ s g x = condExpect θ s (fun y => g (patch s x y)) x := by
    refine condExpect_congr θ s x fun y hy => ?_
    congr 1
    funext i
    by_cases hi : i ∈ s
    · rw [patch_of_mem x y hi]
    · rw [patch_of_not_mem x y hi, hy i hi]
  rw [h1]
  refine condExpect_eq_expect θ s (fun y y' hyy' => ?_) x
  congr 1
  funext i
  by_cases hi : i ∈ s
  · rw [patch_of_mem x y hi, patch_of_mem x y' hi]
    exact hyy' i (mem_coe.2 hi)
  · rw [patch_of_not_mem x y hi, patch_of_not_mem x y' hi]

/-- An event splits into its parts inside and outside a second event. -/
theorem prob_inter_add_diff (θ : ι → ℝ) (A B : Set (ι → Bool)) :
    prob θ (A ∩ B) + prob θ (A \ B) = prob θ A := by
  unfold Trials.prob wprob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_add]
  congr 1
  by_cases h1 : y ∈ A <;> by_cases h2 : y ∈ B <;> simp [h1, h2]

/-- Monotonicity of the conditional expectation, on the fibre of the outside. -/
theorem condExpect_mono_fibre {θ : ι → ℝ} (hθ : IsRates θ) (s : Finset ι)
    {g g' : (ι → Bool) → ℝ} (x : ι → Bool)
    (h : ∀ y, (∀ i, i ∉ s → y i = x i) → g y ≤ g' y) :
    condExpect θ s g x ≤ condExpect θ s g' x := by
  unfold condExpect
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with hy
  · refine mul_le_mul_of_nonneg_left (h y hy) (Finset.prod_nonneg fun i _ => ?_)
    split_ifs
    · exact (hθ i).1
    · linarith [(hθ i).2]
  · exact le_rfl

/-- **The split by the value of a choice, relative form.** The exposed data determine a choice
`c`, and the choice determines the free positions `free c`; the event `{choice = c}` may depend
on the free positions (for instance through degree parities). If for every good `c` and every
outside the conditional probability of `E ∩ {choice = c}` over the free positions is at most `ε`
times that of `{choice = c}`, then `Pr(E) ≤ ε + Pr(E, choice not good)`. -/
theorem prob_le_of_choice_rel {γ : Type*} [DecidableEq γ] {θ : ι → ℝ} (hθ : IsRates θ)
    (choice : (ι → Bool) → γ) (free : γ → Finset ι) (Good : Set γ)
    (E : Set (ι → Bool)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ c ∈ Good, ∀ x,
      condExpect θ (free c) ((E ∩ {y | choice y = c}).indicator 1) x ≤
        ε * condExpect θ (free c) (({y | choice y = c} : Set (ι → Bool)).indicator 1) x) :
    prob θ E ≤ ε + prob θ (E ∩ {x | choice x ∉ Good}) := by
  have hw := weight_nonneg hθ
  have hsub : E ⊆ (E ∩ {x | choice x ∈ Good}) ∪ (E ∩ {x | choice x ∉ Good}) := by
    intro x hx
    by_cases hc : choice x ∈ Good
    · exact Or.inl ⟨hx, hc⟩
    · exact Or.inr ⟨hx, hc⟩
  refine (prob_mono hθ hsub).trans ((prob_union_le hθ _ _).trans (add_le_add ?_ le_rfl))
  have hterm : ∀ c, wprob (weight θ) ((E ∩ {x | choice x ∈ Good}) ∩ {x | choice x = c}) ≤
      ε * wprob (weight θ) {x | choice x = c} + 0 := by
    intro c
    rw [add_zero]
    by_cases hc : c ∈ Good
    · have h1 : prob θ (E ∩ {x | choice x = c}) ≤ ε * prob θ {x | choice x = c} := by
        have e1 : prob θ (E ∩ {x | choice x = c}) =
            expect θ (condExpect θ (free c) ((E ∩ {y | choice y = c}).indicator 1)) := by
          rw [expect_condExpect]
          rfl
        have e2 : prob θ {x | choice x = c} = expect θ (condExpect θ (free c)
            (({y | choice y = c} : Set (ι → Bool)).indicator 1)) := by
          rw [expect_condExpect]
          rfl
        rw [e1, e2]
        refine (wexpect_mono hw (h c hc)).trans (le_of_eq ?_)
        unfold Trials.expect wexpect
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      refine (wprob_mono hw ?_).trans h1
      exact fun x hx => ⟨hx.1.1, hx.2⟩
    · have hempty : (E ∩ {x | choice x ∈ Good}) ∩ {x | choice x = c} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => hc ?_
        have h2 : choice x = c := hx.2
        rw [← h2]
        exact hx.1.2
      rw [hempty, wprob_empty]
      exact mul_nonneg hε (wprob_nonneg hw _)
  have h2 := wprob_le_of_choice (weight θ) choice (E ∩ {x | choice x ∈ Good})
    (fun _ => (0 : ℝ)) hterm
  rw [Trials.sum_weight, mul_one, Finset.sum_const_zero, add_zero] at h2
  exact h2

end Trials

end GraphLinear
