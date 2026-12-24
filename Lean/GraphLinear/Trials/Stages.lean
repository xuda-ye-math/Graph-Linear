import GraphLinear.Trials.Fibre
import GraphLinear.Trials.Product

/-!
# Exposure in stages, monotonicity in the rates, erasure

Devices for independent trials with individual rates:

* two stages (`prob_le_stage`) and the split by the value of a choice whose set of free
  positions depends on the choice (`prob_le_of_choice_free`): the events `{choice = c}` are
  disjoint, each is bounded with its own fixed set of free positions, and nothing is lost;
* monotonicity in the rates for decreasing events (`prob_le_of_decreasing`, by thinning);
* erasure (`prob_erase_le`): setting the trials of `Z` to failure costs at most the factor
  `(∏_{i ∈ Z} (1 - θ_i))⁻¹` (`anchors prop::transfer`, steps X6 and X8).
-/

namespace GraphLinear

open Finset

namespace Trials

open Random Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Two stages**: if outside a bad event `B` the conditional probability of `E` given the
trials outside `s` is at most `ε₂`, then `Pr(E) ≤ Pr(B) + ε₂`. -/
theorem prob_le_stage {θ : ι → ℝ} (hθ : IsRates θ) (s : Finset ι) (E B : Set (ι → Bool))
    {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂) (hB : prob θ B ≤ ε₁)
    (h : ∀ x, x ∉ B → condExpect θ s (E.indicator 1) x ≤ ε₂) : prob θ E ≤ ε₁ + ε₂ := by
  have h1 : prob θ E = expect θ (condExpect θ s (E.indicator 1)) := by
    rw [expect_condExpect]
    rfl
  rw [h1]
  have key : ∀ x, condExpect θ s (E.indicator 1) x ≤ B.indicator 1 x + ε₂ := by
    intro x
    by_cases hx : x ∈ B
    · have e1 : B.indicator (1 : (ι → Bool) → ℝ) x = 1 := by simp [hx]
      have e2 : condExpect θ s (E.indicator 1) x ≤ 1 := by
        have h3 := condExpect_mono hθ s (fun y => indicator_one_le_one E y) x
        rwa [condExpect_const] at h3
      linarith
    · have e1 : B.indicator (1 : (ι → Bool) → ℝ) x = 0 := by simp [hx]
      linarith [h x hx]
  refine (wexpect_mono (weight_nonneg hθ) key).trans ?_
  unfold wexpect
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_weight, one_mul]
  exact add_le_add hB le_rfl

/-- **The split by the value of a choice with free positions** (`anchors lem::success` step
S5, `prop::transfer` step X4). The exposed data determine
a choice `c` (a side, the sets `B₀`, `R`, a tree) and the choice determines the set `free c`
of the positions that stay free. If for every good value `c` the event `{choice = c}` does not
depend on the free positions of `c`, and on that event the conditional probability of `E`
given all the other positions is at most `ε`, then `Pr(E) ≤ ε + Pr(choice not good)`. -/
theorem prob_le_of_choice_free {γ : Type*} [DecidableEq γ] {θ : ι → ℝ} (hθ : IsRates θ)
    (choice : (ι → Bool) → γ) (free : γ → Finset ι) (Good : Set γ)
    (hfree : ∀ c ∈ Good, DetBy (↑(free c))ᶜ (fun x => choice x = c))
    (E : Set (ι → Bool)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ c ∈ Good, ∀ x, choice x = c → condExpect θ (free c) (E.indicator 1) x ≤ ε) :
    prob θ E ≤ ε + prob θ {x | choice x ∉ Good} := by
  have hw := weight_nonneg hθ
  have hsub : E ⊆ (E ∩ {x | choice x ∈ Good}) ∪ {x | choice x ∉ Good} := by
    intro x hx
    by_cases hc : choice x ∈ Good
    · exact Or.inl ⟨hx, hc⟩
    · exact Or.inr hc
  refine (prob_mono hθ hsub).trans ((prob_union_le hθ _ _).trans (add_le_add ?_ le_rfl))
  have hterm : ∀ c, wprob (weight θ) ((E ∩ {x | choice x ∈ Good}) ∩ {x | choice x = c}) ≤
      ε * wprob (weight θ) {x | choice x = c} + 0 := by
    intro c
    rw [add_zero]
    by_cases hc : c ∈ Good
    · have hA : DetBy (↑(free c))ᶜ (· ∈ {x : ι → Bool | choice x = c}) := hfree c hc
      have h1 : prob θ (E ∩ {x | choice x = c}) ≤ ε * prob θ {x | choice x = c} :=
        prob_inter_le_of_condExpect hθ (free c) hA (fun x hx => h c hc x hx)
      refine (wprob_mono hw ?_).trans h1
      exact fun x hx => ⟨hx.1.1, hx.2⟩
    · have hempty : (E ∩ {x | choice x ∈ Good}) ∩ {x | choice x = c} = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨-, h1⟩, h2⟩
        exact hc (by rw [← h2]; exact h1)
      rw [hempty, wprob_empty]
      exact mul_nonneg hε (wprob_nonneg hw _)
  have h2 := wprob_le_of_choice (weight θ) choice (E ∩ {x | choice x ∈ Good})
    (fun _ => (0 : ℝ)) hterm
  rw [sum_weight, mul_one, Finset.sum_const_zero, add_zero] at h2
  exact h2

/-- A set of outcomes is decreasing: it is closed under turning successes into failures. -/
def Decreasing (S : Set (ι → Bool)) : Prop :=
  ∀ x y : ι → Bool, (∀ i, x i = true → y i = true) → y ∈ S → x ∈ S

/-- **Monotonicity in the rates** (`anchors prop::transfer`, step X6): a decreasing event
is at least as likely under smaller rates. Proved by thinning (`prob_and`): trials with the
rates `θ ≤ θ'` are trials with the rates `θ'` thinned independently. -/
theorem prob_le_of_decreasing {θ θ' : ι → ℝ} (hθ : IsRates θ) (hθ' : IsRates θ')
    (hle : ∀ i, θ i ≤ θ' i) {S : Set (ι → Bool)} (hS : Decreasing S) :
    prob θ' S ≤ prob θ S := by
  obtain ⟨c, hc, hprod⟩ : ∃ c : ι → ℝ, IsRates c ∧ ∀ i, θ i = θ' i * c i := by
    refine ⟨fun i => if θ' i = 0 then 0 else θ i / θ' i, fun i => ?_, fun i => ?_⟩
    · show 0 ≤ (if θ' i = 0 then 0 else θ i / θ' i) ∧ (if θ' i = 0 then 0 else θ i / θ' i) ≤ 1
      split_ifs with h0
      · exact ⟨le_rfl, zero_le_one⟩
      · have hpos : 0 < θ' i := lt_of_le_of_ne (hθ' i).1 (Ne.symm h0)
        exact ⟨div_nonneg (hθ i).1 hpos.le, (div_le_one hpos).2 (hle i)⟩
    · show θ i = θ' i * (if θ' i = 0 then 0 else θ i / θ' i)
      split_ifs with h0
      · have h1 := hle i
        rw [h0] at h1
        rw [mul_zero]
        exact le_antisymm h1 (hθ i).1
      · field_simp
  have hθeq : θ = fun i => θ' i * c i := funext hprod
  rw [hθeq, prob_and θ' c S]
  show ∑ m, weight θ' m * S.indicator 1 m ≤ _
  refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hθ' m)
  by_cases hm : m ∈ S
  · have huniv : {φ : ι → Bool | (fun i => m i && φ i) ∈ S} = Set.univ := by
      refine Set.eq_univ_of_forall fun φ => hS _ m (fun i hi => ?_) hm
      simp only [Bool.and_eq_true] at hi
      exact hi.1
    have e1 : S.indicator (1 : (ι → Bool) → ℝ) m = 1 := by simp [hm]
    rw [huniv, prob_univ, e1]
  · have e1 : S.indicator (1 : (ι → Bool) → ℝ) m = 0 := by simp [hm]
    rw [e1]
    exact prob_nonneg hc _

/-- The outcome with the trials of `Z` set to failure. -/
def erase (Z : Finset ι) (x : ι → Bool) : ι → Bool := fun i => x i && decide (i ∉ Z)

private theorem indicator_preimage_one {α β : Type*} (f : α → β) (E : Set β) (y : α) :
    ({x | f x ∈ E} : Set α).indicator (1 : α → ℝ) y = E.indicator 1 (f y) := by
  by_cases h : f y ∈ E
  · rw [Set.indicator_of_mem (show y ∈ {x | f x ∈ E} from h), Set.indicator_of_mem h]
    rfl
  · rw [Set.indicator_of_notMem (show y ∉ {x | f x ∈ E} from h), Set.indicator_of_notMem h]

/-- **Erasure** (`anchors prop::transfer`, step X8): the outcome erased on `Z` has the law of
the outcome conditioned on the failure of every trial of `Z`; hence an event of the erased
outcome has at most `(∏_{i ∈ Z} (1 - θ_i))⁻¹` times the probability of the event. -/
theorem prob_erase_le {θ : ι → ℝ} (hθ : IsRates θ) (Z : Finset ι) (hZ : ∀ i ∈ Z, θ i < 1)
    (E : Set (ι → Bool)) :
    prob θ {x | erase Z x ∈ E} ≤ (∏ i ∈ Z, (1 - θ i))⁻¹ * prob θ E := by
  have hP : 0 < ∏ i ∈ Z, (1 - θ i) := Finset.prod_pos fun i hi => sub_pos.2 (hZ i hi)
  have hzero : weight (fun i : {i // i ∈ Z} => θ i) (fun _ => false) = ∏ i ∈ Z, (1 - θ i) := by
    unfold weight
    simp only [Bool.false_eq_true, ite_false]
    exact Finset.prod_coe_sort Z (fun i => 1 - θ i)
  have herase : ∀ z u, erase Z ((Cond.split Z).symm (z, u)) =
      (Cond.split Z).symm (fun _ => false, u) := by
    intro z u
    funext i
    by_cases hi : i ∈ Z
    · have h1 := Cond.split_symm_mem Z (fun _ => false) u ⟨i, hi⟩
      simp only at h1
      rw [h1]
      simp [erase, hi]
    · have h1 := Cond.split_symm_not_mem Z z u ⟨i, hi⟩
      have h2 := Cond.split_symm_not_mem Z (fun _ => false) u ⟨i, hi⟩
      simp only at h1 h2
      simp [erase, hi, h1, h2]
  have hL : prob θ {x | erase Z x ∈ E} = ∑ u, weight (fun i : {i // i ∉ Z} => θ i) u *
      E.indicator 1 ((Cond.split Z).symm (fun _ => false, u)) := by
    unfold prob wprob
    rw [Cond.sum_split Z]
    have e : ∀ z u, weight θ ((Cond.split Z).symm (z, u)) *
        ({x | erase Z x ∈ E} : Set (ι → Bool)).indicator 1 ((Cond.split Z).symm (z, u)) =
          weight (fun i : {i // i ∈ Z} => θ i) z * (weight (fun i : {i // i ∉ Z} => θ i) u *
            E.indicator 1 ((Cond.split Z).symm (fun _ => false, u))) := by
      intro z u
      rw [Cond.weight_split, indicator_preimage_one (erase Z) E, herase]
      ring
    simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul, sum_weight, one_mul]
  have hR : (∏ i ∈ Z, (1 - θ i)) * ∑ u, weight (fun i : {i // i ∉ Z} => θ i) u *
      E.indicator 1 ((Cond.split Z).symm (fun _ => false, u)) ≤ prob θ E := by
    unfold prob wprob
    rw [Cond.sum_split Z]
    have hinner : ∀ z, 0 ≤ ∑ u, weight θ ((Cond.split Z).symm (z, u)) *
        E.indicator 1 ((Cond.split Z).symm (z, u)) := fun z =>
      Finset.sum_nonneg fun u _ => mul_nonneg (weight_nonneg hθ _) (indicator_one_nonneg _ _)
    refine le_trans ?_ (Finset.single_le_sum (fun z _ => hinner z)
      (Finset.mem_univ (fun _ => false)))
    rw [← hzero, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun u _ => ?_)
    rw [Cond.weight_split]
    ring
  rw [hL, le_inv_mul_iff₀ hP]
  exact hR

end Trials

end GraphLinear
