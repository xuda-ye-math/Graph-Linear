import GraphLinear.Trials.Fibre

/-!
# Rules for fibre sums and indicators

A factor that does not depend on the trials of `s` comes out of the fibre sum over `s`
(`fibreSum_mul_of_detBy`); the fibre sum over a disjoint union is the iterated fibre sum
(`fibreSum_union`). Indicators of preimages and of events that depend on some trials only
(`indicator_preimage`, `detBy_indicator_preimage`, `detBy_indicator`), and the weighted sums of a
weight restricted to an event (`wprob_mul_indicator`).
-/

namespace GraphLinear

open Finset

namespace Trials

open Random

/-- The indicator of a preimage. -/
theorem indicator_preimage {α β : Type*} (f : α → β) (E : Set β) (y : α) :
    ({x | f x ∈ E} : Set α).indicator (1 : α → ℝ) y = E.indicator 1 (f y) := by
  by_cases h : f y ∈ E
  · rw [Set.indicator_of_mem (show y ∈ {x | f x ∈ E} from h), Set.indicator_of_mem h]
    rfl
  · rw [Set.indicator_of_notMem (show y ∉ {x | f x ∈ E} from h), Set.indicator_of_notMem h]

/-- The indicator of a point of an event is one. -/
theorem ind_one_of_mem {α : Type*} {S : Set α} {a : α} (h : a ∈ S) :
    S.indicator (1 : α → ℝ) a = 1 := by simp [h]

/-- The indicator of a point outside an event is zero. -/
theorem ind_one_of_not_mem {α : Type*} {S : Set α} {a : α} (h : a ∉ S) :
    S.indicator (1 : α → ℝ) a = 0 := by simp [h]

/-- The weight restricted to an event: its weighted sums are the weighted sums inside the
event. -/
theorem wprob_mul_indicator {α : Type*} [Fintype α] (w : α → ℝ) (A X : Set α) :
    wprob (fun y => w y * A.indicator 1 y) X = wprob w (X ∩ A) := by
  unfold wprob
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hA : y ∈ A <;> by_cases hX : y ∈ X <;> simp [hA, hX]

/-- The indicator of an event of a function that does not depend on some trials. -/
theorem detBy_indicator_preimage {ι β : Type*} {s : Set ι} {f : (ι → Bool) → β}
    (hf : DetBy s f) (T : Set β) :
    DetBy s (({y | f y ∈ T} : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ)) := by
  intro x x' h
  rw [indicator_preimage f T x, indicator_preimage f T x', hf x x' h]

/-- The indicator of an event that depends only on the trials of `s`. -/
theorem detBy_indicator {ι : Type*} {s : Set ι} {A : Set (ι → Bool)} (h : DetBy s (· ∈ A)) :
    DetBy s (A.indicator (1 : (ι → Bool) → ℝ)) := by
  intro x y hxy
  have hmem : (x ∈ A) = (y ∈ A) := h x y hxy
  by_cases hx : x ∈ A
  · rw [ind_one_of_mem hx, ind_one_of_mem (hmem ▸ hx)]
  · rw [ind_one_of_not_mem hx, ind_one_of_not_mem (hmem ▸ hx)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A factor that does not depend on the trials of `s` comes out of the fibre sum over `s`. -/
theorem fibreSum_mul_of_detBy (s : Finset ι) {f : (ι → Bool) → ℝ} (hf : DetBy (↑s)ᶜ f)
    (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    fibreSum s (fun y => g y * f y) x = fibreSum s g x * f x := by
  unfold fibreSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : ∀ i, i ∉ s → y i = x i
  · rw [ite_eq_left h, ite_eq_left h]
    show g y * f y = g y * f x
    rw [hf y x fun i hi => h i (by simpa using hi)]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- The fibre sum over a disjoint union is the iterated fibre sum (exposure in two stages for
an arbitrary weight). -/
theorem fibreSum_union {s t : Finset ι} (hst : Disjoint s t) (g : (ι → Bool) → ℝ)
    (x : ι → Bool) : fibreSum (s ∪ t) g x = fibreSum s (fibreSum t g) x := by
  unfold fibreSum
  have e1 : ∀ y : ι → Bool,
      (if (∀ i, i ∉ s → y i = x i) then
        ∑ z : ι → Bool, (if (∀ i, i ∉ t → z i = y i) then g z else 0) else 0) =
      ∑ z : ι → Bool,
        if ((∀ i, i ∉ s → y i = x i) ∧ ∀ i, i ∉ t → z i = y i) then g z else 0 := by
    intro y
    by_cases h : ∀ i, i ∉ s → y i = x i
    · rw [ite_eq_left h]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h2 : ∀ i, i ∉ t → z i = y i
      · rw [ite_eq_left h2, ite_eq_left ⟨h, h2⟩]
      · rw [ite_eq_right h2, ite_eq_right fun h' => h2 h'.2]
    · rw [ite_eq_right h]
      exact (Finset.sum_eq_zero fun z _ => ite_eq_right fun h' => h h'.1).symm
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Eq.symm ?_
  by_cases hz : ∀ i, i ∉ s ∪ t → z i = x i
  · rw [ite_eq_left hz, Finset.sum_eq_single (fun i => if i ∈ s then z i else x i)]
    · have hc : (∀ i, i ∉ s → (if i ∈ s then z i else x i) = x i) ∧
          ∀ i, i ∉ t → z i = if i ∈ s then z i else x i := by
        refine ⟨fun i hi => by simp [hi], fun i hi => ?_⟩
        by_cases his : i ∈ s
        · simp [his]
        · simp only [his, ite_false]
          exact hz i (by simp [his, hi])
      exact ite_eq_left hc
    · intro y _ hy
      refine ite_eq_right ?_
      rintro ⟨h1, h2⟩
      apply hy
      funext i
      by_cases his : i ∈ s
      · simp only [his, ite_true]
        exact (h2 i (Finset.disjoint_left.1 hst his)).symm
      · simp only [his, ite_false]
        exact h1 i his
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hz]
    refine Finset.sum_eq_zero fun y _ => ite_eq_right ?_
    rintro ⟨h1, h2⟩
    apply hz
    intro i hi
    rw [Finset.mem_union, not_or] at hi
    rw [h2 i hi.2, h1 i hi.1]

end Trials

end GraphLinear
