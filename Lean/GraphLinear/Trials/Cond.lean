import GraphLinear.Trials.Basic

/-!
# Averaging over some of the trials

`condExpect θ s g x` is the average of `g` over the trials of `s`, the other trials being those
of `x`: the conditional expectation of `g` given the trials outside `s`. It is the expectation
of the trials of `s` alone (`condExpect_eq`): the outcomes split as a pair of an outcome of the
trials of `s` and one of the other trials (`Cond.split`), and the weight is the product of the
two weights (`Cond.weight_split`).

The rules: the tower rule `expect_condExpect`, averaging over no trial, all trials, one trial,
one trial at a time and a disjoint union, monotonicity, constants and factors that do not
depend on the averaged trials, functions of the averaged trials only, and the conditional
probability of hitting a target that does not depend on the averaged trials.
-/

namespace GraphLinear

open Finset

namespace Trials

open Random

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The average of `g` over the trials of `s`, the other trials being those of `x`: the
conditional expectation given the trials outside `s`. (The analogue of `Random.expectOn`.) -/
noncomputable def condExpect (θ : ι → ℝ) (s : Finset ι) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    ℝ :=
  ∑ y : ι → Bool, if (∀ i, i ∉ s → y i = x i) then
    (∏ i ∈ s, if y i then θ i else 1 - θ i) * g y else 0

/-- The conditional expectation does not depend on the trials that were integrated out. -/
theorem detBy_condExpect (θ : ι → ℝ) (s : Finset ι) (g : (ι → Bool) → ℝ) :
    DetBy (↑s)ᶜ (condExpect θ s g) := by
  intro x x' h
  unfold condExpect
  refine Finset.sum_congr rfl fun y _ => ?_
  have : (∀ i, i ∉ s → y i = x i) ↔ (∀ i, i ∉ s → y i = x' i) :=
    forall₂_congr fun i hi => by rw [h i (by simpa using hi)]
  simp only [this]

/-- A factor that does not depend on the trials of `s` comes out of the average over `s`. -/
theorem condExpect_mul_of_detBy (θ : ι → ℝ) (s : Finset ι) {f : (ι → Bool) → ℝ}
    (hf : DetBy (↑s)ᶜ f) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    condExpect θ s (fun y => f y * g y) x = f x * condExpect θ s g x := by
  unfold condExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · have hfy : f y = f x := hf y x fun i hi => h i (by simpa using hi)
    simp only [hfy]
    ring
  · rw [mul_zero]

namespace Cond

/-- An outcome is a pair of an outcome of the trials of `s` and one of the other trials. -/
abbrev split (s : Finset ι) :
    (ι → Bool) ≃ ({i // i ∈ s} → Bool) × ({i // i ∉ s} → Bool) :=
  Equiv.piEquivPiSubtypeProd (· ∈ s) fun _ => Bool

omit [Fintype ι] in
theorem split_symm_mem (s : Finset ι) (z : {i // i ∈ s} → Bool) (u : {i // i ∉ s} → Bool)
    (i : {i // i ∈ s}) : (split s).symm (z, u) i = z i := by
  simp [split, i.2]

omit [Fintype ι] in
theorem split_symm_not_mem (s : Finset ι) (z : {i // i ∈ s} → Bool) (u : {i // i ∉ s} → Bool)
    (i : {i // i ∉ s}) : (split s).symm (z, u) i = u i := by
  simp [split, i.2]

omit [Fintype ι] in
theorem split_symm_snd (s : Finset ι) (z : {i // i ∈ s} → Bool) (u : {i // i ∉ s} → Bool) :
    (fun i : {i // i ∉ s} => (split s).symm (z, u) i) = u :=
  funext fun i => split_symm_not_mem s z u i

/-- A sum over the outcomes is a double sum over the trials of `s` and the other trials. -/
theorem sum_split (s : Finset ι) (F : (ι → Bool) → ℝ) :
    ∑ x, F x = ∑ z : {i // i ∈ s} → Bool, ∑ u : {i // i ∉ s} → Bool, F ((split s).symm (z, u)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (split s) _ _ fun x => congrArg F ((split s).symm_apply_apply x).symm

/-- The weight of an outcome is the product of the weights of its two parts. -/
theorem weight_split (θ : ι → ℝ) (s : Finset ι) (z : {i // i ∈ s} → Bool)
    (u : {i // i ∉ s} → Bool) :
    weight θ ((split s).symm (z, u)) =
      weight (fun i : {i // i ∈ s} => θ i) z * weight (fun i : {i // i ∉ s} => θ i) u := by
  unfold weight
  rw [← prod_mul_prod_compl s, ← prod_coe_sort s,
    prod_subtype sᶜ (p := (· ∉ s)) (fun i => mem_compl)]
  congr 1
  · exact Fintype.prod_congr _ _ fun i => by rw [split_symm_mem]
  · exact Fintype.prod_congr _ _ fun i => by rw [split_symm_not_mem]

/-- A sum over the outcomes that agree with `x` outside `s` is a sum over the trials of `s`. -/
theorem sum_fibre (s : Finset ι) (x : ι → Bool) (F : (ι → Bool) → ℝ)
    {d : ∀ y : ι → Bool, Decidable (∀ i, i ∉ s → y i = x i)} :
    ∑ y, @ite ℝ (∀ i, i ∉ s → y i = x i) (d y) (F y) 0 =
      ∑ z : {i // i ∈ s} → Bool, F ((split s).symm (z, fun i => x i)) := by
  rw [sum_split s fun y => @ite ℝ (∀ i, i ∉ s → y i = x i) (d y) (F y) 0]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun i : {i // i ∉ s} => x i)]
  · rw [ite_eq_left]
    intro i hi
    exact split_symm_not_mem s z _ ⟨i, hi⟩
  · intro u _ hu
    rw [ite_eq_right]
    intro h
    apply hu
    funext i
    rw [← h i i.2, split_symm_not_mem]
  · intro h
    exact absurd (mem_univ _) h

/-- The sum over the outcomes that agree with `x` outside one trial `i`. -/
theorem sum_fibre_singleton (i : ι) (x : ι → Bool) (F : (ι → Bool) → ℝ)
    {d : ∀ y : ι → Bool, Decidable (∀ j, j ∉ ({i} : Finset ι) → y j = x j)} :
    ∑ y, @ite ℝ (∀ j, j ∉ ({i} : Finset ι) → y j = x j) (d y) (F y) 0 =
      F (Function.update x i false) + F (Function.update x i true) := by
  have hne : Function.update x i false ≠ Function.update x i true := fun h => by
    simpa using congrFun h i
  have hmem : ∀ b, ∀ j, j ∉ ({i} : Finset ι) → Function.update x i b j = x j := fun b j hj =>
    Function.update_of_ne (by simpa using hj) _ _
  rw [Fintype.sum_eq_add (f := fun y => @ite ℝ (∀ j, j ∉ ({i} : Finset ι) → y j = x j) (d y)
    (F y) 0) _ _ hne ?_, ite_eq_left (hmem false), ite_eq_left (hmem true)]
  rintro y ⟨h1, h2⟩
  rw [ite_eq_right]
  intro hy
  have e : y = Function.update x i (y i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Function.update_of_ne hj]
      exact hy j (by simpa using hj)
  cases hb : y i
  · exact h1 (e.trans (by rw [hb]))
  · exact h2 (e.trans (by rw [hb]))

end Cond

open Cond

/-- The average over the trials of `s` is the expectation of these trials alone. -/
theorem condExpect_eq (θ : ι → ℝ) (s : Finset ι) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    condExpect θ s g x = ∑ z : {i // i ∈ s} → Bool,
      weight (fun i : {i // i ∈ s} => θ i) z * g ((split s).symm (z, fun i => x i)) := by
  unfold condExpect
  rw [sum_fibre]
  refine sum_congr rfl fun z _ => ?_
  congr 1
  unfold weight
  rw [← prod_coe_sort s]
  exact prod_congr rfl fun i _ => by rw [split_symm_mem]

/-- The tower rule: averaging over some trials does not change the expectation.
(The analogue of `Random.expect_expectOn`.) -/
theorem expect_condExpect (θ : ι → ℝ) (s : Finset ι) (g : (ι → Bool) → ℝ) :
    expect θ (condExpect θ s g) = expect θ g := by
  unfold expect wexpect
  rw [sum_split s (fun x => weight θ x * condExpect θ s g x),
    sum_split s (fun x => weight θ x * g x)]
  have e1 : ∀ z' : {i // i ∈ s} → Bool, ∑ u : {i // i ∉ s} → Bool,
      weight θ ((split s).symm (z', u)) * condExpect θ s g ((split s).symm (z', u)) =
        weight (fun i : {i // i ∈ s} => θ i) z' * ∑ u : {i // i ∉ s} → Bool,
          ∑ z : {i // i ∈ s} → Bool, weight (fun i : {i // i ∉ s} => θ i) u *
            (weight (fun i : {i // i ∈ s} => θ i) z * g ((split s).symm (z, u))) := by
    intro z'
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [weight_split, condExpect_eq, split_symm_snd, mul_sum, mul_sum]
    exact sum_congr rfl fun z _ => by ring
  rw [sum_congr rfl fun z' _ => e1 z', ← sum_mul, sum_weight, one_mul, sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun u _ => ?_
  rw [weight_split]
  ring

/-- Averaging over no trial. -/
theorem condExpect_empty (θ : ι → ℝ) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    condExpect θ ∅ g x = g x := by
  unfold condExpect
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    have hne : ¬ (∀ i, y i = x i) := fun h => hy (funext h)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- Averaging over all trials is the expectation. -/
theorem condExpect_univ (θ : ι → ℝ) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    condExpect θ Finset.univ g x = expect θ g := by
  unfold condExpect expect wexpect weight
  refine Finset.sum_congr rfl fun y _ => ?_
  simp

/-- Averaging over one trial. -/
theorem condExpect_singleton (θ : ι → ℝ) (i : ι) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    condExpect θ {i} g x =
      θ i * g (Function.update x i true) + (1 - θ i) * g (Function.update x i false) := by
  unfold condExpect
  rw [sum_fibre_singleton i x fun y => (∏ j ∈ {i}, if y j then θ j else 1 - θ j) * g y]
  simp only [prod_singleton, Function.update_self]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  ring

/-- Averaging over the trials one at a time. -/
theorem condExpect_insert (θ : ι → ℝ) {i : ι} {s : Finset ι} (hi : i ∉ s)
    (g : (ι → Bool) → ℝ) :
    condExpect θ (insert i s) g = condExpect θ {i} (condExpect θ s g) := by
  funext x
  rw [condExpect_singleton]
  unfold condExpect
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_insert hi]
  have key : ∀ b, (∀ j, j ∉ s → y j = Function.update x i b j) ↔
      y i = b ∧ ∀ j, j ∉ insert i s → y j = x j := by
    intro b
    constructor
    · intro h
      refine ⟨by simpa using h i hi, fun j hj => ?_⟩
      have hj' : j ≠ i ∧ j ∉ s := by simpa using hj
      rw [h j hj'.2, Function.update_of_ne hj'.1]
    · rintro ⟨hb, h⟩ j hj
      by_cases hji : j = i
      · subst hji
        simp [hb]
      · rw [Function.update_of_ne hji]
        exact h j (by simp [hji, hj])
  by_cases hP : ∀ j, j ∉ insert i s → y j = x j
  · rw [ite_eq_left hP]
    cases hy : y i
    · have h1 : ¬ ∀ j, j ∉ s → y j = Function.update x i true j := fun h => by
        simpa [hy] using ((key true).1 h).1
      rw [ite_eq_right (c := ∀ j, j ∉ s → y j = Function.update x i true j) h1,
        ite_eq_left (c := ∀ j, j ∉ s → y j = Function.update x i false j)
          ((key false).2 ⟨hy, hP⟩)]
      simp only [Bool.false_eq_true, ite_false]
      ring
    · have h1 : ¬ ∀ j, j ∉ s → y j = Function.update x i false j := fun h => by
        simpa [hy] using ((key false).1 h).1
      rw [ite_eq_left (c := ∀ j, j ∉ s → y j = Function.update x i true j)
          ((key true).2 ⟨hy, hP⟩),
        ite_eq_right (c := ∀ j, j ∉ s → y j = Function.update x i false j) h1]
      simp only [ite_true]
      ring
  · rw [ite_eq_right hP, ite_eq_right (fun h => hP ((key true).1 h).2),
      ite_eq_right (fun h => hP ((key false).1 h).2)]
    ring

/-- Averaging over a disjoint union. -/
theorem condExpect_union (θ : ι → ℝ) {s t : Finset ι} (h : Disjoint s t) (g : (ι → Bool) → ℝ) :
    condExpect θ (s ∪ t) g = condExpect θ s (condExpect θ t g) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.empty_union]
    funext x
    rw [condExpect_empty]
  | insert i s hi ih =>
    rw [Finset.disjoint_insert_left] at h
    have hit : i ∉ s ∪ t := fun h' => (Finset.mem_union.1 h').elim hi h.1
    rw [Finset.insert_union, condExpect_insert θ hit, ih h.2, ← condExpect_insert θ hi]

theorem condExpect_mono {θ : ι → ℝ} (hθ : IsRates θ) (s : Finset ι) {g g' : (ι → Bool) → ℝ}
    (h : ∀ y, g y ≤ g' y) (x : ι → Bool) : condExpect θ s g x ≤ condExpect θ s g' x := by
  unfold condExpect
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs
  · refine mul_le_mul_of_nonneg_left (h y) (Finset.prod_nonneg fun i _ => ?_)
    split_ifs
    · exact (hθ i).1
    · linarith [(hθ i).2]
  · exact le_refl _


/-- The average of a constant is the constant. -/
theorem condExpect_const (θ : ι → ℝ) (s : Finset ι) (c : ℝ) (x : ι → Bool) :
    condExpect θ s (fun _ => c) x = c := by
  rw [condExpect_eq, ← sum_mul, sum_weight, one_mul]

/-- A function that does not depend on the trials of `s` is its own average over `s`. -/
theorem condExpect_of_detBy (θ : ι → ℝ) (s : Finset ι) {g : (ι → Bool) → ℝ}
    (hg : DetBy (↑s)ᶜ g) (x : ι → Bool) : condExpect θ s g x = g x := by
  have h := condExpect_mul_of_detBy θ s hg (fun _ => (1 : ℝ)) x
  simp only [mul_one] at h
  rw [h, condExpect_const, mul_one]

/-- The average over `s` at `x` depends only on the values of `g` on the outcomes that agree
with `x` outside `s`. -/
theorem condExpect_congr (θ : ι → ℝ) (s : Finset ι) {g g' : (ι → Bool) → ℝ} (x : ι → Bool)
    (h : ∀ y : ι → Bool, (∀ i, i ∉ s → y i = x i) → g y = g' y) :
    condExpect θ s g x = condExpect θ s g' x := by
  unfold condExpect
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : ∀ i, i ∉ s → y i = x i
  · rw [ite_eq_left hy, ite_eq_left hy, h y hy]
  · rw [ite_eq_right hy, ite_eq_right hy]

/-- A function of the trials of `s` alone has its expectation as its average over `s`. -/
theorem condExpect_eq_expect (θ : ι → ℝ) (s : Finset ι) {g : (ι → Bool) → ℝ}
    (hg : DetBy (↑s) g) (x : ι → Bool) : condExpect θ s g x = expect θ g := by
  have hc : ∀ y, condExpect θ s g y = condExpect θ s g x := by
    intro y
    rw [condExpect_eq, condExpect_eq]
    refine sum_congr rfl fun z _ => ?_
    congr 1
    exact hg _ _ fun i hi => by
      rw [split_symm_mem s z _ ⟨i, hi⟩, split_symm_mem s z _ ⟨i, hi⟩]
  rw [← expect_condExpect θ s g]
  unfold expect wexpect
  simp_rw [hc]
  rw [← sum_mul, sum_weight, one_mul]

/-- The conditional probability of `{φ = t}` given the trials outside `s`, for `φ` a function
of the trials of `s` and a target `t` that does not depend on them, is the probability of
`{φ = t x}` for the fixed value of the target. -/
theorem condExpect_indicator_eq {β : Type*} (θ : ι → ℝ) (s : Finset ι) {φ t : (ι → Bool) → β}
    (hφ : DetBy (↑s) φ) (ht : DetBy (↑s)ᶜ t) (x : ι → Bool) :
    condExpect θ s (Set.indicator {y | φ y = t y} 1) x = prob θ {y | φ y = t x} := by
  have e : condExpect θ s (Set.indicator {y | φ y = t y} 1) x =
      condExpect θ s (Set.indicator {y | φ y = t x} 1) x := by
    refine condExpect_congr θ s x fun y hy => ?_
    have hty : t y = t x := ht y x fun i hi => hy i hi
    have hmem : (y ∈ {y : ι → Bool | φ y = t y}) ↔ (y ∈ {y : ι → Bool | φ y = t x}) := by
      show φ y = t y ↔ φ y = t x
      rw [hty]
    by_cases h1 : y ∈ {y : ι → Bool | φ y = t x}
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hmem.2 h1)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hmem.1 h1)]
  have hdet : DetBy (↑s) (Set.indicator {y | φ y = t x} (1 : (ι → Bool) → ℝ)) := by
    intro y y' hyy'
    have hφy : φ y = φ y' := hφ y y' hyy'
    by_cases h1 : y ∈ {y : ι → Bool | φ y = t x}
    · have h2 : y' ∈ {y : ι → Bool | φ y = t x} := by
        show φ y' = t x
        rw [← hφy]
        exact h1
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      rfl
    · have h2 : y' ∉ {y : ι → Bool | φ y = t x} := fun h2 => h1 (by
        show φ y = t x
        rw [hφy]
        exact h2)
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [e, condExpect_eq_expect θ s hdet]
  rfl

end Trials

end GraphLinear
