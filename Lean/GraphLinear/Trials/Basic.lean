import GraphLinear.Random.Weights
import GraphLinear.Random.SignedMass
import GraphLinear.Seeds.Bits

/-!
# Independent Boolean trials with individual rates

`model lem::tails` (general form). `Trials.weight θ x` is the probability of the outcome
`x : ι → Bool` when the trials, indexed by a finite type `ι`, are independent and trial `i`
succeeds with probability `θ i`; `Trials.prob` and `Trials.expect` are the weighted sums of
`Random/Weights.lean`. One finite product space serves every consumer: one sample of marks
(`ι = Fin n`), the four mark sets (`ι = Fin 4 × Fin n`), the pairs of a graph (`ι = Pair n`,
the bridge of `Trials/Bits.lean`), several layers of bits. With one rate the weight is
`Signed.vecWeight` and the probability is `Seeds.bernProd`.

`DetBy s g` says that `g` depends only on the trials of `s`.
-/

namespace GraphLinear

open Finset

namespace Trials

open Random Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability of the outcome `x` of independent Boolean trials with rates `θ`. -/
noncomputable def weight (θ : ι → ℝ) (x : ι → Bool) : ℝ := ∏ i, if x i then θ i else 1 - θ i

/-- The probability of a set of outcomes. -/
noncomputable def prob (θ : ι → ℝ) (S : Set (ι → Bool)) : ℝ := wprob (weight θ) S

/-- The expectation of a real function of the outcome. -/
noncomputable def expect (θ : ι → ℝ) (g : (ι → Bool) → ℝ) : ℝ := wexpect (weight θ) g

/-- The rates are probabilities. -/
def IsRates (θ : ι → ℝ) : Prop := ∀ i, 0 ≤ θ i ∧ θ i ≤ 1

omit [DecidableEq ι] in
theorem weight_nonneg {θ : ι → ℝ} (hθ : IsRates θ) (x : ι → Bool) : 0 ≤ weight θ x :=
  prod_nonneg fun i _ => by
    split_ifs
    · exact (hθ i).1
    · linarith [(hθ i).2]

/-- The product formula: a product over the trials of a factor that depends on the trial and
on its result has the expectation `∏ (θ i * f i + (1 - θ i) * g i)`. -/
theorem expect_prod (θ f g : ι → ℝ) :
    expect θ (fun x => ∏ i, if x i then f i else g i) = ∏ i, (θ i * f i + (1 - θ i) * g i) := by
  have h := Fintype.prod_sum (fun (i : ι) (b : Bool) =>
    (if b then θ i else 1 - θ i) * (if b then f i else g i))
  unfold expect wexpect weight
  simp_rw [← Finset.prod_mul_distrib]
  rw [← h]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- The weights sum to one. -/
theorem sum_weight (θ : ι → ℝ) : ∑ x, weight θ x = 1 := by
  have h := Fintype.prod_sum (fun (i : ι) (b : Bool) => if b then θ i else 1 - θ i)
  unfold weight
  rw [← h]
  simp

omit [DecidableEq ι] in
/-- With one rate the weight is `Signed.vecWeight` of the library. -/
theorem weight_const (θ : ℝ) (x : ι → Bool) : weight (fun _ => θ) x = Signed.vecWeight θ x :=
  rfl

/-- With one rate the probability is `Seeds.bernProd` of the library. -/
theorem prob_const_eq_bernProd (θ : ℝ) (A : Set (ι → Bool)) :
    prob (fun _ => θ) A = Seeds.bernProd θ A := by
  unfold prob wprob Seeds.bernProd weight
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A <;> simp [hx]

theorem prob_nonneg {θ : ι → ℝ} (hθ : IsRates θ) (S : Set (ι → Bool)) : 0 ≤ prob θ S :=
  wprob_nonneg (weight_nonneg hθ) S

theorem prob_mono {θ : ι → ℝ} (hθ : IsRates θ) {S T : Set (ι → Bool)} (h : S ⊆ T) :
    prob θ S ≤ prob θ T :=
  wprob_mono (weight_nonneg hθ) h

theorem prob_univ (θ : ι → ℝ) : prob θ Set.univ = 1 := by
  rw [prob, wprob_univ, sum_weight]

theorem prob_le_one {θ : ι → ℝ} (hθ : IsRates θ) (S : Set (ι → Bool)) : prob θ S ≤ 1 :=
  (wprob_le_total (weight_nonneg hθ) S).trans_eq (sum_weight θ)

theorem prob_union_le {θ : ι → ℝ} (hθ : IsRates θ) (S T : Set (ι → Bool)) :
    prob θ (S ∪ T) ≤ prob θ S + prob θ T :=
  wprob_union_le (weight_nonneg hθ) S T

theorem prob_biUnion_le {κ : Type*} {θ : ι → ℝ} (hθ : IsRates θ) (s : Finset κ)
    (S : κ → Set (ι → Bool)) : prob θ (⋃ k ∈ s, S k) ≤ ∑ k ∈ s, prob θ (S k) :=
  wprob_biUnion_le (weight_nonneg hθ) s S

theorem prob_compl (θ : ι → ℝ) (S : Set (ι → Bool)) : prob θ Sᶜ = 1 - prob θ S := by
  rw [prob, wprob_compl, sum_weight]
  rfl

/-- Trial `i` succeeds with probability `θ i`. -/
theorem prob_coord (θ : ι → ℝ) (i : ι) : prob θ {x | x i = true} = θ i := by
  have h := expect_prod θ (fun _ => 1) (fun j => if j = i then 0 else 1)
  unfold expect wexpect at h
  have h2 : ∀ x : ι → Bool,
      ({x | x i = true} : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x =
        ∏ j, if x j then (1 : ℝ) else if j = i then 0 else 1 := by
    intro x
    by_cases hx : x i = true
    · rw [Finset.prod_eq_one]
      · simp [hx]
      · intro j _
        split_ifs with h1 h2
        · rfl
        · exact absurd (h2 ▸ hx) h1
        · rfl
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hx])]
      simp [hx]
  unfold prob wprob
  refine (Finset.sum_congr rfl fun x _ => by rw [h2 x]).trans (h.trans ?_)
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hne
    simp [hne]

/-! ### Functions of some of the trials, and integrating trials out -/

/-- `g` depends only on the trials of `s`. (The analogue of `Random.DeterminedBy` for a block
of pairs.) -/
def DetBy {β : Type*} (s : Set ι) (g : (ι → Bool) → β) : Prop :=
  ∀ x y : ι → Bool, (∀ i ∈ s, x i = y i) → g x = g y

omit [Fintype ι] [DecidableEq ι] in
theorem DetBy.mono {β : Type*} {s t : Set ι} {g : (ι → Bool) → β} (h : DetBy s g)
    (hst : s ⊆ t) : DetBy t g := fun x y hxy => h x y fun i hi => hxy i (hst hi)

omit [Fintype ι] [DecidableEq ι] in
theorem DetBy.comp {β γ : Type*} {s : Set ι} {g : (ι → Bool) → β} (h : DetBy s g)
    (φ : β → γ) : DetBy s (φ ∘ g) := fun x y hxy => congrArg φ (h x y hxy)

omit [Fintype ι] in
/-- A function that does not depend on trial `i` is unchanged by an update of trial `i`. -/
theorem DetBy.update {β : Type*} {s : Set ι} {g : (ι → Bool) → β} (h : DetBy s g) {i : ι}
    (hi : i ∉ s) (x : ι → Bool) (b : Bool) : g (Function.update x i b) = g x :=
  h _ _ fun j hj => by
    have : j ≠ i := fun e => hi (e ▸ hj)
    simp [Function.update_of_ne this]

end Trials

end GraphLinear
