import GraphLinear.Trials.Cond

/-!
# Products and coordinatewise combinations of independent trials

Functions of pairwise disjoint sets of trials are independent: the expectation of their product
is the product of their expectations (`expect_prod_of_disjoint`), and events that depend on
pairwise disjoint sets of trials are independent (`prob_biInter_of_disjoint`).

The coordinatewise combination `op (m i) (φ i)` of two independent families of trials with
rates `a` and `b` is a family of independent trials with the rates `zipRate op (a i) (b i)`
(`prob_zip`); thinning (`and`, rates `a b`) and flips (`xor`) are the two instances used.
All identities hold for arbitrary real rates.
-/

namespace GraphLinear

open Finset

namespace Trials

open Random

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two functions of disjoint sets of trials are independent. -/
theorem expect_mul_of_disjoint (θ : ι → ℝ) {A A' : Set ι} (hd : Disjoint A A')
    {f h : (ι → Bool) → ℝ} (hf : DetBy A f) (hh : DetBy A' h) :
    expect θ (fun x => f x * h x) = expect θ f * expect θ h := by
  classical
  set s : Finset ι := univ.filter (· ∈ A') with hs_def
  have hs : (↑s : Set ι) = A' := by
    ext i
    simp [hs_def]
  have hf' : DetBy (↑s)ᶜ f := hf.mono (by rw [hs]; exact hd.subset_compl_right)
  have hh' : DetBy (↑s) h := by rwa [hs]
  rw [← expect_condExpect θ s]
  have e : condExpect θ s (fun y => f y * h y) = fun x => f x * expect θ h := funext fun x => by
    rw [condExpect_mul_of_detBy θ s hf' h x, condExpect_eq_expect θ s hh' x]
  rw [e]
  unfold expect wexpect
  rw [sum_mul]
  exact sum_congr rfl fun x _ => by ring

/-- The product formula for blocks of trials: functions of pairwise disjoint sets of trials
are independent. (The analogue of `Random.expect_prod_of_disjoint`.) -/
theorem expect_prod_of_disjoint {κ : Type*} (θ : ι → ℝ) (K : Finset κ) (B : κ → Set ι)
    (hB : (K : Set κ).PairwiseDisjoint B) (g : κ → (ι → Bool) → ℝ)
    (hg : ∀ k ∈ K, DetBy (B k) (g k)) :
    expect θ (fun x => ∏ k ∈ K, g k x) = ∏ k ∈ K, expect θ (g k) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    unfold expect wexpect
    rw [← sum_mul, sum_weight, one_mul]
  | insert k K hk ih =>
    have hB' : (K : Set κ).PairwiseDisjoint B :=
      hB.subset (by simp only [coe_insert]; exact Set.subset_insert _ _)
    have hd : Disjoint (B k) (⋃ j ∈ K, B j) := by
      refine Set.disjoint_iUnion₂_right.2 fun j hj => ?_
      exact hB (by simp) (by simp [hj]) (fun h => hk (h ▸ hj))
    have hdet : DetBy (⋃ j ∈ K, B j) (fun x => ∏ j ∈ K, g j x) := by
      intro x y hxy
      exact prod_congr rfl fun j hj =>
        hg j (mem_insert_of_mem hj) x y fun i hi => hxy i (Set.mem_iUnion₂.2 ⟨j, hj, hi⟩)
    simp_rw [prod_insert hk]
    rw [expect_mul_of_disjoint θ hd (hg k (mem_insert_self k K)) hdet,
      ih hB' fun j hj => hg j (mem_insert_of_mem hj)]

/-- Events that depend on pairwise disjoint sets of trials are independent. -/
theorem prob_biInter_of_disjoint {κ : Type*} (θ : ι → ℝ) (K : Finset κ) (B : κ → Set ι)
    (hB : (K : Set κ).PairwiseDisjoint B) (A : κ → Set (ι → Bool))
    (hA : ∀ k ∈ K, DetBy (B k) (· ∈ A k)) :
    prob θ (⋂ k ∈ K, A k) = ∏ k ∈ K, prob θ (A k) := by
  have hdet : ∀ k ∈ K, DetBy (B k) ((A k).indicator (1 : (ι → Bool) → ℝ)) := by
    intro k hk x y hxy
    have hmem : (x ∈ A k) = (y ∈ A k) := hA k hk x y hxy
    by_cases hx : x ∈ A k
    · have hy : y ∈ A k := hmem.mp hx
      simp [hx, hy]
    · have hy : y ∉ A k := fun hy => hx (hmem.mpr hy)
      simp [hx, hy]
  have h := expect_prod_of_disjoint θ K B hB (fun k => (A k).indicator 1) hdet
  have e : ∀ x, (⋂ k ∈ K, A k).indicator (1 : (ι → Bool) → ℝ) x =
      ∏ k ∈ K, (A k).indicator (1 : (ι → Bool) → ℝ) x := by
    intro x
    by_cases hx : ∀ k ∈ K, x ∈ A k
    · have h1 : x ∈ ⋂ k ∈ K, A k := Set.mem_iInter₂.2 hx
      have h2 : ∀ k ∈ K, (A k).indicator (1 : (ι → Bool) → ℝ) x = 1 :=
        fun k hk => by simp [hx k hk]
      rw [Finset.prod_eq_one h2, Set.indicator_of_mem h1, Pi.one_apply]
    · have h1 : x ∉ ⋂ k ∈ K, A k := fun h' => hx (Set.mem_iInter₂.1 h')
      obtain ⟨k, hk, hxk⟩ : ∃ k ∈ K, x ∉ A k := by
        by_contra hcon
        exact hx fun k hk => by_contra fun hk' => hcon ⟨k, hk, hk'⟩
      have h2 : (A k).indicator (1 : (ι → Bool) → ℝ) x = 0 := by simp [hxk]
      have h3 : (⋂ k ∈ K, A k).indicator (1 : (ι → Bool) → ℝ) x = 0 :=
        Set.indicator_of_notMem h1 _
      rw [Finset.prod_eq_zero hk h2, h3]
  have e2 : prob θ (⋂ k ∈ K, A k) = expect θ (fun x => ∏ k ∈ K, (A k).indicator 1 x) := by
    unfold prob wprob expect wexpect
    exact Finset.sum_congr rfl fun x _ => by rw [e x]
  rw [e2, h]
  rfl

/-- The rate of `op u v` for independent `u`, `v` with rates `a`, `b`. -/
noncomputable def zipRate (op : Bool → Bool → Bool) (a b : ℝ) : ℝ :=
  (if op true true then a * b else 0) + (if op true false then a * (1 - b) else 0) +
    (if op false true then (1 - a) * b else 0) + (if op false false then (1 - a) * (1 - b) else 0)

/-- The coordinatewise combination `op (m i) (φ i)` of two independent families of trials
with rates `a` and `b` is a family of independent trials with the rates `zipRate`. -/
theorem prob_zip (op : Bool → Bool → Bool) (a b : ι → ℝ) (S : Set (ι → Bool)) :
    ∑ m : ι → Bool, weight a m * prob b {φ | (fun i => op (m i) (φ i)) ∈ S} =
      prob (fun i => zipRate op (a i) (b i)) S := by
  classical
  -- the indicator of `{zip m φ = x}` is a product over the trials
  have hind : ∀ m φ x : ι → Bool, (if (fun i => op (m i) (φ i)) = x then (1 : ℝ) else 0) =
      ∏ i, if op (m i) (φ i) = x i then (1 : ℝ) else 0 := by
    intro m φ x
    by_cases h : (fun i => op (m i) (φ i)) = x
    · rw [ite_eq_left h]
      exact (prod_eq_one fun i _ => ite_eq_left (congrFun h i)).symm
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i, op (m i) (φ i) ≠ x i := by
        by_contra hc
        exact h (funext fun i => not_not.1 (not_exists.1 hc i))
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  -- the weight of one outcome of the combination
  have hpt : ∀ x : ι → Bool, ∑ m : ι → Bool, weight a m * ∑ φ : ι → Bool,
      weight b φ * (if (fun i => op (m i) (φ i)) = x then (1 : ℝ) else 0) =
        weight (fun i => zipRate op (a i) (b i)) x := by
    intro x
    simp_rw [hind]
    have e1 : ∀ m : ι → Bool, ∑ φ : ι → Bool, weight b φ *
        (∏ i, if op (m i) (φ i) = x i then (1 : ℝ) else 0) =
          ∏ i, ∑ c : Bool, (if c then b i else 1 - b i) *
            (if op (m i) c = x i then (1 : ℝ) else 0) := by
      intro m
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun φ _ => ?_
      unfold weight
      rw [prod_mul_distrib]
    simp_rw [e1]
    have e2 : ∑ m : ι → Bool, weight a m * ∏ i, ∑ c : Bool, (if c then b i else 1 - b i) *
          (if op (m i) c = x i then (1 : ℝ) else 0) =
        ∏ i, ∑ d : Bool, (if d then a i else 1 - a i) * ∑ c : Bool,
          (if c then b i else 1 - b i) * (if op d c = x i then (1 : ℝ) else 0) := by
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun m _ => ?_
      unfold weight
      rw [prod_mul_distrib]
    rw [e2]
    unfold weight
    refine prod_congr rfl fun i _ => ?_
    unfold zipRate
    cases hx : x i <;> cases h1 : op true true <;> cases h2 : op true false <;>
      cases h3 : op false true <;> cases h4 : op false false <;>
      simp [h1, h2, h3, h4] <;> ring
  unfold prob wprob
  have e3 : ∀ m : ι → Bool, ∑ φ : ι → Bool, weight b φ *
      S.indicator 1 (fun i => op (m i) (φ i)) = ∑ x, S.indicator 1 x * ∑ φ : ι → Bool,
        weight b φ * (if (fun i => op (m i) (φ i)) = x then (1 : ℝ) else 0) := by
    intro m
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun φ _ => ?_
    rw [sum_eq_single (fun i => op (m i) (φ i))]
    · rw [ite_eq_left rfl]
      ring
    · intro x _ hx
      rw [ite_eq_right (Ne.symm hx)]
      ring
    · intro h
      exact absurd (mem_univ _) h
  have e0 : ∀ m φ : ι → Bool,
      ({φ | (fun i => op (m i) (φ i)) ∈ S} : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) φ =
        S.indicator 1 (fun i => op (m i) (φ i)) := by
    intro m φ
    by_cases h : (fun i => op (m i) (φ i)) ∈ S
    · rw [Set.indicator_of_mem (show φ ∈ {φ | (fun i => op (m i) (φ i)) ∈ S} from h),
        Set.indicator_of_mem h]
      rfl
    · rw [Set.indicator_of_notMem (show φ ∉ {φ | (fun i => op (m i) (φ i)) ∈ S} from h),
        Set.indicator_of_notMem h]
  simp_rw [e0, e3, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← hpt x, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun φ _ => by ring

/-- **Thinning**: the coordinatewise `and` of independent trials with rates `a` and `b` has
the rates `a b` (in particular `Ber(θ) = Ber(2θ) and Ber(1/2)`). -/
theorem prob_and (a b : ι → ℝ) (S : Set (ι → Bool)) :
    prob (fun i => a i * b i) S =
      ∑ m : ι → Bool, weight a m * prob b {φ | (fun i => m i && φ i) ∈ S} := by
  rw [prob_zip]
  simp [zipRate]

/-- **Flips**: the coordinatewise `xor` of independent trials with rates `a` and `b` has the
rates `a (1 - b) + (1 - a) b`. -/
theorem prob_xor (a b : ι → ℝ) (S : Set (ι → Bool)) :
    prob (fun i => a i * (1 - b i) + (1 - a i) * b i) S =
      ∑ m : ι → Bool, weight a m * prob b {φ | (fun i => xor (m i) (φ i)) ∈ S} := by
  rw [prob_zip]
  simp [zipRate]

end Trials

end GraphLinear
