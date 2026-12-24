import GraphLinear.Random.Signed

/-!
# Conditioning a signed sum on some of its summands

refinement lem::atom, the two conditioning steps. Split the coordinates of a vector of
independent Bernoulli(θ) indicators into a set `P` and its complement. Given the coordinates
outside `P`, the signed sum is a translate of the signed sum over `P`. If the signs are
constant on `P`, the number of indicators equal to `1` in `P` has the binomial law.

* Conditioning on the summands of the minority sign bounds every point mass by a binomial point
  mass with at least `a / 2` trials (`signedMass_le_binomWeight`).
* Conditioning on all but `a'` summands: if the target is the value without flips among them,
  a single flip avoids it; otherwise the event of no flip does (`signedMass_le_one_flip`).

Hence the steps `SignedSteps` hold (`signedSteps`).
-/

namespace GraphLinear.Signed

open Finset

section Vectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of a `0/1` vector over a finite index type under independent Bernoulli(θ)
coordinates. -/
noncomputable def vecWeight (θ : ℝ) (x : ι → Bool) : ℝ := ∏ i, if x i then θ else 1 - θ

/-- The signed sum `∑ εᵢ xᵢ` over a finite index type. -/
def vecSum (ε : ι → ℤ) (x : ι → Bool) : ℤ := ∑ i, if x i then ε i else 0

/-- The number of coordinates equal to `1`. -/
def numTrue (x : ι → Bool) : ℕ := #(univ.filter fun i => x i = true)

omit [DecidableEq ι] in
theorem vecWeight_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x : ι → Bool) :
    0 ≤ vecWeight θ x :=
  prod_nonneg fun i _ => by split_ifs <;> linarith

/-- The number of coordinates equal to `1` has the binomial law with `|ι|` trials. -/
theorem sum_vecWeight_mul (θ : ℝ) (h : ℕ → ℝ) :
    ∑ x : ι → Bool, vecWeight θ x * h (numTrue x) =
      ∑ j ∈ range (Fintype.card ι + 1), Atom.binomWeight (Fintype.card ι) θ j * h j := by
  classical
  have e : ∑ x : ι → Bool, vecWeight θ x * h (numTrue x) =
      ∑ s ∈ (univ : Finset ι).powerset, θ ^ #s * (1 - θ) ^ (Fintype.card ι - #s) * h #s := by
    refine sum_nbij' (fun x => univ.filter fun i => x i = true) (fun s i => decide (i ∈ s))
      ?_ ?_ ?_ ?_ ?_
    · intro x _
      exact mem_powerset.2 (subset_univ _)
    · intro s _
      exact mem_univ _
    · intro x _
      funext i
      simp
    · intro s _
      ext i
      simp
    · intro x _
      have hc := card_filter_add_card_filter_not (s := (univ : Finset ι))
        (fun i => x i = true)
      rw [card_univ] at hc
      rw [vecWeight, prod_ite, prod_const, prod_const, numTrue,
        show #(univ.filter fun i => ¬ x i = true) =
          Fintype.card ι - #(univ.filter fun i => x i = true) by omega]
  have h2 := sum_powerset_apply_card
    (fun k => θ ^ k * (1 - θ) ^ (Fintype.card ι - k) * h k) (x := (univ : Finset ι))
  beta_reduce at h2
  rw [e, h2, card_univ]
  refine sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul, Atom.binomWeight]
  ring

/-- The weights of the `0/1` vectors sum to one. -/
theorem sum_vecWeight (θ : ℝ) : ∑ x : ι → Bool, vecWeight θ x = 1 := by
  have h := sum_vecWeight_mul (ι := ι) θ (fun _ => 1)
  simp only [mul_one] at h
  rw [h, Atom.sum_binomWeight]

omit [DecidableEq ι] in
/-- The signed sum is the sum of the signs of the coordinates equal to `1`. -/
theorem vecSum_eq_sum_filter (ε : ι → ℤ) (x : ι → Bool) :
    vecSum ε x = ∑ i ∈ univ.filter (fun i => x i = true), ε i := by
  rw [vecSum, sum_filter]

end Vectors

/-- Conditioning on the coordinates outside `P`: if for every value `z` of these coordinates
the probability that the signed sum over `P` hits `k` minus the signed sum of `z` is at most
`M`, then the point mass at `k` of the whole signed sum is at most `M`. -/
theorem signedMass_le_of_cond {a : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (ε : Fin a → ℤ)
    (k : ℤ) (P : Fin a → Prop) [DecidablePred P] {M : ℝ}
    (hM : ∀ z : {i // ¬ P i} → Bool, ∑ y : {i // P i} → Bool,
      (if vecSum (ε ∘ Subtype.val) y + vecSum (ε ∘ Subtype.val) z = k then vecWeight θ y else 0) ≤
        M) :
    signedMass a θ ε k ≤ M := by
  have hx : ∀ x : Fin a → Bool, (if signedSum ε x = k then bernWeight θ x else 0) =
      vecWeight θ (Equiv.piEquivPiSubtypeProd P (fun _ => Bool) x).2 *
        (if vecSum (ε ∘ Subtype.val) (Equiv.piEquivPiSubtypeProd P (fun _ => Bool) x).1 +
            vecSum (ε ∘ Subtype.val) (Equiv.piEquivPiSubtypeProd P (fun _ => Bool) x).2 = k
          then vecWeight θ (Equiv.piEquivPiSubtypeProd P (fun _ => Bool) x).1 else 0) := by
    intro x
    have hs : signedSum ε x =
        vecSum (ε ∘ Subtype.val) (Equiv.piEquivPiSubtypeProd P (fun _ => Bool) x).1 +
          vecSum (ε ∘ Subtype.val) (Equiv.piEquivPiSubtypeProd P (fun _ => Bool) x).2 :=
      (Fintype.sum_subtype_add_sum_subtype P (fun i => if x i then ε i else 0)).symm
    have hw : bernWeight θ x =
        vecWeight θ (Equiv.piEquivPiSubtypeProd P (fun _ => Bool) x).1 *
          vecWeight θ (Equiv.piEquivPiSubtypeProd P (fun _ => Bool) x).2 :=
      (Fintype.prod_subtype_mul_prod_subtype P (fun i => if x i then θ else 1 - θ)).symm
    rw [hs, hw]
    split_ifs <;> ring
  rw [signedMass, Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd P (fun _ => Bool)) _
    (fun w => vecWeight θ w.2 * (if vecSum (ε ∘ Subtype.val) w.1 + vecSum (ε ∘ Subtype.val) w.2 = k
      then vecWeight θ w.1 else 0)) hx, Fintype.sum_prod_type_right]
  calc ∑ z, ∑ y, vecWeight θ z * (if vecSum (ε ∘ Subtype.val) y + vecSum (ε ∘ Subtype.val) z = k
        then vecWeight θ y else 0)
      ≤ ∑ z : {i // ¬ P i} → Bool, vecWeight θ z * M := by
        refine sum_le_sum fun z _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hM z) (vecWeight_nonneg h0 h1 z)
    _ = M := by rw [← sum_mul, sum_vecWeight, one_mul]

/-- lem::atom, second bound, step 1: conditioning on the summands of the minority sign, the
point mass is at most a binomial point mass with `a' ≥ a / 2` trials. -/
theorem signedMass_le_binomWeight : ∀ {a : ℕ} {θ : ℝ}, 0 ≤ θ → θ ≤ 1 →
    ∀ {ε : Fin a → ℤ}, IsSigns ε → ∀ k : ℤ,
      ∃ a' j : ℕ, a ≤ 2 * a' ∧ a' ≤ a ∧ signedMass a θ ε k ≤ Atom.binomWeight a' θ j := by
  intro a θ h0 h1 ε hε k
  obtain ⟨σ, hσ, hmaj⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      a ≤ 2 * #(univ.filter fun i => ε i = σ) := by
    have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin a)))
      (fun i => ε i = 1)
    have hneg : univ.filter (fun i => ¬ ε i = 1) = univ.filter (fun i => ε i = -1) :=
      filter_congr fun i _ => by rcases hε i with h | h <;> simp [h]
    rw [hneg, card_univ, Fintype.card_fin] at hc
    by_cases h : a ≤ 2 * #(univ.filter fun i => ε i = 1)
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  set a' := #(univ.filter fun i => ε i = σ) with ha'
  have hcard : Fintype.card {i // ε i = σ} = a' := Fintype.card_subtype _
  obtain ⟨j, -, hj⟩ := exists_max_image (range (a' + 1)) (fun j => Atom.binomWeight a' θ j)
    nonempty_range_add_one
  refine ⟨a', j, hmaj, (card_le_univ _).trans (by simp), signedMass_le_of_cond h0 h1 ε k
    (fun i => ε i = σ) fun z => ?_⟩
  set R := vecSum (ε ∘ Subtype.val) z
  set g : ℕ → ℝ := fun m => if σ * m + R = k then 1 else 0 with hg
  clear_value g
  have hy : ∀ y : {i // ε i = σ} → Bool, vecSum (ε ∘ Subtype.val) y = σ * numTrue y := by
    intro y
    rw [vecSum_eq_sum_filter, sum_congr rfl fun i _ => i.2, sum_const, nsmul_eq_mul, numTrue,
      mul_comm]
  calc ∑ y : {i // ε i = σ} → Bool,
        (if vecSum (ε ∘ Subtype.val) y + R = k then vecWeight θ y else 0)
      = ∑ y : {i // ε i = σ} → Bool, vecWeight θ y * g (numTrue y) := by
        refine sum_congr rfl fun y _ => ?_
        rw [hy, hg]
        by_cases h : σ * (numTrue y : ℤ) + R = k <;> simp [h]
    _ = ∑ m ∈ range (a' + 1), Atom.binomWeight a' θ m * g m := by
        rw [sum_vecWeight_mul, hcard]
    _ ≤ Atom.binomWeight a' θ j := by
        by_cases hex : ∃ m ∈ range (a' + 1), σ * m + R = k
        · obtain ⟨m, hm, hmk⟩ := hex
          rw [sum_eq_single m]
          · rw [hg]
            simp only [hmk, ↓reduceIte, mul_one]
            exact hj m hm
          · intro m' _ hm'
            have hne : σ * (m' : ℤ) + R ≠ k := by
              intro h
              apply hm'
              have h2 : σ * (m' : ℤ) = σ * m := by linarith
              rcases hσ with rfl | rfl <;> omega
            rw [hg]
            simp [hne]
          · intro hm'
            exact absurd hm hm'
        · push Not at hex
          rw [sum_eq_zero fun m hm => by rw [hg]; simp [hex m hm]]
          exact Atom.binomWeight_nonneg _ _ h0 h1

/-- lem::atom, first bound, step 1: conditioning on all but `a'` summands, a single flip avoids
the target if it is the value without flips among them, and otherwise the event of no flip
does. -/
theorem signedMass_le_one_flip : ∀ {a a' : ℕ}, 1 ≤ a' → a' ≤ a → ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ 1 →
    ∀ {ε : Fin a → ℤ}, IsSigns ε → ∀ k : ℤ,
      signedMass a θ ε k ≤ max (1 - a' * θ * (1 - θ) ^ (a' - 1)) (1 - (1 - θ) ^ a') := by
  intro a a' ha' haa θ h0 h1 ε hε k
  refine signedMass_le_of_cond h0 h1 ε k (fun i => (i : ℕ) < a') fun z => ?_
  set R := vecSum (ε ∘ Subtype.val) z
  have hcard : Fintype.card {i : Fin a // (i : ℕ) < a'} = a' := Fintype.card_fin_lt_of_le haa
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, j₀ = if k - R = 0 then 1 else 0 :=
    ⟨if k - R = 0 then 1 else 0, rfl⟩
  have hj₀a : j₀ < a' + 1 := by
    have : j₀ ≤ 1 := by rw [hj₀]; split_ifs <;> norm_num
    omega
  set g : ℕ → ℝ := fun m => 1 - if m = j₀ then 1 else 0 with hg
  clear_value g
  have hne : ∀ y : {i : Fin a // (i : ℕ) < a'} → Bool,
      vecSum (ε ∘ Subtype.val) y + R = k → numTrue y ≠ j₀ := by
    intro y hy hy₀
    rw [hj₀] at hy₀
    split_ifs at hy₀ with hk
    · obtain ⟨i, hi⟩ := card_eq_one.1 hy₀
      rw [vecSum_eq_sum_filter, hi, sum_singleton, Function.comp_apply] at hy
      rcases hε i with h | h <;> omega
    · rw [numTrue, card_eq_zero] at hy₀
      rw [vecSum_eq_sum_filter, hy₀, sum_empty] at hy
      omega
  calc ∑ y : {i : Fin a // (i : ℕ) < a'} → Bool,
        (if vecSum (ε ∘ Subtype.val) y + R = k then vecWeight θ y else 0)
      ≤ ∑ y : {i : Fin a // (i : ℕ) < a'} → Bool, vecWeight θ y * g (numTrue y) := by
        refine sum_le_sum fun y _ => ?_
        rw [hg]
        by_cases hy : vecSum (ε ∘ Subtype.val) y + R = k
        · simp [hy, hne y hy]
        · simp only [hy, ↓reduceIte]
          have := vecWeight_nonneg h0 h1 y
          split_ifs <;> simp [this]
    _ = ∑ m ∈ range (a' + 1), Atom.binomWeight a' θ m * g m := by
        rw [sum_vecWeight_mul, hcard]
    _ = 1 - Atom.binomWeight a' θ j₀ := by
        rw [hg]
        simp only [mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib, Atom.sum_binomWeight,
          sum_ite_eq', mem_range, hj₀a, ↓reduceIte]
    _ ≤ max (1 - a' * θ * (1 - θ) ^ (a' - 1)) (1 - (1 - θ) ^ a') := by
        rw [hj₀]
        split_ifs
        · refine le_max_of_le_left (le_of_eq ?_)
          simp [Atom.binomWeight]
        · refine le_max_of_le_right (le_of_eq ?_)
          simp [Atom.binomWeight]

/-- The steps of lem::atom hold. -/
theorem signedSteps : SignedSteps := ⟨signedMass_le_binomWeight, signedMass_le_one_flip⟩

end GraphLinear.Signed
