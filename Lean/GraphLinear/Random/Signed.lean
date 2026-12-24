import GraphLinear.Basic
import GraphLinear.Random.Atom
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Point masses of signed sums of independent indicators

refinement lem::atom. Let `X₁, …, X_a` be independent Bernoulli(θ) indicators and
`ε₁, …, ε_a ∈ {-1, 1}`. Every point mass of `∑ εᵢ Xᵢ` is at most
`min(exp(-c min(aθ, 1)), C₁ / √(aθ))`, here with the explicit constants `c = 1/8` and `C₁ = 4`
for `0 < θ ≤ 1/2`. The first bound comes from conditioning on all but `a' = min(a, ⌊1/(2θ)⌋)`
summands: either a single flip or no flip among them avoids the target. The second comes from
conditioning on the summands of the minority sign: the rest is, up to sign and translation,
binomial with at least `a / 2` trials, and the binomial atom bound applies. The reflection
`X ↦ 1 - X` turns the first bound into a bound in terms of `θ (1 - θ)`, valid for every
`θ ∈ (0, 1)`. The two conditioning steps are the fields of `SignedSteps`.
-/

namespace GraphLinear.Signed

open Finset Real

/-- The weight of a `0/1` vector under independent Bernoulli(θ) coordinates. -/
noncomputable def bernWeight {a : ℕ} (θ : ℝ) (x : Fin a → Bool) : ℝ :=
  ∏ i, if x i then θ else 1 - θ

/-- The signed sum `∑ εᵢ xᵢ`. -/
def signedSum {a : ℕ} (ε : Fin a → ℤ) (x : Fin a → Bool) : ℤ := ∑ i, if x i then ε i else 0

/-- The point mass at `k` of the signed sum of `a` independent Bernoulli(θ) variables. An
integer translate of the sum has the point masses of the sum at translated points. -/
noncomputable def signedMass (a : ℕ) (θ : ℝ) (ε : Fin a → ℤ) (k : ℤ) : ℝ :=
  ∑ x : Fin a → Bool, if signedSum ε x = k then bernWeight θ x else 0

/-- Signs in `{-1, 1}`. -/
def IsSigns {a : ℕ} (ε : Fin a → ℤ) : Prop := ∀ i, ε i = 1 ∨ ε i = -1

/-- Reflection `X ↦ 1 - X`: parameter `1 - θ`, opposite signs, translated target. -/
theorem signedMass_one_sub (a : ℕ) (θ : ℝ) (ε : Fin a → ℤ) (k : ℤ) :
    signedMass a θ ε k = signedMass a (1 - θ) (fun i => -ε i) (k - ∑ i, ε i) := by
  unfold signedMass
  refine Fintype.sum_equiv ⟨fun x i => !x i, fun x i => !x i, fun x => by simp,
    fun x => by simp⟩ _ _ fun x => ?_
  have hsum : signedSum (fun i => -ε i) (fun i => !x i) = signedSum ε x - ∑ i, ε i := by
    unfold signedSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases h : x i <;> simp [h]
  have hw : bernWeight (1 - θ) (fun i => !x i) = bernWeight θ x := by
    unfold bernWeight
    refine prod_congr rfl fun i _ => ?_
    cases h : x i <;> simp [h]
  simp only [Equiv.coe_fn_mk, hsum, hw, sub_left_inj]

/-- The arithmetic of the first bound for a number `a'` of free summands with `a' θ ≤ 1/2` and
`a' θ ≥ μ / 4`: by Bernoulli's inequality `(1 - θ)^k ≥ 1/2` for `k ≤ a'`. -/
theorem one_flip_arith_of_le {a' : ℕ} (ha' : 1 ≤ a') {θ : ℝ} (h0 : 0 < θ)
    (hθa : (a' : ℝ) * θ ≤ 1 / 2) {μ : ℝ} (hμ1 : μ ≤ 1) (hμ : μ / 4 ≤ a' * θ) :
    max (1 - a' * θ * (1 - θ) ^ (a' - 1)) (1 - (1 - θ) ^ a') ≤ exp (-(1 / 8) * μ) := by
  have ha'1 : (1 : ℝ) ≤ a' := by exact_mod_cast ha'
  have hθ : θ ≤ 1 / 2 := by nlinarith
  have hb : ∀ k : ℕ, (k : ℝ) ≤ a' → 1 / 2 ≤ (1 - θ) ^ k := by
    intro k hk
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -θ by linarith) k
    have h2 : (k : ℝ) * θ ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_right hk h0.le) hθa
    rw [← sub_eq_add_neg] at h1
    linarith
  have hpow1 : 1 / 2 ≤ (1 - θ) ^ a' := hb a' le_rfl
  have hpow2 : 1 / 2 ≤ (1 - θ) ^ (a' - 1) := hb (a' - 1) (by exact_mod_cast Nat.sub_le a' 1)
  have hexp : 1 - μ / 8 ≤ exp (-(1 / 8) * μ) := by
    have := add_one_le_exp (-(1 / 8) * μ)
    linarith
  have ha'θ : 0 ≤ (a' : ℝ) * θ := by positivity
  refine max_le ?_ ?_
  · have : (a' : ℝ) * θ / 2 ≤ a' * θ * (1 - θ) ^ (a' - 1) := by nlinarith
    linarith
  · linarith

/-- lem::atom, first bound, step 2 (arithmetic): with `a' = min(a, ⌊1/(2θ)⌋)` one has
`a' θ ≤ 1/2` and `a' θ ≥ min(aθ, 1) / 4`, and the two one-flip bounds are at most
`exp(-min(aθ, 1) / 8)`. -/
theorem one_flip_arith {a : ℕ} (ha : 1 ≤ a) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    ∃ a' : ℕ, 1 ≤ a' ∧ a' ≤ a ∧
      max (1 - a' * θ * (1 - θ) ^ (a' - 1)) (1 - (1 - θ) ^ a') ≤
        exp (-(1 / 8) * min (a * θ) 1) := by
  set m := ⌊1 / (2 * θ)⌋₊ with hm
  have hθ2 : 0 < 2 * θ := by positivity
  have hy : (1 : ℝ) ≤ 1 / (2 * θ) := by
    rw [le_div_iff₀ hθ2]
    linarith
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hy)
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmle : (m : ℝ) ≤ 1 / (2 * θ) := Nat.floor_le (by positivity)
  have hmgt : 1 / (2 * θ) < m + 1 := Nat.lt_floor_add_one _
  have hmθ : (m : ℝ) * θ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hmle h0.le
    rwa [show 1 / (2 * θ) * θ = 1 / 2 by field_simp] at this
  have hmθ' : 1 / 4 < (m : ℝ) * θ := by
    have h2 : 1 / (2 * θ) < 2 * m := by linarith
    rw [div_lt_iff₀ hθ2] at h2
    linarith
  have hmin1 : min ((a : ℝ) * θ) 1 ≤ 1 := min_le_right _ _
  rcases le_total a m with ham | ham
  · refine ⟨a, ha, le_rfl, one_flip_arith_of_le ha h0 ?_ hmin1 ?_⟩
    · have : (a : ℝ) ≤ m := by exact_mod_cast ham
      nlinarith
    · have := min_le_left ((a : ℝ) * θ) 1
      have : 0 ≤ (a : ℝ) * θ := by positivity
      linarith
  · refine ⟨m, hm1, ham, one_flip_arith_of_le hm1 h0 hmθ hmin1 ?_⟩
    linarith

/-- The steps of lem::atom taken as hypotheses by the bounds below. -/
structure SignedSteps : Prop where
  /-- Second bound, step 1: conditioning on the summands of the minority sign, the point mass
  is at most a binomial point mass with `a' ≥ a / 2` trials. -/
  le_binomWeight : ∀ {a : ℕ} {θ : ℝ}, 0 ≤ θ → θ ≤ 1 → ∀ {ε : Fin a → ℤ}, IsSigns ε → ∀ k : ℤ,
    ∃ a' j : ℕ, a ≤ 2 * a' ∧ a' ≤ a ∧ signedMass a θ ε k ≤ Atom.binomWeight a' θ j
  /-- First bound, step 1: conditioning on all but `a'` summands, a single flip avoids the
  target if it is the value without flips among them, and otherwise the event of no flip does. -/
  le_one_flip : ∀ {a a' : ℕ}, 1 ≤ a' → a' ≤ a → ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ 1 →
    ∀ {ε : Fin a → ℤ}, IsSigns ε → ∀ k : ℤ,
      signedMass a θ ε k ≤ max (1 - a' * θ * (1 - θ) ^ (a' - 1)) (1 - (1 - θ) ^ a')

namespace SignedSteps

variable (hS : SignedSteps)
include hS

/-- lem::atom, second bound, with `C₁ = 4`: step 1 and the binomial atom bound
`2 / √(a' θ)` with `a' ≥ a / 2`. -/
theorem signedMass_le_sqrt {a : ℕ} (ha : 1 ≤ a) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2)
    {ε : Fin a → ℤ} (hε : IsSigns ε) (k : ℤ) : signedMass a θ ε k ≤ 4 / √(a * θ) := by
  obtain ⟨a', j, h2, -, h⟩ := hS.le_binomWeight h0.le (by linarith) hε k
  have ha' : 1 ≤ a' := by omega
  refine h.trans ((Atom.binomWeight_le_of_le_half a' j h0 h1 ha').trans ?_)
  have ha'0 : (1 : ℝ) ≤ a' := by exact_mod_cast ha'
  have ha0 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2' : (a : ℝ) ≤ 2 * a' := by exact_mod_cast h2
  have hpos : 0 < (a' : ℝ) * θ := by positivity
  have hpos2 : 0 < (a : ℝ) * θ := by positivity
  have hle : √((a : ℝ) * θ) ≤ 2 * √((a' : ℝ) * θ) := by
    calc √((a : ℝ) * θ) ≤ √((2 * 2) * ((a' : ℝ) * θ)) := sqrt_le_sqrt (by nlinarith)
      _ = 2 * √((a' : ℝ) * θ) := by rw [sqrt_mul (by norm_num), sqrt_mul_self (by norm_num)]
  rw [div_le_div_iff₀ (sqrt_pos.2 hpos) (sqrt_pos.2 hpos2)]
  linarith

/-- lem::atom, first bound with `c = 1/8`. -/
theorem signedMass_le_exp_min {a : ℕ} (ha : 1 ≤ a) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2)
    {ε : Fin a → ℤ} (hε : IsSigns ε) (k : ℤ) :
    signedMass a θ ε k ≤ exp (-(1 / 8) * min (a * θ) 1) := by
  obtain ⟨a', ha'1, ha'a, harith⟩ := one_flip_arith ha h0 h1
  exact (hS.le_one_flip ha'1 ha'a h0.le (by linarith) hε k).trans harith

/-- lem::atom, elementary form with the explicit constants `c = 1/8` and `C₁ = 4`. -/
theorem signedMass_le {a : ℕ} (ha : 1 ≤ a) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2)
    {ε : Fin a → ℤ} (hε : IsSigns ε) (k : ℤ) :
    signedMass a θ ε k ≤ min (exp (-(1 / 8) * min (a * θ) 1)) (4 / √(a * θ)) :=
  le_min (hS.signedMass_le_exp_min ha h0 h1 hε k) (hS.signedMass_le_sqrt ha h0 h1 hε k)

/-- lem::atom with absolute constants `c, C₁ > 0`. -/
theorem exists_atom_constants : ∃ c C₁ : ℝ, 0 < c ∧ 0 < C₁ ∧ ∀ a : ℕ, 1 ≤ a → ∀ θ : ℝ,
    0 < θ → θ ≤ 1 / 2 → ∀ ε : Fin a → ℤ, IsSigns ε → ∀ k : ℤ,
    signedMass a θ ε k ≤ min (exp (-c * min (a * θ) 1)) (C₁ / √(a * θ)) :=
  ⟨1 / 8, 4, by norm_num, by norm_num, fun _ ha _ h0 h1 _ hε k => hS.signedMass_le ha h0 h1 hε k⟩

/-- lem::atom, first bound for every parameter in `(0, 1)` (used by prop::two_rounds): by the
reflection, `min(θ, 1 - θ) ≥ θ (1 - θ)` replaces `θ`. -/
theorem signedMass_le_exp {a : ℕ} (ha : 1 ≤ a) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {ε : Fin a → ℤ} (hε : IsSigns ε) (k : ℤ) :
    signedMass a θ ε k ≤ exp (-(1 / 8) * min (a * θ * (1 - θ)) 1) := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rcases le_total θ (1 / 2) with hθ | hθ
  · refine (hS.signedMass_le_exp_min ha h0 hθ hε k).trans (exp_le_exp.2 ?_)
    have : (a : ℝ) * θ * (1 - θ) ≤ a * θ := by
      have : 0 ≤ (a : ℝ) * θ := by positivity
      nlinarith
    have := min_le_min_right 1 this
    linarith
  · rw [signedMass_one_sub]
    have hε' : IsSigns (fun i => -ε i) := fun i => by
      rcases hε i with h | h <;> simp [h]
    refine (hS.signedMass_le_exp_min ha (by linarith) (by linarith) hε' _).trans
      (exp_le_exp.2 ?_)
    have : (a : ℝ) * θ * (1 - θ) ≤ a * (1 - θ) := by
      have : 0 ≤ (a : ℝ) * (1 - θ) := mul_nonneg ha0 (by linarith)
      nlinarith
    have := min_le_min_right 1 this
    linarith

end SignedSteps

end GraphLinear.Signed

namespace GraphLinear.Random

variable {n : ℕ}

open Classical in
/-- The signed count `∑_{e ∈ K} s e [e ∈ F]` of the edges of `F` in the block `K`. -/
noncomputable def blockSum (K : Graph n) (s : Sym2 (Fin n) → ℤ) (F : Graph n) : ℤ :=
  ∑ e ∈ K.edgeFinset, if e ∈ F.edgeSet then s e else 0

end GraphLinear.Random
