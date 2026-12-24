import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Probability.Distributions.Binomial

/-!
# The largest atom of a binomial law

`model lem::tails`, second part: for `a ≥ 1` and `0 < θ < 1`, every point mass of the binomial
law with parameters `a, θ` satisfies
`choose a k * θ ^ k * (1 - θ) ^ (a - k) ≤ 2 / √(a θ (1 - θ))`.

The proof is elementary. The central binomial bound `choose K k / 2 ^ K ≤ 1 / √(K + 1)` handles
`θ = 1 / 2`. For `θ ≤ 1 / 2`, the law with parameter `θ` is the law with parameter `2 θ` thinned
by fair coins, so a point mass is an average of point masses of fair-coin laws `Bin(K, 1/2)`
with `K ~ Bin(a, 2 θ)`; the values `K ≤ a θ` have total weight at most `exp (-a θ / 4)`, and
the others contribute at most `1 / √(a θ)`. The case `θ > 1 / 2` follows by symmetry.
-/

namespace GraphLinear.Atom

open Finset Real

/-- The binomial weight `choose a k * θ ^ k * (1 - θ) ^ (a - k)`. -/
noncomputable def binomWeight (a : ℕ) (θ : ℝ) (k : ℕ) : ℝ :=
  (a.choose k : ℝ) * θ ^ k * (1 - θ) ^ (a - k)

theorem binomWeight_nonneg (a k : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ binomWeight a θ k := by
  unfold binomWeight
  have : 0 ≤ 1 - θ := by linarith
  positivity

theorem sum_binomWeight (a : ℕ) (θ : ℝ) : ∑ k ∈ range (a + 1), binomWeight a θ k = 1 := by
  have h := add_pow θ (1 - θ) a
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  unfold binomWeight
  ring

theorem binomWeight_of_lt {a k : ℕ} (θ : ℝ) (h : a < k) : binomWeight a θ k = 0 := by
  simp [binomWeight, Nat.choose_eq_zero_of_lt h]

theorem binomWeight_symm {a k : ℕ} (θ : ℝ) (h : k ≤ a) :
    binomWeight a θ k = binomWeight a (1 - θ) (a - k) := by
  unfold binomWeight
  rw [Nat.choose_symm h, sub_sub_cancel, Nat.sub_sub_self h]
  ring

/-! ### Central binomial coefficients -/

/-- `centralBinom m ^ 2 * (2 m + 1) ≤ 16 ^ m`. -/
theorem centralBinom_sq_mul_le (m : ℕ) : m.centralBinom ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (m + 1) ^ 2 by positivity)
    calc (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (2 * (m + 1) + 1))
        = ((m + 1) * (m + 1).centralBinom) ^ 2 * (2 * m + 3) := by ring
      _ = (2 * (2 * m + 1) * m.centralBinom) ^ 2 * (2 * m + 3) := by rw [h]
      _ = 4 * (2 * m + 1) * (2 * m + 3) * (m.centralBinom ^ 2 * (2 * m + 1)) := by ring
      _ ≤ 4 * (2 * m + 1) * (2 * m + 3) * 16 ^ m := Nat.mul_le_mul_left _ ih
      _ ≤ (m + 1) ^ 2 * 16 * 16 ^ m := by
          refine Nat.mul_le_mul_right _ ?_
          ring_nf; omega
      _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring

/-- `choose K k ^ 2 * (K + 1) ≤ 4 ^ K`. -/
theorem choose_sq_mul_le (K k : ℕ) : K.choose k ^ 2 * (K + 1) ≤ 4 ^ K := by
  have hmid := Nat.choose_le_middle k K
  rcases Nat.even_or_odd' K with ⟨m, rfl | rfl⟩
  · have h2 : 2 * m / 2 = m := by omega
    rw [h2, ← Nat.centralBinom_eq_two_mul_choose] at hmid
    calc (2 * m).choose k ^ 2 * (2 * m + 1) ≤ m.centralBinom ^ 2 * (2 * m + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmid 2)
      _ ≤ 16 ^ m := centralBinom_sq_mul_le m
      _ = 4 ^ (2 * m) := by rw [pow_mul]; norm_num
  · have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h2] at hmid
    have hc : (m + 1).centralBinom = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Nat.choose_succ_succ', Nat.choose_symm_half]
      ring
    have h3 := centralBinom_sq_mul_le (m + 1)
    rw [hc] at h3
    have h4 : (2 * m + 1).choose m ^ 2 * (2 * m + 3) ≤ 4 ^ (2 * m + 1) := by
      have e : 16 ^ (m + 1) = 4 * 4 ^ (2 * m + 1) := by
        rw [pow_succ, pow_succ, pow_mul]; norm_num; ring
      rw [e] at h3
      have : (2 * (2 * m + 1).choose m) ^ 2 * (2 * (m + 1) + 1) =
          4 * ((2 * m + 1).choose m ^ 2 * (2 * m + 3)) := by ring
      rw [this] at h3
      omega
    calc (2 * m + 1).choose k ^ 2 * (2 * m + 1 + 1)
        ≤ (2 * m + 1).choose m ^ 2 * (2 * m + 3) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hmid 2) (by omega)
      _ ≤ 4 ^ (2 * m + 1) := h4

/-- The point masses of the fair-coin law: `choose K k / 2 ^ K ≤ 1 / √(K + 1)`. -/
theorem choose_div_two_pow_le (K k : ℕ) :
    (K.choose k : ℝ) / 2 ^ K ≤ 1 / √((K : ℝ) + 1) := by
  have hs : 0 < √((K : ℝ) + 1) := sqrt_pos.2 (by positivity)
  have hsq : √((K : ℝ) + 1) ^ 2 = (K : ℝ) + 1 := sq_sqrt (by positivity)
  rw [div_le_div_iff₀ (by positivity) hs, one_mul]
  have h : ((K.choose k : ℕ) : ℝ) ^ 2 * ((K : ℝ) + 1) ≤ ((2 : ℝ) ^ K) ^ 2 := by
    rw [← pow_mul, mul_comm K 2, pow_mul]
    exact_mod_cast choose_sq_mul_le K k
  have hc : (0 : ℝ) ≤ (K.choose k : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  nlinarith [mul_nonneg hc hs.le]

/-! ### Thinning -/

/-- Thinning by fair coins: the law with parameter `θ` is the mixture over `K ~ Bin(a, 2 θ)` of
the fair-coin laws `Bin(K, 1/2)`. -/
theorem binomWeight_eq_sum (a k : ℕ) (θ : ℝ) :
    binomWeight a θ k =
      ∑ K ∈ range (a + 1), binomWeight a (2 * θ) K * ((K.choose k : ℝ) / 2 ^ K) := by
  have hterm : ∀ K, binomWeight a (2 * θ) K * ((K.choose k : ℝ) / 2 ^ K) =
      (a.choose K : ℝ) * (K.choose k : ℝ) * θ ^ K * (1 - 2 * θ) ^ (a - K) := by
    intro K
    unfold binomWeight
    rw [mul_pow]
    field_simp
  simp_rw [hterm]
  rcases lt_or_ge a k with hak | hka
  · rw [binomWeight_of_lt θ hak]
    refine (sum_eq_zero fun K hK => ?_).symm
    rw [Nat.choose_eq_zero_of_lt (show K < k by simp at hK; omega)]
    simp
  · rw [← sum_range_add_sum_Ico _ (show k ≤ a + 1 by omega)]
    rw [sum_eq_zero (s := range k) fun K hK => by
      rw [Nat.choose_eq_zero_of_lt (show K < k by simpa using hK)]; simp, zero_add,
      sum_Ico_eq_sum_range, show a + 1 - k = (a - k) + 1 by omega]
    have hi : ∀ i ∈ range (a - k + 1),
        (a.choose (k + i) : ℝ) * ((k + i).choose k : ℝ) * θ ^ (k + i) *
          (1 - 2 * θ) ^ (a - (k + i)) =
        (a.choose k : ℝ) * θ ^ k *
          (θ ^ i * (1 - 2 * θ) ^ (a - k - i) * ((a - k).choose i : ℝ)) := by
      intro i _
      have hc := Nat.choose_mul (n := a) (k := k + i) (s := k) (by omega)
      rw [show k + i - k = i by omega] at hc
      have hc' : (a.choose (k + i) : ℝ) * ((k + i).choose k : ℝ) =
          (a.choose k : ℝ) * ((a - k).choose i : ℝ) := by exact_mod_cast hc
      rw [hc', show a - (k + i) = a - k - i by omega, pow_add]
      ring
    rw [sum_congr rfl hi, ← mul_sum, ← add_pow, show θ + (1 - 2 * θ) = 1 - θ by ring]
    rfl

/-- The lower tail of `Bin(a, 2 θ)` below `a θ`: its total weight is at most
`exp (-a θ / 4)`. -/
theorem sum_binomWeight_le_half (a : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    ∑ K ∈ (range (a + 1)).filter (fun K : ℕ => (K : ℝ) ≤ a * θ), binomWeight a (2 * θ) K ≤
      exp (-(a * θ) / 4) := by
  have hw : ∀ K, 0 ≤ binomWeight a (2 * θ) K := fun K =>
    binomWeight_nonneg a K (by linarith) (by linarith)
  have hm : ∀ K : ℕ, (K : ℝ) ≤ a * θ → 1 ≤ exp (log 2 * (a * θ)) / 2 ^ K := by
    intro K hK
    rw [le_div_iff₀ (by positivity), one_mul, ← exp_log (show (0 : ℝ) < 2 by norm_num),
      ← exp_nat_mul, exp_log (show (0 : ℝ) < 2 by norm_num), exp_le_exp]
    have := log_pos one_lt_two
    nlinarith
  calc ∑ K ∈ (range (a + 1)).filter (fun K : ℕ => (K : ℝ) ≤ a * θ), binomWeight a (2 * θ) K
      ≤ ∑ K ∈ (range (a + 1)).filter (fun K : ℕ => (K : ℝ) ≤ a * θ),
          binomWeight a (2 * θ) K * (exp (log 2 * (a * θ)) / 2 ^ K) := by
        refine sum_le_sum fun K hK => ?_
        have := hm K (mem_filter.1 hK).2
        nlinarith [hw K]
    _ ≤ ∑ K ∈ range (a + 1), binomWeight a (2 * θ) K * (exp (log 2 * (a * θ)) / 2 ^ K) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun K _ _ =>
          mul_nonneg (hw K) (by positivity)
    _ = exp (log 2 * (a * θ)) * binomWeight a θ 0 := by
        rw [binomWeight_eq_sum a 0 θ, mul_sum]
        refine sum_congr rfl fun K _ => ?_
        simp only [Nat.choose_zero_right, Nat.cast_one]
        ring
    _ = exp (log 2 * (a * θ)) * (1 - θ) ^ a := by simp [binomWeight]
    _ ≤ exp (log 2 * (a * θ)) * exp (-θ) ^ a := by
        refine mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) ?_ a) (exp_pos _).le
        linarith [add_one_le_exp (-θ)]
    _ = exp ((log 2 - 1) * (a * θ)) := by
        rw [← exp_nat_mul, ← exp_add]; ring_nf
    _ ≤ exp (-(a * θ) / 4) := by
        rw [exp_le_exp]
        have : 0 ≤ (a : ℝ) * θ := by positivity
        nlinarith [log_two_lt_d9]

/-! ### The atom bound -/

/-- `exp (-x / 4) ≤ 1 / √x` for `x > 0`. -/
theorem exp_neg_div_four_le (x : ℝ) (hx : 0 < x) : exp (-x / 4) ≤ 1 / √x := by
  have hs : 0 < √x := sqrt_pos.2 hx
  have hsq : √x ^ 2 = x := sq_sqrt hx.le
  have h1 : √x ≤ exp (x / 4) := by
    have := add_one_le_exp (x / 4)
    nlinarith [sq_nonneg (√x - 2)]
  rw [show -x / 4 = -(x / 4) by ring, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hs h1

/-- The atom bound for `0 < θ ≤ 1 / 2`: `binomWeight a θ k ≤ 2 / √(a θ)`. -/
theorem binomWeight_le_of_le_half (a k : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2)
    (ha : 1 ≤ a) : binomWeight a θ k ≤ 2 / √(a * θ) := by
  set x : ℝ := a * θ with hx_def
  have hx : 0 < x := mul_pos (by exact_mod_cast ha) h0
  have hs : 0 < √x := sqrt_pos.2 hx
  have hw : ∀ K, 0 ≤ binomWeight a (2 * θ) K := fun K =>
    binomWeight_nonneg a K (by linarith) (by linarith)
  have hg0 : ∀ K : ℕ, 0 ≤ (K.choose k : ℝ) / 2 ^ K := fun K => by positivity
  have hg1 : ∀ K : ℕ, (K.choose k : ℝ) / 2 ^ K ≤ 1 := fun K => by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.choose_le_two_pow K k
  rw [binomWeight_eq_sum, ← sum_filter_add_sum_filter_not _ (fun K : ℕ => (K : ℝ) ≤ x)]
  have hA : ∑ K ∈ (range (a + 1)).filter (fun K : ℕ => (K : ℝ) ≤ x),
      binomWeight a (2 * θ) K * ((K.choose k : ℝ) / 2 ^ K) ≤ 1 / √x := by
    refine le_trans ?_ ((sum_binomWeight_le_half a h0.le h1).trans (exp_neg_div_four_le x hx))
    exact sum_le_sum fun K _ => mul_le_of_le_one_right (hw K) (hg1 K)
  have hB : ∑ K ∈ (range (a + 1)).filter (fun K : ℕ => ¬ (K : ℝ) ≤ x),
      binomWeight a (2 * θ) K * ((K.choose k : ℝ) / 2 ^ K) ≤ 1 / √x := by
    calc ∑ K ∈ (range (a + 1)).filter (fun K : ℕ => ¬ (K : ℝ) ≤ x),
          binomWeight a (2 * θ) K * ((K.choose k : ℝ) / 2 ^ K)
        ≤ ∑ K ∈ (range (a + 1)).filter (fun K : ℕ => ¬ (K : ℝ) ≤ x),
            binomWeight a (2 * θ) K * (1 / √x) := by
          refine sum_le_sum fun K hK => mul_le_mul_of_nonneg_left ?_ (hw K)
          have hKx : x < (K : ℝ) + 1 := by linarith [not_le.1 (mem_filter.1 hK).2]
          exact (choose_div_two_pow_le K k).trans
            (one_div_le_one_div_of_le hs (sqrt_le_sqrt hKx.le))
      _ ≤ ∑ K ∈ range (a + 1), binomWeight a (2 * θ) K * (1 / √x) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun K _ _ =>
            mul_nonneg (hw K) (by positivity)
      _ = 1 / √x := by rw [← sum_mul, sum_binomWeight, one_mul]
  calc _ ≤ 1 / √x + 1 / √x := add_le_add hA hB
    _ = 2 / √x := by ring

/-- `model lem::tails`: for `a ≥ 1` and `0 < θ < 1`, the largest point mass of the binomial
law with parameters `a, θ` is at most `2 / √(a θ (1 - θ))`. -/
theorem binomial_atom_le (a k : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (ha : 1 ≤ a) :
    (a.choose k : ℝ) * θ ^ k * (1 - θ) ^ (a - k) ≤ 2 / √(a * θ * (1 - θ)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hpos : 0 < (a : ℝ) * θ * (1 - θ) := by
    have : 0 < 1 - θ := by linarith
    positivity
  have hs : 0 < √((a : ℝ) * θ * (1 - θ)) := sqrt_pos.2 hpos
  change binomWeight a θ k ≤ _
  rcases le_total θ (1 / 2) with hθ | hθ
  · refine (binomWeight_le_of_le_half a k h0 hθ ha).trans ?_
    refine div_le_div_of_nonneg_left (by norm_num) hs (sqrt_le_sqrt ?_)
    nlinarith
  · rcases lt_or_ge a k with hak | hka
    · rw [binomWeight_of_lt θ hak]; positivity
    rw [binomWeight_symm θ hka]
    refine (binomWeight_le_of_le_half a (a - k) (by linarith) (by linarith) ha).trans ?_
    refine div_le_div_of_nonneg_left (by norm_num) hs (sqrt_le_sqrt ?_)
    nlinarith

/-- The atom bound for Mathlib's binomial law `Bin(a, p)`. -/
theorem binomial_real_singleton_le (a k : ℕ) (p : unitInterval) (h0 : 0 < (p : ℝ))
    (h1 : (p : ℝ) < 1) (ha : 1 ≤ a) :
    (ProbabilityTheory.binomial a p).real {k} ≤ 2 / √(a * p * (1 - p)) := by
  rw [ProbabilityTheory.binomial_real_singleton]
  exact binomial_atom_le a k h0 h1 ha

end GraphLinear.Atom
