import GraphLinear.Isolation.Lipschitz
import GraphLinear.Isolation.Growth
import GraphLinear.Samples.Marks

/-!
# Isolation: `lem::third`, the components

`isolation lem::third`, the second half (probability over the third sample): for a matrix `B`
symmetric on `V` with all degrees at most `8 L`, except with probability `exp (-L / 2)`,
`max_x b_x ≤ L` and `∑_x f_a(b_x) ≤ K n` (`third_components`), assembled from the maximum
(step T6), the mean and the bounded differences of the truncated cost (step T7) and the growth
estimate `third_growth`. The stage form `third_components_stage` states the same bound for the
four marks when the matrix is a function of the samples other than the third.
-/

namespace GraphLinear

open Finset

namespace Isolation

open Blocks Samples Components Scales

open Probe ProbeRun

variable {n : ℕ}

variable {B : Mat n} {V : Finset (Fin n)}

/-- The growth estimates of `lem::third`: for large `n`, `n (1/5)^(L+1)` (the maximum) and
`exp (-2 n / h²)` (the bounded differences at excess `n`, with
`h = lipT a j (8 L) L = n^{o(1)}`) add up to at most `exp (-L / 2)`. -/
theorem third_growth (a j : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (n : ℝ) * (1 / 5 : ℝ) ^ (L j n + 1) +
      Real.exp (-2 * (n : ℝ) ^ 2 / (n * (lipT a j (8 * L j n) (L j n) : ℝ) ^ 2)) ≤
        Real.exp (-(1 / 2) * L j n) := by
  have hsub : Subpoly (fun n => (162 : ℝ) ^ 2 * ((L j n : ℝ) ^ 7 * (f a j (L j n) : ℝ) ^ 2)) :=
    (Subpoly.const _).mul (((subpoly_L j).pow (fun n => Nat.cast_nonneg _) 7).mul
      ((subpoly_f_L a j j).pow (fun n => Nat.cast_nonneg _) 2)
      (fun n => by positivity)) (fun n => by positivity)
  obtain ⟨N, hN⟩ := hsub.mul_le_self (C := 1) zero_le_one
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN' := hN n ((le_max_left _ _).trans hn)
  have hL1 : 1 ≤ L j n := one_le_L j n
  have hL1' : (1 : ℝ) ≤ L j n := by exact_mod_cast hL1
  -- the Lipschitz constant is at most `162 L³ f_a(L)`
  have hlip : lipT a j (8 * L j n) (L j n) ≤ 162 * (L j n ^ 3 * f a j (L j n)) := by
    unfold lipT
    have h0 : f a j 0 ≤ f a j (L j n) := f_mono a j (Nat.zero_le _)
    have h1 : 1 + 8 * L j n ≤ 9 * L j n := by omega
    have h2 : f a j 0 ≤ 9 * L j n * (L j n * f a j (L j n)) := by
      refine h0.trans ?_
      calc f a j (L j n) = 1 * (1 * f a j (L j n)) := by ring
        _ ≤ 9 * L j n * (L j n * f a j (L j n)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hL1)
    calc (1 + 8 * L j n) * (f a j 0 + (1 + 8 * L j n) * (L j n * f a j (L j n)))
        ≤ 9 * L j n * (9 * L j n * (L j n * f a j (L j n)) +
            9 * L j n * (L j n * f a j (L j n))) :=
          Nat.mul_le_mul h1 (Nat.add_le_add h2 (Nat.mul_le_mul_right _ h1))
      _ = 162 * (L j n ^ 3 * f a j (L j n)) := by ring
  have hlip' : (lipT a j (8 * L j n) (L j n) : ℝ) ≤ 162 * ((L j n : ℝ) ^ 3 * f a j (L j n)) := by
    exact_mod_cast hlip
  have hpos : (0 : ℝ) < lipT a j (8 * L j n) (L j n) := by
    have : 0 < lipT a j (8 * L j n) (L j n) :=
      Nat.mul_pos (by omega) (Nat.add_pos_left (f_pos a j 0) _)
    exact_mod_cast this
  have hle : (L j n : ℝ) * (lipT a j (8 * L j n) (L j n) : ℝ) ^ 2 ≤ n := by
    refine le_trans ?_ (le_trans (le_of_eq (one_mul _).symm) hN')
    have h3 : (lipT a j (8 * L j n) (L j n) : ℝ) ^ 2 ≤
        (162 * ((L j n : ℝ) ^ 3 * f a j (L j n))) ^ 2 :=
      pow_le_pow_left₀ hpos.le hlip' 2
    calc (L j n : ℝ) * (lipT a j (8 * L j n) (L j n) : ℝ) ^ 2
        ≤ (L j n : ℝ) * (162 * ((L j n : ℝ) ^ 3 * f a j (L j n))) ^ 2 :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = 162 ^ 2 * ((L j n : ℝ) ^ 7 * (f a j (L j n) : ℝ) ^ 2) := by ring
  have p1 : (n : ℝ) * (1 / 5 : ℝ) ^ (L j n + 1) ≤ 1 / 2 * Real.exp (-(1 / 2) * L j n) := by
    rw [pow_succ]
    exact pow_tail_le (le_two_pow_L j n) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have p2 := exp_diff_le hpos hn0 hL1' hle
  linarith

/-- **`isolation lem::third`, the components** (probability over the third sample; everything
else fixed). For every `a` there are `c > 0`, `K`, `N₀` such that for `n ≥ N₀` and every matrix
`B` symmetric on `V` with all degrees at most `8 L`: except with probability `exp (-c L)`,
`max_x b_x ≤ L` and `∑_x f_a(b_x) ≤ K n`. (Here `c = 1/2`.) -/
theorem third_components (a j : ℕ) :
    ∃ (c : ℝ) (K N₀ : ℕ), 0 < c ∧ ∀ n ≥ N₀, ∀ (B : Mat n) (V : Finset (Fin n)),
      IsSymmOn B V → (∀ x ∈ V, mdegOn B V x ≤ 8 * L j n) →
      sampleProb {M : Sample n | (∃ x, L j n < bOf B V M x) ∨
        K * n < ∑ x ∈ V, f a j (bOf B V M x)} ≤ Real.exp (-c * L j n) := by
  obtain ⟨K₀, hK₀⟩ := Disparity.Weights.exists_f_le_two_pow a j
  obtain ⟨N₀, hN₀⟩ := third_growth a j
  refine ⟨1 / 2, 2 * K₀ + 1, max N₀ 1, by norm_num, fun n hn B V hB hΔ => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hE := expect_truncSum_le hB a j (L j n) (K₀ := (K₀ : ℝ))
    (fun t => by exact_mod_cast hK₀ t)
  have hsub : {M : Sample n | (∃ x, L j n < bOf B V M x) ∨
      (2 * K₀ + 1) * n < ∑ x ∈ V, f a j (bOf B V M x)} ⊆
      {M | ∃ x, L j n < bOf B V M x} ∪
        {M | sampleExpect (truncSum a j (L j n) B V) + n < truncSum a j (L j n) B V M} := by
    intro M hM
    by_cases hmax : ∃ x, L j n < bOf B V M x
    · exact Or.inl hmax
    · refine Or.inr ?_
      have hsum : (2 * K₀ + 1) * n < ∑ x ∈ V, f a j (bOf B V M x) := hM.resolve_left hmax
      have heq : ∑ x ∈ V, trunc a j (L j n) (bOf B V M x) = ∑ x ∈ V, f a j (bOf B V M x) :=
        sum_congr rfl fun x _ => trunc_of_le (not_lt.1 fun h => hmax ⟨x, h⟩)
      have hZ : ((2 * K₀ + 1) * n : ℝ) < truncSum a j (L j n) B V M := by
        unfold truncSum
        rw [heq]
        exact_mod_cast hsum
      show sampleExpect (truncSum a j (L j n) B V) + n < truncSum a j (L j n) B V M
      linarith
  refine (sampleProb_mono hsub).trans ((sampleProb_union_le _ _).trans ?_)
  refine (add_le_add (prob_bOf_gt hB (L j n)) (prob_truncSum_gt hB hΔ a j (L j n) hn0)).trans ?_
  exact hN₀ n ((le_max_left _ _).trans hn)

/-- **`isolation lem::third`, the components, as a stage of the marks**: `Bof M` is the
reference matrix, a function of the marks that does not depend on the third sample (number
`2`); outside the bad event `Bad` it is symmetric on `V` with all degrees at most `8 L`. Then
`max_x b_x > L` or `∑_x f_a(b_x) > K n` has probability at most `Pr(Bad) + exp (-c L)`. -/
theorem third_components_stage (a j : ℕ) :
    ∃ (c : ℝ) (K N₀ : ℕ), 0 < c ∧ ∀ n ≥ N₀, ∀ (Bof : Marks n → Mat n) (V : Finset (Fin n))
      (Bad : Set (Marks n)) (ε : ℝ),
      (∀ (M : Marks n) (N : Sample n), Bof (Function.update M 2 N) = Bof M) →
      markProb Bad ≤ ε →
      (∀ M, M ∉ Bad → IsSymmOn (Bof M) V ∧ ∀ x ∈ V, mdegOn (Bof M) V x ≤ 8 * L j n) →
      markProb {M : Marks n | (∃ x, L j n < bOf (Bof M) V (M 2) x) ∨
        K * n < ∑ x ∈ V, f a j (bOf (Bof M) V (M 2) x)} ≤ ε + Real.exp (-c * L j n) := by
  obtain ⟨c, K, N₀, hc, h⟩ := third_components a j
  refine ⟨c, K, N₀, hc, fun n hn Bof V Bad ε hinv hBad hgood => ?_⟩
  refine markProb_le_stage 2 _ Bad (Real.exp_pos _).le hBad fun M hM => ?_
  have h1 := h n hn (Bof M) V (hgood M hM).1 (hgood M hM).2
  refine le_trans (le_of_eq ?_) h1
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, hinv, Function.update_self]

end Isolation

end GraphLinear
