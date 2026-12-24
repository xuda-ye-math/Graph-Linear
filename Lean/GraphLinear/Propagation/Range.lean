import GraphLinear.Propagation.Compare
import GraphLinear.Propagation.Ranges
import GraphLinear.Random.BlockCount
import GraphLinear.Refine.Main

/-!
# Success of the selection, the edge count and the iteration of the contraction

propagation def::range. In the dense range `D ℓ ≤ n p`, `p ≤ 3/4`, the selection succeeds
(refinement thm::selection) and the graph has at least `n² p / 8` edges (model lem::tails),
outside a negligible event. The edge count fails with probability at most `exp(-n/7)` for every
`n ≥ 2`.

The deterministic half of propagation lem::high and lem::half. The halving inequalities
`x_{i+1} ≤ max(L, x_i / 2)` for `i < N` give `x_i ≤ L + 2^{-i} x_0` (in integers: the excess
over `L` at least halves), hence `x_N ≤ L` once `x_0 < 2^N`, and `∑_{i<N} x_i ≤ N L + 2 x_0`.
Applied to the active sets with `N = b`, `b L ≤ n` and `|S_0| ≤ δ n`: on the high range
`|S| ≤ L` and `∑_{i<b} |S_{i-1}| ≤ 4 n`; on the intermediate range, applied inside the auxiliary
core and with `b |U| ≤ n`, `|S \ U| ≤ L` and `∑_{i<b} |S_{i-1}| ≤ 4 n`.
-/

namespace GraphLinear.Propagation

open Finset Real Scales GraphLinear.Random GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-! ### def::range -/

/-- def::range, the edge count: for `n ≥ 2` in the dense range, `m < n² p / 8` has probability
at most `exp(-n/7)`. The steps: `n² p / 8 ≤ p C(n,2) / 2` for `n ≥ 2`, the binomial lower tail
`exp(-p C(n,2) / 7)`, and `p C(n,2) ≥ D ℓ (n-1)/2 ≥ n`. -/
theorem edges_lower {p : ℝ} (hn : 2 ≤ n) (hp : DenseRange n p) :
    prob n p {G : Graph n | (G.edgeSet.ncard : ℝ) < n ^ 2 * p / 8} ≤ exp (-(1 / 7) * n) := by
  have hp0 : 0 ≤ p := hp.nonneg
  have hp1 : p ≤ 1 := hp.le_one
  have hN : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hDl : (2 : ℝ) * 10 ^ 15 ≤ n * p := hp.le_mul
  have hnp : (0 : ℝ) ≤ n * p := by linarith
  calc prob n p {G : Graph n | (G.edgeSet.ncard : ℝ) < n ^ 2 * p / 8}
      ≤ prob n p {G : Graph n | (G.edgeSet.ncard : ℝ) ≤ p * n.choose 2 / 2} := by
        refine prob_mono hp0 hp1 fun G hG => ?_
        have hG' : (G.edgeSet.ncard : ℝ) < n ^ 2 * p / 8 := hG
        show (G.edgeSet.ncard : ℝ) ≤ p * n.choose 2 / 2
        rw [hN]
        nlinarith [mul_nonneg hnp (show (0 : ℝ) ≤ n - 2 by linarith)]
    _ ≤ exp (-(p * n.choose 2) / 7) := prob_ncard_le_half_mean hp0 hp1
    _ ≤ exp (-(1 / 7) * n) := by
        rw [exp_le_exp, hN]
        nlinarith [mul_le_mul_of_nonneg_right hDl (show (0 : ℝ) ≤ n - 1 by linarith)]

/-- def::range: `m ≥ n² p / 8` outside a negligible event. -/
theorem range_edges (j : ℕ) : Negligible j DenseRange fun n p =>
    prob n p {G : Graph n | (G.edgeSet.ncard : ℝ) < n ^ 2 * p / 8} :=
  (negligible_exp_neg_mul j DenseRange (by norm_num : (0 : ℝ) < 1 / 7)).mono 2
    fun _ hn _ hp => edges_lower hn hp

/-- def::range: in the dense range (both the high and the intermediate range) the selection
succeeds and `m ≥ n² p / 8`, outside a negligible event (refinement thm::selection, model
lem::tails). -/
theorem range_good (j : ℕ) : Negligible j DenseRange fun n p =>
    prob n p {G : Graph n | selection G = none ∨ (G.edgeSet.ncard : ℝ) < n ^ 2 * p / 8} := by
  refine ((negligible_selection_fail j).add (range_edges j)).mono 0 fun n _ p hp => ?_
  have hp' : DenseRange n p := hp
  exact prob_union_le hp'.nonneg hp'.le_one _ _

/-! ### Iterating the contraction -/

/-- The halving inequalities `x (i + 1) ≤ max(L, x i / 2)` for `i < N`. -/
def Halves (L : ℕ) (x : ℕ → ℕ) (N : ℕ) : Prop := ∀ i < N, x (i + 1) ≤ L ∨ 2 * x (i + 1) ≤ x i

variable {Lb N : ℕ} {x : ℕ → ℕ}

/-- The excess over `L` at least halves. -/
theorem Halves.excess (h : Halves Lb x N) {i : ℕ} (hi : i < N) :
    2 * (x (i + 1) - Lb) ≤ x i - Lb := by
  rcases h i hi with h1 | h1 <;> omega

theorem Halves.pow_mul_excess (h : Halves Lb x N) : ∀ i ≤ N, 2 ^ i * (x i - Lb) ≤ x 0 - Lb
  | 0, _ => by simp
  | i + 1, hi => by
    have h1 := h.excess (show i < N by omega)
    have ih := h.pow_mul_excess i (by omega)
    calc 2 ^ (i + 1) * (x (i + 1) - Lb) = 2 ^ i * (2 * (x (i + 1) - Lb)) := by ring
      _ ≤ 2 ^ i * (x i - Lb) := Nat.mul_le_mul_left _ h1
      _ ≤ x 0 - Lb := ih

/-- Iteration: `x i ≤ max(L, 2^{-i} x 0)`; in particular `x N ≤ L` once `x 0 < 2^N`. -/
theorem Halves.last_le (h : Halves Lb x N) (h0 : x 0 < 2 ^ N) : x N ≤ Lb := by
  have h1 := h.pow_mul_excess N le_rfl
  by_contra hc
  have hpos : 1 ≤ x N - Lb := by omega
  have h2 : 2 ^ N ≤ 2 ^ N * (x N - Lb) := Nat.le_mul_of_pos_right _ hpos
  omega

theorem Halves.sum_excess (h : Halves Lb x N) :
    ∀ M ≤ N, ∑ i ∈ range M, (x i - Lb) + 2 * (x M - Lb) ≤ 2 * (x 0 - Lb)
  | 0, _ => by simp
  | M + 1, hM => by
    rw [sum_range_succ]
    have h1 := h.excess (show M < N by omega)
    have ih := h.sum_excess M (by omega)
    omega

/-- Summation: `∑_{i<N} x i ≤ N L + 2 x 0`. -/
theorem Halves.sum_le (h : Halves Lb x N) : ∑ i ∈ range N, x i ≤ N * Lb + 2 * x 0 := by
  have h1 := h.sum_excess N le_rfl
  have h2 : ∑ i ∈ range N, x i ≤ ∑ i ∈ range N, ((x i - Lb) + Lb) :=
    sum_le_sum fun i _ => by omega
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at h2
  have h3 : N * Lb = Lb * N := mul_comm _ _
  omega

/-- Eventually `b L ≤ n`. -/
theorem exists_b_mul_L_le (j : ℕ) : ∃ N₀ : ℕ, ∀ n ≥ N₀, b n * L j n ≤ n := by
  obtain ⟨N₀, hN₀⟩ := exists_b_pow_le (j + 4)
  refine ⟨N₀, fun n hn => ?_⟩
  have h : b n * L j n = b n ^ (j + 4) := by rw [L]; ring
  rw [h]
  exact_mod_cast hN₀ n hn

/-- `|U| ≤ n / b⁴` gives `b |U| ≤ n`. -/
theorem b_mul_le_of_le_div {u : ℕ} (h : (u : ℝ) ≤ n / (b n : ℝ) ^ 4) : b n * u ≤ n := by
  have hb : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
  have hb4 : (b n : ℝ) ≤ (b n : ℝ) ^ 4 := le_self_pow₀ hb (by norm_num)
  have hpos : (0 : ℝ) < (b n : ℝ) ^ 4 := by positivity
  have key : (b n : ℝ) * u ≤ n :=
    calc (b n : ℝ) * u ≤ (b n : ℝ) ^ 4 * u := mul_le_mul_of_nonneg_right hb4 (Nat.cast_nonneg u)
      _ ≤ (b n : ℝ) ^ 4 * (n / (b n : ℝ) ^ 4) := mul_le_mul_of_nonneg_left h hpos.le
      _ = n := by field_simp
  exact_mod_cast key

variable {G : Graph n} {c : Fin n → ℕ}

/-- lem::high, the deterministic consequences: the contraction for `i < b` gives `|S| ≤ L` and,
with `b L ≤ n`, `∑_{i<b} |S_{i-1}| ≤ n + b L + 2 |S_0| ≤ 4 n`. -/
theorem high_consequence (hc : selection G = some c) {Lb : ℕ}
    (h : Halves Lb (fun i => #(Sset G c (i + 1))) (b n)) (hbL : b n * Lb ≤ n) :
    #(finalSet G c) ≤ Lb ∧ activeSum G c ≤ 4 * n := by
  have h0 : #(Sset G c 1) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hpow : n < 2 ^ b n := by have := add_two_le_two_pow_b n; omega
  refine ⟨?_, ?_⟩
  · rw [finalSet_eq]
    exact h.last_le (by simpa using h0.trans_lt hpow)
  · have hs := h.sum_le
    have ha := activeSum_le G c
    have hδ := card_Sset_le hc (le_refl 1)
    simp only [zero_add] at hs
    linarith

/-- lem::half, the deterministic consequences: the contraction inside `B` for `i < b` gives
`|S \ U| = |B ∩ S_b| ≤ L` and, with `b |U| ≤ n` and `b L ≤ n`,
`∑_{i<b} |S_{i-1}| ≤ n + b |U| + b L + 2 |S_0| ≤ 4 n`. -/
theorem half_consequence (hc : selection G = some c) {p : ℝ} {Lb : ℕ}
    (h : Halves Lb (fun i => #(auxCore G p ∩ Sset G c (i + 1))) (b n))
    (hU : b n * #(exterior G p) ≤ n) (hbL : b n * Lb ≤ n) :
    #(finalSet G c \ exterior G p) ≤ Lb ∧ activeSum G c ≤ 4 * n := by
  have h0 : #(auxCore G p ∩ Sset G c 1) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hpow : n < 2 ^ b n := by have := add_two_le_two_pow_b n; omega
  have hsd : finalSet G c \ exterior G p = auxCore G p ∩ Sset G c (b n + 1) := by
    ext v
    simp [exterior, finalSet_eq, and_comm]
  refine ⟨?_, ?_⟩
  · rw [hsd]
    exact h.last_le (by simpa using h0.trans_lt hpow)
  · have hs := h.sum_le
    have ha := activeSum_le G c
    have hsplit : ∀ i, #(Sset G c (i + 1)) ≤
        #(exterior G p) + #(auxCore G p ∩ Sset G c (i + 1)) := fun i => by
      refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
      by_cases hvB : v ∈ auxCore G p
      · exact mem_union_right _ (mem_inter.2 ⟨hvB, hv⟩)
      · exact mem_union_left _ (mem_sdiff.2 ⟨mem_univ v, hvB⟩)
    have hsum : ∑ i ∈ range (b n), #(Sset G c (i + 1)) ≤
        b n * #(exterior G p) + ∑ i ∈ range (b n), #(auxCore G p ∩ Sset G c (i + 1)) := by
      calc ∑ i ∈ range (b n), #(Sset G c (i + 1))
          ≤ ∑ i ∈ range (b n), (#(exterior G p) + #(auxCore G p ∩ Sset G c (i + 1))) :=
            sum_le_sum fun i _ => hsplit i
        _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
    have hδ := card_Sset_le hc (le_refl 1)
    have hBS : #(auxCore G p ∩ Sset G c 1) ≤ #(Sset G c 1) := card_le_card inter_subset_right
    simp only [zero_add] at hs
    linarith

end GraphLinear.Propagation
