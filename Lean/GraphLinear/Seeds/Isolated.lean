import GraphLinear.Random.Degree
import GraphLinear.Random.Exposure
import GraphLinear.Random.Negligible
import GraphLinear.Seeds.Asymptotics
import GraphLinear.Seeds.Exposure

/-!
# Many possible leaves (`seeds lem::isolated`)

On the sparse range, the set `I` of vertices isolated outside the core has at least
`n e^(-2Dℓ)/2` elements outside a negligible event. Every isolated vertex of `G` lies in `I`; the
number `X` of isolated vertices has mean `n (1 - p)^(n-1) ≥ n e^(-2Dℓ)` (for `p ≤ 1/2`), and
Finner's inequality for the stars with `g_v = 2^(-X_v/2)` gives `E 2^(-X/2) ≤ e^(-E X/4)`, so by
Markov `P(X ≤ E X/2) ≤ exp(-(1 - ln 2) E X/4)`, the paper's bound.

Finner's inequality for two-fold covers is the open step of `IsolatedSteps`.
-/

namespace GraphLinear.Seeds

open Finset Real Scales GraphLinear.Random Decomp Kernel
open scoped Classical

variable {n : ℕ}

/-- The number `X` of isolated vertices of `G`. -/
noncomputable def isolCount (G : Graph n) : ℕ := #(univ.filter fun v => ∀ w, ¬ G.Adj v w)

/-- `seeds lem::isolated`, step 1: `|I| ≥ X` (an isolated vertex is outside the core, whose
vertices have two core neighbours, and isolated outside it). -/
theorem isolCount_le (G : Graph n) : isolCount G ≤ #(isoSet G) := by
  refine card_le_card fun v hv => ?_
  have hv' : ∀ w, ¬ G.Adj v w := (mem_filter.mp hv).2
  refine mem_isoSet.mpr ⟨fun hc => ?_, fun w _ => hv' w⟩
  have h2 := two_le_coreDeg G hc
  have h3 := coreDeg_le_degree G v
  have h0 : G.degree v = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    exact hv' w ((G.mem_neighborFinset v w).mp hw)
  omega

/-- A vertex is isolated with probability `(1 - p)^(n - 1)`. -/
theorem prob_isolated {p : ℝ} (v : Fin n) :
    prob n p {G | ∀ w, ¬ G.Adj v w} = (1 - p) ^ (n - 1) := by
  have hset : {G : Graph n | ∀ w, ¬ G.Adj v w} = {G | (G.neighborSet v).ncard = 0} := by
    ext G
    simp only [Set.mem_ofPred_eq]
    rw [Set.ncard_eq_zero]
    constructor
    · intro h
      ext w
      simp [h w]
    · intro h w hw
      have : w ∈ G.neighborSet v := hw
      rw [h] at this
      exact this
  rw [hset, prob_degree_eq]
  simp

/-- `seeds lem::isolated`, step 2: `E X = n (1 - p)^(n - 1)`. -/
theorem expect_isolCount (p : ℝ) :
    expect n p (fun G => (isolCount G : ℝ)) = n * (1 - p) ^ (n - 1) := by
  have h : ∀ G : Graph n, (isolCount G : ℝ) =
      ∑ v, ({G : Graph n | ∀ w, ¬ G.Adj v w}).indicator 1 G := fun G => by
    rw [isolCount, card_filter]
    push_cast
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : ∀ w, ¬ G.Adj v w <;> simp [hv]
  rw [expect_congr h, expect_sum]
  simp only [← prob_def, prob_isolated]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `seeds lem::isolated`, step 3: `E X ≥ n e^(-2Dℓ)` for large `n` on the sparse range:
`p ≤ 1/2` (`exists_le_half`), so `1 - p ≥ e^(-2p)` and `(1 - p)^(n-1) ≥ e^(-2np) ≥ e^(-2Dℓ)`. -/
theorem exp_le_isolMean (D : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, SparseRange D n p →
      (n : ℝ) * exp (-2 * D * ℓ n) ≤ n * (1 - p) ^ (n - 1) := by
  obtain ⟨N, hN⟩ := exists_le_half D
  refine ⟨N, fun n hn p hp => ?_⟩
  have hhalf := hN n hn p hp
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have h1 : exp (-2 * p) ^ (n - 1) ≤ (1 - p) ^ (n - 1) :=
    pow_le_pow_left₀ (exp_pos _).le (exp_neg_two_mul_le hp.1 hhalf) _
  have h2 : exp (-2 * D * ℓ n) ≤ exp (-2 * p) ^ (n - 1) := by
    rw [← Real.exp_nat_mul, exp_le_exp]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have h0 : (0 : ℝ) ≤ D * ℓ 0 := by simpa using hp.2.2
      simp only [Nat.zero_sub, Nat.cast_zero, zero_mul]
      linarith
    · have hc : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hpos]; simp
      rw [hc]
      nlinarith [hp.1, hp.2.2]
  exact h2.trans h1

/-- The stars cover every pair of vertices at most twice. -/
theorem card_filter_starGraph_adj_le (u w : Fin n) :
    #(univ.filter fun v => (starGraph v).Adj u w) ≤ 2 := by
  refine (card_le_card fun v hv => ?_).trans (card_le_two (a := u) (b := w))
  simp only [mem_filter, mem_univ, true_and, starGraph, SimpleGraph.fromEdgeSet_adj,
    Set.mem_ofPred_eq, Sym2.mem_iff] at hv
  rcases hv.1 with rfl | rfl <;> simp

/-- The open step of `seeds lem::isolated`. -/
structure IsolatedSteps : Prop where
  /-- Finner's inequality for two-fold covers (`seeds lem::isolated`, step 4): if the
  nonnegative functions `g i` are determined by the blocks `K i` and every pair of vertices lies
  in at most two of the blocks, then `E ∏ g_i ≤ ∏ (E g_i²)^(1/2)`. Proof: integrate one pair at
  a time (`expectOn` with a one-pair block, `expect_expectOn`, `DeterminedBy.expectOn`,
  `expectOn_sup_mul`), with Cauchy–Schwarz on the at most two factors that contain the pair;
  the new factors `(E_e g_i²)^(1/2)` are determined by the smaller blocks `K i` minus the pair,
  so the statement is its own induction hypothesis. -/
  expect_prod_le_of_cover : ∀ {n : ℕ} {ι : Type} (s : Finset ι) (K : ι → Graph n) {p : ℝ},
    0 ≤ p → p ≤ 1 → ∀ g : ι → Graph n → ℝ, (∀ i G, 0 ≤ g i G) →
    (∀ i ∈ s, DeterminedBy (K i) (g i)) →
    (∀ u w : Fin n, #(s.filter fun i => (K i).Adj u w) ≤ 2) →
    expect n p (fun G => ∏ i ∈ s, g i G) ≤ ∏ i ∈ s, √(expect n p fun G => g i G ^ 2)

namespace IsolatedSteps

variable (hI : IsolatedSteps)
include hI

/-- `seeds lem::isolated`, step 4 (Finner's inequality for stars): for nonnegative functions
`g v` of the pairs at `v`, `E ∏ g_v ≤ ∏ (E g_v²)^(1/2)`. -/
theorem expect_prod_star_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : Fin n → Graph n → ℝ)
    (hg0 : ∀ v G, 0 ≤ g v G) (hg : ∀ v, DeterminedBy (starGraph v) (g v)) :
    expect n p (fun G => ∏ v, g v G) ≤ ∏ v, √(expect n p fun G => g v G ^ 2) :=
  hI.expect_prod_le_of_cover univ starGraph hp0 hp1 g hg0 (fun v _ => hg v)
    card_filter_starGraph_adj_le

/-- `seeds lem::isolated`, step 5 (the paper's choice `g_v = 2^(-X_v/2)`):
`E 2^(-X/2) ≤ ∏ (1 - P(X_v = 1)/2)^(1/2) ≤ e^(-E X / 4)`. -/
theorem expect_inv_sqrt_two_pow_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expect n p (fun G => (√2)⁻¹ ^ isolCount G) ≤ exp (-(n * (1 - p) ^ (n - 1)) / 4) := by
  set g : Fin n → Graph n → ℝ := fun v G => if ∀ w, ¬ G.Adj v w then (√2)⁻¹ else 1 with hg
  have hprod : ∀ G : Graph n, (√2)⁻¹ ^ isolCount G = ∏ v, g v G := fun G => by
    rw [isolCount, ← prod_const, prod_filter]
  have hg0 : ∀ v G, 0 ≤ g v G := fun v G => by
    simp only [hg]
    split_ifs <;> positivity
  have hdet : ∀ v, DeterminedBy (starGraph v) (g v) := by
    intro v G H hGH
    rw [inf_eq_inf_iff] at hGH
    have key : ∀ w, G.Adj v w ↔ H.Adj v w := fun w => by
      by_cases hw : v = w
      · subst hw
        simp
      · exact hGH v w (by simp [starGraph, hw])
    simp only [hg, key]
  have hq0 : 0 ≤ (1 - p) ^ (n - 1) := pow_nonneg (by linarith) _
  have hsq : ∀ v, expect n p (fun G => g v G ^ 2) = 1 - (1 - p) ^ (n - 1) / 2 := by
    intro v
    have hpt : ∀ G : Graph n, g v G ^ 2 =
        (fun _ => (1 : ℝ)) G - (fun G => 1 / 2 * ({G : Graph n | ∀ w, ¬ G.Adj v w}).indicator
          1 G) G := fun G => by
      simp only [hg]
      by_cases hv : ∀ w, ¬ G.Adj v w
      · rw [Set.indicator_of_mem (show G ∈ {G : Graph n | ∀ w, ¬ G.Adj v w} from hv)]
        split_ifs
        rw [inv_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      · rw [Set.indicator_of_notMem (show G ∉ {G : Graph n | ∀ w, ¬ G.Adj v w} from hv)]
        split_ifs
        norm_num
    rw [expect_congr hpt]
    rw [show (fun G => (fun _ => (1 : ℝ)) G - (fun G => 1 / 2 *
      ({G : Graph n | ∀ w, ¬ G.Adj v w}).indicator 1 G) G) = (fun _ => (1 : ℝ)) -
        (fun G => 1 / 2 * ({G : Graph n | ∀ w, ¬ G.Adj v w}).indicator 1 G) from rfl,
      Random.expect_sub, Random.expect_const, Random.expect_const_mul, ← prob_def,
      prob_isolated]
    ring
  have hle : ∀ v, √(expect n p fun G => g v G ^ 2) ≤ exp (-((1 - p) ^ (n - 1)) / 4) := by
    intro v
    rw [hsq v, show -((1 - p) ^ (n - 1)) / 4 = (-((1 - p) ^ (n - 1)) / 2) / 2 by ring,
      Real.exp_half]
    refine Real.sqrt_le_sqrt ?_
    linarith [add_one_le_exp (-((1 - p) ^ (n - 1)) / 2)]
  calc expect n p (fun G => (√2)⁻¹ ^ isolCount G)
      = expect n p (fun G => ∏ v, g v G) := expect_congr hprod
    _ ≤ ∏ v, √(expect n p fun G => g v G ^ 2) := hI.expect_prod_star_le hp0 hp1 g hg0 hdet
    _ ≤ ∏ _v : Fin n, exp (-((1 - p) ^ (n - 1)) / 4) := by
        gcongr with v
        exact hle v
    _ = exp (-(n * (1 - p) ^ (n - 1)) / 4) := by
        rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul]
        ring_nf

/-- `seeds lem::isolated`, step 6 (Markov): `P(X ≤ E X/2) ≤ exp(-(1 - ln 2) E X / 4)`. -/
theorem prob_isolCount_le_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob n p {G | (isolCount G : ℝ) ≤ n * (1 - p) ^ (n - 1) / 2} ≤
      exp (-(1 - log 2) * (n * (1 - p) ^ (n - 1)) / 4) := by
  set μ : ℝ := n * (1 - p) ^ (n - 1)
  have h5 := hI.expect_inv_sqrt_two_pow_le (n := n) hp0 hp1
  have hs : (√2)⁻¹ = exp (-(log 2 / 2)) := by
    rw [exp_neg, Real.exp_half, Real.exp_log two_pos]
  have hpow : ∀ k : ℕ, (√2)⁻¹ ^ k = exp (-(k * log 2) / 2) := by
    intro k; rw [hs, ← Real.exp_nat_mul]; ring_nf
  set a : ℝ := exp (-(log 2) * μ / 4)
  have ha : 0 < a := exp_pos _
  have hsub : {G : Graph n | (isolCount G : ℝ) ≤ μ / 2} ⊆
      {G | a ≤ (√2)⁻¹ ^ isolCount G} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [hpow, exp_le_exp]
    have : 0 < log 2 := log_pos one_lt_two
    nlinarith
  calc prob n p {G | (isolCount G : ℝ) ≤ μ / 2}
      ≤ prob n p {G | a ≤ (√2)⁻¹ ^ isolCount G} := prob_mono hp0 hp1 hsub
    _ ≤ expect n p (fun G => (√2)⁻¹ ^ isolCount G) / a :=
        prob_le_expect_div hp0 hp1 (fun G => by positivity) ha
    _ ≤ exp (-μ / 4) / a := div_le_div_of_nonneg_right h5 ha.le
    _ = exp (-(1 - log 2) * μ / 4) := by
        rw [← exp_sub]; ring_nf

end IsolatedSteps

/-- `seeds lem::isolated`, step 7: `b^(j+2) ≤ (1 - ln 2) n e^(-2Dℓ)/4` for large `n`
(`exists_pow_mul_exp_le` with `K = 2D`). -/
theorem isolated_threshold (j : ℕ) (D : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, (b n : ℝ) ^ (j + 2) ≤ (1 - log 2) * (n * exp (-2 * D * ℓ n)) / 4 := by
  obtain ⟨N, hN⟩ := exists_pow_mul_exp_le (j + 2) 1 (2 * D) (c := (1 - log 2) / 4)
    (by linarith [log_two_lt_d9])
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have he : exp (2 * D * (ℓ n : ℝ) ^ 1) * exp (-2 * D * ℓ n) = 1 := by
    rw [← exp_add]; simp
  have hpos : 0 < exp (-2 * D * ℓ n) := exp_pos _
  calc (b n : ℝ) ^ (j + 2) = (b n : ℝ) ^ (j + 2) * exp (2 * D * (ℓ n : ℝ) ^ 1) *
        exp (-2 * D * ℓ n) := by rw [mul_assoc, he, mul_one]
    _ ≤ (1 - log 2) / 4 * n * exp (-2 * D * ℓ n) := mul_le_mul_of_nonneg_right h hpos.le
    _ = (1 - log 2) * (n * exp (-2 * D * ℓ n)) / 4 := by ring

/-- `seeds lem::isolated`: on the sparse range, `|I| < n e^(-2Dℓ)/2` has negligible probability.
The paper's bound `exp(-(1 - ln 2) E X / 4)`; the outline's `exp(-(E X)²/(4n))` (Hoeffding) is
not used. -/
theorem IsolatedSteps.isolated (hI : IsolatedSteps) (j : ℕ) (D : ℝ) :
    Negligible j (SparseRange D) fun n p =>
      prob n p {G : Graph n | (#(isoSet G) : ℝ) < n * exp (-2 * D * ℓ n) / 2} := by
  obtain ⟨N₁, h₁⟩ := exp_le_isolMean D
  obtain ⟨N₂, h₂⟩ := isolated_threshold j D
  refine ⟨1, one_pos, max N₁ N₂, fun n hn p hp => ?_⟩
  have hμ := h₁ n (le_of_max_le_left hn) p hp
  have hb := h₂ n (le_of_max_le_right hn)
  have hl : 0 < 1 - log 2 := by linarith [log_two_lt_d9]
  calc prob n p {G : Graph n | (#(isoSet G) : ℝ) < n * exp (-2 * D * ℓ n) / 2}
      ≤ prob n p {G | (isolCount G : ℝ) ≤ n * (1 - p) ^ (n - 1) / 2} := by
        refine prob_mono hp.1 hp.2.1 fun G hG => ?_
        have h1 : (isolCount G : ℝ) ≤ #(isoSet G) := by exact_mod_cast isolCount_le G
        change (isolCount G : ℝ) ≤ n * (1 - p) ^ (n - 1) / 2
        have h2 : (#(isoSet G) : ℝ) < n * exp (-2 * D * ℓ n) / 2 := hG
        linarith
    _ ≤ exp (-(1 - log 2) * (n * (1 - p) ^ (n - 1)) / 4) :=
        hI.prob_isolCount_le_half hp.1 hp.2.1
    _ ≤ exp (-1 * (b n : ℝ) ^ (j + 2)) := by
        rw [exp_le_exp]
        nlinarith

end GraphLinear.Seeds
