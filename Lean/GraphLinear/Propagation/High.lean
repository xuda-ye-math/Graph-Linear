import GraphLinear.Propagation.Range
import GraphLinear.Propagation.Records

/-!
# Contraction of the active sets at high degree

propagation lem::high: in the high range `n p ≥ 1000 log₂ n`, outside a negligible event, on
successful selection `|S_{i+1}| ≤ max(L, |S_i| / 2)` for `0 ≤ i < b`; hence `|S| ≤ L` and
`∑_{i<b} |S_{i-1}| ≤ 4 n`.

The proof has three parts; the first two are the fields of `HighSteps`.

* Extraction (deterministic): if `L < a = |S_{i+1}|` and `|S_i| < 2a`, consecutive vertices of
  the cells of `S_{i+1}` give at least `a / 3` vertex-disjoint pairs inside `I = S_i`, whose rows
  agree outside `I` (row agreement); `I` has fewer than `2a` and at most `δ n` vertices.
* One record (the independent experiment): for a fixed set `I` and fixed vertex-disjoint pairs
  inside `I`, the agreement tests `x w ∈ G ↔ y w ∈ G` (`w ∉ I`) use pairwise disjoint pairs of
  potential edges, so all of them hold with probability exactly `(1 - 2p(1-p))^{t (n - |I|)}`.
* The sum over the sizes `a > L` of the bounds `(n+1)^{5a} exp(-a n p / 8)` (`high_sum`).

The arithmetic of one record (`high_arith`), the union over the at most `(n+1)^{4a}` records of
size `a` (`HighSteps.high_union`), the sum and the assembly are proved here. The records do not
depend on the step `i`, so one union bound covers every step.
-/

namespace GraphLinear.Propagation

open Finset Real Scales GraphLinear.Random GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- lem::high: the rows of every pair of `prs` agree outside `I`. -/
def AgreeOutside (G : Graph n) (I : Finset (Fin n)) (prs : List (Fin n × Fin n)) : Prop :=
  ∀ xy ∈ prs, ∀ w ∉ I, (G.Adj xy.1 w ↔ G.Adj xy.2 w)

/-- A record of lem::high for the size `a`: a set `I` of fewer than `2a` and at most `δ n`
vertices, and at least `a / 3` vertex-disjoint pairs inside `I`. -/
def HighRecord (n a : ℕ) (I : Finset (Fin n)) (prs : List (Fin n × Fin n)) : Prop :=
  #I < 2 * a ∧ 10 ^ 10 * #I ≤ n ∧ IsPairing prs ∧ (∀ xy ∈ prs, xy.1 ∈ I ∧ xy.2 ∈ I) ∧
    a ≤ 3 * prs.length

/-- The open steps of lem::high. -/
structure HighSteps : Prop where
  /-- Step 1 (extraction, deterministic). Let `a = |S_{i+1}|` with `|S_i| < 2a`. Pair
  consecutive vertices inside each cell of `S_{i+1}` (cells of `colAt G c (i + 1)` with at least
  two vertices; `⌊s/2⌋ ≥ s/3` pairs in a cell of size `s ≥ 2`), giving at least `a / 3`
  vertex-disjoint pairs inside `I = S_i`. By `rows_agree_step` their rows agree outside `S_i`;
  `10¹⁰ |S_i| ≤ n` is `card_Sset_le`. -/
  extract : ∀ {n : ℕ} {G : Graph n} {c : Fin n → ℕ}, selection G = some c → ∀ {i : ℕ},
    #(Sset G c (i + 1)) < 2 * #(Sset G c (i + 2)) →
    ∃ prs, HighRecord n (#(Sset G c (i + 2))) (Sset G c (i + 1)) prs ∧
      AgreeOutside G (Sset G c (i + 1)) prs
  /-- Step 2 (the independent experiment). For a fixed set `I` and fixed vertex-disjoint pairs
  inside `I`, the agreement tests `x w ∈ G ↔ y w ∈ G` (a pair `(x, y)`, `w ∉ I`) use pairwise
  disjoint pairs of potential edges (the blocks `pairStarBlock x y Iᶜ` are pairwise disjoint,
  and inside a block the tests for distinct `w` are disjoint); each succeeds with probability
  `p² + (1-p)² = 1 - 2p(1-p)`. -/
  fixed : ∀ {n : ℕ} {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ (I : Finset (Fin n))
    {prs : List (Fin n × Fin n)}, IsPairing prs → (∀ xy ∈ prs, xy.1 ∈ I ∧ xy.2 ∈ I) →
    prob n p {G : Graph n | AgreeOutside G I prs} =
      (1 - 2 * p * (1 - p)) ^ (prs.length * (n - #I))

/-- lem::high, step 2 as an inequality. -/
theorem HighSteps.fixed_le (hH : HighSteps) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset (Fin n)) {prs : List (Fin n × Fin n)} (hprs : IsPairing prs)
    (hI : ∀ xy ∈ prs, xy.1 ∈ I ∧ xy.2 ∈ I) :
    prob n p {G : Graph n | AgreeOutside G I prs} ≤
      (1 - 2 * p * (1 - p)) ^ (prs.length * (n - #I)) :=
  (hH.fixed hp0 hp1 I hprs hI).le

/-- lem::high, step 3 (one record). With `t ≥ a / 3` pairs, `|I| ≤ δ n` and `1 - p ≥ 1/4`:
`(1 - 2p(1-p))^{t(n-|I|)} ≤ exp(-p t (n - |I|) / 2) ≤ exp(-a n p/8)`, since
`4 t (n - |I|) ≥ a n`. -/
theorem high_arith {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 3 / 4) {a t s : ℕ} (ht : a ≤ 3 * t)
    (hs : 10 ^ 10 * s ≤ n) :
    (1 - 2 * p * (1 - p)) ^ (t * (n - s)) ≤ exp (-(a * n * p / 8)) := by
  have hβ0 : 0 ≤ 1 - 2 * p * (1 - p) := by nlinarith
  have hβ : 1 - 2 * p * (1 - p) ≤ exp (-(p / 2)) := by
    have h1 := add_one_le_exp (-(2 * p * (1 - p)))
    have h2 : -(2 * p * (1 - p)) ≤ -(p / 2) := by nlinarith
    calc 1 - 2 * p * (1 - p) = -(2 * p * (1 - p)) + 1 := by ring
      _ ≤ exp (-(2 * p * (1 - p))) := h1
      _ ≤ exp (-(p / 2)) := exp_le_exp.2 h2
  have hsn : s ≤ n := by omega
  have hs' : (10 : ℝ) ^ 10 * s ≤ n := by exact_mod_cast hs
  have ht' : (a : ℝ) ≤ 3 * t := by exact_mod_cast ht
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hns : (((t * (n - s) : ℕ) : ℝ)) = t * (n - s) := by
    rw [Nat.cast_mul, Nat.cast_sub hsn]
  have key : (a : ℝ) * n ≤ 4 * (t * (n - s)) := by
    nlinarith [mul_le_mul_of_nonneg_right ht' hn0, mul_nonneg ht0 (show (0 : ℝ) ≤ n - 4 * s by
      nlinarith)]
  calc (1 - 2 * p * (1 - p)) ^ (t * (n - s)) ≤ exp (-(p / 2)) ^ (t * (n - s)) :=
        pow_le_pow_left₀ hβ0 hβ _
    _ = exp ((((t * (n - s) : ℕ) : ℝ)) * -(p / 2)) := (exp_nat_mul _ _).symm
    _ ≤ exp (-(a * n * p / 8)) := by
        rw [exp_le_exp, hns]
        nlinarith [mul_le_mul_of_nonneg_left key hp0]

/-- lem::high, step 4 (union over the records of size `a`). A record is a set `I` with
`|I| < 2a` and a pairing inside `I`, hence of fewer than `a` pairs: at most `(n+1)^{4a}`
records (`card_recordsUpTo_le`), each bounded by step 2 and `high_arith`. The count is enlarged
to the outline's `(n+1)^{5a}`. -/
theorem HighSteps.high_union (hH : HighSteps) (a : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 3 / 4) :
    prob n p {G : Graph n | ∃ I prs, HighRecord n a I prs ∧ AgreeOutside G I prs} ≤
      ((n : ℝ) + 1) ^ (5 * a) * exp (-(a * n * p / 8)) := by
  have hp1 : p ≤ 1 := by linarith
  have hset : {G : Graph n | ∃ I prs, HighRecord n a I prs ∧ AgreeOutside G I prs} =
      {G | ∃ r : Finset (Fin n) × List (Fin n × Fin n), HighRecord n a r.1 r.2 ∧
        G ∈ {G : Graph n | AgreeOutside G r.1 r.2}} := by
    ext G
    simp only [Set.mem_ofPred_eq, Prod.exists]
  rw [hset]
  refine (prob_exists_record_le hp0 hp1 (recordsUpTo n (2 * a) a) _ _ (fun r hr => ?_)
    (exp_pos (-(a * n * p / 8))).le fun r hr => ?_).trans ?_
  · obtain ⟨hI, -, hprs, hin, -⟩ := hr
    have h2 := two_mul_length_le hprs hin
    exact mem_recordsUpTo (by omega) (by omega)
  · obtain ⟨-, hδ, hprs, hin, h3⟩ := hr
    rw [hH.fixed hp0 hp1 _ hprs hin]
    exact high_arith hp0 hp h3 hδ
  · have hc := card_recordsUpTo_le n (2 * a) a
    have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hc' : ((#(recordsUpTo n (2 * a) a) : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ (5 * a) :=
      calc ((#(recordsUpTo n (2 * a) a) : ℕ) : ℝ) ≤ (((n + 1) ^ (2 * a + 2 * a) : ℕ) : ℝ) := by
            exact_mod_cast hc
        _ = ((n : ℝ) + 1) ^ (2 * a + 2 * a) := by push_cast; ring
        _ ≤ ((n : ℝ) + 1) ^ (5 * a) := pow_le_pow_right₀ hn1 (by omega)
    exact mul_le_mul_of_nonneg_right hc' (exp_pos _).le

/-- lem::high, step 5 (summation over `a > L`). In the high range
`n p ≥ 1000 log₂ n = 1000 q` with `q = log₂ n ≥ 1`, and `ln(n + 1) ≤ ln 2 + q ln 2`, so
`5 ln(n+1) + 1 ≤ n p / 8`; each term is at most `e^{-a}` and the sum over `a > L` is at most
`e^{-L} ≤ e^{-b^{j+2}}`. -/
theorem high_sum (j : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p, HighRange n p →
    ∑ a ∈ Ioc (L j n) n, ((n : ℝ) + 1) ^ (5 * a) * exp (-(a * n * p / 8)) ≤
      exp (-c * (b n : ℝ) ^ (j + 2)) := by
  refine ⟨1, one_pos, 2, fun n hn p hp => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hl2' : log 2 < 0.7 := by linarith [log_two_lt_d9]
  set q := log n / log 2 with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hl2, one_mul]; exact log_le_log two_pos hn2
  have hlogn : log n = q * log 2 := by rw [hq]; field_simp
  have hnp : 1000 * q ≤ n * p := by have := hp.2; rwa [logb] at this
  have hlog1 : log ((n : ℝ) + 1) ≤ log 2 + log n := by
    rw [← log_mul two_ne_zero (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  have key : 5 * log ((n : ℝ) + 1) + 1 ≤ n * p / 8 := by
    rw [hlogn] at hlog1
    nlinarith
  have hterm : ∀ a ∈ Ioc (L j n) n,
      ((n : ℝ) + 1) ^ (5 * a) * exp (-(a * n * p / 8)) ≤ exp (-(a : ℝ)) := by
    intro a _
    rw [← exp_log (by positivity : (0 : ℝ) < n + 1), ← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith [mul_le_mul_of_nonneg_left key ha]
  calc ∑ a ∈ Ioc (L j n) n, ((n : ℝ) + 1) ^ (5 * a) * exp (-(a * n * p / 8))
      ≤ ∑ a ∈ Ioc (L j n) n, exp (-(a : ℝ)) := sum_le_sum hterm
    _ ≤ exp (-(L j n : ℝ)) := sum_Ioc_exp_neg_le _ _
    _ ≤ exp (-1 * (b n : ℝ) ^ (j + 2)) := by
        rw [exp_le_exp, L]
        have hb : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
        have := pow_le_pow_right₀ hb (show j + 2 ≤ j + 3 by omega)
        push_cast
        linarith

/-- lem::high, the contraction (assembled). The records do not depend on the step `i`: one
union bound covers every step. -/
theorem high_contraction (hH : HighSteps) (j : ℕ) : HighContraction j := by
  obtain ⟨c₀, hc₀, N₀, hN₀⟩ := high_sum j
  refine ⟨c₀, hc₀, N₀, fun n hn p hp => ?_⟩
  have hp0 : 0 ≤ p := hp.1.nonneg
  have hp1 : p ≤ 1 := hp.1.le_one
  calc prob n p {G : Graph n | ∃ c, selection G = some c ∧ ∃ i < b n,
        L j n < #(Sset G c (i + 2)) ∧ #(Sset G c (i + 1)) < 2 * #(Sset G c (i + 2))}
      ≤ prob n p (⋃ a ∈ Ioc (L j n) n,
          {G : Graph n | ∃ I prs, HighRecord n a I prs ∧ AgreeOutside G I prs}) := by
        refine prob_mono hp0 hp1 fun G hG => ?_
        obtain ⟨c, hc, i, -, hL, hlt⟩ := hG
        obtain ⟨prs, hrec, hag⟩ := hH.extract hc hlt
        exact Set.mem_iUnion₂.2 ⟨_, mem_Ioc.2 ⟨hL, (card_le_univ _).trans_eq
          (Fintype.card_fin n)⟩, _, prs, hrec, hag⟩
    _ ≤ ∑ a ∈ Ioc (L j n) n,
          prob n p {G : Graph n | ∃ I prs, HighRecord n a I prs ∧ AgreeOutside G I prs} :=
        prob_biUnion_le hp0 hp1 _ _
    _ ≤ ∑ a ∈ Ioc (L j n) n, ((n : ℝ) + 1) ^ (5 * a) * exp (-(a * n * p / 8)) :=
        sum_le_sum fun a _ => hH.high_union a hp0 hp.1.2
    _ ≤ exp (-c₀ * (b n : ℝ) ^ (j + 2)) := hN₀ n hn p hp

/-- lem::high (assembled): in the high range, outside a negligible event, on successful
selection `|S| ≤ L` and `∑_{i<b} |S_{i-1}| ≤ 4 n`. -/
theorem high (hH : HighSteps) (j : ℕ) : HighBound j := by
  obtain ⟨N₁, hN₁⟩ := exists_b_mul_L_le j
  refine (high_contraction hH j).mono N₁ fun n hn p hp => ?_
  have hp0 : 0 ≤ p := hp.1.nonneg
  have hp1 : p ≤ 1 := hp.1.le_one
  refine prob_mono hp0 hp1 fun G hG => ?_
  obtain ⟨c, hc, hbad⟩ := hG
  refine ⟨c, hc, ?_⟩
  by_contra hno
  push Not at hno
  refine hbad (high_consequence hc (fun i hi => ?_) (hN₁ n hn))
  have := hno i hi
  show #(Sset G c (i + 2)) ≤ L j n ∨ 2 * #(Sset G c (i + 2)) ≤ #(Sset G c (i + 1))
  omega

end GraphLinear.Propagation
