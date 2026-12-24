import GraphLinear.Propagation.High
import GraphLinear.Propagation.Internal
import GraphLinear.Propagation.Outside
import GraphLinear.Random.NegligibleOr

/-!
# Contraction inside the auxiliary core and the bound on the active sets

propagation lem::half: in the intermediate range, outside a negligible event, on successful
selection `|B ∩ S_{i+1}| ≤ max(L, |B ∩ S_i| / 2)` for `0 ≤ i < b`, where `B` is the auxiliary
core; hence `|S \ U| ≤ L` and `∑_{i<b} |S_{i-1}| ≤ 4 n`. With lem::high this gives
`∑_{i<b} |S_{i-1}| ≤ 4 n` on the whole dense range (`activeSum_dense`).

Let `a = |B ∩ S_{i+1}| > L` with `|B ∩ S_i| < 2a`. The steps (the first three are the fields of
`HalfSteps`):

* Step 1 (deterministic): inside the cells of `S_{i+1}`, between `a / 3` and `a` vertex-disjoint
  pairs `(x, y)` of the same colour with `x ∈ B`.
* Step 2 (deterministic, on the good event of lem::internal): with `I = B ∩ S_i` and
  `P = I ∪ endpoints`, the pairs have at least `k a / 4` common neighbours outside `P`, counted
  with multiplicity.
* Step 3 (a fixed record): the tests `(j, z)`, `z ∉ P` adjacent to both ends of the `j`-th
  pair, use pairwise disjoint pairs of potential edges, at most `t n` of them; at least `s` of
  them hold with probability at most `(e t n p² / s)^s`.
* Step 5: the sum over the sizes `a > L` (`half_sum`).

The union over the at most `(n+1)^{4a}` records of size `a` (step 4, `HalfSteps.half_union`),
the sum and the assembly are proved here. The records do not depend on the step `i`, and the
test does not condition on the core or on the refinement: the records range over all sets and
pairs.
-/

namespace GraphLinear.Propagation

open Finset Real Scales GraphLinear.Random GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- The common-neighbour count of lem::half: the pairs `(j, z)` with `z ∉ P` adjacent to both
ends of the `j`-th pair. -/
noncomputable def commonCount (G : Graph n) (prs : List (Fin n × Fin n)) (P : Finset (Fin n)) :
    ℕ :=
  (prs.map fun xy => #((univ \ P).filter fun z => G.Adj xy.1 z ∧ G.Adj xy.2 z)).sum

/-- A record of lem::half for the size `a`: a set `I` of fewer than `2a` vertices and between
`a / 3` and `a` vertex-disjoint pairs whose first ends lie in `I`. -/
def HalfRecord (a : ℕ) (I : Finset (Fin n)) (prs : List (Fin n × Fin n)) : Prop :=
  #I < 2 * a ∧ IsPairing prs ∧ (∀ xy ∈ prs, xy.1 ∈ I) ∧ a ≤ 3 * prs.length ∧ prs.length ≤ a

/-- The open steps of lem::half. -/
structure HalfSteps : Prop where
  /-- Step 1 (disjoint pairs, deterministic). For any vertex set `B`: within each cell of
  `S_{i+1}` pair its points in `B` consecutively (dropping the last one of an odd count greater
  than one); a cell with exactly one point in `B` pairs it with another point of the cell. This
  gives between `a / 3` and `a` vertex-disjoint pairs `(x, y)` with `x ∈ B ∩ S_{i+1}`,
  `y ∈ S_{i+1}` and `x, y` in the same cell, where `a = |B ∩ S_{i+1}|`. -/
  pairs : ∀ {n : ℕ} {G : Graph n} {c : Fin n → ℕ} (B : Finset (Fin n)) (i : ℕ),
    ∃ prs : List (Fin n × Fin n), IsPairing prs ∧
      (∀ xy ∈ prs, xy.1 ∈ B ∩ Sset G c (i + 2) ∧ xy.2 ∈ Sset G c (i + 2) ∧
        colAt G c (i + 1) xy.1 = colAt G c (i + 1) xy.2) ∧
      #(B ∩ Sset G c (i + 2)) ≤ 3 * prs.length ∧ prs.length ≤ #(B ∩ Sset G c (i + 2))
  /-- Step 2 (many common neighbours, deterministic on the good event of lem::internal). Put
  `I = B ∩ S_i`, `a = |B ∩ S_{i+1}|` with `L < a` and `|I| < 2a`, and `P = I ∪ endpoints`, so
  `|P| < 3a` and `a ≤ δ n`. Every `x_j ∈ B` has at least `k` neighbours in `B`; at most
  `2 e(G[P])` incidences go into `P`, so at least `k a / 3 - 2 e(G[P]) ≥ k a / 3 - k a / 12 =
  k a / 4` incidences go from the `x_j` to `B \ P`. These vertices lie outside `S_i`, so by
  `rows_agree_step` they are common neighbours of `x_j` and `y_j`. -/
  incidences : ∀ {n : ℕ} {G : Graph n} {c : Fin n → ℕ} {j : ℕ} {p : ℝ},
    selection G = some c → ∀ {i : ℕ} {prs : List (Fin n × Fin n)}, IsPairing prs →
    (∀ xy ∈ prs, xy.1 ∈ auxCore G p ∩ Sset G c (i + 2) ∧ xy.2 ∈ Sset G c (i + 2) ∧
      colAt G c (i + 1) xy.1 = colAt G c (i + 1) xy.2) →
    #(auxCore G p ∩ Sset G c (i + 2)) ≤ 3 * prs.length →
    prs.length ≤ #(auxCore G p ∩ Sset G c (i + 2)) →
    #(auxCore G p ∩ Sset G c (i + 1)) < 2 * #(auxCore G p ∩ Sset G c (i + 2)) →
    L j n < #(auxCore G p ∩ Sset G c (i + 2)) → G ∉ InternalBad j n p →
    kOf n p * #(auxCore G p ∩ Sset G c (i + 2)) ≤
      4 * commonCount G prs (auxCore G p ∩ Sset G c (i + 1) ∪ endpoints prs)
  /-- Step 3 (a test free of the core, for a fixed record). The tests `(j, z)` with `z ∉ P`
  (`z` adjacent to both ends of the `j`-th pair) use pairwise disjoint pairs of potential
  edges, at most `t n` of them, each of probability `p²`. The first moment of disjoint tests
  (`prob_le_card_tests_exp`) gives `C(t n, s) p^{2s} ≤ (e t n p² / s)^s`. -/
  fixed : ∀ {n : ℕ} {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ (P : Finset (Fin n))
    {prs : List (Fin n × Fin n)}, IsPairing prs → (∀ xy ∈ prs, xy.1 ∈ P ∧ xy.2 ∈ P) →
    ∀ s : ℕ, prob n p {G : Graph n | s ≤ commonCount G prs P} ≤
      (exp 1 * ((prs.length * n : ℕ) : ℝ) * p ^ 2 / s) ^ s

/-- lem::half, steps 1 and 2 (assembled): a violation at step `i` on the good event of
lem::internal yields a record whose common-neighbour count reaches `k a / 4`. -/
theorem HalfSteps.half_extract (hF : HalfSteps) {G : Graph n} {c : Fin n → ℕ} {j : ℕ} {p : ℝ}
    (hc : selection G = some c) {i : ℕ}
    (hlt : #(auxCore G p ∩ Sset G c (i + 1)) < 2 * #(auxCore G p ∩ Sset G c (i + 2)))
    (hL : L j n < #(auxCore G p ∩ Sset G c (i + 2))) (hgood : G ∉ InternalBad j n p) :
    ∃ prs, HalfRecord (#(auxCore G p ∩ Sset G c (i + 2))) (auxCore G p ∩ Sset G c (i + 1)) prs ∧
      kOf n p * #(auxCore G p ∩ Sset G c (i + 2)) ≤
        4 * commonCount G prs (auxCore G p ∩ Sset G c (i + 1) ∪ endpoints prs) := by
  obtain ⟨prs, hprs, hmem, h3, hlen⟩ := hF.pairs (G := G) (c := c) (auxCore G p) i
  refine ⟨prs, ⟨hlt, hprs, fun xy hxy => ?_, h3, hlen⟩,
    hF.incidences hc hprs hmem h3 hlen hlt hL hgood⟩
  have h := (hmem xy hxy).1
  rw [mem_inter] at h ⊢
  exact ⟨h.1, Sset_succ_subset G c (i + 1) h.2⟩

/-- The ends of the pairs are endpoints. -/
theorem mem_endpoints {prs : List (Fin n × Fin n)} {xy : Fin n × Fin n} (hxy : xy ∈ prs) :
    xy.1 ∈ endpoints prs ∧ xy.2 ∈ endpoints prs := by
  simp only [endpoints, List.mem_toFinset, List.mem_flatMap]
  exact ⟨⟨xy, hxy, by simp⟩, ⟨xy, hxy, by simp⟩⟩

/-- The base comparison of step 4: `t ≤ a`, `s = ⌈k a / 4⌉`, `k ≥ 1` and `a ≥ 1` give
`e t n p² / s ≤ 4 e n p² / k`. -/
theorem half_base_le {k a t : ℕ} {m p : ℝ} (hm : 0 ≤ m) (hk : 1 ≤ k) (ha : 1 ≤ a)
    (ht : t ≤ a) :
    exp 1 * ((t : ℝ) * m) * p ^ 2 / (((k * a + 3) / 4 : ℕ) : ℝ) ≤ 4 * exp 1 * m * p ^ 2 / k := by
  have hs : k * a ≤ 4 * ((k * a + 3) / 4) := by omega
  have hs1 : 1 ≤ (k * a + 3) / 4 := by
    have : 1 ≤ k * a := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hsR : (k : ℝ) * a ≤ 4 * (((k * a + 3) / 4 : ℕ) : ℝ) := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < (((k * a + 3) / 4 : ℕ) : ℝ) := by exact_mod_cast hs1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have htR : (t : ℝ) ≤ a := by exact_mod_cast ht
  have hX : 0 ≤ exp 1 * m * p ^ 2 := by positivity
  rw [div_le_div_iff₀ hs0 hk0]
  have h1 : (t : ℝ) * k ≤ 4 * (((k * a + 3) / 4 : ℕ) : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right htR hk0.le]
  nlinarith [mul_le_mul_of_nonneg_left h1 hX]

/-- lem::half, step 4 (union over the records of size `a`). A record is a set `I` with
`|I| < 2a` and at most `a` pairs: at most `(n+1)^{4a}` records (`card_recordsUpTo_le`), enlarged
to `(n+1)^{6a}`. For each, step 3 with `s = ⌈k a / 4⌉` and `P = I ∪ endpoints`, `t ≤ a` and
`a / s ≤ 4 / k` give `(4 e n p² / k)^s`. -/
theorem HalfSteps.half_union (hF : HalfSteps) (a : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob n p {G : Graph n | ∃ I prs, HalfRecord a I prs ∧
        kOf n p * a ≤ 4 * commonCount G prs (I ∪ endpoints prs)} ≤
      ((n : ℝ) + 1) ^ (6 * a) * (4 * exp 1 * n * p ^ 2 / kOf n p) ^ ((kOf n p * a + 3) / 4) := by
  set k := kOf n p with hk
  set s := (k * a + 3) / 4 with hs
  have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hβ : 0 ≤ (4 * exp 1 * n * p ^ 2 / k) ^ s := by positivity
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · have hs0 : s = 0 := by rw [hs, hk0]; simp
    rw [hs0, pow_zero, mul_one]
    exact (prob_le_one hp0 hp1 _).trans (one_le_pow₀ hn1)
  have hset : {G : Graph n | ∃ I prs, HalfRecord a I prs ∧
      k * a ≤ 4 * commonCount G prs (I ∪ endpoints prs)} =
      {G | ∃ r : Finset (Fin n) × List (Fin n × Fin n), HalfRecord a r.1 r.2 ∧
        G ∈ {G : Graph n | s ≤ commonCount G r.2 (r.1 ∪ endpoints r.2)}} := by
    ext G
    simp only [Set.mem_ofPred_eq, Prod.exists]
    refine exists_congr fun I => exists_congr fun prs => and_congr_right fun _ => ?_
    omega
  rw [hset]
  refine (prob_exists_record_le hp0 hp1 (recordsUpTo n (2 * a) a) _ _
    (fun r hr => mem_recordsUpTo (by have := hr.1; omega) hr.2.2.2.2) hβ
    fun r hr => ?_).trans ?_
  · obtain ⟨hI, hprs, -, -, hlen⟩ := hr
    have hP : ∀ xy ∈ r.2, xy.1 ∈ r.1 ∪ endpoints r.2 ∧ xy.2 ∈ r.1 ∪ endpoints r.2 :=
      fun xy hxy => ⟨mem_union_right _ (mem_endpoints hxy).1,
        mem_union_right _ (mem_endpoints hxy).2⟩
    refine (hF.fixed hp0 hp1 _ hprs hP s).trans (pow_le_pow_left₀ (by positivity) ?_ s)
    rw [Nat.cast_mul]
    exact half_base_le (Nat.cast_nonneg n) hk0 (by omega) hlen
  · have hc := card_recordsUpTo_le n (2 * a) a
    have hc' : ((#(recordsUpTo n (2 * a) a) : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ (6 * a) :=
      calc ((#(recordsUpTo n (2 * a) a) : ℕ) : ℝ) ≤ (((n + 1) ^ (2 * a + 2 * a) : ℕ) : ℝ) := by
            exact_mod_cast hc
        _ = ((n : ℝ) + 1) ^ (2 * a + 2 * a) := by push_cast; ring
        _ ≤ ((n : ℝ) + 1) ^ (6 * a) := pow_le_pow_right₀ hn1 (by omega)
    exact mul_le_mul_of_nonneg_right hc' hβ

/-- lem::half, step 5 (summation over `a > L`). In the intermediate range `k ≥ n p / 5` and
`n p ≤ 1000 log₂ n ≤ 1000 b`, so the base is `4 e n p² / k ≤ 20 e p ≤ b² / n ≤ n^{-3/4}` once
`b ≥ 60000` and `b⁸ ≤ n`; with `s ≥ k a / 4`, `k ≥ 80` and `ln(n+1) ≤ 2 ln n` each term is at
most `exp(-3 a ln n) ≤ e^{-a}`, and the sum over `a > L` is at most `e^{-L}`. -/
theorem half_sum (j : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p, MidRange n p →
    ∑ a ∈ Ioc (L j n) n, ((n : ℝ) + 1) ^ (6 * a) *
      (4 * exp 1 * n * p ^ 2 / kOf n p) ^ ((kOf n p * a + 3) / 4) ≤
        exp (-c * (b n : ℝ) ^ (j + 2)) := by
  obtain ⟨N₁, hN₁⟩ := exists_b_pow_le 8
  refine ⟨1, one_pos, max N₁ (2 ^ 60000), fun n hn p hp => ?_⟩
  have hb8 : (b n : ℝ) ^ 8 ≤ n := hN₁ n (le_of_max_le_left hn)
  have hB : (60000 : ℝ) ≤ b n := by exact_mod_cast (lt_b_of_two_pow_le (le_of_max_le_right hn)).le
  have hB0 : (0 : ℝ) < b n := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hb8
  have hp0 : 0 < p := hp.1.pos.1
  have hnp : 2 * 10 ^ 15 ≤ (n : ℝ) * p := hp.1.le_mul
  have hk : (n : ℝ) * p / 5 ≤ kOf n p := by have := lt_kOf_add_one (n := n) p; linarith
  have hk80 : (80 : ℝ) ≤ kOf n p := by linarith
  have hk0 : (0 : ℝ) < kOf n p := by linarith
  have hpb : (n : ℝ) * p ≤ 1000 * b n := hp.2.trans (by linarith [logb_le_b n])
  have he : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
  have hβ0 : 0 < 4 * exp 1 * n * p ^ 2 / kOf n p := by positivity
  have hβ : 4 * exp 1 * n * p ^ 2 / kOf n p ≤ (b n : ℝ) ^ 2 / n := by
    rw [div_le_div_iff₀ hk0 hn0]
    have h1 : 4 * exp 1 * n * p ^ 2 * n = 4 * exp 1 * (n * p) * (n * p) := by ring
    have h2 : 4 * exp 1 * (n * p) ≤ 12000 * b n := by nlinarith [exp_pos 1]
    have h3 : 4 * exp 1 * (n * p) * (n * p) ≤ 12000 * b n * (n * p) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : (b n : ℝ) ^ 2 * (n * p / 5) ≤ (b n : ℝ) ^ 2 * kOf n p :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hB (show (0 : ℝ) ≤ b n * (n * p) by positivity)]
  have hlogb : 8 * log (b n) ≤ log n := by
    have h := Real.log_pow (b n : ℝ) 8
    push_cast at h
    rw [← h]
    exact log_le_log (by positivity) hb8
  have hlogβ : log (4 * exp 1 * n * p ^ 2 / kOf n p) ≤ -(3 / 4) * log n := by
    calc log (4 * exp 1 * n * p ^ 2 / kOf n p) ≤ log ((b n : ℝ) ^ 2 / n) := log_le_log hβ0 hβ
      _ = 2 * log (b n) - log n := by
          rw [log_div (by positivity) hn0.ne', log_pow]
          push_cast
          ring
      _ ≤ -(3 / 4) * log n := by linarith
  have hlogn : 1 ≤ log n := by
    rw [le_log_iff_exp_le hn0]
    have : (3 : ℝ) ≤ (b n : ℝ) ^ 8 := by nlinarith [pow_le_pow_left₀ (by norm_num) hB 8]
    linarith
  have hlog1 : log ((n : ℝ) + 1) ≤ 2 * log n := by
    have h := Real.log_pow (n : ℝ) 2
    push_cast at h
    rw [← h]
    have hn2 : (2 : ℝ) ≤ n := by nlinarith [pow_le_pow_left₀ (by norm_num) hB 8]
    exact log_le_log (by positivity) (by nlinarith)
  have hterm : ∀ a ∈ Ioc (L j n) n, ((n : ℝ) + 1) ^ (6 * a) *
      (4 * exp 1 * n * p ^ 2 / kOf n p) ^ ((kOf n p * a + 3) / 4) ≤ exp (-(a : ℝ)) := by
    intro a _
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hs : (kOf n p : ℝ) * a / 4 ≤ (((kOf n p * a + 3) / 4 : ℕ) : ℝ) := by
      have h : kOf n p * a ≤ 4 * ((kOf n p * a + 3) / 4) := by omega
      have h' : ((kOf n p * a : ℕ) : ℝ) ≤ ((4 * ((kOf n p * a + 3) / 4) : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at h'
      linarith
    rw [← exp_log (by positivity : (0 : ℝ) < n + 1), ← exp_log hβ0, ← exp_nat_mul,
      ← exp_nat_mul, ← exp_add, exp_le_exp]
    have hlogβ0 : log (4 * exp 1 * n * p ^ 2 / kOf n p) ≤ 0 := by linarith
    have h1 := mul_le_mul_of_nonpos_right hs hlogβ0
    have h2 := mul_le_mul_of_nonneg_left hlogβ (show (0 : ℝ) ≤ kOf n p * a / 4 by positivity)
    have h3 : (kOf n p : ℝ) * a / 4 * (-(3 / 4) * log n) ≤ -15 * (a * log n) := by
      nlinarith [mul_nonneg ha (show (0 : ℝ) ≤ log n by linarith)]
    have h4 : ((6 * a : ℕ) : ℝ) * log ((n : ℝ) + 1) ≤ 12 * (a * log n) := by
      push_cast
      nlinarith
    have h5 : (a : ℝ) ≤ a * log n := by nlinarith
    linarith
  calc ∑ a ∈ Ioc (L j n) n, ((n : ℝ) + 1) ^ (6 * a) *
        (4 * exp 1 * n * p ^ 2 / kOf n p) ^ ((kOf n p * a + 3) / 4)
      ≤ ∑ a ∈ Ioc (L j n) n, exp (-(a : ℝ)) := sum_le_sum hterm
    _ ≤ exp (-(L j n : ℝ)) := sum_Ioc_exp_neg_le _ _
    _ ≤ exp (-1 * (b n : ℝ) ^ (j + 2)) := by
        rw [exp_le_exp, L]
        have hb : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
        have := pow_le_pow_right₀ hb (show j + 2 ≤ j + 3 by omega)
        push_cast
        linarith

/-- lem::half, the contraction (assembled from lem::internal and steps 1–5). -/
theorem half_contraction (hI : InternalSteps) (hF : HalfSteps) (j : ℕ) : HalfContraction j := by
  obtain ⟨c₀, hc₀, N₀, hN₀⟩ := half_sum j
  have hsum : Negligible j MidRange fun n p => ∑ a ∈ Ioc (L j n) n, ((n : ℝ) + 1) ^ (6 * a) *
      (4 * exp 1 * n * p ^ 2 / kOf n p) ^ ((kOf n p * a + 3) / 4) := ⟨c₀, hc₀, N₀, hN₀⟩
  refine (((internal hI j).mono_range fun n p hp => hp.1).add hsum).mono 0 fun n _ p hp => ?_
  have hp0 : 0 ≤ p := hp.1.nonneg
  have hp1 : p ≤ 1 := hp.1.le_one
  calc prob n p {G : Graph n | ∃ c, selection G = some c ∧ ∃ i < b n,
        L j n < #(auxCore G p ∩ Sset G c (i + 2)) ∧
          #(auxCore G p ∩ Sset G c (i + 1)) < 2 * #(auxCore G p ∩ Sset G c (i + 2))}
      ≤ prob n p (InternalBad j n p ∪ ⋃ a ∈ Ioc (L j n) n, {G : Graph n | ∃ I prs,
          HalfRecord a I prs ∧ kOf n p * a ≤ 4 * commonCount G prs (I ∪ endpoints prs)}) := by
        refine prob_mono hp0 hp1 fun G hG => ?_
        obtain ⟨c, hc, i, -, hL, hlt⟩ := hG
        by_cases hgood : G ∈ InternalBad j n p
        · exact Or.inl hgood
        · obtain ⟨prs, hrec, hcount⟩ := hF.half_extract hc hlt hL hgood
          exact Or.inr (Set.mem_iUnion₂.2 ⟨_, mem_Ioc.2 ⟨hL, (card_le_univ _).trans_eq
            (Fintype.card_fin n)⟩, _, prs, hrec, hcount⟩)
    _ ≤ prob n p (InternalBad j n p) + prob n p (⋃ a ∈ Ioc (L j n) n, {G : Graph n | ∃ I prs,
          HalfRecord a I prs ∧ kOf n p * a ≤ 4 * commonCount G prs (I ∪ endpoints prs)}) :=
        prob_union_le hp0 hp1 _ _
    _ ≤ prob n p (InternalBad j n p) + ∑ a ∈ Ioc (L j n) n, prob n p {G : Graph n | ∃ I prs,
          HalfRecord a I prs ∧ kOf n p * a ≤ 4 * commonCount G prs (I ∪ endpoints prs)} :=
        add_le_add le_rfl (prob_biUnion_le hp0 hp1 _ _)
    _ ≤ prob n p (InternalBad j n p) + ∑ a ∈ Ioc (L j n) n, ((n : ℝ) + 1) ^ (6 * a) *
          (4 * exp 1 * n * p ^ 2 / kOf n p) ^ ((kOf n p * a + 3) / 4) :=
        add_le_add le_rfl (sum_le_sum fun a _ => hF.half_union a hp0 hp1)

/-- lem::half (assembled): `HalfBound`. Iterate the contraction (`half_consequence`) and use
lem::outside (`|U| ≤ n / b⁴`, so `b |U| ≤ n`) and `b L ≤ n`: `|S \ U| ≤ L` and
`∑_{i<b} |S_{i-1}| ≤ n + b(|U| + L) + 2 δ n ≤ 4 n`. -/
theorem half (hI : InternalSteps) (hF : HalfSteps) (j : ℕ) :
    HalfBound j := by
  obtain ⟨N₁, hN₁⟩ := exists_b_mul_L_le j
  refine ((half_contraction hI hF j).add
    ((outside_exterior j).mono_range fun n p hp => hp.1)).mono N₁ fun n hn p hp => ?_
  have hp0 : 0 ≤ p := hp.1.nonneg
  have hp1 : p ≤ 1 := hp.1.le_one
  refine (prob_mono hp0 hp1 fun G hG => ?_).trans (prob_union_le hp0 hp1 _ _)
  obtain ⟨c, hc, hbad⟩ := hG
  by_cases hU : (n : ℝ) / (b n : ℝ) ^ 4 < #(exterior G p)
  · exact Or.inr hU
  · refine Or.inl ⟨c, hc, ?_⟩
    by_contra hno
    push Not at hno
    refine hbad (half_consequence hc (fun i hi => ?_) (b_mul_le_of_le_div (not_lt.1 hU))
      (hN₁ n hn))
    have := hno i hi
    show #(auxCore G p ∩ Sset G c (i + 2)) ≤ L j n ∨
      2 * #(auxCore G p ∩ Sset G c (i + 2)) ≤ #(auxCore G p ∩ Sset G c (i + 1))
    omega

/-- The open steps of propagation lem::high, lem::internal and lem::half. -/
structure PropagationSteps : Prop where
  /-- The steps of lem::high. -/
  highSteps : HighSteps
  /-- The step of lem::internal. -/
  internalSteps : InternalSteps
  /-- The steps of lem::half. -/
  halfSteps : HalfSteps

/-- The concluding bound on the active sets (lem::high and lem::half): on the whole dense range,
outside a negligible event, on successful selection `∑_{i<b} |S_{i-1}| ≤ 4 n`. -/
theorem activeSum_dense (hP : PropagationSteps) (j : ℕ) : Negligible j DenseRange fun n p =>
    prob n p {G : Graph n | ∃ c, selection G = some c ∧ 4 * n < activeSum G c} := by
  have hH : Negligible j HighRange fun n p =>
      prob n p {G : Graph n | ∃ c, selection G = some c ∧ 4 * n < activeSum G c} := by
    refine (high hP.highSteps j).mono 0 fun n _ p hp => ?_
    exact prob_mono hp.1.nonneg hp.1.le_one fun G ⟨c, hc, h⟩ => ⟨c, hc, fun h' => by omega⟩
  have hM : Negligible j MidRange fun n p =>
      prob n p {G : Graph n | ∃ c, selection G = some c ∧ 4 * n < activeSum G c} := by
    refine (half hP.internalSteps hP.halfSteps j).mono 0 fun n _ p hp => ?_
    exact prob_mono hp.1.nonneg hp.1.le_one fun G ⟨c, hc, h⟩ => ⟨c, hc, fun h' => by omega⟩
  exact (hH.or hM).mono_range fun n p hp => hp.high_or_mid

end GraphLinear.Propagation
