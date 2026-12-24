import GraphLinear.Propagation.Ranges
import GraphLinear.Random.BlockCount
import GraphLinear.Random.Degree
import GraphLinear.Refine.Square

/-!
# Few vertices outside the auxiliary core and bounded degrees

propagation lem::cut and lem::outside.

* lem::cut: for a fixed set `X` of `u` vertices with `10 u ≤ n`, fewer than `k u` edges leave
  `X` with probability at most `exp(-u n p / 8)`; the cut is binomial with mean `p u (n - u)`.
* lem::outside: in the intermediate range, outside a negligible event, `|U| ≤ n / b⁴` and the
  maximum degree is at most `L`. If `|U| > n / b⁴`, the first `u = ⌈n / b⁴⌉` vertices of a
  peeling list of the auxiliary core form a set with fewer than `k u` leaving edges
  (`exists_small_cut`); the union bound over the `C(n, u)` sets of size `u` and lem::cut give
  the first part. The second part is the degree tail of model lem::tails.

Everything is proved here. The bound on `|U|` holds on the whole dense range
(`outside_exterior`).
-/

namespace GraphLinear.Propagation

open Finset Real Scales GraphLinear.Random GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-! ### lem::cut -/

/-- The number of edges of `G` leaving `X`. -/
noncomputable def cutSize (G : Graph n) (X : Finset (Fin n)) : ℕ :=
  #((X ×ˢ Xᶜ).filter fun uw => G.Adj uw.1 uw.2)

/-- The cut is the number of edges of `G` in the block of the pairs between `X` and `Xᶜ`. -/
theorem cutSize_eq (G : Graph n) (X : Finset (Fin n)) :
    cutSize G X = (G ⊓ crossBlock X Xᶜ).edgeSet.ncard :=
  (ncard_edgeSet_inf_crossBlock G disjoint_compl_right).symm

/-- lem::cut, step 1: the block between `X` and `Xᶜ` has `|X| (n - |X|)` pairs. -/
theorem ncard_crossBlock_compl (X : Finset (Fin n)) :
    (crossBlock X Xᶜ).edgeSet.ncard = #X * (n - #X) := by
  have hc : #Xᶜ = n - #X := by rw [card_compl, Fintype.card_fin]
  have h : ∀ uw ∈ X ×ˢ Xᶜ, (⊤ : Graph n).Adj uw.1 uw.2 := by
    intro uw huw
    rw [mem_product] at huw
    exact (SimpleGraph.top_adj _ _).2 fun h => disjoint_left.1 disjoint_compl_right huw.1
      (h ▸ huw.2)
  rw [← top_inf_eq (crossBlock X Xᶜ), ncard_edgeSet_inf_crossBlock ⊤ disjoint_compl_right, ← hc,
    ← card_product]
  convert congrArg card (filter_true_of_mem h)

/-- lem::cut, step 2 (arithmetic). With `k ≤ n p / 4`, `n - u ≥ 0.9 n` (from `10 u ≤ n`) and
`ln 2 / 4 < 0.45 - 1/8`: `k u ln 2 - p u (n-u)/2 ≤ u n p (ln 2 / 4 - 0.45) ≤ -u n p / 8`. -/
theorem cut_arith {p : ℝ} (hp0 : 0 ≤ p) {u : ℕ} (hu : 10 * u ≤ n) :
    (kOf n p : ℝ) * u * log 2 - p * (u * ((n - u : ℕ) : ℝ)) / 2 ≤ -(u * n * p / 8) := by
  have hk : (kOf n p : ℝ) ≤ n * p / 4 := kOf_le hp0
  have hu' : (10 : ℝ) * u ≤ n := by exact_mod_cast hu
  have hnu : ((n - u : ℕ) : ℝ) = n - u := Nat.cast_sub (by omega)
  have hlog : log 2 < 0.6931471808 := log_two_lt_d9
  have hlog0 : 0 < log 2 := log_pos one_lt_two
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hB : (n : ℝ) * log 2 / 4 - (n - u) / 2 + n / 8 ≤ 0 := by nlinarith
  have hX : 0 ≤ (u : ℝ) * p := mul_nonneg hu0 hp0
  have h1 : (kOf n p : ℝ) * u * log 2 ≤ n * p / 4 * u * log 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hu0) hlog0.le
  have h2 := mul_le_mul_of_nonneg_left hB hX
  rw [hnu]
  linarith

/-- lem::cut: for a fixed set of `u` vertices with `10 u ≤ n` (in particular for
`1 ≤ u ≤ ⌈n / b⁴⌉` once `n` is large, `uOut_bounds`), fewer than `k u` edges leave it with
probability at most `exp(-u n p / 8)`. The cut is binomial with mean `p u (n - u)`, and
`E[2^{-Y}] ≤ exp(-μ/2)` is the tail `prob_ncard_inf_le_exp`. No threshold on `n` is needed. -/
theorem cut {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : Finset (Fin n)) (hX : 10 * #X ≤ n) :
    prob n p {G : Graph n | cutSize G X < kOf n p * #X} ≤ exp (-(#X * n * p / 8)) := by
  calc prob n p {G : Graph n | cutSize G X < kOf n p * #X}
      ≤ prob n p {G : Graph n | ((G ⊓ crossBlock X Xᶜ).edgeSet.ncard : ℝ) ≤
          ((kOf n p * #X : ℕ) : ℝ)} := by
        refine prob_mono hp0 hp1 fun G hG => ?_
        simp only [Set.mem_ofPred_eq, ← cutSize_eq] at hG ⊢
        exact_mod_cast hG.le
    _ ≤ exp (((kOf n p * #X : ℕ) : ℝ) * log 2 - p * (crossBlock X Xᶜ).edgeSet.ncard / 2) :=
        prob_ncard_inf_le_exp hp0 hp1 _ _
    _ ≤ exp (-(#X * n * p / 8)) := by
        rw [exp_le_exp, ncard_crossBlock_compl]
        have h := cut_arith hp0 hX
        push_cast at h ⊢
        linarith

/-! ### lem::outside -/

/-- lem::outside, step 1 (peeling, deterministic). If at least `u ≥ 1` vertices lie outside the
auxiliary core, the first `u` vertices `x₁, …, x_u` of a peeling list
(`Decomp.exists_isMaximalPeelingList`) form a set with fewer than `k u` leaving edges: an edge
from `x_t` to a vertex outside the set was present when `x_t` was removed, and `x_t` then had
fewer than `k` remaining neighbours. -/
theorem exists_small_cut (G : Graph n) (p : ℝ) {u : ℕ} (hu : 1 ≤ u)
    (hU : u ≤ #(exterior G p)) : ∃ X : Finset (Fin n), #X = u ∧ cutSize G X < kOf n p * u := by
  obtain ⟨l, hl, hlU⟩ := Decomp.exists_isMaximalPeelingList G (kOf n p)
  have hnd : l.Nodup := hl.1.1
  have hlen : u ≤ l.length := by
    have h : #(exterior G p) = l.length := by
      rw [exterior, auxCore, ← hlU, List.toFinset_card_of_nodup hnd]
    omega
  set X := (l.take u).toFinset with hX
  have hXc : #X = u := by
    rw [hX, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take]
    omega
  refine ⟨X, hXc, ?_⟩
  have hcut : cutSize G X = ∑ x ∈ X, #(Xᶜ.filter fun w => G.Adj x w) := by
    rw [cutSize, card_filter, sum_product]
    exact sum_congr rfl fun x _ => (card_filter _ _).symm
  have hterm : ∀ x ∈ X, #(Xᶜ.filter fun w => G.Adj x w) < kOf n p := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hx)
    rw [List.length_take] at ht
    have htu : t < u := lt_of_lt_of_le ht (min_le_left _ _)
    have htl : t < l.length := lt_of_lt_of_le ht (min_le_right _ _)
    rw [List.getElem_take]
    refine lt_of_le_of_lt (card_le_card fun w hw => ?_) (hl.1.2 t htl)
    rw [mem_filter, mem_compl] at hw
    rw [mem_inter, SimpleGraph.mem_neighborFinset, mem_sdiff, List.mem_toFinset]
    refine ⟨hw.2, mem_univ _, fun hwt => hw.1 ?_⟩
    rw [hX, List.mem_toFinset]
    exact (List.take_subset_take_left l htu.le) hwt
  have hne : X.Nonempty := by rw [← card_pos, hXc]; omega
  calc cutSize G X = ∑ x ∈ X, #(Xᶜ.filter fun w => G.Adj x w) := hcut
    _ < ∑ _x ∈ X, kOf n p := sum_lt_sum_of_nonempty hne hterm
    _ = kOf n p * u := by rw [sum_const, hXc, smul_eq_mul, mul_comm]

/-- lem::outside: the size `u = ⌈n / b⁴⌉` of the first block of peeled vertices. -/
noncomputable def uOut (n : ℕ) : ℕ := ⌈(n : ℝ) / (b n : ℝ) ^ 4⌉₊

/-- lem::outside, step 2: `1 ≤ ⌈n / b⁴⌉` and `10 ⌈n / b⁴⌉ ≤ n` for `n ≥ 20` (then `b ≥ 3`). -/
theorem uOut_bounds : ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ uOut n ∧ 10 * uOut n ≤ n := by
  refine ⟨20, fun n hn => ?_⟩
  have hb : 2 < b n := lt_b_of_two_pow_le (by norm_num; omega)
  have hb' : (3 : ℝ) ≤ b n := by exact_mod_cast hb
  have hb4 : (81 : ℝ) ≤ (b n : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hb' 4
    norm_num at h
    linarith
  have hn' : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < (n : ℝ) / (b n : ℝ) ^ 4 := div_pos (by linarith) (by positivity)
  unfold uOut
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hx0)), ?_⟩
  have hlt := Nat.ceil_lt_add_one hx0.le
  have hdiv : (n : ℝ) / (b n : ℝ) ^ 4 ≤ n / 81 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) hb4
  have key : (10 : ℝ) * (⌈(n : ℝ) / (b n : ℝ) ^ 4⌉₊ : ℕ) ≤ n := by linarith
  have key' : 10 * ⌈(n : ℝ) / (b n : ℝ) ^ 4⌉₊ ≤ n := by exact_mod_cast key
  exact key'

theorem uOut_le_of_lt {x : ℕ} (h : (n : ℝ) / (b n : ℝ) ^ 4 < x) : uOut n ≤ x :=
  Nat.ceil_le.2 h.le

/-- lem::outside, step 3 (arithmetic of the union bound over the sets of `u = ⌈n / b⁴⌉`
vertices). `C(n, u) ≤ (e n / u)^u ≤ (e b⁴)^u`, so
`C(n,u) e^{-u n p / 8} ≤ exp(u (1 + 4 ln b - n p / 8))`. Since `n p ≥ D ℓ` and `ln b ≤ ℓ`, this
is at most `exp(-u)`, and `u ≥ n / b⁴ ≥ b^{j+2}` for large `n`. -/
theorem outside_sum (j : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p, DenseRange n p →
    (n.choose (uOut n) : ℝ) * exp (-(uOut n * n * p / 8)) ≤ exp (-c * (b n : ℝ) ^ (j + 2)) := by
  obtain ⟨N₁, hN₁⟩ := exists_b_pow_le (j + 6)
  obtain ⟨N₂, hN₂⟩ := uOut_bounds
  refine ⟨1, one_pos, max N₁ N₂, fun n hn p hp => ?_⟩
  have hu1 : 1 ≤ uOut n := (hN₂ n (le_of_max_le_right hn)).1
  have huR : (1 : ℝ) ≤ uOut n := by exact_mod_cast hu1
  have hB1 : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
  have hB0 : (0 : ℝ) < b n := by linarith
  have hB4 : (0 : ℝ) < (b n : ℝ) ^ 4 := by positivity
  have hn_le : (n : ℝ) ≤ uOut n * (b n : ℝ) ^ 4 := by
    have h := Nat.le_ceil ((n : ℝ) / (b n : ℝ) ^ 4)
    rw [div_le_iff₀ hB4] at h
    exact h
  have hch : (n.choose (uOut n) : ℝ) ≤ (exp 1 * n / uOut n) ^ uOut n := by
    have h := cast_choose_mul_pow_le n (uOut n) (zero_le_one (α := ℝ))
    simpa using h
  have hbase : exp 1 * n / uOut n ≤ exp 1 * (b n : ℝ) ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [exp_pos 1]
  have hpow : (exp 1 * (b n : ℝ) ^ 4) ^ uOut n = exp (uOut n * (1 + 4 * log (b n))) := by
    rw [exp_nat_mul, exp_add, show (4 : ℝ) * log (b n) = ((4 : ℕ) : ℝ) * log (b n) by norm_num,
      exp_nat_mul, exp_log hB0]
  have hlogb : log (b n) ≤ ℓ n := by
    have h1 : (b n : ℝ) ≤ 2 ^ ℓ n := by exact_mod_cast b_le_two_pow_ℓ n
    have h2 : log (b n) ≤ ℓ n * log 2 := by
      rw [← log_pow]; exact log_le_log hB0 h1
    have h3 : log 2 < 1 := by linarith [log_two_lt_d9]
    have hl0 : (0 : ℝ) ≤ ℓ n := Nat.cast_nonneg _
    nlinarith
  have hl2 : (2 : ℝ) ≤ ℓ n := by exact_mod_cast two_le_ℓ n
  have hnp : (10 : ℝ) ^ 15 * ℓ n ≤ n * p := by have := hp.1; rw [D] at this; linarith
  have hexp : 2 + 4 * log (b n) ≤ (n : ℝ) * p / 8 := by nlinarith
  have hbj : (b n : ℝ) ^ (j + 2) ≤ uOut n := by
    have h := hN₁ n (le_of_max_le_left hn)
    have e : (b n : ℝ) ^ (j + 6) = (b n : ℝ) ^ (j + 2) * (b n : ℝ) ^ 4 := by ring
    rw [e] at h
    have : (b n : ℝ) ^ (j + 2) * (b n : ℝ) ^ 4 ≤ uOut n * (b n : ℝ) ^ 4 := h.trans hn_le
    exact le_of_mul_le_mul_right this hB4
  calc (n.choose (uOut n) : ℝ) * exp (-(uOut n * n * p / 8))
      ≤ (exp 1 * (b n : ℝ) ^ 4) ^ uOut n * exp (-(uOut n * n * p / 8)) := by
        refine mul_le_mul_of_nonneg_right (hch.trans ?_) (exp_pos _).le
        exact pow_le_pow_left₀ (by positivity) hbase _
    _ = exp (uOut n * (1 + 4 * log (b n)) - uOut n * n * p / 8) := by
        rw [hpow, ← exp_add]; ring_nf
    _ ≤ exp (-1 * (b n : ℝ) ^ (j + 2)) := by
        rw [exp_le_exp]
        have h0 : (0 : ℝ) ≤ uOut n := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hexp h0]

/-- lem::outside, step 4 (arithmetic of the degree tail). In the intermediate range
`e (n-1) p / (L+1) ≤ 3000 b / b^{j+3} ≤ 1/2` once `b ≥ 100`, and `n ≤ 2^b`, so
`n (e (n-1) p / (L+1))^{L+1} ≤ 2^{b - L - 1} ≤ exp(-b^{j+2} / 2)`. -/
theorem maxDeg_sum (j : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p, MidRange n p →
    (n : ℝ) * (exp 1 * ((n - 1 : ℕ) : ℝ) * p / ((L j n + 1 : ℕ) : ℝ)) ^ (L j n + 1) ≤
      exp (-c * (b n : ℝ) ^ (j + 2)) := by
  refine ⟨1 / 2, by norm_num, 2 ^ 100, fun n hn p hp => ?_⟩
  have hB : 100 < b n := lt_b_of_two_pow_le hn
  have hB' : (100 : ℝ) ≤ b n := by exact_mod_cast hB.le
  have hp0 : 0 ≤ p := hp.1.nonneg
  have hnp : (n : ℝ) * p ≤ 1000 * b n := hp.2.trans (by linarith [logb_le_b n])
  have hL : ((L j n + 1 : ℕ) : ℝ) = (b n : ℝ) ^ (j + 3) + 1 := by push_cast [L]; ring
  have hn1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hBj : (b n : ℝ) ^ 2 ≤ (b n : ℝ) ^ (j + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have hB1 : (b n : ℝ) ≤ (b n : ℝ) ^ (j + 2) := by
    calc (b n : ℝ) = (b n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (b n : ℝ) ^ (j + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have hBj3 : (b n : ℝ) ^ (j + 3) = b n * (b n : ℝ) ^ (j + 2) := by ring
  have hbase0 : 0 ≤ exp 1 * ((n - 1 : ℕ) : ℝ) * p / ((L j n + 1 : ℕ) : ℝ) := by positivity
  have hbase : exp 1 * ((n - 1 : ℕ) : ℝ) * p / ((L j n + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [hL, div_le_iff₀ (by positivity)]
    have he : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    have h1 : exp 1 * ((n - 1 : ℕ) : ℝ) * p ≤ 3 * (n * p) := by
      have := mul_le_mul_of_nonneg_right hn1 hp0
      nlinarith [exp_pos 1, mul_nonneg (Nat.cast_nonneg (n - 1)) hp0]
    have h2 : (10000 : ℝ) * b n ≤ (b n : ℝ) ^ (j + 3) := by
      rw [hBj3]; nlinarith
    nlinarith
  have hn2 : (n : ℝ) ≤ 2 ^ b n := by
    exact_mod_cast (show n ≤ 2 ^ b n by have := add_two_le_two_pow_b n; omega)
  have hlog2 : (1 / 2 : ℝ) < log 2 := by linarith [log_two_gt_d9]
  calc (n : ℝ) * (exp 1 * ((n - 1 : ℕ) : ℝ) * p / ((L j n + 1 : ℕ) : ℝ)) ^ (L j n + 1)
      ≤ 2 ^ b n * (1 / 2) ^ (L j n + 1) :=
        mul_le_mul hn2 (pow_le_pow_left₀ hbase0 hbase _) (by positivity) (by positivity)
    _ = exp ((b n : ℝ) * log 2 - ((L j n + 1 : ℕ) : ℝ) * log 2) := by
        have e2 : ∀ m : ℕ, (2 : ℝ) ^ m = exp (m * log 2) := fun m => by
          rw [exp_nat_mul, exp_log two_pos]
        have e3 : ∀ m : ℕ, (1 / 2 : ℝ) ^ m = exp (-(m * log 2)) := fun m => by
          rw [exp_neg, ← e2, one_div, inv_pow]
        rw [e2, e3, ← exp_add, sub_eq_add_neg]
    _ ≤ exp (-(1 / 2) * (b n : ℝ) ^ (j + 2)) := by
        rw [exp_le_exp, hL]
        have h3 : (100 : ℝ) * (b n : ℝ) ^ (j + 2) ≤ (b n : ℝ) ^ (j + 3) := by
          rw [hBj3]; nlinarith
        nlinarith

/-- lem::outside, the exterior (assembled): in the dense range (the outline states the
intermediate range; the proof uses only `n p ≥ D ℓ`), outside a negligible event
`|U| ≤ n / b⁴`. -/
theorem outside_exterior (j : ℕ) : Negligible j DenseRange fun n p =>
    prob n p {G : Graph n | (n : ℝ) / (b n : ℝ) ^ 4 < #(exterior G p)} := by
  obtain ⟨c, hc, N₀, hN₀⟩ := outside_sum j
  obtain ⟨N₁, hN₁⟩ := uOut_bounds
  refine ⟨c, hc, max N₀ N₁, fun n hn p hp => ?_⟩
  have hp0 : 0 ≤ p := hp.nonneg
  have hp1 : p ≤ 1 := hp.le_one
  obtain ⟨hu1, hu10⟩ := hN₁ n (le_of_max_le_right hn)
  calc prob n p {G : Graph n | (n : ℝ) / (b n : ℝ) ^ 4 < #(exterior G p)}
      ≤ prob n p (⋃ X ∈ powersetCard (uOut n) (univ : Finset (Fin n)),
          {G : Graph n | cutSize G X < kOf n p * uOut n}) := by
        refine prob_mono hp0 hp1 fun G hG => ?_
        obtain ⟨X, hX, hcut⟩ := exists_small_cut G p hu1 (uOut_le_of_lt hG)
        exact Set.mem_iUnion₂.2 ⟨X, mem_powersetCard.2 ⟨subset_univ _, hX⟩, hcut⟩
    _ ≤ ∑ X ∈ powersetCard (uOut n) (univ : Finset (Fin n)),
          prob n p {G : Graph n | cutSize G X < kOf n p * uOut n} :=
        prob_biUnion_le hp0 hp1 _ _
    _ ≤ ∑ X ∈ powersetCard (uOut n) (univ : Finset (Fin n)), exp (-(uOut n * n * p / 8)) := by
        refine sum_le_sum fun X hX => ?_
        have hXc := (mem_powersetCard.1 hX).2
        have h := cut hp0 hp1 X (by rw [hXc]; exact hu10)
        rw [hXc] at h
        exact h
    _ = (n.choose (uOut n) : ℝ) * exp (-(uOut n * n * p / 8)) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ exp (-c * (b n : ℝ) ^ (j + 2)) := hN₀ n (le_of_max_le_left hn) p hp

/-- lem::outside, the maximum degree (assembled): in the intermediate range, outside a
negligible event, `Δ(G) ≤ L` (model lem::tails, the degree tail `prob_exists_degree_ge`). -/
theorem outside_maxDeg (j : ℕ) : Negligible j MidRange fun n p =>
    prob n p {G : Graph n | ∃ v, L j n < deg G v} := by
  obtain ⟨c, hc, N₀, hN₀⟩ := maxDeg_sum j
  refine ⟨c, hc, N₀, fun n hn p hp => ?_⟩
  have hp0 : 0 ≤ p := hp.1.nonneg
  have hp1 : p ≤ 1 := hp.1.le_one
  have hset : {G : Graph n | ∃ v, L j n < deg G v} =
      {G : Graph n | ∃ v, L j n + 1 ≤ (G.neighborSet v).ncard} := by
    ext G
    simp only [Set.mem_ofPred_eq, deg_eq_ncard, Nat.lt_iff_add_one_le]
  show prob n p {G : Graph n | ∃ v, L j n < deg G v} ≤ _
  rw [hset]
  exact (prob_exists_degree_ge hp0 hp1 _).trans (hN₀ n hn p hp)

/-- lem::outside (assembled): `OutsideBound`. -/
theorem outside (j : ℕ) : OutsideBound j := by
  refine (((outside_exterior j).mono_range fun n p hp => hp.1).add
    (outside_maxDeg j)).mono 0 fun n _ p hp => ?_
  exact prob_union_le hp.1.nonneg hp.1.le_one _ _

end GraphLinear.Propagation
