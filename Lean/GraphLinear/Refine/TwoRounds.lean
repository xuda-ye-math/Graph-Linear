import GraphLinear.Random.Edges
import GraphLinear.Refine.Separate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two rounds of refinement at a fixed edge probability

For every fixed `p` with `0 < p < 1` there are `c > 0` and `n₀` such that for all `n ≥ n₀` the
colouring of `G(n, p)` after two full rounds of refinement from the constant colouring fails to
be discrete with probability at most `exp (-c √n)` (refinement prop::two_rounds and Paper
Appendix A, Proposition A.1).

The proof takes `t = ⌈A √n⌉` with `A = 20 / √(p (1 - p))` and `r = ⌊(n - 2) / t⌋`. For a pair
`x ≠ y`, a degree class of `G - {x, y}` with at least `t` vertices has probability at most
`n * choose (n - 2) t * β ^ t ≤ n * 2 ^ (-t)`, and otherwise there are at least `r ≥ √n / (2 A)`
classes, each of which separates `x` from `y` except with probability `max p (1 - p)`. A union
over the `n²` pairs absorbs the polynomial factors.
-/

namespace GraphLinear.Refine

open Finset GraphLinear.Random Real

variable {n : ℕ} {p : ℝ}

/-- Union over the pairs: the colouring after two rounds is not discrete with probability at
most `n² (n * choose (n - 2) t * β ^ t + max p (1 - p) ^ r)` whenever `t r ≤ n - 2`. -/
theorem prob_not_isDiscrete_rounds_two_le (hp0 : 0 < p) (hp1 : p < 1) {t r : ℕ} (ht : 1 ≤ t)
    (htn : t + 3 ≤ n) (hr : t * r ≤ n - 2) :
    prob n p {G : Graph n | ¬ IsDiscrete (rounds G 2)} ≤
      n ^ 2 * (n * ((n - 2).choose t * (2 / √((n - 2 - t : ℕ) * p * (1 - p))) ^ t) +
        max p (1 - p) ^ r) := by
  set b := (n : ℝ) * ((n - 2).choose t * (2 / √((n - 2 - t : ℕ) * p * (1 - p))) ^ t) +
    max p (1 - p) ^ r
  have hb : 0 ≤ b := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (div_nonneg zero_le_two (sqrt_nonneg _)) _)))
    (pow_nonneg (le_max_of_le_left hp0.le) _)
  have hsub : {G : Graph n | ¬ IsDiscrete (rounds G 2)} ⊆
      ⋃ x ∈ (univ : Finset (Fin n)), ⋃ y ∈ univ.erase x, {G | rounds G 2 x = rounds G 2 y} := by
    intro G hG
    obtain ⟨x, y, hxy, h⟩ := not_isDiscrete_iff.mp hG
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_univ, mem_erase]
    exact ⟨x, trivial, y, ⟨Ne.symm hxy, trivial⟩, h⟩
  refine (prob_mono hp0.le hp1.le hsub).trans ((prob_biUnion_le hp0.le hp1.le _ _).trans ?_)
  calc ∑ x : Fin n, prob n p (⋃ y ∈ univ.erase x, {G | rounds G 2 x = rounds G 2 y})
      ≤ ∑ _x : Fin n, ∑ _y : Fin n, b := by
        refine sum_le_sum fun x _ => (prob_biUnion_le hp0.le hp1.le _ _).trans ?_
        refine (sum_le_sum fun y hy => prob_rounds_two_eq_le hp0 hp1
          (Ne.symm (mem_erase.mp hy).1) ht htn hr).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => hb
    _ = n ^ 2 * b := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- `2 ^ (-t) ≤ exp (-t / 2)`. -/
theorem half_pow_le_exp (t : ℕ) : (1 / 2 : ℝ) ^ t ≤ exp (-(t / 2)) := by
  have h : (1 / 2 : ℝ) = exp (-log 2) := by
    rw [exp_neg, exp_log two_pos, one_div]
  rw [h, ← exp_nat_mul, exp_le_exp]
  have := half_lt_log_two
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

/-- `(1 - μ) ^ r ≤ exp (-μ r)` for `μ ≤ 1`. -/
theorem one_sub_pow_le_exp {μ : ℝ} (hμ : μ ≤ 1) (r : ℕ) : (1 - μ) ^ r ≤ exp (-(μ * r)) := by
  have h : 1 - μ ≤ exp (-μ) := by linarith [add_one_le_exp (-μ)]
  calc (1 - μ) ^ r ≤ exp (-μ) ^ r := pow_le_pow_left₀ (by linarith) h r
    _ = exp (-(μ * r)) := by rw [← exp_nat_mul]; ring_nf

/-- The union bound term for large classes: if `t ≥ 1`, `2 t + 4 ≤ n` and
`400 n ≤ p (1 - p) t²`, then `choose (n - 2) t * β ^ t ≤ 2 ^ (-t)` with
`β = 2 / √((n - 2 - t) p (1 - p))`. -/
theorem choose_mul_atom_pow_le (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 1 ≤ t)
    (htn : 2 * t + 4 ≤ n) (ht2 : 400 * (n : ℝ) ≤ p * (1 - p) * (t : ℝ) ^ 2) :
    ((n - 2).choose t : ℝ) * (2 / √((n - 2 - t : ℕ) * p * (1 - p))) ^ t ≤ (1 / 2) ^ t := by
  set m := n - 2 - t
  set q := p * (1 - p)
  have hq : 0 < q := mul_pos hp0 (by linarith)
  have hm : (m : ℝ) + t + 2 = n := by exact_mod_cast (by omega : m + t + 2 = n)
  have hn2 : ((n - 2 : ℕ) : ℝ) = n - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num
  have hm2 : (n : ℝ) - 2 ≤ 2 * m := by
    have : n - 2 ≤ 2 * m := by omega
    have h' : ((n - 2 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast this
    rwa [hn2] at h'
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmq : (m : ℝ) * p * (1 - p) = m * q := by ring
  rw [hmq]
  set X := √(m * q)
  have hX : 0 < X := sqrt_pos.mpr (by positivity)
  have hX2 : X ^ 2 = m * q := sq_sqrt (by positivity)
  have he : exp 1 < 3 := by linarith [exp_one_lt_d9]
  have he0 : 0 < exp 1 := exp_pos 1
  have hn2' : (0 : ℝ) ≤ n - 2 := by linarith
  -- the key inequality `4 e (n - 2) ≤ t X`
  have hkey : 4 * exp 1 * (n - 2) ≤ t * X := by
    have hsq : (4 * exp 1 * (n - 2)) ^ 2 ≤ (t * X) ^ 2 := by
      rw [show ((t : ℝ) * X) ^ 2 = (t : ℝ) ^ 2 * X ^ 2 by ring, hX2]
      have h1 : (4 * exp 1 * ((n : ℝ) - 2)) ^ 2 ≤ 144 * ((n : ℝ) - 2) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have h2 : 144 * ((n : ℝ) - 2) ^ 2 ≤ 400 * n * m := by nlinarith
      have h3 : 400 * (n : ℝ) * m ≤ (t : ℝ) ^ 2 * (m * q) := by nlinarith
      linarith
    nlinarith [mul_pos (by linarith : (0 : ℝ) < t) hX]
  have hbase : exp 1 * ((n - 2 : ℕ) : ℝ) * (2 / X) / t ≤ 1 / 2 := by
    rw [hn2, div_le_iff₀ (by linarith), mul_div_assoc']
    rw [div_le_iff₀ hX]
    nlinarith
  have hbase0 : 0 ≤ exp 1 * ((n - 2 : ℕ) : ℝ) * (2 / X) / t := by positivity
  calc ((n - 2).choose t : ℝ) * (2 / X) ^ t
      ≤ (exp 1 * ((n - 2 : ℕ) : ℝ) * (2 / X) / t) ^ t :=
        cast_choose_mul_pow_le _ _ (by positivity)
    _ ≤ (1 / 2) ^ t := pow_le_pow_left₀ hbase0 hbase t

/-- For `c > 0` there is `S` with `2 s ^ 6 exp (-c s) ≤ 1` for all `s ≥ S`. -/
theorem exists_two_mul_pow_six_mul_exp_le {c : ℝ} (hc : 0 < c) :
    ∃ S : ℝ, ∀ s ≥ S, 2 * s ^ 6 * exp (-(c * s)) ≤ 1 := by
  have hev : ∀ᶠ x in Filter.atTop, x ^ 6 * exp (-x) ≤ c ^ 6 / 2 :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).eventually (ge_mem_nhds (by positivity))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
  refine ⟨X / c, fun s hs => ?_⟩
  have hcs : X ≤ c * s := by
    rw [ge_iff_le, div_le_iff₀ hc] at hs
    linarith
  have h := hX (c * s) hcs
  have hc6 : 0 < c ^ 6 := by positivity
  have h' : c ^ 6 * (s ^ 6 * exp (-(c * s))) ≤ c ^ 6 * (1 / 2) := by
    rw [mul_pow] at h
    linarith
  have := le_of_mul_le_mul_left h' hc6
  linarith

/-- The choice of the parameters: if `A > 0`, `A² q = 400` and `√n ≥ 2 A + 1 / A + 6`, then
`t = ⌈A √n⌉` satisfies `1 ≤ t`, `2 t + 4 ≤ n`, `400 n ≤ q t²` and `A √n ≤ t`, and
`r = ⌊(n - 2) / t⌋` satisfies `√n / (2 A) ≤ r`. -/
theorem ceil_params_spec {A q : ℝ} (hA : 0 < A) (hA2 : A ^ 2 * q = 400) {n : ℕ}
    (hs : 2 * A + 1 / A + 6 ≤ √(n : ℝ)) :
    1 ≤ ⌈A * √(n : ℝ)⌉₊ ∧ 2 * ⌈A * √(n : ℝ)⌉₊ + 4 ≤ n ∧
      400 * (n : ℝ) ≤ q * (⌈A * √(n : ℝ)⌉₊ : ℝ) ^ 2 ∧ A * √(n : ℝ) ≤ ⌈A * √(n : ℝ)⌉₊ ∧
        √(n : ℝ) / (2 * A) ≤ ((n - 2) / ⌈A * √(n : ℝ)⌉₊ : ℕ) := by
  set s := √(n : ℝ)
  set t := ⌈A * s⌉₊
  have hA1 : 0 < 1 / A := by positivity
  have hs0 : 0 < s := by linarith
  have hs2 : s ^ 2 = n := sq_sqrt (Nat.cast_nonneg _)
  have hC2 : 2 * (A * s) + 1 / A * s + 6 ≤ s ^ 2 := by
    have h1 : (2 * A + 1 / A + 6) * s ≤ s * s := mul_le_mul_of_nonneg_right hs hs0.le
    have h2 : 6 ≤ s := by linarith
    nlinarith
  have hAs : 0 < A * s := by positivity
  have ht_ge : A * s ≤ t := Nat.le_ceil _
  have ht_lt : (t : ℝ) < A * s + 1 := Nat.ceil_lt_add_one hAs.le
  have ht1 : 1 ≤ t := Nat.one_le_ceil_iff.mpr hAs
  have htn : 2 * t + 4 ≤ n := by
    have : (2 * t + 4 : ℝ) ≤ n := by
      rw [← hs2]
      have : 0 ≤ 1 / A * s := by positivity
      linarith
    exact_mod_cast this
  refine ⟨ht1, htn, ?_, ht_ge, ?_⟩
  · have hq : q = 400 / A ^ 2 := by
      field_simp
      linarith
    have h1 : (A * s) ^ 2 ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ hAs.le ht_ge 2
    have h2 : 400 * (n : ℝ) = q * (A * s) ^ 2 := by
      rw [hq, ← hs2]
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by rw [hq]; positivity)
  · set r := (n - 2) / t
    have hr_lt : n - 2 < t * (r + 1) := Nat.lt_mul_div_succ (n - 2) (by omega)
    have h1 : (n : ℝ) - 2 < t * (r + 1) := by
      have : ((n - 2 : ℕ) : ℝ) < ((t * (r + 1) : ℕ) : ℝ) := by exact_mod_cast hr_lt
      rw [Nat.cast_sub (by omega : 2 ≤ n)] at this
      push_cast at this
      exact this
    by_contra hcon
    push Not at hcon
    have h2 : (t : ℝ) * (r + 1) ≤ (A * s + 1) * (s / (2 * A) + 1) :=
      mul_le_mul ht_lt.le (by linarith) (by positivity) (by positivity)
    have h3 : (A * s + 1) * (s / (2 * A) + 1) = s ^ 2 / 2 + A * s + 1 / A * s / 2 + 1 := by
      field_simp
      ring
    rw [h3] at h2
    linarith

/-- The last step: if `P ≤ n² (n X + Y)` with `X, Y ≤ e²`, `n = s²`, `n ≥ 1` and
`2 s⁶ e ≤ 1` with `e ≥ 0`, then `P ≤ e`. -/
theorem le_of_pair_bounds {P X Y e s : ℝ} {n : ℕ} (hP : P ≤ n ^ 2 * (n * X + Y))
    (hX : X ≤ e * e) (hY : Y ≤ e * e) (he : 0 ≤ e) (hs2 : s ^ 2 = n) (hn : (1 : ℝ) ≤ n)
    (hfin : 2 * s ^ 6 * e ≤ 1) : P ≤ e := by
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have h1 : (n : ℝ) * X + Y ≤ n * (e * e) + n * (e * e) := by
    have : Y ≤ n * (e * e) := hY.trans (le_mul_of_one_le_left (by positivity) hn)
    have := mul_le_mul_of_nonneg_left hX hn0
    linarith
  have h2 : (n : ℝ) ^ 2 * (n * X + Y) ≤ (2 * s ^ 6 * e) * e := by
    calc (n : ℝ) ^ 2 * (n * X + Y) ≤ n ^ 2 * (n * (e * e) + n * (e * e)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * (s ^ 2) ^ 3 * e) * e := by rw [hs2]; ring
      _ = (2 * s ^ 6 * e) * e := by ring
  calc P ≤ (2 * s ^ 6 * e) * e := hP.trans h2
    _ ≤ 1 * e := mul_le_mul_of_nonneg_right hfin he
    _ = e := one_mul e

/-- **Two rounds suffice at a fixed edge probability** (refinement prop::two_rounds, Paper
Proposition A.1): for every `p` with `0 < p < 1` there are `c > 0` and `n₀` such that for all
`n ≥ n₀` the colouring of `G(n, p)` after two full rounds of refinement from the constant
colouring is not discrete with probability at most `exp (-c √n)`. -/
theorem exists_prob_not_isDiscrete_rounds_two_le (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      prob n p {G : Graph n | ¬ IsDiscrete (rounds G 2)} ≤ exp (-(c * √n)) := by
  set q := p * (1 - p)
  have hq : 0 < q := mul_pos hp0 (by linarith)
  set μ := 1 - max p (1 - p)
  have hμ : 0 < μ := by
    have := max_lt hp1 (by linarith : 1 - p < 1)
    linarith
  have hμ1 : μ ≤ 1 := by
    have : 0 ≤ max p (1 - p) := le_max_of_le_left hp0.le
    linarith
  set A := 20 / √q
  have hA : 0 < A := div_pos (by norm_num) (sqrt_pos.mpr hq)
  have hA2 : A ^ 2 * q = 400 := by
    rw [div_pow, sq_sqrt hq.le]
    field_simp
    norm_num
  set c₁ := min (A / 2) (μ / (2 * A))
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by positivity)
  obtain ⟨S₃, hS₃⟩ := exists_two_mul_pow_six_mul_exp_le (by positivity : 0 < c₁ / 2)
  set S := max (2 * A + 1 / A + 6) S₃
  have hS0 : 0 ≤ S := le_max_of_le_left (by positivity)
  refine ⟨c₁ / 2, by positivity, ⌈S ^ 2⌉₊, fun n hn => ?_⟩
  set s := √(n : ℝ)
  have hs : S ≤ s := by
    rw [le_sqrt hS0 (Nat.cast_nonneg _)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hs0 : 0 ≤ s := sqrt_nonneg _
  obtain ⟨ht1, htn, ht2, ht_ge, hrR⟩ :=
    ceil_params_spec (q := q) hA hA2 ((le_max_left _ _).trans hs)
  set t := ⌈A * s⌉₊
  set r := (n - 2) / t
  have hr : t * r ≤ n - 2 := Nat.mul_div_le (n - 2) t
  have key := prob_not_isDiscrete_rounds_two_le hp0 hp1 ht1 (by omega) hr (n := n)
  set e := exp (-(c₁ / 2 * s))
  have hee : e * e = exp (-(c₁ * s)) := by
    rw [← exp_add]
    ring_nf
  have b1 : ((n - 2).choose t : ℝ) * (2 / √((n - 2 - t : ℕ) * p * (1 - p))) ^ t ≤ e * e := by
    refine (choose_mul_atom_pow_le hp0 hp1 ht1 htn ht2).trans ((half_pow_le_exp t).trans ?_)
    rw [hee, exp_le_exp]
    have h1 : c₁ * s ≤ A / 2 * s := mul_le_mul_of_nonneg_right (min_le_left _ _) hs0
    linarith
  have b2 : max p (1 - p) ^ r ≤ e * e := by
    have hρ : max p (1 - p) = 1 - μ := by ring
    rw [hρ]
    refine (one_sub_pow_le_exp hμ1 r).trans ?_
    rw [hee, exp_le_exp]
    have h1 : c₁ * s ≤ μ / (2 * A) * s := mul_le_mul_of_nonneg_right (min_le_right _ _) hs0
    have h2 : μ / (2 * A) * s = μ * (s / (2 * A)) := by ring
    have h3 : μ * (s / (2 * A)) ≤ μ * r := mul_le_mul_of_nonneg_left hrR hμ.le
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  exact le_of_pair_bounds key b1 b2 (exp_pos _).le (sq_sqrt (Nat.cast_nonneg _)) hn1
    (hS₃ s ((le_max_right _ _).trans hs))

end GraphLinear.Refine
