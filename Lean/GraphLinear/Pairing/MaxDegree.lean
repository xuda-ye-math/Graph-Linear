import GraphLinear.Random.Degree
import GraphLinear.Random.Negligible
import GraphLinear.Random.Ranges

/-!
# The maximum degree in the sparse range

`pairing lem::small` (2): throughout the sparse range `0 ≤ n p ≤ D ℓ`, the maximum degree of
`G(n, p)` is at most `L = b^(j+3)` outside a negligible event. By the union bound over the
vertices and the binomial tail, a violation has probability at most
`n (e (n - 1) p / (L + 1))^(L + 1) ≤ e^(-b^(j+2))` for `n` large.
-/

namespace GraphLinear.Pairing

open Finset Real Scales GraphLinear.Random

/-- The arithmetic of `pairing lem::small` (2): on the sparse range `(n - 1) p ≤ D ℓ`, and for
`n` large `e D ℓ / (L + 1) ≤ e^(-2)` (as `L = b^(j+3)` and `b ≥ 2^(ℓ-1)`) and `log n ≤ b ≤ L`,
so `n (e (n - 1) p / (L + 1))^(L + 1) ≤ n e^(-2(L + 1)) ≤ e^(-L) ≤ e^(-b^(j+2))`. -/
theorem degree_tail_le (j : ℕ) (D : ℝ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p, SparseRange D n p →
      (n : ℝ) * (exp 1 * ((n - 1 : ℕ) : ℝ) * p / ((L j n + 1 : ℕ) : ℝ)) ^ (L j n + 1) ≤
        exp (-1 * (b n : ℝ) ^ (j + 2)) := by
  set K : ℝ := exp 3 * |D| + 1 with hK
  have hKpos : 0 < K := by positivity
  have hev := (tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1 : ℝ) < 2)).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / (2 * K) by positivity))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (2 ^ 2 ^ M) 1, fun n hn p hp => ?_⟩
  obtain ⟨hp0, -, hnp⟩ := hp
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hℓ : M < ℓ n := lt_ℓ_of_le (le_of_max_le_left hn)
  have hMℓ := hM (ℓ n) hℓ.le
  have hb1 : (2 : ℝ) ^ (ℓ n - 1) ≤ b n := by exact_mod_cast two_pow_ℓ_sub_one_le_b hn1
  have hbL : (b n : ℝ) ≤ L j n := by
    have : b n ≤ b n ^ (j + 3) := le_self_pow₀ (one_le_b n) (by omega)
    exact_mod_cast this
  have hbjL : (b n : ℝ) ^ (j + 2) ≤ L j n := by
    rw [L]
    push_cast
    exact pow_le_pow_right₀ (by exact_mod_cast one_le_b n) (by omega)
  -- `K ℓ ≤ 2^(ℓ - 1) ≤ b ≤ L`
  have hKℓ : K * ℓ n ≤ (L j n : ℝ) := by
    have h2 : (2 : ℝ) ^ ℓ n = 2 * 2 ^ (ℓ n - 1) := by
      rw [← pow_succ']
      congr 1
      have := two_le_ℓ n
      omega
    rw [pow_one, div_le_iff₀ (by positivity)] at hMℓ
    calc K * ℓ n ≤ K * (1 / (2 * K) * 2 ^ ℓ n) := by gcongr
      _ = 2 ^ (ℓ n - 1) := by
          rw [h2]
          field_simp
      _ ≤ b n := hb1
      _ ≤ L j n := hbL
  set Lr : ℝ := ((L j n + 1 : ℕ) : ℝ) with hLr
  have hLpos : 0 < Lr := by positivity
  have hLLr : (L j n : ℝ) ≤ Lr := by
    rw [hLr]
    push_cast
    linarith
  have hx0 : 0 ≤ exp 1 * ((n - 1 : ℕ) : ℝ) * p / Lr := by positivity
  have hx : exp 1 * ((n - 1 : ℕ) : ℝ) * p / Lr ≤ exp (-2) := by
    rw [div_le_iff₀ hLpos]
    have h1 : ((n - 1 : ℕ) : ℝ) * p ≤ |D| * ℓ n := by
      have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      calc ((n - 1 : ℕ) : ℝ) * p ≤ n * p := mul_le_mul_of_nonneg_right this hp0
        _ ≤ D * ℓ n := hnp
        _ ≤ |D| * ℓ n := mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)
    have h3 : exp 3 * |D| * ℓ n ≤ Lr := by
      have : exp 3 * |D| * ℓ n ≤ K * ℓ n := by
        have : (0 : ℝ) ≤ ℓ n := by positivity
        nlinarith
      linarith
    have he : exp 1 = exp (-2) * exp 3 := by rw [← exp_add]; norm_num
    calc exp 1 * ((n - 1 : ℕ) : ℝ) * p = exp 1 * (((n - 1 : ℕ) : ℝ) * p) := by ring
      _ ≤ exp 1 * (|D| * ℓ n) := mul_le_mul_of_nonneg_left h1 (exp_pos 1).le
      _ = exp (-2) * (exp 3 * |D| * ℓ n) := by rw [he]; ring
      _ ≤ exp (-2) * Lr := mul_le_mul_of_nonneg_left h3 (exp_pos _).le
  -- `n ≤ 2^b ≤ e^b ≤ e^L`
  have hnexp : (n : ℝ) ≤ exp (L j n) := by
    have h1 : (n : ℝ) + 2 ≤ 2 ^ b n := by exact_mod_cast add_two_le_two_pow_b n
    have h2 : (2 : ℝ) ^ b n ≤ exp (b n) := by
      calc (2 : ℝ) ^ b n ≤ exp 1 ^ b n :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        _ = exp (b n) := by rw [← Real.exp_nat_mul, mul_one]
    have h3 : exp (b n : ℝ) ≤ exp (L j n) := exp_le_exp.mpr hbL
    linarith
  calc (n : ℝ) * (exp 1 * ((n - 1 : ℕ) : ℝ) * p / Lr) ^ (L j n + 1)
      ≤ exp (L j n) * exp (-2) ^ (L j n + 1) :=
        mul_le_mul hnexp (pow_le_pow_left₀ hx0 hx _) (by positivity) (exp_pos _).le
    _ = exp ((L j n : ℝ) + (L j n + 1 : ℕ) * (-2)) := by rw [← Real.exp_nat_mul, ← exp_add]
    _ ≤ exp (-1 * (b n : ℝ) ^ (j + 2)) := by
        rw [exp_le_exp]
        push_cast
        linarith

/-- **`pairing lem::small` (2).** Throughout the sparse range the maximum degree of `G` is at
most `L` outside a negligible event: by the union bound and the degree tail
(`prob_exists_degree_ge`), `P(Δ(G) > L) ≤ n (e (n - 1) p / (L + 1))^(L + 1) ≤ e^(-b^(j+2))`. -/
theorem small_maxDegree (j : ℕ) (D : ℝ) :
    Negligible j (SparseRange D) fun n p =>
      prob n p {G | ∃ v, L j n < (G.neighborSet v).ncard} := by
  obtain ⟨N₀, hN₀⟩ := degree_tail_le j D
  refine ⟨1, one_pos, N₀, fun n hn p hp => ?_⟩
  have hset : {G : Graph n | ∃ v, L j n < (G.neighborSet v).ncard} =
      {G | ∃ v, L j n + 1 ≤ (G.neighborSet v).ncard} := by
    ext G
    simp only [Set.mem_ofPred_eq, Nat.lt_iff_add_one_le]
  show prob n p {G : Graph n | ∃ v, L j n < (G.neighborSet v).ncard} ≤ _
  rw [hset]
  exact (prob_exists_degree_ge hp.1 hp.2.1 _).trans (hN₀ n hn p hp)

end GraphLinear.Pairing
