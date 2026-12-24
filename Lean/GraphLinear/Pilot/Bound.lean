import GraphLinear.Input.Facts
import GraphLinear.Pilot.Log
import GraphLinear.Random.Negligible
import GraphLinear.Refine.TwoRoundsLaw

/-!
# The cost bound of the pilot and its expectation

`Bpilot A j R n G` bounds the number of structured operations of the pilot program on a pair
`(G, H)` by a function of `G` alone: linear in `n + m`, plus the fallback on both graphs, which
is paid only when two rounds of refinement do not give a discrete colouring of `G`
(`fallbackCost`, for the rounds `mrounds` of the machine, which have the cells of the rounds of
the refinement section). It is an isomorphism invariant (`Bpilot_iso`).

* `exists_worst_le` (`linear lem::exact`, last sentence, for `j ≥ 1`): `7 B(G) ≤ exp (c b ^ j)`;
* `exists_expect_Bpilot_le`: at a fixed `0 < p < 1`, `E_{G(n, p)} [7 B(G)] ≤ C n²` for all
  `n ≥ 1`, by the probability theorem of two rounds of refinement
  (`Refine.exists_expect_cost_le`); the quasi-polynomial bound `f A j n` of the fallback is
  absorbed by the probability `exp (-c √n)` of a non-discrete colouring
  (`exists_f_mul_exp_le`).
-/

namespace GraphLinear.Pilot

open Input Refine Real

variable {n : ℕ}

open Classical in
/-- The cost of the fallback on one graph, paid only when two rounds do not give a discrete
colouring: writing the graph on the tape, Wiebking's program, reading the numbering back. -/
noncomputable def fallbackCost (A j R n : ℕ) (G : Graph n) : ℕ :=
  if IsDiscrete (mrounds G 2) then 0 else 110 * (n + 1) ^ 2 + Scales.f A j n + R

/-- **The cost bound of the pilot program** on `G` (structured operations; the machine pays at
most seven steps per operation): linear in `n + m`, plus the fallback on both graphs. `R` is the
number of registers of Wiebking's program. -/
noncomputable def Bpilot (A j R n : ℕ) (G : Graph n) : ℕ :=
  5000 * (n + edgeCount G + 1) + 2 * fallbackCost A j R n G

theorem fallbackCost_of_isDiscrete (A j R : ℕ) {G : Graph n} (h : IsDiscrete (mrounds G 2)) :
    fallbackCost A j R n G = 0 := by
  simp [fallbackCost, h]

theorem fallbackCost_of_not_isDiscrete (A j R : ℕ) {G : Graph n}
    (h : ¬ IsDiscrete (mrounds G 2)) :
    fallbackCost A j R n G = 110 * (n + 1) ^ 2 + Scales.f A j n + R := by
  simp [fallbackCost, h]

theorem fallbackCost_eq_of_discBit {A j R : ℕ} {G H : Graph n} (h : discBit G = discBit H) :
    fallbackCost A j R n G = fallbackCost A j R n H := by
  have hd := isDiscrete_iff_of_discBit h
  unfold fallbackCost
  by_cases hG : IsDiscrete (mrounds G 2)
  · simp only [hG, hd.1 hG, ↓reduceIte]
  · have hH : ¬ IsDiscrete (mrounds H 2) := fun h => hG (hd.2 h)
    simp only [hG, hH, ↓reduceIte]

theorem Bpilot_iso (A j R n : ℕ) (G G' : Graph n) (h : Nonempty (G ≃g G')) :
    Bpilot A j R n G = Bpilot A j R n G' := by
  obtain ⟨φ⟩ := h
  simp only [Bpilot, edgeCount_iso φ, fallbackCost_eq_of_discBit (discBit_iso φ)]

theorem fallbackCost_le (A j R n : ℕ) (G : Graph n) :
    fallbackCost A j R n G ≤ 110 * (n + 1) ^ 2 + Scales.f A j n + R := by
  unfold fallbackCost
  split_ifs <;> omega

/-- The bound in powers of two. -/
theorem Bpilot_le {A j : ℕ} (R : ℕ) (G : Graph n) (hj : 1 ≤ j) :
    Bpilot A j R n G ≤ (5222 + 2 * R) * 2 ^ ((A + 2) * Scales.b n ^ j) := by
  set b := Scales.b n
  set N := (A + 2) * b ^ j
  have hb : n + 2 ≤ 2 ^ b := Scales.add_two_le_two_pow_b n
  have hbj : b ≤ b ^ j := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ j := Nat.pow_le_pow_right (Scales.one_le_b n) hj
  have hsq : (n + 2) ^ 2 ≤ 2 ^ N := by
    calc (n + 2) ^ 2 ≤ (2 ^ b) ^ 2 := Nat.pow_le_pow_left hb 2
      _ = 2 ^ (2 * b) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by simp only [N]; nlinarith)
  have hf : Scales.f A j n ≤ 2 ^ N :=
    Nat.pow_le_pow_right (by norm_num) (by simp only [N]; nlinarith)
  have h1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  have hm := edgeCount_le_sq G
  have hfb := fallbackCost_le A j R n G
  have e1 : n + edgeCount G + 1 ≤ 2 ^ N := by nlinarith
  have e2 : (n + 1) ^ 2 ≤ 2 ^ N := by nlinarith
  have e3 : R ≤ R * 2 ^ N := Nat.le_mul_of_pos_right _ h1
  unfold Bpilot
  nlinarith

/-- **Worst case** (`linear lem::exact`, last sentence, for `j ≥ 1`):
`7 B(G) ≤ exp (c b ^ j)`. -/
theorem exists_worst_le (A j R : ℕ) (hj : 1 ≤ j) : ∃ c : ℝ, ∀ n (G : Graph n),
    ((7 * Bpilot A j R n G : ℕ) : ℝ) ≤ exp (c * (Scales.b n : ℝ) ^ j) := by
  refine ⟨((7 * (5222 + 2 * R) + (A + 2) : ℕ) : ℝ), fun n G => ?_⟩
  have h := Bpilot_le (A := A) R G hj
  set N := (A + 2) * Scales.b n ^ j with hN
  have hb1 : (1 : ℝ) ≤ (Scales.b n : ℝ) ^ j :=
    one_le_pow₀ (by exact_mod_cast Scales.one_le_b n)
  have h2e : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hC : ((7 * (5222 + 2 * R) : ℕ) : ℝ) ≤ exp ((7 * (5222 + 2 * R) : ℕ) : ℝ) := by
    linarith [add_one_le_exp ((7 * (5222 + 2 * R) : ℕ) : ℝ)]
  have h2N : (2 : ℝ) ^ N ≤ exp (N : ℝ) := by
    calc (2 : ℝ) ^ N ≤ exp 1 ^ N := pow_le_pow_left₀ (by norm_num) h2e N
      _ = exp (N : ℝ) := by rw [← exp_nat_mul, mul_one]
  have hle : 7 * Bpilot A j R n G ≤ 7 * (5222 + 2 * R) * 2 ^ N := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left 7 h
  calc ((7 * Bpilot A j R n G : ℕ) : ℝ) ≤ ((7 * (5222 + 2 * R) * 2 ^ N : ℕ) : ℝ) := by
        exact_mod_cast hle
    _ = ((7 * (5222 + 2 * R) : ℕ) : ℝ) * (2 : ℝ) ^ N := by push_cast; ring
    _ ≤ exp ((7 * (5222 + 2 * R) : ℕ) : ℝ) * exp (N : ℝ) :=
        mul_le_mul hC h2N (by positivity) (exp_pos _).le
    _ = exp ((7 * (5222 + 2 * R) : ℕ) + (N : ℝ)) := (exp_add _ _).symm
    _ ≤ exp ((7 * (5222 + 2 * R) + (A + 2) : ℕ) * (Scales.b n : ℝ) ^ j) := by
        rw [exp_le_exp, hN]
        push_cast
        nlinarith

/-- The quasi-polynomial term is absorbed by `exp (-c √n)`. -/
theorem exists_f_mul_exp_le (A j : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ Cf : ℝ, 1 ≤ Cf ∧ ∀ n : ℕ, (Scales.f A j n : ℝ) * exp (-(c * √n)) ≤ Cf := by
  obtain ⟨N₁, h₁⟩ := Scales.exists_b_pow_le (2 * (j + 1))
  obtain ⟨N₂, h₂⟩ := Scales.exists_le_mul_b (A : ℝ) hc
  refine ⟨max 1 (Scales.f A j (max N₁ N₂)), le_max_left _ _, fun n => ?_⟩
  have h2e : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  by_cases hn : max N₁ N₂ ≤ n
  · have hb0 : (0 : ℝ) ≤ Scales.b n := Nat.cast_nonneg _
    have hsq : (Scales.b n : ℝ) ^ (j + 1) ≤ √n := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _), ← pow_mul, mul_comm]
      exact h₁ n (le_of_max_le_left hn)
    have hA : (A : ℝ) ≤ c * Scales.b n := h₂ n (le_of_max_le_right hn)
    have hAb : (A : ℝ) * (Scales.b n : ℝ) ^ j ≤ c * √n := by
      calc (A : ℝ) * (Scales.b n : ℝ) ^ j ≤ c * Scales.b n * (Scales.b n : ℝ) ^ j :=
            mul_le_mul_of_nonneg_right hA (by positivity)
        _ = c * (Scales.b n : ℝ) ^ (j + 1) := by ring
        _ ≤ c * √n := mul_le_mul_of_nonneg_left hsq hc.le
    have hf : (Scales.f A j n : ℝ) ≤ exp ((A : ℝ) * (Scales.b n : ℝ) ^ j) := by
      calc (Scales.f A j n : ℝ) = (2 : ℝ) ^ (A * Scales.b n ^ j) := by simp [Scales.f]
        _ ≤ exp 1 ^ (A * Scales.b n ^ j) := pow_le_pow_left₀ (by norm_num) h2e _
        _ = exp ((A : ℝ) * (Scales.b n : ℝ) ^ j) := by
            rw [← exp_nat_mul, mul_one]; push_cast; ring_nf
    calc (Scales.f A j n : ℝ) * exp (-(c * √n)) ≤ exp (c * √n) * exp (-(c * √n)) :=
          mul_le_mul_of_nonneg_right (hf.trans (exp_le_exp.2 hAb)) (exp_pos _).le
      _ = 1 := by rw [← exp_add]; simp
      _ ≤ _ := le_max_left _ _
  · push Not at hn
    have hmono : (Scales.f A j n : ℝ) ≤ Scales.f A j (max N₁ N₂) := by
      exact_mod_cast Scales.f_mono A j hn.le
    have he : exp (-(c * √n)) ≤ 1 :=
      exp_le_one_iff.2 (by have := Real.sqrt_nonneg (n : ℝ); nlinarith)
    calc (Scales.f A j n : ℝ) * exp (-(c * √n)) ≤ Scales.f A j (max N₁ N₂) * 1 :=
          mul_le_mul hmono he (exp_pos _).le (by positivity)
      _ ≤ _ := by rw [mul_one]; exact le_max_right _ _

/-- **The expectation of the cost bound at a fixed `p`** is at most `C n²`, by the probability
theorem of two rounds of refinement (`Refine.exists_expect_cost_le`). -/
theorem exists_expect_Bpilot_le (A j R : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      Random.expect n p (fun G => ((7 * Bpilot A j R n G : ℕ) : ℝ)) ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨c, hc, n₀, h⟩ := exists_expect_cost_le hp0 hp1
  obtain ⟨Cf, hCf1, hCf⟩ := exists_f_mul_exp_le A j hc
  set M₀ : ℝ := 110 * ((n₀ : ℝ) + 1) ^ 2 + Scales.f A j n₀ + R with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  refine ⟨105000 + 14 * (440 + Cf + R) + 14 * M₀, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  set F : Graph n → ℝ := fun G => (fallbackCost A j R n G : ℝ) with hF
  set M : ℝ := 110 * ((n : ℝ) + 1) ^ 2 + Scales.f A j n + R with hM
  have hM0 : 0 ≤ M := by positivity
  have hFM : ∀ G, ¬ IsDiscrete (rounds G 2) → F G ≤ M := fun G hG => by
    simp [hF, hM, fallbackCost, isDiscrete_mrounds_iff, hG]
  have hF0 : ∀ G, IsDiscrete (rounds G 2) → F G = 0 := fun G hG => by
    simp [hF, fallbackCost, isDiscrete_mrounds_iff, hG]
  have hEF : Random.expect n p F ≤ (440 + Cf + R + M₀) * (n : ℝ) ^ 2 := by
    have hsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
    by_cases hn₀ : n₀ ≤ n
    · have h1 := h n hn₀ F M hM0 hFM hF0
      have he1 : exp (-(c * √n)) ≤ 1 :=
        exp_le_one_iff.2 (by have := Real.sqrt_nonneg (n : ℝ); nlinarith)
      have he0 : 0 ≤ exp (-(c * √n)) := (exp_pos _).le
      have h2 : M * exp (-(c * √n)) ≤ 110 * ((n : ℝ) + 1) ^ 2 + Cf + R := by
        have := hCf n
        rw [hM]
        nlinarith
      have h3 : 110 * ((n : ℝ) + 1) ^ 2 ≤ 440 * (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    · push Not at hn₀
      have h1 : Random.expect n p F ≤ M :=
        Random.expect_le_of_le hp0.le hp1.le fun G => by
          by_cases hG : IsDiscrete (rounds G 2)
          · rw [hF0 G hG]; exact hM0
          · exact hFM G hG
      have hMM : M ≤ M₀ := by
        have hf : (Scales.f A j n : ℝ) ≤ Scales.f A j n₀ := by
          exact_mod_cast Scales.f_mono A j hn₀.le
        have hn' : (n : ℝ) ≤ n₀ := by exact_mod_cast hn₀.le
        rw [hM, hM₀]
        nlinarith
      nlinarith
  have hpt : ∀ G : Graph n, ((7 * Bpilot A j R n G : ℕ) : ℝ) ≤
      35000 * ((n : ℝ) + (n : ℝ) ^ 2 + 1) + 14 * F G := by
    intro G
    have hm : (edgeCount G : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast edgeCount_le_sq G
    simp only [Bpilot, hF]
    push_cast
    nlinarith
  calc Random.expect n p (fun G => ((7 * Bpilot A j R n G : ℕ) : ℝ))
      ≤ Random.expect n p (fun G => 35000 * ((n : ℝ) + (n : ℝ) ^ 2 + 1) + 14 * F G) :=
        Random.expect_mono hp0.le hp1.le hpt
    _ = 35000 * ((n : ℝ) + (n : ℝ) ^ 2 + 1) + 14 * Random.expect n p F := by
        rw [show (fun G => 35000 * ((n : ℝ) + (n : ℝ) ^ 2 + 1) + 14 * F G) =
          (fun _ => 35000 * ((n : ℝ) + (n : ℝ) ^ 2 + 1)) + (fun G => 14 * F G) from rfl,
          Random.expect_add, Random.expect_const, Random.expect_const_mul]
    _ ≤ (105000 + 14 * (440 + Cf + R) + 14 * M₀) * (n : ℝ) ^ 2 := by nlinarith

end GraphLinear.Pilot
