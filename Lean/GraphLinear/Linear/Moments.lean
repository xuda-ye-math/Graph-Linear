import GraphLinear.Input.Format
import GraphLinear.Random.Bridge
import GraphLinear.Random.Edges
import GraphLinear.Random.Negligible

/-!
# From a worst-case bound and a tail bound to the bounds of the main results

The analytic part of `linear thm::uniform` (step 3) and of `linear cor::joint`, for an arbitrary
function `T n G` with values in `ℝ≥0∞` on the graphs on `[n]`. It uses two facts about `T`:

* `WorstCase T j c₃`: `T ≤ exp (c₃ b ^ j)` for every `n` and every graph;
* `Tail T j K c N₀`: `Pr[T > K (n + m)] ≤ exp (-c b ^ (j + 2))` for all `n ≥ N₀` and all `p`.

From them follow, with explicit bounds: the excess moments
`E[(T - K (n + m))₊ ^ a] ≤ exp (a c₃ b ^ j) exp (-c b ^ (j + 2))` for `n ≥ N₀`, which tend to
zero uniformly in `p` (`tendsto_excess`); the expectation
`E[T] ≤ K (n + p (n choose 2)) + ε n` for every `n`, where the error term `ε n = errTerm` is the
worst-case bound below `N₀` and tends to zero (`lintegral_le_errTerm`); and, for `j ≥ 3`, a
constant `C` with `E[T] ≤ C (n + p n²)` and `Pr[T > C (n + p n²)] ≤ exp (-(log₂ n) ^ 4)` for
all `n ≥ 1` and all `p` (`joint_of_tail`). The constant is
`max (2 K + 1) (exp (c₃ b(N₁) ^ j))`: the second term covers the orders below the threshold
`N₁`, where only the worst-case bound is available.
-/

namespace GraphLinear.Linear

open Scales GraphLinear.Random Input MeasureTheory Filter Topology
open Real (exp)
open scoped ENNReal

variable (T : ∀ n : ℕ, Graph n → ℝ≥0∞)

/-- The worst-case bound `T ≤ exp (c₃ b ^ j)`, for every `n` and every graph. -/
def WorstCase (j : ℕ) (c₃ : ℝ) : Prop :=
  ∀ n (G : Graph n), T n G ≤ ENNReal.ofReal (exp (c₃ * (b n : ℝ) ^ j))

/-- The tail bound `Pr[T > K (n + m)] ≤ exp (-c b ^ (j + 2))` for all `n ≥ N₀` and all `p`. -/
def Tail (j : ℕ) (K c : ℝ) (N₀ : ℕ) : Prop :=
  ∀ n ≥ N₀, ∀ p : unitInterval,
    gnp n p {G | ENNReal.ofReal (K * (n + edgeCount G)) < T n G} ≤
      ENNReal.ofReal (exp (-(c * (b n : ℝ) ^ (j + 2))))

variable {T} {j : ℕ} {c₃ K c : ℝ} {N₀ : ℕ}

/-! ### Paying on the exceptional event (`thm::uniform`, step 3) -/

/-- The excess `(T - K (n + m))₊ ^ a` vanishes outside the exceptional event and is at most
`exp (a c₃ b ^ j)` on it, so its expectation is at most `exp (a c₃ b ^ j)` times the
probability of the event. -/
theorem lintegral_excess_le (hW : WorstCase T j c₃) (K : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (p : unitInterval) :
    ∫⁻ G, (T n G - ENNReal.ofReal (K * (n + edgeCount G))) ^ a ∂gnp n p ≤
      ENNReal.ofReal (exp (a * c₃ * (b n : ℝ) ^ j)) *
        gnp n p {G | ENNReal.ofReal (K * (n + edgeCount G)) < T n G} := by
  have hM : ENNReal.ofReal (exp (c₃ * (b n : ℝ) ^ j)) ^ a =
      ENNReal.ofReal (exp (a * c₃ * (b n : ℝ) ^ j)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      show c₃ * (b n : ℝ) ^ j * a = a * c₃ * (b n : ℝ) ^ j by ring]
  rw [← lintegral_indicator_const (measurableSet_graph _)]
  refine lintegral_mono fun G => ?_
  rw [Set.indicator_apply]
  split_ifs with hG
  · rw [← hM]
    exact ENNReal.rpow_le_rpow (tsub_le_self.trans (hW n G)) ha.le
  · rw [tsub_eq_zero_of_le (not_lt.1 hG), ENNReal.zero_rpow_of_pos ha]

/-- `model lem::budget` in the form used at the top level: `exp (K b ^ j) exp (-c b ^ (j + 2))`
is eventually below any `ε > 0`. -/
theorem exists_exp_mul_exp_le (j : ℕ) (K : ℝ) {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      exp (K * (b n : ℝ) ^ j) * exp (-(c * (b n : ℝ) ^ (j + 2))) ≤ ε := by
  have h : Negligible j (fun _ (_ : Unit) => True) fun n _ => exp (-c * (b n : ℝ) ^ (j + 2)) :=
    ⟨c, hc, 0, fun _ _ _ _ => le_rfl⟩
  obtain ⟨N, hN⟩ := h.exp_mul_eventually_le K hε
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn () trivial
  rwa [neg_mul] at this

/-- `linear thm::uniform`, the excess moments in explicit form: for `n ≥ N₀`, every `p` and
every `a > 0`, `E[(T - K (n + m))₊ ^ a] ≤ exp (a c₃ b ^ j) exp (-c b ^ (j + 2))`. -/
theorem lintegral_excess_le_exp (hW : WorstCase T j c₃) (hT : Tail T j K c N₀) {a : ℝ}
    (ha : 0 < a) {n : ℕ} (hn : N₀ ≤ n) (p : unitInterval) :
    ∫⁻ G, (T n G - ENNReal.ofReal (K * (n + edgeCount G))) ^ a ∂gnp n p ≤
      ENNReal.ofReal (exp (a * c₃ * (b n : ℝ) ^ j) * exp (-(c * (b n : ℝ) ^ (j + 2)))) :=
  calc ∫⁻ G, (T n G - ENNReal.ofReal (K * (n + edgeCount G))) ^ a ∂gnp n p
      ≤ ENNReal.ofReal (exp (a * c₃ * (b n : ℝ) ^ j)) *
          gnp n p {G | ENNReal.ofReal (K * (n + edgeCount G)) < T n G} :=
        lintegral_excess_le hW K ha n p
    _ ≤ ENNReal.ofReal (exp (a * c₃ * (b n : ℝ) ^ j)) *
          ENNReal.ofReal (exp (-(c * (b n : ℝ) ^ (j + 2)))) :=
        mul_le_mul_right (hT n hn p) _
    _ = ENNReal.ofReal (exp (a * c₃ * (b n : ℝ) ^ j) * exp (-(c * (b n : ℝ) ^ (j + 2)))) :=
        (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

/-- `linear thm::uniform`, the excess moments: for every `a > 0`,
`sup_p E[(T - K (n + m))₊ ^ a] ≤ exp (a c₃ b ^ j - c b ^ (j + 2)) → 0`. -/
theorem tendsto_excess (hW : WorstCase T j c₃) (hT : Tail T j K c N₀) (hc : 0 < c) {a : ℝ}
    (ha : 0 < a) :
    Tendsto (fun n => ⨆ p : unitInterval,
      ∫⁻ G, (T n G - ENNReal.ofReal (K * (n + edgeCount G))) ^ a ∂gnp n p) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨ε', hε', hεε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hne, (ENNReal.ofReal_toReal hne).le⟩
  obtain ⟨N, hN⟩ := exists_exp_mul_exp_le j (a * c₃) hc hε'
  filter_upwards [eventually_ge_atTop (max N N₀)] with n hn
  refine iSup_le fun p => ?_
  exact ((lintegral_excess_le_exp hW hT ha (le_of_max_le_right hn) p).trans
    (ENNReal.ofReal_le_ofReal (hN n (le_of_max_le_left hn)))).trans hεε'

/-! ### The expectation (`thm::uniform`, last display) -/

/-- `E[K (n + m)] = K (n + p (n choose 2))`. -/
theorem lintegral_linear (hK : 0 ≤ K) (n : ℕ) (p : unitInterval) :
    ∫⁻ G, ENNReal.ofReal (K * (n + edgeCount G)) ∂gnp n p =
      ENNReal.ofReal (K * (n + (p : ℝ) * n.choose 2)) := by
  rw [lintegral_ofReal_gnp fun G => mul_nonneg hK (by positivity), expect_const_mul]
  have h : (fun G : Graph n => (n : ℝ) + (edgeCount G : ℝ)) =
      (fun _ => (n : ℝ)) + fun G : Graph n => (G.edgeSet.ncard : ℝ) := rfl
  rw [h, expect_add, expect_const, expect_ncard]

/-- The expectation is at most the worst-case bound. -/
theorem lintegral_le_worst (hW : WorstCase T j c₃) (n : ℕ) (p : unitInterval) :
    ∫⁻ G, T n G ∂gnp n p ≤ ENNReal.ofReal (exp (c₃ * (b n : ℝ) ^ j)) := by
  calc ∫⁻ G, T n G ∂gnp n p ≤ ∫⁻ _, ENNReal.ofReal (exp (c₃ * (b n : ℝ) ^ j)) ∂gnp n p :=
        lintegral_mono (hW n)
    _ = ENNReal.ofReal (exp (c₃ * (b n : ℝ) ^ j)) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- For `n ≥ N₀`: `E[T] ≤ E[K (n + m)] + E[(T - K (n + m))₊]
≤ K (n + p (n choose 2)) + exp (c₃ b ^ j - c b ^ (j + 2))` (the excess moment with `a = 1` and
`E m = p (n choose 2)`). -/
theorem lintegral_le_of_tail (hW : WorstCase T j c₃) (hT : Tail T j K c N₀) (hK : 0 ≤ K)
    {n : ℕ} (hn : N₀ ≤ n) (p : unitInterval) :
    ∫⁻ G, T n G ∂gnp n p ≤ ENNReal.ofReal (K * (n + (p : ℝ) * n.choose 2) +
      exp (c₃ * (b n : ℝ) ^ j) * exp (-(c * (b n : ℝ) ^ (j + 2)))) := by
  have h1 := lintegral_excess_le_exp hW hT one_pos hn p
  rw [one_mul] at h1
  calc ∫⁻ G, T n G ∂gnp n p
      ≤ ∫⁻ G, (ENNReal.ofReal (K * (n + edgeCount G)) +
          (T n G - ENNReal.ofReal (K * (n + edgeCount G))) ^ (1 : ℝ)) ∂gnp n p :=
        lintegral_mono fun G => by
          rw [ENNReal.rpow_one]
          exact le_add_tsub
    _ = ∫⁻ G, ENNReal.ofReal (K * (n + edgeCount G)) ∂gnp n p +
          ∫⁻ G, (T n G - ENNReal.ofReal (K * (n + edgeCount G))) ^ (1 : ℝ) ∂gnp n p :=
        lintegral_add_left Measurable.of_discrete _
    _ ≤ ENNReal.ofReal (K * (n + (p : ℝ) * n.choose 2)) +
          ENNReal.ofReal (exp (c₃ * (b n : ℝ) ^ j) * exp (-(c * (b n : ℝ) ^ (j + 2)))) :=
        add_le_add (lintegral_linear hK n p).le h1
    _ = _ := (ENNReal.ofReal_add (mul_nonneg hK (add_nonneg (Nat.cast_nonneg n)
          (mul_nonneg p.2.1 (Nat.cast_nonneg _)))) (by positivity)).symm

/-- The error term of the expectation bound: the worst-case bound below `N₀`, and
`exp (c₃ b ^ j - c b ^ (j + 2))` from `N₀` on. -/
noncomputable def errTerm (j : ℕ) (c₃ c : ℝ) (N₀ n : ℕ) : ℝ :=
  if n < N₀ then exp (c₃ * (b n : ℝ) ^ j)
  else exp (c₃ * (b n : ℝ) ^ j) * exp (-(c * (b n : ℝ) ^ (j + 2)))

/-- The error term is nonnegative. -/
theorem errTerm_nonneg (j : ℕ) (c₃ c : ℝ) (N₀ n : ℕ) : 0 ≤ errTerm j c₃ c N₀ n := by
  unfold errTerm
  split_ifs <;> positivity

/-- The error term tends to zero. -/
theorem tendsto_errTerm (j : ℕ) (c₃ : ℝ) {c : ℝ} (hc : 0 < c) (N₀ : ℕ) :
    Tendsto (errTerm j c₃ c N₀) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_exp_mul_exp_le j c₃ hc (half_pos hε)
  refine ⟨max N N₀, fun n hn => ?_⟩
  have h1 : errTerm j c₃ c N₀ n =
      exp (c₃ * (b n : ℝ) ^ j) * exp (-(c * (b n : ℝ) ^ (j + 2))) := by
    have hn' : ¬ n < N₀ := not_lt.2 (le_of_max_le_right hn)
    simp only [errTerm, hn', ↓reduceIte]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (errTerm_nonneg j c₃ c N₀ n), h1]
  linarith [hN n (le_of_max_le_left hn)]

/-- `linear thm::uniform`, the expectation: `E[T] ≤ K (n + p (n choose 2)) + ε n` for every
`n` and `p`, with the error term `ε n → 0`. -/
theorem lintegral_le_errTerm (hW : WorstCase T j c₃) (hT : Tail T j K c N₀) (hK : 0 ≤ K)
    (n : ℕ) (p : unitInterval) :
    ∫⁻ G, T n G ∂gnp n p ≤
      ENNReal.ofReal (K * (n + (p : ℝ) * n.choose 2) + errTerm j c₃ c N₀ n) := by
  by_cases hn : n < N₀
  · refine (lintegral_le_worst hW n p).trans (ENNReal.ofReal_le_ofReal ?_)
    have h0 : 0 ≤ K * (n + (p : ℝ) * n.choose 2) :=
      mul_nonneg hK (add_nonneg (Nat.cast_nonneg n) (mul_nonneg p.2.1 (Nat.cast_nonneg _)))
    simp only [errTerm, hn, ↓reduceIte]
    linarith
  · have h := lintegral_le_of_tail hW hT hK (not_lt.1 hn) p
    simpa only [errTerm, hn, ↓reduceIte] using h

/-! ### The main theorem (`cor::joint`) -/

/-- `cor::joint`: `2 ^ (-n)` and the tail bound are together at most `exp (-(log₂ n) ^ 4)` for
large `n`, since `b ≥ log₂ n` and `j ≥ 3`. -/
theorem exists_two_tails_le (hj : 3 ≤ j) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, ((2 : ℝ) ^ n)⁻¹ + exp (-(c * (b n : ℝ) ^ (j + 2))) ≤
      exp (-(Real.logb 2 n ^ 4)) := by
  have h1 : Negligible j (fun _ (_ : Unit) => True) fun n _ =>
      exp (-Real.log 2 * (n : ℝ)) :=
    negligible_exp_neg_mul j _ (Real.log_pos one_lt_two)
  have h2 : Negligible j (fun _ (_ : Unit) => True) fun n _ =>
      exp (-c * (b n : ℝ) ^ (j + 2)) :=
    ⟨c, hc, 0, fun _ _ _ _ => le_rfl⟩
  obtain ⟨N, hN⟩ := (h1.add h2).eventually_le_exp_neg_logb_pow_four hj
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn () trivial
  have h3 : exp (-Real.log 2 * (n : ℝ)) = ((2 : ℝ) ^ n)⁻¹ := by
    rw [show -Real.log 2 * (n : ℝ) = -((n : ℝ) * Real.log 2) by ring, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log two_pos]
  rw [h3, neg_mul] at h
  have hpos : 0 < exp (-(Real.logb 2 n) ^ 4) := Real.exp_pos _
  linarith

/-- `cor::joint`, the tail for large `n`: if `m ≤ n + p n²` then `K (n + m) ≤ 2 K (n + p n²)`,
so `Pr[T > C (n + p n²)] ≤ Pr[m > n + p n²] + Pr[T > K (n + m)] ≤ 2 ^ (-n) +
exp (-c b ^ (j + 2))` for `C ≥ 2 K` (`E[2^m] = (1 + p)^N ≤ 2^(p n²)` and Markov's
inequality). -/
theorem gnp_joint_le (hT : Tail T j K c N₀) (hK : 0 ≤ K) {C : ℝ} (hC : 2 * K ≤ C) {n : ℕ}
    (hn : N₀ ≤ n) (p : unitInterval) :
    gnp n p {G | ENNReal.ofReal (C * (n + (p : ℝ) * (n : ℝ) ^ 2)) < T n G} ≤
      ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ + exp (-(c * (b n : ℝ) ^ (j + 2)))) := by
  have hsub : {G : Graph n | ENNReal.ofReal (C * (n + (p : ℝ) * (n : ℝ) ^ 2)) < T n G} ⊆
      {G | (n : ℝ) + (p : ℝ) * (n : ℝ) ^ 2 < G.edgeSet.ncard} ∪
        {G | ENNReal.ofReal (K * (n + edgeCount G)) < T n G} := by
    intro G hG
    by_cases hm : (n : ℝ) + (p : ℝ) * (n : ℝ) ^ 2 < G.edgeSet.ncard
    · exact Or.inl hm
    · refine Or.inr (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hG)
      have hm' : (edgeCount G : ℝ) ≤ (n : ℝ) + (p : ℝ) * (n : ℝ) ^ 2 := not_lt.1 hm
      have hpn : 0 ≤ (n : ℝ) + (p : ℝ) * (n : ℝ) ^ 2 :=
        add_nonneg (Nat.cast_nonneg n) (mul_nonneg p.2.1 (by positivity))
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hpn2 : 0 ≤ (p : ℝ) * (n : ℝ) ^ 2 := mul_nonneg p.2.1 (by positivity)
      calc K * (n + edgeCount G) ≤ K * (2 * ((n : ℝ) + (p : ℝ) * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) hK
        _ = 2 * K * ((n : ℝ) + (p : ℝ) * (n : ℝ) ^ 2) := by ring
        _ ≤ C * ((n : ℝ) + (p : ℝ) * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hC hpn
  calc gnp n p {G | ENNReal.ofReal (C * (n + (p : ℝ) * (n : ℝ) ^ 2)) < T n G}
      ≤ gnp n p {G | (n : ℝ) + (p : ℝ) * (n : ℝ) ^ 2 < G.edgeSet.ncard} +
          gnp n p {G | ENNReal.ofReal (K * (n + edgeCount G)) < T n G} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) +
          ENNReal.ofReal (exp (-(c * (b n : ℝ) ^ (j + 2)))) := by
        refine add_le_add ?_ (hT n hn p)
        rw [gnp_apply]
        exact ENNReal.ofReal_le_ofReal (prob_ncard_gt_le p.2.1 p.2.2)
    _ = _ := (ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le).symm

/-- `cor::joint`, the expectation for large `n`: `K (n + p (n choose 2)) + ε ≤
(K + 1) (n + p n²)` once `ε ≤ 1 ≤ n`. -/
theorem linear_add_le (hK : 0 ≤ K) {n : ℕ} (hn : 1 ≤ n) {p ε : ℝ} (hp : 0 ≤ p) (hε : ε ≤ 1) :
    K * (n + p * n.choose 2) + ε ≤ (K + 1) * (n + p * (n : ℝ) ^ 2) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have := choose_two_le_sq_div_two (n := n)
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    linarith
  have h3 : p * (n.choose 2 : ℕ) ≤ p * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h2 hp
  have h4 : 0 ≤ p * (n : ℝ) ^ 2 := mul_nonneg hp (by positivity)
  have h5 : K * (n + p * n.choose 2) ≤ K * (n + p * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  nlinarith

/-- `linear cor::joint` from the worst case and the tail: for a constant `C`, all `n ≥ 1` and
all `p`, `E[T] ≤ C (n + p n²)` and `Pr[T > C (n + p n²)] ≤ exp (-(log₂ n) ^ 4)`. The constant
is `max (2 K + 1) (exp (c₃ b(N₁) ^ j))`, where the second term covers the worst running time at
the orders below the threshold `N₁`. -/
theorem joint_of_tail (hj : 3 ≤ j) (hW : WorstCase T j c₃) (hT : Tail T j K c N₀) (hK : 0 ≤ K)
    (hc₃ : 0 ≤ c₃) (hc : 0 < c) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ p : unitInterval,
      ∫⁻ G, T n G ∂gnp n p ≤ ENNReal.ofReal (C * (n + (p : ℝ) * (n : ℝ) ^ 2)) ∧
        gnp n p {G | ENNReal.ofReal (C * (n + (p : ℝ) * (n : ℝ) ^ 2)) < T n G} ≤
          ENNReal.ofReal (exp (-(Real.logb 2 n ^ 4))) := by
  obtain ⟨N₂, hN₂⟩ := exists_two_tails_le hj hc
  obtain ⟨N₃, hN₃⟩ := exists_exp_mul_exp_le j c₃ hc one_pos
  set N₁ := max (max N₀ N₂) N₃ with hN₁
  set C := max (2 * K + 1) (exp (c₃ * (b N₁ : ℝ) ^ j)) with hCdef
  have hC1 : 2 * K + 1 ≤ C := le_max_left _ _
  have hC2 : exp (c₃ * (b N₁ : ℝ) ^ j) ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, fun n hn p => ?_⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hpn2 : 0 ≤ (p : ℝ) * (n : ℝ) ^ 2 := mul_nonneg hp0 (by positivity)
  rcases lt_or_ge n N₁ with hlt | hge
  · -- the orders below the threshold: the worst-case bound is below `C ≤ C (n + p n²)`
    have hb : exp (c₃ * (b n : ℝ) ^ j) ≤ C * (n + (p : ℝ) * (n : ℝ) ^ 2) := by
      have hbn : (b n : ℝ) ^ j ≤ (b N₁ : ℝ) ^ j :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast b_mono hlt.le) j
      have h2 : exp (c₃ * (b n : ℝ) ^ j) ≤ C :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbn hc₃)).trans hC2
      nlinarith
    have hTle : ∀ G : Graph n, T n G ≤ ENNReal.ofReal (C * (n + (p : ℝ) * (n : ℝ) ^ 2)) :=
      fun G => (hW n G).trans (ENNReal.ofReal_le_ofReal hb)
    refine ⟨(lintegral_le_worst hW n p).trans (ENNReal.ofReal_le_ofReal hb), ?_⟩
    have hempty : {G : Graph n | ENNReal.ofReal (C * (n + (p : ℝ) * (n : ℝ) ^ 2)) < T n G} =
        ∅ := Set.eq_empty_of_forall_notMem fun G hG => not_le.2 hG (hTle G)
    rw [hempty, measure_empty]
    exact zero_le
  · have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hge
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hge
    have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hge
    constructor
    · refine (lintegral_le_of_tail hW hT hK hn0 p).trans (ENNReal.ofReal_le_ofReal ?_)
      refine (linear_add_le hK hn hp0 (hN₃ n hn3)).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · exact (gnp_joint_le hT hK (by linarith) hn0 p).trans
        (ENNReal.ofReal_le_ofReal (hN₂ n hn2))
end GraphLinear.Linear
