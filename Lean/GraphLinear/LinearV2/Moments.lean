import GraphLinear.Linear.Moments

/-!
# The analytic part for a class of laws

`linear prop::excess` (step 3) and `linear lem::mean` for an arbitrary function `T n G` with
values in `ℝ≥0∞` and an arbitrary class of laws: a `LawClass` is a parametrized family of laws
on the graphs on `[n]`, each with a number `mean` that bounds its mean number of edges. The two
classes of the paper are `gnpLaws` and `indepLaws D` (`LinearV2/Classes.lean`).

From the worst case `Linear.WorstCase T j c₃` and the tail bound `TailOn` over the class
follow the vanishing excess moments (`tendsto_excess`) and, for `j ≥ 3` and a regular class
(`LawClass.Regular`: probability measures, `E m ≤ μ`, `Pr[m > n + 2 μ] ≤ 2^{-n}`), one constant
`C` with `E[T] ≤ C (n + μ)` and `Pr[T > C (n + μ)] ≤ exp (-(log₂ n) ^ 4)` for all `n ≥ 1` and all
laws of the class, and the same tail with `m` in place of `μ` (`mean_of_tailOn`).
-/

namespace GraphLinear.LinearV2

open Scales GraphLinear.Random Input MeasureTheory Filter Topology
open Real (exp)
open scoped ENNReal

variable {j : ℕ}

/-- A class of laws on the graphs of every order, given by parameters: at the order `n` the
laws `law n x` for the parameters `x` with `mem n x`, each with a number `mean n x` that bounds
its mean number of edges. The two classes of `prop::excess` are `gnpLaws` and `indepLaws D`. -/
structure LawClass where
  /-- The parameters of the laws on the graphs on `[n]`. -/
  Param : ℕ → Type
  /-- The law with a given parameter. -/
  law : ∀ n : ℕ, Param n → Measure (Graph n)
  /-- The parameters that belong to the class. -/
  mem : ∀ n : ℕ, Param n → Prop
  /-- The mean number of edges `μ = E m`. -/
  mean : ∀ n : ℕ, Param n → ℝ

/-- What `lem::mean` uses of a class of laws with independent edges: every law is a probability
measure, `E m ≤ μ` with `μ ≥ 0`, and `Pr[m > n + 2 μ] ≤ 2^{-n}` (from
`E 2^m = ∏ (1 + p_e) ≤ e^μ ≤ 4^μ` and Markov's inequality). -/
structure LawClass.Regular (𝓛 : LawClass) : Prop where
  /-- Every law of the class is a probability measure. -/
  prob : ∀ n x, 𝓛.mem n x → IsProbabilityMeasure (𝓛.law n x)
  /-- The mean is nonnegative. -/
  mean_nonneg : ∀ n x, 𝓛.mem n x → 0 ≤ 𝓛.mean n x
  /-- The mean number of edges is at most `mean`. -/
  lintegral_edges : ∀ n x, 𝓛.mem n x →
    ∫⁻ G, ENNReal.ofReal (edgeCount G) ∂𝓛.law n x ≤ ENNReal.ofReal (𝓛.mean n x)
  /-- `lem::mean`: `Pr[m > n + 2 μ] ≤ 2^{-n}`. -/
  edges_tail : ∀ n x, 𝓛.mem n x →
    𝓛.law n x {G | (n : ℝ) + 2 * 𝓛.mean n x < edgeCount G} ≤ ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹)

variable (𝓛 : LawClass) (T : ∀ n : ℕ, Graph n → ℝ≥0∞)

/-- The tail bound of `prop::excess`, uniform over a class of laws:
`Pr[T > K (n + m)] ≤ exp (-c b ^ (j + 2))` for all `n ≥ N₀` and all laws of the class, with one
rate `c` and one threshold `N₀`. -/
def TailOn (j : ℕ) (K c : ℝ) (N₀ : ℕ) : Prop :=
  ∀ n ≥ N₀, ∀ x, 𝓛.mem n x →
    𝓛.law n x {G | ENNReal.ofReal (K * (n + edgeCount G)) < T n G} ≤
      ENNReal.ofReal (exp (-(c * (b n : ℝ) ^ (j + 2))))

/-- The three bounds of `lem::mean` with the constant `C`, for a class of laws: for all `n ≥ 1`
and all laws of the class, `E[T] ≤ C (n + μ)`, `Pr[T > C (n + μ)] ≤ exp (-(log₂ n) ^ 4)`, and
the same tail with the observed number of edges `m` in place of `μ`. -/
def MeanBoundsOn (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x, 𝓛.mem n x →
    ∫⁻ G, T n G ∂𝓛.law n x ≤ ENNReal.ofReal (C * (n + 𝓛.mean n x)) ∧
    𝓛.law n x {G | ENNReal.ofReal (C * (n + 𝓛.mean n x)) < T n G} ≤
      ENNReal.ofReal (exp (-(Real.logb 2 n ^ 4))) ∧
    𝓛.law n x {G | ENNReal.ofReal (C * (n + edgeCount G)) < T n G} ≤
      ENNReal.ofReal (exp (-(Real.logb 2 n ^ 4)))

variable {𝓛 T} {c₃ K c : ℝ} {N₀ : ℕ}

/-- `prop::excess`, step 3, for any measure: the excess `(T - K (n + m))₊ ^ a` vanishes outside
the exceptional event and is at most `exp (a c₃ b ^ j)` on it. -/
theorem lintegral_excess_le (hW : Linear.WorstCase T j c₃) (K : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (ν : Measure (Graph n)) :
    ∫⁻ G, (T n G - ENNReal.ofReal (K * (n + edgeCount G))) ^ a ∂ν ≤
      ENNReal.ofReal (exp (a * c₃ * (b n : ℝ) ^ j)) *
        ν {G | ENNReal.ofReal (K * (n + edgeCount G)) < T n G} := by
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

/-- `prop::excess`, the excess moments in explicit form: for `n ≥ N₀`, every law of the class
and every `a > 0`, `E[(T - K (n + m))₊ ^ a] ≤ exp (a c₃ b ^ j) exp (-c b ^ (j + 2))`. -/
theorem lintegral_excess_le_exp (hW : Linear.WorstCase T j c₃) (hT : TailOn 𝓛 T j K c N₀)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : N₀ ≤ n) {x : 𝓛.Param n} (hx : 𝓛.mem n x) :
    ∫⁻ G, (T n G - ENNReal.ofReal (K * (n + edgeCount G))) ^ a ∂𝓛.law n x ≤
      ENNReal.ofReal (exp (a * c₃ * (b n : ℝ) ^ j) * exp (-(c * (b n : ℝ) ^ (j + 2)))) :=
  calc ∫⁻ G, (T n G - ENNReal.ofReal (K * (n + edgeCount G))) ^ a ∂𝓛.law n x
      ≤ ENNReal.ofReal (exp (a * c₃ * (b n : ℝ) ^ j)) *
          𝓛.law n x {G | ENNReal.ofReal (K * (n + edgeCount G)) < T n G} :=
        lintegral_excess_le hW K ha n _
    _ ≤ ENNReal.ofReal (exp (a * c₃ * (b n : ℝ) ^ j)) *
          ENNReal.ofReal (exp (-(c * (b n : ℝ) ^ (j + 2)))) :=
        mul_le_mul_right (hT n hn x hx) _
    _ = ENNReal.ofReal (exp (a * c₃ * (b n : ℝ) ^ j) * exp (-(c * (b n : ℝ) ^ (j + 2)))) :=
        (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

/-- `prop::excess`, the second display: for every `a > 0` the supremum over the class of
`E[(T - K (n + m))₊ ^ a]` is at most `exp (a c₃ b ^ j - c b ^ (j + 2))` and tends to `0`. -/
theorem tendsto_excess (hW : Linear.WorstCase T j c₃) (hT : TailOn 𝓛 T j K c N₀) (hc : 0 < c)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => ⨆ (x : 𝓛.Param n) (_ : 𝓛.mem n x),
      ∫⁻ G, (T n G - ENNReal.ofReal (K * (n + edgeCount G))) ^ a ∂𝓛.law n x) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨ε', hε', hεε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hne, (ENNReal.ofReal_toReal hne).le⟩
  obtain ⟨N, hN⟩ := Linear.exists_exp_mul_exp_le j (a * c₃) hc hε'
  filter_upwards [eventually_ge_atTop (max N N₀)] with n hn
  refine iSup₂_le fun x hx => ?_
  exact ((lintegral_excess_le_exp hW hT ha (le_of_max_le_right hn) hx).trans
    (ENNReal.ofReal_le_ofReal (hN n (le_of_max_le_left hn)))).trans hεε'

/-- `lem::mean`, step 1: `E[K (n + m)] ≤ K (n + μ)`. -/
theorem lintegral_linear_le (hR : 𝓛.Regular) (hK : 0 ≤ K) {n : ℕ} {x : 𝓛.Param n}
    (hx : 𝓛.mem n x) :
    ∫⁻ G, ENNReal.ofReal (K * (n + edgeCount G)) ∂𝓛.law n x ≤
      ENNReal.ofReal (K * (n + 𝓛.mean n x)) := by
  have := hR.prob n x hx
  have hμ := hR.mean_nonneg n x hx
  have hKn : 0 ≤ K * (n : ℝ) := mul_nonneg hK (Nat.cast_nonneg n)
  have h1 : ∀ G : Graph n, ENNReal.ofReal (K * (n + edgeCount G)) =
      ENNReal.ofReal (K * n) + ENNReal.ofReal K * ENNReal.ofReal (edgeCount G) := fun G => by
    rw [mul_add, ENNReal.ofReal_add hKn (mul_nonneg hK (Nat.cast_nonneg _))]
    congr 1
    exact ENNReal.ofReal_mul hK
  calc ∫⁻ G, ENNReal.ofReal (K * (n + edgeCount G)) ∂𝓛.law n x
      = ∫⁻ G, (ENNReal.ofReal (K * n) +
          ENNReal.ofReal K * ENNReal.ofReal (edgeCount G)) ∂𝓛.law n x :=
        lintegral_congr h1
    _ = ENNReal.ofReal (K * n) +
          ENNReal.ofReal K * ∫⁻ G, ENNReal.ofReal (edgeCount G) ∂𝓛.law n x := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ Measurable.of_discrete]
    _ ≤ ENNReal.ofReal (K * n) + ENNReal.ofReal K * ENNReal.ofReal (𝓛.mean n x) :=
        add_le_add le_rfl (mul_le_mul_right (hR.lintegral_edges n x hx) _)
    _ = ENNReal.ofReal (K * (n + 𝓛.mean n x)) := by
        rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add hKn (mul_nonneg hK hμ), mul_add]

/-- Under a probability measure the expectation is at most the worst-case bound. -/
theorem lintegral_le_worst (hW : Linear.WorstCase T j c₃) (n : ℕ) (ν : Measure (Graph n))
    [IsProbabilityMeasure ν] :
    ∫⁻ G, T n G ∂ν ≤ ENNReal.ofReal (exp (c₃ * (b n : ℝ) ^ j)) := by
  calc ∫⁻ G, T n G ∂ν ≤ ∫⁻ _, ENNReal.ofReal (exp (c₃ * (b n : ℝ) ^ j)) ∂ν :=
        lintegral_mono (hW n)
    _ = ENNReal.ofReal (exp (c₃ * (b n : ℝ) ^ j)) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- `lem::mean`, step 1 ("use the first excess moment for the expectation"): for `n ≥ N₀`,
`E[T] ≤ E[K (n + m)] + E[(T - K (n + m))₊] ≤ K (n + μ) + exp (c₃ b ^ j - c b ^ (j + 2))`. -/
theorem lintegral_le_of_tailOn (hR : 𝓛.Regular) (hW : Linear.WorstCase T j c₃)
    (hT : TailOn 𝓛 T j K c N₀) (hK : 0 ≤ K) {n : ℕ} (hn : N₀ ≤ n) {x : 𝓛.Param n}
    (hx : 𝓛.mem n x) :
    ∫⁻ G, T n G ∂𝓛.law n x ≤ ENNReal.ofReal (K * (n + 𝓛.mean n x) +
      exp (c₃ * (b n : ℝ) ^ j) * exp (-(c * (b n : ℝ) ^ (j + 2)))) := by
  have h1 := lintegral_excess_le_exp hW hT one_pos hn hx
  rw [one_mul] at h1
  calc ∫⁻ G, T n G ∂𝓛.law n x
      ≤ ∫⁻ G, (ENNReal.ofReal (K * (n + edgeCount G)) +
          (T n G - ENNReal.ofReal (K * (n + edgeCount G))) ^ (1 : ℝ)) ∂𝓛.law n x :=
        lintegral_mono fun G => by
          rw [ENNReal.rpow_one]
          exact le_add_tsub
    _ = ∫⁻ G, ENNReal.ofReal (K * (n + edgeCount G)) ∂𝓛.law n x +
          ∫⁻ G, (T n G - ENNReal.ofReal (K * (n + edgeCount G))) ^ (1 : ℝ) ∂𝓛.law n x :=
        lintegral_add_left Measurable.of_discrete _
    _ ≤ ENNReal.ofReal (K * (n + 𝓛.mean n x)) +
          ENNReal.ofReal (exp (c₃ * (b n : ℝ) ^ j) * exp (-(c * (b n : ℝ) ^ (j + 2)))) :=
        add_le_add (lintegral_linear_le hR hK hx) h1
    _ = _ := (ENNReal.ofReal_add (mul_nonneg hK (add_nonneg (Nat.cast_nonneg n)
          (hR.mean_nonneg n x hx))) (by positivity)).symm

/-- The expectation for every order: `E[T] ≤ K (n + μ) + ε n` for every `n` and every law of the
class, with the error term `ε n = Linear.errTerm j c₃ c N₀ n → 0` (the third clause of
`Bounds.UniformBounds`, for a class of laws). -/
theorem lintegral_le_errTerm (hR : 𝓛.Regular) (hW : Linear.WorstCase T j c₃)
    (hT : TailOn 𝓛 T j K c N₀) (hK : 0 ≤ K) (n : ℕ) {x : 𝓛.Param n} (hx : 𝓛.mem n x) :
    ∫⁻ G, T n G ∂𝓛.law n x ≤
      ENNReal.ofReal (K * (n + 𝓛.mean n x) + Linear.errTerm j c₃ c N₀ n) := by
  have := hR.prob n x hx
  by_cases hn : n < N₀
  · refine (lintegral_le_worst hW n _).trans (ENNReal.ofReal_le_ofReal ?_)
    have h0 : 0 ≤ K * (n + 𝓛.mean n x) :=
      mul_nonneg hK (add_nonneg (Nat.cast_nonneg n) (hR.mean_nonneg n x hx))
    simp only [Linear.errTerm, hn, ↓reduceIte]
    linarith
  · have h := lintegral_le_of_tailOn hR hW hT hK (not_lt.1 hn) hx
    simpa only [Linear.errTerm, hn, ↓reduceIte] using h

/-- `lem::mean`, steps 3 and 4: if `m ≤ n + 2 μ` then `K (n + m) ≤ 2 K (n + μ)`, so for
`C ≥ 2 K` and `n ≥ N₀`, `Pr[T > C (n + μ)] ≤ Pr[m > n + 2 μ] + Pr[T > K (n + m)]
≤ 2^{-n} + exp (-c b ^ (j + 2))`. -/
theorem tail_mean_le (hR : 𝓛.Regular) (hT : TailOn 𝓛 T j K c N₀) (hK : 0 ≤ K) {C : ℝ}
    (hC : 2 * K ≤ C) {n : ℕ} (hn : N₀ ≤ n) {x : 𝓛.Param n} (hx : 𝓛.mem n x) :
    𝓛.law n x {G | ENNReal.ofReal (C * (n + 𝓛.mean n x)) < T n G} ≤
      ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ + exp (-(c * (b n : ℝ) ^ (j + 2)))) := by
  have hμ := hR.mean_nonneg n x hx
  have hsub : {G : Graph n | ENNReal.ofReal (C * (n + 𝓛.mean n x)) < T n G} ⊆
      {G | (n : ℝ) + 2 * 𝓛.mean n x < edgeCount G} ∪
        {G | ENNReal.ofReal (K * (n + edgeCount G)) < T n G} := by
    intro G hG
    by_cases hm : (n : ℝ) + 2 * 𝓛.mean n x < edgeCount G
    · exact Or.inl hm
    · refine Or.inr (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hG)
      have hm' : (edgeCount G : ℝ) ≤ (n : ℝ) + 2 * 𝓛.mean n x := not_lt.1 hm
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc K * (n + edgeCount G) ≤ K * (2 * ((n : ℝ) + 𝓛.mean n x)) :=
            mul_le_mul_of_nonneg_left (by linarith) hK
        _ = 2 * K * ((n : ℝ) + 𝓛.mean n x) := by ring
        _ ≤ C * ((n : ℝ) + 𝓛.mean n x) := mul_le_mul_of_nonneg_right hC (by linarith)
  calc 𝓛.law n x {G | ENNReal.ofReal (C * (n + 𝓛.mean n x)) < T n G}
      ≤ 𝓛.law n x {G | (n : ℝ) + 2 * 𝓛.mean n x < edgeCount G} +
          𝓛.law n x {G | ENNReal.ofReal (K * (n + edgeCount G)) < T n G} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) +
          ENNReal.ofReal (exp (-(c * (b n : ℝ) ^ (j + 2)))) :=
        add_le_add (hR.edges_tail n x hx) (hT n hn x hx)
    _ = _ := (ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le).symm

/-- **`linear lem::mean` for a class of laws**, from the worst case and the tail: there is a
constant `C ≥ 0` with, for all `n ≥ 1` and all laws of the class, `E[T] ≤ C (n + μ)`,
`Pr[T > C (n + μ)] ≤ exp (-(log₂ n) ^ 4)` and `Pr[T > C (n + m)] ≤ exp (-(log₂ n) ^ 4)`. The
constant is `max (2 K + 1) (exp (c₃ b(N₁) ^ j))`: the second term is the worst running time at
the orders below the threshold `N₁`, where only `lem::exact` is available (step 6; this uses
`n ≥ 1`). Step 5 needs `2^{-n} ≤ exp (-(log₂ n) ^ 4)`, which fails exactly for
`3 ≤ n ≤ 115355`; so `N₁ > 115355`, and the constant `C` is at least the worst running time at
such orders. -/
theorem mean_of_tailOn (hR : 𝓛.Regular) (hj : 3 ≤ j) (hW : Linear.WorstCase T j c₃)
    (hT : TailOn 𝓛 T j K c N₀) (hK : 0 ≤ K) (hc₃ : 0 ≤ c₃) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ MeanBoundsOn 𝓛 T C := by
  obtain ⟨N₂, hN₂⟩ := Linear.exists_two_tails_le hj hc
  obtain ⟨N₃, hN₃⟩ := Linear.exists_exp_mul_exp_le j c₃ hc one_pos
  set N₁ := max (max N₀ N₂) N₃ with hN₁
  set C := max (2 * K + 1) (exp (c₃ * (b N₁ : ℝ) ^ j)) with hCdef
  have hC1 : 2 * K + 1 ≤ C := le_max_left _ _
  have hC2 : exp (c₃ * (b N₁ : ℝ) ^ j) ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, hC0, fun n hn x hx => ?_⟩
  have := hR.prob n x hx
  have hμ := hR.mean_nonneg n x hx
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases lt_or_ge n N₁ with hlt | hge
  · -- the orders below the threshold: the worst-case bound is below `C ≤ C (n + y)`
    have hbn : (b n : ℝ) ^ j ≤ (b N₁ : ℝ) ^ j :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast b_mono hlt.le) j
    have h2 : exp (c₃ * (b n : ℝ) ^ j) ≤ C :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbn hc₃)).trans hC2
    have hb : ∀ y : ℝ, 0 ≤ y → exp (c₃ * (b n : ℝ) ^ j) ≤ C * (n + y) := fun y hy => by
      nlinarith
    have hTle : ∀ y : ℝ, 0 ≤ y → ∀ G : Graph n, T n G ≤ ENNReal.ofReal (C * (n + y)) :=
      fun y hy G => (hW n G).trans (ENNReal.ofReal_le_ofReal (hb y hy))
    refine ⟨(lintegral_le_worst hW n _).trans (ENNReal.ofReal_le_ofReal (hb _ hμ)), ?_, ?_⟩
    · have hempty : {G : Graph n | ENNReal.ofReal (C * (n + 𝓛.mean n x)) < T n G} = ∅ :=
        Set.eq_empty_of_forall_notMem fun G hG => not_le.2 hG (hTle _ hμ G)
      rw [hempty, measure_empty]
      exact zero_le
    · have hempty : {G : Graph n | ENNReal.ofReal (C * (n + edgeCount G)) < T n G} = ∅ :=
        Set.eq_empty_of_forall_notMem fun G hG =>
          not_le.2 hG (hTle _ (Nat.cast_nonneg _) G)
      rw [hempty, measure_empty]
      exact zero_le
  · have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hge
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hge
    have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hge
    refine ⟨?_, ?_, ?_⟩
    · refine (lintegral_le_of_tailOn hR hW hT hK hn0 hx).trans (ENNReal.ofReal_le_ofReal ?_)
      have hε := hN₃ n hn3
      have hnμ : (0 : ℝ) ≤ n + 𝓛.mean n x := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hC1 hnμ, mul_nonneg hK hnμ]
    · exact (tail_mean_le hR hT hK (by linarith) hn0 hx).trans
        (ENNReal.ofReal_le_ofReal (hN₂ n hn2))
    · refine (measure_mono fun G hG => ?_).trans
        ((hT n hn0 x hx).trans (ENNReal.ofReal_le_ofReal ?_))
      · exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (by linarith) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) hG
      · have h3 := hN₂ n hn2
        have h4 : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
        linarith

/-- The bounds of `lem::mean` are monotone in the constant. -/
theorem MeanBoundsOn.mono {𝓛 : LawClass} {T : ∀ n : ℕ, Graph n → ℝ≥0∞} {C C' : ℝ}
    (hR : 𝓛.Regular) (h : MeanBoundsOn 𝓛 T C) (hC : C ≤ C') : MeanBoundsOn 𝓛 T C' := by
  intro n hn x hx
  obtain ⟨h1, h2, h3⟩ := h n hn x hx
  have hμ := hR.mean_nonneg n x hx
  have hle : ∀ y : ℝ, 0 ≤ y → C * (n + y) ≤ C' * (n + y) := fun y hy =>
    mul_le_mul_of_nonneg_right hC (add_nonneg (Nat.cast_nonneg n) hy)
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal (hle _ hμ)),
    (measure_mono fun G hG => ?_).trans h2, (measure_mono fun G hG => ?_).trans h3⟩
  · exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hle _ hμ)) hG
  · exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hle _ (Nat.cast_nonneg _))) hG

end GraphLinear.LinearV2
