import GraphLinear.Active.Link
import GraphLinear.Isolation.Third
import GraphLinear.Isolation.Fourth
import GraphLinear.Transfer.Marks

/-!
# The weight remaining after each phase (`components lem::active`)

"Fix `a > 0`. With probability at least `1 - e^{-Ω(L)}` over the four samples, simultaneously
for all initial colourings of `J` respecting them and all phases, the set `V_t` remaining after
parameter `t` satisfies `∑_{x ∈ V_t} (1 + d_A(x)) ≤ K_a w / f_a(t)`."

The good event of the marks (`Good`): the event of `disparity lem::up` with the degrees, the sum
bound of `isolation lem::third` and the sum bound of `isolation lem::fourth`. On it the bound
holds for every respecting colouring (`activeBound_of_good`). The good event is a product over
the samples: `lem::up` is an event of the first two samples, `lem::third` of the third given
the first two and `lem::fourth` of the fourth given the first three (`markProb_not_good_le`).
The export is `active` in the shape `Transfer.MarkedBound` of `anchors prop::transfer`.
-/

namespace GraphLinear

open Finset

namespace Active

open Blocks Components Samples Scales Phases
open scoped Classical

variable {n : ℕ}

section Link

variable {J : Graph n} {V : Finset (Fin n)} {M : Marks n} {c₀ : Fin n → ℕ}

/-- **The good event of `components lem::active`** for the marks `M` (no colouring): the event
of `disparity lem::up` with the degrees for the coefficient `a' + 2`, the sum bound of
`isolation lem::third` for `g = f_{8(a+1)}` and the sum bound of `isolation lem::fourth` for `g`
with the coefficient `a'` on the cells. The first is an event of `(M 0, M 1)`, the second of
`(M 0, M 1, M 2)`, the third of all four samples. -/
structure Good (a j a' : ℕ) (Ku : ℝ) (K₃ K₄ : ℕ) (J : Graph n) (V : Finset (Fin n))
    (M : Marks n) : Prop where
  /-- `disparity lem::up` with the degrees. -/
  up : Disparity.UpDegrees (a' + 2) j Ku J V (M 0) (M 1)
  /-- `isolation lem::third`: `∑_x g(b_x) ≤ K₃ n`. -/
  third : ∑ x ∈ V, f (8 * (a + 1)) j (Isolation.bOf (refB J V M) V (M 2) x) ≤ K₃ * n
  /-- `isolation lem::fourth`: `∑_C λ_C g(λ_C) ≤ K₄ (n + ∑_C |C| f_{a'}(|C|))`. -/
  fourth : ∑ C ∈ cells J V M, lamOf J V M C * f (8 * (a + 1)) j (lamOf J V M C) ≤
    K₄ * (n + ∑ C ∈ cells J V M, #C * f a' j #C)

/-- The constant `K_a` of `components lem::active` in terms of the constants of the three
events. -/
noncomputable def activeConst (j a' : ℕ) (Ku : ℝ) (K₃ K₄ : ℕ) : ℕ :=
  16 * ⌈Ku⌉₊ + K₃ + K₄ * (1 + f a' j 1 + ⌈Ku⌉₊)

/-- Step AC2 on the good event: `∑_x (1 + d_A(x))² ≤ 16 ⌈K⌉ w` for every colouring that
respects the marks. -/
theorem Good.sum_sq_le {a j a' : ℕ} {Ku : ℝ} {K₃ K₄ : ℕ} (hj : 1 ≤ j)
    (h : Good a j a' Ku K₃ K₄ J V M) (hres : Respects V M c₀) :
    ∑ x ∈ V, (1 + mdegOn (startMat J V c₀) V x) ^ 2 ≤
      16 * ⌈Ku⌉₊ * (n + Input.edgeCount J) := by
  have h1 := Disparity.UpEvent.sum_sq_startMat_le hj
    (h.up.up.mono (Nat.le_add_left 2 a') le_rfl) hres
  have h2 : Ku * ((n : ℝ) + Input.edgeCount J) ≤ (⌈Ku⌉₊ : ℝ) * ((n : ℝ) + Input.edgeCount J) :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil Ku) (by positivity)
  have h3 : ((∑ x ∈ V, (1 + mdegOn (startMat J V c₀) V x) ^ 2 : ℕ) : ℝ) ≤
      ((16 * ⌈Ku⌉₊ * (n + Input.edgeCount J) : ℕ) : ℝ) := by
    push_cast at h1 ⊢
    linarith
  exact_mod_cast h3

/-- `isolation lem::third`, the cells, on the good event: `∑_C |C| f_{a'}(|C|) ≤
n f_{a'}(1) + ⌈K⌉ w` (the degree form of `disparity lem::up` for the coefficient `a' + 1`). -/
theorem Good.sum_cells_le {a j a' : ℕ} {Ku : ℝ} {K₃ K₄ : ℕ} (hj : 1 ≤ j)
    (h : Good a j a' Ku K₃ K₄ J V M) :
    ∑ C ∈ cells J V M, #C * f a' j #C ≤
      n * f a' j 1 + ⌈Ku⌉₊ * (n + Input.edgeCount J) := by
  have hB : IsSymmOn (refB J V M) V := Disparity.refMat_isSymmOn J V (M 0) (M 1)
  have h1 := (Isolation.third_cells a' j hj (refB J V M) V hB (M 2) _ _ (isStar_starCol J V M)
    (8 * L j n) (fun x hx => h.up.refMat_deg_le hx)).2
  have h2 := h.up.refMat_sum_le
  have h3 : Ku * ((n : ℝ) + Input.edgeCount J) ≤ (⌈Ku⌉₊ : ℝ) * ((n : ℝ) + Input.edgeCount J) :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil Ku) (by positivity)
  have h4 : ∑ v ∈ V, f (a' + 1) j (mdegOn (refB J V M) V v) ≤
      ⌈Ku⌉₊ * (n + Input.edgeCount J) := by
    have h5 : ((∑ v ∈ V, f (a' + 1) j (mdegOn (refB J V M) V v) : ℕ) : ℝ) ≤
        ∑ v ∈ V, (f (a' + 2) j (mdegOn (Disparity.refMat J V (M 0) (M 1)) V v) : ℝ) := by
      push_cast
      exact sum_le_sum fun v _ => by
        exact_mod_cast f_mono_A j (mdegOn (refB J V M) V v) (Nat.le_succ (a' + 1))
    have h6 : ((∑ v ∈ V, f (a' + 1) j (mdegOn (refB J V M) V v) : ℕ) : ℝ) ≤
        ((⌈Ku⌉₊ * (n + Input.edgeCount J) : ℕ) : ℝ) := by
      push_cast
      push_cast at h5
      linarith
    exact_mod_cast h6
  exact h1.trans (Nat.add_le_add_left h4 _)

/-- **The good event gives the bound for every respecting colouring** (the assembly of the
deterministic part of `components lem::active`): on the good event, for every colouring `c₀`
that respects the marks, `ActiveBound a j K` holds with `K = activeConst j a' Ku K₃ K₄`. -/
theorem activeBound_of_good {a j a' : ℕ} {Ku : ℝ} {K₃ K₄ : ℕ} (hj : 1 ≤ j)
    (h : Good a j a' Ku K₃ K₄ J V M) (hres : Respects V M c₀) :
    ActiveBound a j (activeConst j a' Ku K₃ K₄) n J V c₀ := by
  have hw : n ≤ n + Input.edgeCount J := Nat.le_add_right _ _
  refine active_core hj a hres (h.sum_sq_le hj hres)
    (h.third.trans (Nat.mul_le_mul_left _ hw)) ?_
  refine h.fourth.trans ?_
  have h1 := h.sum_cells_le hj
  calc K₄ * (n + ∑ C ∈ cells J V M, #C * f a' j #C)
      ≤ K₄ * (n + (n * f a' j 1 + ⌈Ku⌉₊ * (n + Input.edgeCount J))) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)
    _ ≤ K₄ * ((1 + f a' j 1 + ⌈Ku⌉₊) * (n + Input.edgeCount J)) := by
        refine Nat.mul_le_mul_left _ ?_
        nlinarith [Nat.zero_le (f a' j 1 * Input.edgeCount J)]
    _ = K₄ * (1 + f a' j 1 + ⌈Ku⌉₊) * (n + Input.edgeCount J) := by ring

end Link

/-! ## The probability

"The same events give all phases, without further sampling": the good event is a product over
the samples. `disparity lem::up` is an event of `(M 0, M 1)`; `isolation lem::third` is an event
of the third sample given the first two; `isolation lem::fourth` is an event of the fourth
sample given the first three. The order of the constants: `g = f_{8(a+1)}`; the
coefficient `a'` of the cells comes from `lem::fourth` for `g`; `lem::up` is taken for the
coefficient `a' + 2` (it gives the degree form for `a' + 1` and the square sum, which needs the
coefficient two); `lem::third` for `g` needs only the degree bound `8 L`. -/

section Probability

/-- A union bound over five events of probability `exp (-c L)` costs half of the exponent for
large `n`: `5 exp (-c L) ≤ exp (-(c / 2) L)` as soon as `c L ≥ 8`. -/
theorem five_exp_le (j : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 5 * Real.exp (-c * L j n) ≤ Real.exp (-(c / 2) * L j n) := by
  refine ⟨2 ^ ⌈8 / c⌉₊, fun n hn => ?_⟩
  have h1 : ⌈8 / c⌉₊ ≤ L j n :=
    (lt_b_of_two_pow_le hn).le.trans (Nat.le_self_pow (by omega) _)
  have h2 : 8 / c ≤ (L j n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h3 : 8 ≤ c * (L j n : ℝ) := by rwa [div_le_iff₀' hc] at h2
  have h4 : (5 : ℝ) ≤ Real.exp (c / 2 * L j n) := by
    have := Real.add_one_le_exp (c / 2 * (L j n : ℝ))
    linarith
  have h5 : Real.exp (-(c / 2) * L j n) = Real.exp (c / 2 * L j n) * Real.exp (-c * L j n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h5]
  exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le

/-- A smaller rate gives a weaker bound. -/
theorem exp_rate_le {c c' : ℝ} (h : c' ≤ c) (j n : ℕ) :
    Real.exp (-c * L j n) ≤ Real.exp (-c' * L j n) := by
  refine Real.exp_le_exp.2 ?_
  have h0 : (0 : ℝ) ≤ L j n := Nat.cast_nonneg _
  nlinarith

/-- **`components lem::active`, the probability of the good event** (a product over the
samples): there are `c > 0`, a coefficient `a'`, constants `Ku`, `K₃`, `K₄` and a threshold `N₀`,
depending only on `(a, j)`, such that for all `n ≥ N₀`, every graph `J` on `[n]` and every
active set `V` the good event fails with probability at most `5 exp (-c L)` over the four
marks. The stages: `Disparity.up_degrees` for `(M 0, M 1)`, then
`Isolation.third_components_stage` for the third sample and `Isolation.fourth_stage` for the
fourth, both with the bad event of `lem::up`. -/
theorem markProb_not_good_le (a j : ℕ) (hj : 1 ≤ j) :
    ∃ (c : ℝ) (a' : ℕ) (Ku : ℝ) (K₃ K₄ N₀ : ℕ), 0 < c ∧ ∀ n ≥ N₀, ∀ (J : Graph n)
      (V : Finset (Fin n)),
      markProb {M : Marks n | ¬ Good a j a' Ku K₃ K₄ J V M} ≤ 5 * Real.exp (-c * L j n) := by
  obtain ⟨c₄, a', K₄, N₄, hc₄, h4⟩ := Isolation.fourth_stage (8 * (a + 1)) j hj
  obtain ⟨c₁, hc₁, Ku, N₁, h1⟩ := Disparity.up_degrees (a' + 2) j hj
  obtain ⟨c₃, K₃, N₃, hc₃, h3⟩ := Isolation.third_components_stage (8 * (a + 1)) j
  refine ⟨min c₁ (min c₃ c₄), a', Ku, K₃, K₄, max N₁ (max N₃ N₄),
    lt_min hc₁ (lt_min hc₃ hc₄), fun n hn J V => ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₃ : N₃ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₄ : N₄ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  set c := min c₁ (min c₃ c₄) with hc
  -- the bad event of `lem::up`, an event of the first two samples
  set Bad : Set (Marks n) := {M | ¬ Disparity.UpDegrees (a' + 2) j Ku J V (M 0) (M 1)}
    with hBad
  have hB : markProb Bad ≤ Real.exp (-c₁ * L j n) := h1 n hn₁ J V
  have hgoodB : ∀ M, M ∉ Bad →
      IsSymmOn (refB J V M) V ∧ ∀ x ∈ V, mdegOn (refB J V M) V x ≤ 8 * L j n := fun M hM => by
    have hU : Disparity.UpDegrees (a' + 2) j Ku J V (M 0) (M 1) := not_not.1 hM
    exact ⟨Disparity.refMat_isSymmOn J V (M 0) (M 1), fun x hx => hU.refMat_deg_le hx⟩
  -- the third sample
  have e3 := h3 n hn₃ (refB J V) V Bad _ (refB_update_two J V) hB hgoodB
  -- the fourth sample
  have e4 := h4 n hn₄ (refB J V) V (starCol J V) (cells J V) Bad _ (refB_update_three J V)
    (starCol_update_three J V) (cells_update_three J V) hB (fun M hM =>
      ⟨(hgoodB M hM).1, (hgoodB M hM).2, fun C hC => Isolation.coveredCells_cell hC,
        (Isolation.third_cells a' j hj (refB J V M) V (hgoodB M hM).1 (M 2) _ _
          (isStar_starCol J V M) (8 * L j n) (hgoodB M hM).2).1⟩)
  -- the union bound
  refine le_trans (markProb_mono (fun M hM => ?_ :
    {M : Marks n | ¬ Good a j a' Ku K₃ K₄ J V M} ⊆ Bad ∪
      ({M : Marks n | (∃ x, L j n < Isolation.bOf (refB J V M) V (M 2) x) ∨
        K₃ * n < ∑ x ∈ V, f (8 * (a + 1)) j (Isolation.bOf (refB J V M) V (M 2) x)} ∪
      {M : Marks n |
        (∃ C ∈ cells J V M, 60 * L j n < Isolation.lam (refB J V M) V (starCol J V M) C (M 3)) ∨
        K₄ * (n + ∑ C ∈ cells J V M, #C * f a' j #C) <
          ∑ C ∈ cells J V M, Isolation.lam (refB J V M) V (starCol J V M) C (M 3) *
            f (8 * (a + 1)) j (Isolation.lam (refB J V M) V (starCol J V M) C (M 3))}))) ?_
  · by_contra hnot
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at hnot
    obtain ⟨hb, h3', h4'⟩ := hnot
    refine hM ⟨not_not.1 hb, ?_, ?_⟩
    · exact not_lt.1 fun h => h3' (Or.inr h)
    · exact not_lt.1 fun h => h4' (Or.inr h)
  · refine (markProb_union_le _ _).trans ?_
    have e5 := markProb_union_le
      {M : Marks n | (∃ x, L j n < Isolation.bOf (refB J V M) V (M 2) x) ∨
        K₃ * n < ∑ x ∈ V, f (8 * (a + 1)) j (Isolation.bOf (refB J V M) V (M 2) x)}
      {M : Marks n |
        (∃ C ∈ cells J V M, 60 * L j n < Isolation.lam (refB J V M) V (starCol J V M) C (M 3)) ∨
        K₄ * (n + ∑ C ∈ cells J V M, #C * f a' j #C) <
          ∑ C ∈ cells J V M, Isolation.lam (refB J V M) V (starCol J V M) C (M 3) *
            f (8 * (a + 1)) j (Isolation.lam (refB J V M) V (starCol J V M) C (M 3))}
    have r1 : Real.exp (-c₁ * L j n) ≤ Real.exp (-c * L j n) :=
      exp_rate_le (min_le_left _ _) j n
    have r3 : Real.exp (-c₃ * L j n) ≤ Real.exp (-c * L j n) :=
      exp_rate_le ((min_le_right _ _).trans (min_le_left _ _)) j n
    have r4 : Real.exp (-c₄ * L j n) ≤ Real.exp (-c * L j n) :=
      exp_rate_le ((min_le_right _ _).trans (min_le_right _ _)) j n
    linarith

/-- **`components lem::active`** in the shape that `anchors prop::transfer` consumes: for every
coefficient `a` (and `j ≥ 1`) there are `c > 0`, `K` and `N₀`, depending only on `(a, j)`, such
that for all `n ≥ N₀`, every graph `J` on `[n]` and every active set `V`, except with probability
`exp (-c L)` over the four marks, for EVERY colouring `c₀` that respects the marks and every
phase `i` the set that remains after the parameter `t = 2 ^ i` has weight
`∑_x (1 + d_A(x)) ≤ K (n + |E(J)|) / f_a(t)`. -/
theorem active (a j : ℕ) (hj : 1 ≤ j) :
    ∃ c : ℝ, 0 < c ∧ ∃ K N₀ : ℕ, Transfer.MarkedBound j (ActiveBound a j K) c N₀ := by
  obtain ⟨c, a', Ku, K₃, K₄, N₀, hc, h⟩ := markProb_not_good_le a j hj
  obtain ⟨N₁, hN₁⟩ := five_exp_le j hc
  refine ⟨c / 2, by positivity, activeConst j a' Ku K₃ K₄, max N₀ N₁, fun n hn J V => ?_⟩
  refine le_trans (markProb_mono fun M hM => ?_)
    ((h n ((le_max_left _ _).trans hn) J V).trans (hN₁ n ((le_max_right _ _).trans hn)))
  obtain ⟨χ, hres, hbad⟩ := hM
  exact fun hG => hbad (activeBound_of_good hj hG hres)

/-- `components lem::active` with everything unfolded: except with probability `exp (-c L)`
over the marks, no colouring `c₀` that respects the marks and no phase `i` has
`weightAt J V c₀ (i + 1) · f_a(2^i) > K (n + |E(J)|)`. -/
theorem active_unfolded (a j : ℕ) (hj : 1 ≤ j) :
    ∃ c : ℝ, 0 < c ∧ ∃ K N₀ : ℕ, ∀ n ≥ N₀, ∀ (J : Graph n) (V : Finset (Fin n)),
      markProb {M : Marks n | ∃ c₀ : Fin n → ℕ, Respects V M c₀ ∧ ∃ i,
        K * (n + Input.edgeCount J) < weightAt J V c₀ (i + 1) * f a j (2 ^ i)} ≤
        Real.exp (-c * (L j n : ℝ)) := by
  obtain ⟨c, hc, K, N₀, h⟩ := active a j hj
  refine ⟨c, hc, K, N₀, fun n hn J V => le_trans (markProb_mono fun M hM => ?_) (h n hn J V)⟩
  obtain ⟨c₀, hres, i, hi⟩ := hM
  exact ⟨c₀, hres, fun hA => absurd (hA i) (not_le.2 hi)⟩

/-- `components lem::active` in the shape of the hypothesis `hact` of
`Independent.indepFacts_of_active`: for every exponent `j ≥ 3` and every coefficient `a`. -/
theorem active_hyp : ∀ j, 3 ≤ j → ∀ a : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ K N₀ : ℕ,
    Transfer.MarkedBound j (ActiveBound a j K) c N₀ :=
  fun j hj a => active a j (by omega)

end Probability

end Active

end GraphLinear
