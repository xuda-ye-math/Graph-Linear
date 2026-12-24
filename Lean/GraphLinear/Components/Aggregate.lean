import GraphLinear.Components.Series
import GraphLinear.Components.Witnesses

/-!
# The aggregate cost of the exterior components

components lem::aggregate (the paper's Lemma `lem:residual`, first half): for every `ε > 0`,
uniformly on the intermediate range, outside a negligible event every component `J` of the
graph induced on the exterior `U` of the auxiliary core has order at most `L`, and
`∑_J |J| f(|J|) ≤ ε n` (the outline's `o(n)`).

The proof. By propagation lem::outside, `|U| ≤ n / b⁴` outside a negligible event. A component
of order `a > L` then has `a ≤ n / b⁴`, and lem::witnesses with `t = 1` and the union bound over
`a` give a negligible probability (`prob_large_comp`). For `a ≤ L`, at least
`t_a = ⌈n e^{-a n p/32}⌉ + L` components of order `a` occur only with negligible probability
(`prob_many_small`). On the remaining event the aggregate cost is at most
`n ∑_{a ≤ L} a f(a) e^{-a n p/32} + (L+1) L² f(L) ≤ ε n` (`extCost_le_of_counts`,
`aggregate_asymptotics`).
-/

namespace GraphLinear.Components

open Finset Real Scales GraphLinear.Random GraphLinear.Propagation
open scoped Classical

variable {n : ℕ}

/-- The aggregate cost `∑_J |J| f(|J|)` over the components `J` of `G[U]`, `U` the exterior of
the auxiliary core. -/
noncomputable def extCost (f : ℕ → ℕ) (G : Graph n) (p : ℝ) : ℕ :=
  ∑ J ∈ comps G (exterior G p), #J * f #J

/-- The cap `t_a = ⌈n e^{-a n p / 32}⌉ + L` on the number of components of order `a ≤ L`
(`n e^{-α a n p / 2}` with `α = 1/16`). -/
noncomputable def capCount (j n : ℕ) (p : ℝ) (a : ℕ) : ℕ :=
  ⌈(n : ℝ) * exp (-(a * (n * p)) / 32)⌉₊ + L j n

/-- The good event of lem::aggregate at precision `ε`: every component of `G[U]` has order at
most `L`, and `∑_J |J| f(|J|) ≤ ε n`. -/
def ExtGood (A j : ℕ) (ε : ℝ) (n : ℕ) (p : ℝ) (G : Graph n) : Prop :=
  (∀ J ∈ comps G (exterior G p), #J ≤ L j n) ∧ (extCost (f A j) G p : ℝ) ≤ ε * n

/-- The union bound with given bounds on the two parts. -/
theorem prob_union_le_of_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S T : Set (Graph n)}
    {x y : ℝ} (hS : prob n p S ≤ x) (hT : prob n p T ≤ y) : prob n p (S ∪ T) ≤ x + y :=
  (prob_union_le hp0 hp1 S T).trans (add_le_add hS hT)

/-- `t_a ≥ n e^{-a n p / 32}`. -/
theorem le_capCount (j n : ℕ) (p : ℝ) (a : ℕ) :
    (n : ℝ) * exp (-(a * (n * p)) / 32) ≤ capCount j n p a := by
  unfold capCount
  push_cast
  linarith [Nat.le_ceil ((n : ℝ) * exp (-(a * (n * p)) / 32)),
    (Nat.cast_nonneg (L j n) : (0 : ℝ) ≤ L j n)]

/-- `t_a ≥ L`. -/
theorem L_le_capCount (j n : ℕ) (p : ℝ) (a : ℕ) : L j n ≤ capCount j n p a :=
  Nat.le_add_left _ _

/-- lem::aggregate, step 3 (deterministic): when every component of `G[U]` has order at most
`M`, the aggregate cost is `∑_{a=1}^M (number of components of order a) · a f(a)` (components
are nonempty). -/
theorem extCost_eq_sum_counts (f : ℕ → ℕ) (G : Graph n) (p : ℝ) {M : ℕ}
    (hM : ∀ J ∈ comps G (exterior G p), #J ≤ M) :
    extCost f G p = ∑ a ∈ Icc 1 M, extCount G p a * (a * f a) := by
  unfold extCost
  rw [← sum_fiberwise_of_maps_to (g := fun J => #J) (t := Icc 1 M) fun J hJ =>
    mem_Icc.2 ⟨card_pos.2 (connectedOn_of_mem_comps hJ).1, hM J hJ⟩]
  refine sum_congr rfl fun a _ => ?_
  rw [extCount, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun J hJ => by rw [(mem_filter.1 hJ).2]

/-- lem::aggregate, step 4 (deterministic, on the good event): if every component of `G[U]` has
order at most `L` and fewer than `t_a` components have order `a ≤ L`, then
`∑_J |J| f(|J|) ≤ n ∑_{a=1}^L a f(a) e^{-a n p/32} + (L+1) L² f(L)`: the number of components
of order `a` is at most `t_a - 1 ≤ n e^{-a n p/32} + L`, and `∑_{a ≤ L} a f(a) ≤ L² f(L)` since
`f` is nondecreasing. -/
theorem extCost_le_of_counts (A j : ℕ) {p : ℝ} {G : Graph n}
    (hM : ∀ J ∈ comps G (exterior G p), #J ≤ L j n)
    (hcnt : ∀ a ∈ Icc 1 (L j n), extCount G p a < capCount j n p a) :
    (extCost (f A j) G p : ℝ) ≤
      n * ∑ a ∈ Icc 1 (L j n), (a : ℝ) * f A j a * exp (-(a * (n * p)) / 32) +
        ((L j n : ℝ) + 1) * L j n ^ 2 * f A j (L j n) := by
  rw [extCost_eq_sum_counts (f A j) G p hM]
  push_cast
  have hc : ∀ a ∈ Icc 1 (L j n),
      (extCount G p a : ℝ) ≤ n * exp (-(a * (n * p)) / 32) + L j n := by
    intro a ha
    have h2 : (⌈(n : ℝ) * exp (-(a * (n * p)) / 32)⌉₊ : ℝ) <
        n * exp (-(a * (n * p)) / 32) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : ((extCount G p a + 1 : ℕ) : ℝ) ≤ (capCount j n p a : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (hcnt a ha)
    simp only [capCount] at h3
    push_cast at h3
    linarith
  have hL0 : (0 : ℝ) ≤ L j n := Nat.cast_nonneg _
  have hf0 : (0 : ℝ) ≤ f A j (L j n) := Nat.cast_nonneg _
  have hsumL : ∑ a ∈ Icc 1 (L j n), (a : ℝ) * f A j a ≤ L j n * (L j n * f A j (L j n)) := by
    calc ∑ a ∈ Icc 1 (L j n), (a : ℝ) * f A j a
        ≤ ∑ _a ∈ Icc 1 (L j n), (L j n : ℝ) * f A j (L j n) := sum_le_sum fun a ha => by
          have haL := (mem_Icc.1 ha).2
          have h1 : (a : ℝ) ≤ L j n := by exact_mod_cast haL
          have h2 : (f A j a : ℝ) ≤ f A j (L j n) := by exact_mod_cast f_mono A j haL
          exact mul_le_mul h1 h2 (Nat.cast_nonneg _) hL0
      _ = L j n * (L j n * f A j (L j n)) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp
  have h4 : (L j n : ℝ) * (L j n * (L j n * f A j (L j n))) ≤
      ((L j n : ℝ) + 1) * L j n ^ 2 * f A j (L j n) := by
    nlinarith [mul_nonneg (mul_nonneg hL0 hL0) hf0]
  calc ∑ a ∈ Icc 1 (L j n), (extCount G p a : ℝ) * (a * f A j a)
      ≤ ∑ a ∈ Icc 1 (L j n), ((n : ℝ) * exp (-(a * (n * p)) / 32) + L j n) * (a * f A j a) :=
        sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hc a ha) (by positivity)
    _ = n * ∑ a ∈ Icc 1 (L j n), (a : ℝ) * f A j a * exp (-(a * (n * p)) / 32) +
          L j n * ∑ a ∈ Icc 1 (L j n), (a : ℝ) * f A j a := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hsumL hL0]

/-- lem::aggregate, step 5: on `|U| ≤ n / b⁴`, a component of `G[U]` of order `a > L` has
`a ≤ n / b⁴`; lem::witnesses with `t = 1` and the union bound over `a` give a negligible
probability (`large_sum_negligible`). -/
theorem prob_large_comp (j : ℕ) :
    Negligible j DenseRange fun n p => prob n p {G : Graph n |
      (#(exterior G p) : ℝ) ≤ n / (b n : ℝ) ^ 4 ∧ ∃ J ∈ comps G (exterior G p), L j n < #J} := by
  obtain ⟨N₀, hw⟩ := witnesses
  refine (large_sum_negligible j).mono N₀ fun n hn p hp => ?_
  have hp0 : 0 ≤ p := hp.nonneg
  have hp1 : p ≤ 1 := hp.le_one
  set s := (Ioc (L j n) n).filter fun a : ℕ => (a : ℝ) ≤ n / (b n : ℝ) ^ 4 with hs
  have hsub : {G : Graph n | (#(exterior G p) : ℝ) ≤ n / (b n : ℝ) ^ 4 ∧
        ∃ J ∈ comps G (exterior G p), L j n < #J} ⊆
      ⋃ a ∈ s, {G | 1 ≤ extCount G p a} := by
    rintro G ⟨hU, J, hJ, hLJ⟩
    have hJU : #J ≤ #(exterior G p) := card_le_of_mem_comps hJ
    have hJn : #J ≤ n := hJU.trans ((card_le_univ _).trans (by simp))
    refine Set.mem_biUnion (x := #J) (Finset.mem_coe.2 (mem_filter.2
      ⟨mem_Ioc.2 ⟨hLJ, hJn⟩, (Nat.cast_le.2 hJU).trans hU⟩)) ?_
    exact card_pos.2 ⟨J, mem_filter.2 ⟨hJ, rfl⟩⟩
  have hterm : ∀ a ∈ s, prob n p {G | 1 ≤ extCount G p a} ≤
      (n : ℝ) * exp (-(a * (n * p)) / 16) := by
    intro a ha
    rw [hs, mem_filter, mem_Ioc] at ha
    have ha1 : 1 ≤ a := (one_le_L j n).trans ha.1.1.le
    have h := hw n hn p hp a 1 ha1 le_rfl (by simpa using ha.2)
    simpa using h
  calc _ ≤ prob n p (⋃ a ∈ s, {G | 1 ≤ extCount G p a}) := prob_mono hp0 hp1 hsub
    _ ≤ ∑ a ∈ s, prob n p {G | 1 ≤ extCount G p a} := prob_biUnion_le hp0 hp1 _ _
    _ ≤ ∑ a ∈ s, (n : ℝ) * exp (-(a * (n * p)) / 16) := sum_le_sum hterm
    _ ≤ ∑ a ∈ Ioc (L j n) n, (n : ℝ) * exp (-(a * (n * p)) / 16) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

/-- lem::aggregate, step 6 (deterministic): `t` components of order `a` of `G[U]` are disjoint
subsets of `U`, so `t a ≤ |U|`. -/
theorem mul_le_card_exterior {G : Graph n} {p : ℝ} {a t : ℕ} (h : t ≤ extCount G p a) :
    t * a ≤ #(exterior G p) := by
  set s := (comps G (exterior G p)).filter fun J => #J = a with hs
  have hdisj : (s : Set (Finset (Fin n))).PairwiseDisjoint id := fun J hJ J' hJ' hne =>
    disjoint_of_mem_comps (mem_filter.1 (mem_coe.1 hJ)).1 (mem_filter.1 (mem_coe.1 hJ')).1 hne
  calc t * a ≤ #s * a := Nat.mul_le_mul_right _ h
    _ = #(s.biUnion id) := by
        rw [card_biUnion hdisj]
        exact (sum_const_nat fun J hJ => (show #(id J) = a from (mem_filter.1 hJ).2)).symm
    _ ≤ #(exterior G p) :=
        card_le_card (biUnion_subset.2 fun J hJ => subset_of_mem_comps (mem_filter.1 hJ).1)

/-- lem::aggregate, step 6: on `|U| ≤ n / b⁴`, at least `t_a` components of some order `a ≤ L`
occur only with negligible probability. If `a t_a > n / b⁴` the event is empty
(`mul_le_card_exterior`); otherwise lem::witnesses and `witness_tail_arith` give
`e^{-a n p t_a/64} ≤ e^{-n p L/64}` (`a ≥ 1`, `t_a ≥ L`), and there are `L` orders. -/
theorem prob_many_small (j : ℕ) :
    Negligible j DenseRange fun n p => prob n p {G : Graph n |
      (#(exterior G p) : ℝ) ≤ n / (b n : ℝ) ^ 4 ∧
        ∃ a ∈ Icc 1 (L j n), capCount j n p a ≤ extCount G p a} := by
  obtain ⟨N₀, hw⟩ := witnesses
  refine (small_sum_negligible j).mono N₀ fun n hn p hp => ?_
  have hp0 : 0 ≤ p := hp.nonneg
  have hp1 : p ≤ 1 := hp.le_one
  have hx : (100 : ℝ) ≤ n * p := by linarith [hp.le_mul]
  set E : ℕ → Set (Graph n) := fun a => {G | (#(exterior G p) : ℝ) ≤ n / (b n : ℝ) ^ 4 ∧
    capCount j n p a ≤ extCount G p a} with hE
  have hsub : {G : Graph n | (#(exterior G p) : ℝ) ≤ n / (b n : ℝ) ^ 4 ∧
        ∃ a ∈ Icc 1 (L j n), capCount j n p a ≤ extCount G p a} ⊆
      ⋃ a ∈ Icc 1 (L j n), E a := by
    rintro G ⟨hU, a, ha, hc⟩
    exact Set.mem_biUnion ha ⟨hU, hc⟩
  have hterm : ∀ a ∈ Icc 1 (L j n), prob n p (E a) ≤ exp (-(n * p * L j n) / 64) := by
    intro a ha
    have ha1 : 1 ≤ a := (mem_Icc.1 ha).1
    have htL := L_le_capCount j n p a
    have ht1 : 1 ≤ capCount j n p a := (one_le_L j n).trans htL
    have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hnp : (0 : ℝ) ≤ n * p := by linarith
    by_cases hta : ((capCount j n p a * a : ℕ) : ℝ) ≤ n / (b n : ℝ) ^ 4
    · have htL' : (L j n : ℝ) ≤ capCount j n p a := by exact_mod_cast htL
      have h1 : (n * p) * (L j n : ℝ) ≤ (n * p) * capCount j n p a :=
        mul_le_mul_of_nonneg_left htL' hnp
      have h2 : (n * p) * (capCount j n p a : ℝ) ≤ a * (n * p) * capCount j n p a := by
        have : (0 : ℝ) ≤ (n * p) * capCount j n p a := by positivity
        nlinarith
      calc prob n p (E a) ≤ prob n p {G | capCount j n p a ≤ extCount G p a} :=
            prob_mono hp0 hp1 fun G hG => hG.2
        _ ≤ (n * exp (-(a * (n * p)) / 16)) ^ capCount j n p a /
              (capCount j n p a).factorial := hw n hn p hp a _ ha1 ht1 hta
        _ ≤ exp (-(a * (n * p) * capCount j n p a) / 64) :=
            witness_tail_arith n ht1 (by nlinarith) (le_capCount j n p a)
        _ ≤ exp (-(n * p * L j n) / 64) := exp_le_exp.2 (by linarith)
    · have hempty : E a = ∅ := by
        ext G
        simp only [hE, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hU hcnt
        exact hta ((Nat.cast_le.2 (mul_le_card_exterior hcnt)).trans hU)
      rw [hempty, prob_empty]
      positivity
  calc _ ≤ prob n p (⋃ a ∈ Icc 1 (L j n), E a) := prob_mono hp0 hp1 hsub
    _ ≤ ∑ a ∈ Icc 1 (L j n), prob n p (E a) := prob_biUnion_le hp0 hp1 _ _
    _ ≤ ∑ _a ∈ Icc 1 (L j n), exp (-(n * p * L j n) / 64) := sum_le_sum hterm
    _ = (L j n : ℝ) * exp (-(n * p * L j n) / 64) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp

/-- components lem::aggregate (the paper's Lemma `lem:residual`, first half): for every
`ε > 0`, uniformly on the intermediate range, outside a negligible event every component of
`G[U]` has order at most `L` and `∑_J |J| f(|J|) ≤ ε n` (the outline's `o(n)`). It combines
propagation lem::outside (`|U| ≤ n / b⁴`), `prob_large_comp`, `prob_many_small`,
`extCost_le_of_counts` and `aggregate_asymptotics`. -/
theorem aggregate (A j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Negligible j MidRange fun n p => prob n p {G : Graph n | ¬ ExtGood A j ε n p G} := by
  obtain ⟨N, hN⟩ := aggregate_asymptotics A j hε
  refine (((outside j).add ((prob_large_comp j).mono_range fun n p hp => hp.1)).add
    ((prob_many_small j).mono_range fun n p hp => hp.1)).mono N fun n hn p hp => ?_
  have hp0 : 0 ≤ p := hp.1.nonneg
  have hp1 : p ≤ 1 := hp.1.le_one
  refine (prob_mono hp0 hp1 ?_).trans
    (prob_union_le_of_le hp0 hp1 (prob_union_le_of_le hp0 hp1 le_rfl le_rfl) le_rfl)
  intro G hG
  by_cases h1 : (#(exterior G p) : ℝ) ≤ n / (b n : ℝ) ^ 4
  · by_cases h2 : ∃ J ∈ comps G (exterior G p), L j n < #J
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · by_cases h3 : ∃ a ∈ Icc 1 (L j n), capCount j n p a ≤ extCount G p a
      · exact Or.inr ⟨h1, h3⟩
      · exfalso
        push Not at h2 h3
        exact hG ⟨h2, (extCost_le_of_counts A j h2 h3).trans (hN n hn p hp.1)⟩
  · exact Or.inl (Or.inl (Or.inl (not_le.1 h1)))

end GraphLinear.Components
