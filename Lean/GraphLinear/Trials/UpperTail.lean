import GraphLinear.Trials.LowerTail

/-!
# The upper tail of a count of independent events

`model lem::tails`, second bound, as finite sums for independent trials with individual rates.
For events `A k`, `k ∈ K`, that depend on pairwise disjoint sets of trials, with
`∑ Pr(A k) ≤ μ ≤ t` and `0 < t`, the number `X` of the events that occur has
`Pr(X ≥ t) ≤ (e μ / t) ^ t` (`upper_tail_events`): Markov's inequality for `e^(z X)` with
`z = ln (t / μ)` and the exponential moment `expect_exp_occur_le`. For the trials themselves
this is `upper_tail`.
-/

namespace GraphLinear

open Finset

namespace Trials

open Random Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `model lem::tails`, upper tail, step (c): for events depending on pairwise disjoint sets
of trials, `∑ Pr(A k) ≤ μ ≤ t` and `0 < t`: `Pr(#occurring ≥ t) ≤ (e μ / t) ^ t`. -/
theorem upper_tail_events {κ : Type*} {θ : ι → ℝ} (hθ : IsRates θ) (K : Finset κ)
    (B : κ → Set ι) (hB : (K : Set κ).PairwiseDisjoint B) (A : κ → Set (ι → Bool))
    (hA : ∀ k ∈ K, DetBy (B k) (· ∈ A k)) {μ t : ℝ} (hle : ∑ k ∈ K, prob θ (A k) ≤ μ)
    (hμt : μ ≤ t) (ht : 0 < t) :
    prob θ {x | t ≤ (occur K A x : ℝ)} ≤ (exp 1 * μ / t) ^ t := by
  have hM0 : 0 ≤ ∑ k ∈ K, prob θ (A k) := Finset.sum_nonneg fun k _ => prob_nonneg hθ (A k)
  have hμ0 : 0 ≤ μ := hM0.trans hle
  rcases hμ0.eq_or_lt with hμ | hμ
  · subst hμ
    classical
    have hsub : {x | t ≤ (occur K A x : ℝ)} ⊆ ⋃ k ∈ K, A k := by
      intro x hx
      have hx' : t ≤ (occur K A x : ℝ) := hx
      have hpos : 0 < occur K A x := by exact_mod_cast ht.trans_le hx'
      unfold occur at hpos
      obtain ⟨k, hk⟩ := Finset.card_pos.1 hpos
      rw [Finset.mem_filter] at hk
      exact Set.mem_iUnion₂.2 ⟨k, hk.1, hk.2⟩
    refine (prob_mono hθ hsub).trans ((prob_biUnion_le hθ K A).trans ?_)
    rw [mul_zero, zero_div, Real.zero_rpow ht.ne']
    exact hle
  · have hq : 1 ≤ t / μ := (one_le_div hμ).2 hμt
    have hq0 : 0 < t / μ := by positivity
    have hz0 : 0 ≤ log (t / μ) := log_nonneg hq
    have hsub : {x | t ≤ (occur K A x : ℝ)} ⊆
        {x | log (t / μ) * t ≤ log (t / μ) * occur K A x} :=
      fun x hx => mul_le_mul_of_nonneg_left hx hz0
    refine (prob_mono hθ hsub).trans ?_
    refine (wprob_le_exp_mul_wexpect_exp (weight_nonneg hθ)
      (fun x => log (t / μ) * occur K A x) (log (t / μ) * t)).trans ?_
    have hm := expect_exp_occur_le hθ K B hB A hA (log (t / μ))
    rw [exp_log hq0] at hm
    refine (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans ?_
    rw [← exp_add]
    have hMb : (∑ k ∈ K, prob θ (A k)) * (t / μ - 1) ≤ t - μ := by
      calc (∑ k ∈ K, prob θ (A k)) * (t / μ - 1) ≤ μ * (t / μ - 1) :=
            mul_le_mul_of_nonneg_right hle (sub_nonneg.2 hq)
        _ = t - μ := by field_simp
    have h1 : exp 1 * μ ≠ 0 := by positivity
    have hR : (exp 1 * μ / t) ^ t = exp (t - t * log (t / μ)) := by
      rw [rpow_def_of_pos (by positivity), log_div h1 ht.ne', log_mul (exp_pos 1).ne' hμ.ne',
        log_exp, log_div ht.ne' hμ.ne']
      congr 1
      ring
    rw [hR, exp_le_exp]
    nlinarith

/-- `model lem::tails`, upper tail for the trials themselves. -/
theorem upper_tail {θ : ι → ℝ} (hθ : IsRates θ) (s : Finset ι) {μ t : ℝ}
    (hle : ∑ i ∈ s, θ i ≤ μ) (hμt : μ ≤ t) (ht : 0 < t) :
    prob θ {x | t ≤ (count s x : ℝ)} ≤ (exp 1 * μ / t) ^ t := by
  have hsum : ∑ i ∈ s, prob θ {x | x i = true} = ∑ i ∈ s, θ i :=
    Finset.sum_congr rfl fun i _ => prob_coord θ i
  have h := upper_tail_events hθ s (fun i => ({i} : Set ι))
    (fun i _ j _ hij => Set.disjoint_singleton.2 hij) (fun i => {x | x i = true})
    (coord_detBy s) (hsum.trans_le hle) hμt ht
  simp only [occur_coord] at h
  exact h

end Trials

end GraphLinear
