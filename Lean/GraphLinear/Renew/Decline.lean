import GraphLinear.Renew.Steps
import GraphLinear.Random.CondBounded

/-!
# The probability that the naming procedure declines

propagation prop::names (iii): for `N ≥ 2^(16 (r₀ + 1))` the explicit bound `declineBound N` is
at most `exp(-N^(2/3))` (`declineBound_le_aux`, `declineBound_le`); hence, for every weight
on the subgraphs of the pairs inside `W` with the one-bit conditional bounds of def::reservoir,
the procedure declines on `F ∆ X` with weight at most `exp(-N^(2/3))` times the total
(`names_decline_of_le`, `names_decline`). The weights of `G(n, θ)` meet the hypothesis
(`reservoir_weight_inf`).
-/

namespace GraphLinear

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

namespace Naming

open Trials Trials.Row Real

variable {n : ℕ}

private theorem exp_neg_one_le : exp (-1) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ exp 1 := by
    have h3 := Real.add_one_le_exp (1 : ℝ)
    linarith
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h2

private theorem exp_neg_two_le : exp (-2) ≤ 1 / 4 := by
  have h := exp_neg_one_le
  have e : exp (-2) = exp (-1) * exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  rw [e]
  have h0 : 0 ≤ exp (-1) := (exp_pos _).le
  nlinarith

/-- The polynomial comparison behind the thresholds: for `T ≥ 2^47`,
`24 T + 13 T³ + T⁸ + 1 ≤ T¹⁰ / (360 · 2^80)`. -/
private theorem poly_core {T : ℝ} (hT : (2 : ℝ) ^ 47 ≤ T) :
    24 * T + 13 * T ^ 3 + T ^ 8 + 1 ≤ T ^ 10 / (360 * 2 ^ 80) := by
  have hT1 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have h7 : (1 : ℝ) ≤ T ^ 7 := one_le_pow₀ hT1
  have h5 : (1 : ℝ) ≤ T ^ 5 := one_le_pow₀ hT1
  have h8 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ hT1
  have h3 : (0 : ℝ) ≤ T ^ 3 := by positivity
  have a1 : T ≤ T ^ 8 := by
    calc T = T * 1 := (mul_one T).symm
      _ ≤ T * T ^ 7 := mul_le_mul_of_nonneg_left h7 hT0
      _ = T ^ 8 := by ring
  have a3 : T ^ 3 ≤ T ^ 8 := by
    calc T ^ 3 = T ^ 3 * 1 := (mul_one _).symm
      _ ≤ T ^ 3 * T ^ 5 := mul_le_mul_of_nonneg_left h5 h3
      _ = T ^ 8 := by ring
  have hT2 : (2 : ℝ) ^ 94 ≤ T ^ 2 := by
    calc (2 : ℝ) ^ 94 = (2 ^ 47) ^ 2 := by rw [← pow_mul]
      _ ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
  have hc : (39 : ℝ) * (360 * 2 ^ 80) ≤ 2 ^ 94 := by norm_num
  rw [le_div_iff₀ (by positivity)]
  have h80 : (0 : ℝ) ≤ T ^ 8 := by positivity
  calc (24 * T + 13 * T ^ 3 + T ^ 8 + 1) * (360 * 2 ^ 80)
      ≤ (39 * T ^ 8) * (360 * 2 ^ 80) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
    _ = T ^ 8 * (39 * (360 * 2 ^ 80)) := by ring
    _ ≤ T ^ 8 * T ^ 2 := mul_le_mul_of_nonneg_left (hc.trans hT2) h80
    _ = T ^ 10 := by ring

/-- **prop::names (iii), the thresholds, explicit**: for every `N ≥ 2^(16 (r₀ + 1))` the
explicit bound is at most `exp(-N^(2/3))`. With `T = N^(1/12)`: `log N ≤ 12 T`, at most
`⌊log₂ N⌋ ≤ 24 T` sends, `2^r' ≤ N^(1/8) ≤ T²` and `2^h' ≤ 2^80 ⌊log₂ N⌋²` for every pair of the
schedule, so each send costs at most `exp(13 T³ - T¹⁰ / (360 · 2^80))`; and `η N ≥ 8 T⁸`. -/
theorem declineBound_le_aux {N : ℕ} (hN : r₀ < Nat.log 2 N / 16) :
    declineBound N ≤ exp (-(N : ℝ) ^ ((2 : ℝ) / 3)) := by
  have h0 := r₀_eq
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hNr : (0 : ℝ) < N := by linarith
  have hNr0 : (0 : ℝ) ≤ N := hNr.le
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (N : ℝ) ^ ((1 : ℝ) / 12) := ⟨_, rfl⟩
  have hT12 : T ^ 12 = N := by
    rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul hNr0]
    norm_num
  have hT8 : T ^ 8 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul hNr0]
    congr 1
    norm_num
  have hT0 : 0 ≤ T := by
    rw [hTdef]
    exact Real.rpow_nonneg hNr0 _
  have hTbig : (2 : ℝ) ^ 964 ≤ T := by
    have key : ∀ m : ℕ, m = 11568 → (2 : ℝ) ^ m ≤ N := by
      intro m hm
      have hm' : m ≤ Nat.log 2 N := by omega
      exact_mod_cast Nat.pow_le_of_le_log hN0 hm'
    have h1 := key 11568 rfl
    have h2 : ((2 : ℝ) ^ 964) ^ 12 ≤ T ^ 12 := by
      rw [hT12, ← pow_mul]
      exact h1
    exact le_of_pow_le_pow_left₀ (by norm_num) hT0 h2
  have hT47 : (2 : ℝ) ^ 47 ≤ T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hTbig
  have hT1 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT47
  have hTpos : 0 < T := lt_of_lt_of_le one_pos hT1
  have hlogN : Real.log N ≤ 12 * T := by
    rw [← hT12, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos hTpos
    push_cast
    linarith only [h1]
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 := Real.log_two_gt_d9
    linarith only [h1]
  have hlog2' : Real.log 2 ≤ 1 := by
    have h1 := Real.log_two_lt_d9
    linarith only [h1]
  have hL24 : ((Nat.log 2 N : ℕ) : ℝ) ≤ 24 * T := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN0
    have h2 : Real.log ((2 : ℝ) ^ (Nat.log 2 N)) ≤ Real.log N :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
    have h4 : ((Nat.log 2 N : ℕ) : ℝ) * (1 / 2) ≤ ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 h3
    linarith only [h4, h2, hlogN]
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ 13 * T := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * N) :=
      Real.log_le_log (by positivity) (by linarith only [hN1])
    rw [Real.log_mul (by norm_num) hNr.ne'] at h1
    linarith only [h1, hlog2', hlogN, hT1]
  have hlogN1' : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith only [hNr0])
  have hstep : ∀ p ∈ schedule N,
      stepBound N p ≤ exp (13 * T ^ 3 - T ^ 10 / (360 * 2 ^ 80)) := by
    intro p hp
    have hpar := schedule_paramOK hN p hp
    have hh := schedule_h_le hN p hp
    unfold stepBound
    have ha : (2 : ℝ) ^ p.2 ≤ T ^ 2 := by
      have h1 : 8 * p.2 ≤ Nat.log 2 N := by
        have h2 := hpar.2.2
        omega
      have h2 : (2 : ℝ) ^ (8 * p.2) ≤ N := by exact_mod_cast Nat.pow_le_of_le_log hN0 h1
      have h3 : ((2 : ℝ) ^ p.2) ^ 8 ≤ (T ^ 2) ^ 8 := by
        calc ((2 : ℝ) ^ p.2) ^ 8 = 2 ^ (8 * p.2) := by rw [← pow_mul, mul_comm]
          _ ≤ N := h2
          _ = T ^ 12 := hT12.symm
          _ ≤ T ^ 16 := pow_le_pow_right₀ hT1 (by norm_num)
          _ = (T ^ 2) ^ 8 := by rw [← pow_mul]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3
    have hfirst : ((N : ℝ) + 1) ^ (2 ^ p.2) ≤ exp (13 * T ^ 3) := by
      have e : ((N : ℝ) + 1) ^ (2 ^ p.2) =
          exp (((2 ^ p.2 : ℕ) : ℝ) * Real.log ((N : ℝ) + 1)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hNr0])]
      rw [e]
      refine exp_le_exp.2 ?_
      push_cast
      calc (2 : ℝ) ^ p.2 * Real.log ((N : ℝ) + 1) ≤ T ^ 2 * (13 * T) :=
            mul_le_mul ha hlogN1 hlogN1' (by positivity)
        _ = 13 * T ^ 3 := by ring
    have hb : (2 : ℝ) ^ p.1 ≤ 2 ^ 80 * (576 * T ^ 2) := by
      have hLpos : Nat.log 2 N ≠ 0 := by omega
      have e1 : 2 * h₀ + 2 * Nat.log 2 (Nat.log 2 N) = 80 + Nat.log 2 (Nat.log 2 N) * 2 := by
        rw [h₀_eq]
        ring
      have h1 : 2 ^ p.1 ≤ 2 ^ 80 * (Nat.log 2 N) ^ 2 := by
        calc 2 ^ p.1 ≤ 2 ^ (2 * h₀ + 2 * Nat.log 2 (Nat.log 2 N)) :=
              Nat.pow_le_pow_right (by norm_num) hh
          _ = 2 ^ 80 * (2 ^ Nat.log 2 (Nat.log 2 N)) ^ 2 := by rw [e1, pow_add, pow_mul]
          _ ≤ 2 ^ 80 * (Nat.log 2 N) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hLpos) 2)
      have h2 : (2 : ℝ) ^ p.1 ≤ 2 ^ 80 * ((Nat.log 2 N : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
      have h3 : ((Nat.log 2 N : ℕ) : ℝ) ^ 2 ≤ (24 * T) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hL24 2
      calc (2 : ℝ) ^ p.1 ≤ 2 ^ 80 * ((Nat.log 2 N : ℕ) : ℝ) ^ 2 := h2
        _ ≤ 2 ^ 80 * (24 * T) ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 ^ 80 * (576 * T ^ 2) := by ring
    have hsecond : exp (-(8 / 5) * N / 2 ^ p.1) ≤ exp (-(T ^ 10 / (360 * 2 ^ 80))) := by
      refine exp_le_exp.2 ?_
      have h4 : T ^ 10 / (360 * 2 ^ 80) ≤ (8 / 5) * N / 2 ^ p.1 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), ← hT12]
        calc T ^ 10 * (2 : ℝ) ^ p.1 ≤ T ^ 10 * (2 ^ 80 * (576 * T ^ 2)) :=
              mul_le_mul_of_nonneg_left hb (by positivity)
          _ = 8 / 5 * T ^ 12 * (360 * 2 ^ 80) := by ring
      have e : -(8 / 5 : ℝ) * N / 2 ^ p.1 = -((8 / 5) * N / 2 ^ p.1) := by ring
      rw [e]
      exact neg_le_neg h4
    calc ((N : ℝ) + 1) ^ (2 ^ p.2) * exp (-(8 / 5) * N / 2 ^ p.1)
        ≤ exp (13 * T ^ 3) * exp (-(T ^ 10 / (360 * 2 ^ 80))) :=
          mul_le_mul hfirst hsecond (exp_pos _).le (exp_pos _).le
      _ = exp (13 * T ^ 3 - T ^ 10 / (360 * 2 ^ 80)) := by
          rw [← Real.exp_add]
          congr 1
  have hsumS : ∑ t ∈ Finset.range ((schedule N).length - 1), stepBound N (scheduleAt N (t + 1)) ≤
      1 / 2 * exp (-T ^ 8) := by
    have hlen := schedule_length hN
    have h1 : ∑ t ∈ Finset.range ((schedule N).length - 1), stepBound N (scheduleAt N (t + 1)) ≤
        ∑ _t ∈ Finset.range ((schedule N).length - 1),
          exp (13 * T ^ 3 - T ^ 10 / (360 * 2 ^ 80)) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have ht' : t + 1 < (schedule N).length := by
        have h2 := Finset.mem_range.1 ht
        omega
      rw [scheduleAt_eq ht']
      exact hstep _ (List.getElem_mem ht')
    refine h1.trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcount : (((schedule N).length - 1 : ℕ) : ℝ) ≤ 24 * T := by
      have h2 : (((schedule N).length - 1 : ℕ) : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_le _ _).trans hlen
      linarith only [h2, hL24]
    have hexp24 : 24 * T ≤ exp (24 * T) := by
      have h2 := Real.add_one_le_exp (24 * T)
      linarith only [h2]
    have hpoly := poly_core hT47
    calc (((schedule N).length - 1 : ℕ) : ℝ) * exp (13 * T ^ 3 - T ^ 10 / (360 * 2 ^ 80))
        ≤ exp (24 * T) * exp (13 * T ^ 3 - T ^ 10 / (360 * 2 ^ 80)) :=
          mul_le_mul_of_nonneg_right (hcount.trans hexp24) (exp_pos _).le
      _ = exp (24 * T + (13 * T ^ 3 - T ^ 10 / (360 * 2 ^ 80))) := (Real.exp_add _ _).symm
      _ ≤ exp (-1 + -T ^ 8) := exp_le_exp.2 (by linarith only [hpoly])
      _ = exp (-1) * exp (-T ^ 8) := Real.exp_add _ _
      _ ≤ 1 / 2 * exp (-T ^ 8) := mul_le_mul_of_nonneg_right exp_neg_one_le (exp_pos _).le
  have hlast : lastBound N ≤ 1 / 2 * exp (-T ^ 8) := by
    unfold lastBound
    have hE0 : (0 : ℝ) < etaInv := by exact_mod_cast etaInv_pos
    have hE : (etaInv : ℝ) ≤ 2 ^ 3851 := by exact_mod_cast Renew.etaInv_le
    have hT4 : 8 * (etaInv : ℝ) ≤ T ^ 4 := by
      calc 8 * (etaInv : ℝ) ≤ 8 * 2 ^ 3851 := mul_le_mul_of_nonneg_left hE (by norm_num)
        _ = 2 ^ 3854 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
        _ ≤ 2 ^ 3856 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ = (2 ^ 964) ^ 4 := by rw [← pow_mul]
        _ ≤ T ^ 4 := pow_le_pow_left₀ (by positivity) hTbig 4
    have hT8pos : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ hT1
    have hM : 8 * T ^ 8 ≤ (N : ℝ) / etaInv := by
      rw [le_div_iff₀ hE0, ← hT12]
      calc 8 * T ^ 8 * (etaInv : ℝ) = T ^ 8 * (8 * etaInv) := by ring
        _ ≤ T ^ 8 * T ^ 4 := mul_le_mul_of_nonneg_left hT4 (by positivity)
        _ = T ^ 12 := by ring
    have hm : (N : ℝ) / etaInv < ((N / etaInv : ℕ) : ℝ) + 1 := by
      have h1 : N < etaInv * (N / etaInv + 1) := Nat.lt_mul_div_succ N etaInv_pos
      have h2 : (N : ℝ) < (etaInv : ℝ) * (((N / etaInv : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      rw [div_lt_iff₀ hE0, mul_comm]
      exact h2
    have e1 : -(125 / 64 : ℝ) * N / etaInv = -(125 / 64) * ((N : ℝ) / etaInv) := by ring
    rw [e1]
    generalize (N : ℝ) / (etaInv : ℝ) = M at hM hm ⊢
    generalize N / etaInv = m at hm ⊢
    have hterm1 : exp (-(125 / 64) * M) ≤ 1 / 4 * exp (-T ^ 8) := by
      calc exp (-(125 / 64) * M) ≤ exp (-2 + -T ^ 8) :=
            exp_le_exp.2 (by linarith only [hM, hT8pos])
        _ = exp (-2) * exp (-T ^ 8) := Real.exp_add _ _
        _ ≤ 1 / 4 * exp (-T ^ 8) := mul_le_mul_of_nonneg_right exp_neg_two_le (exp_pos _).le
    have hterm2 : ((1 : ℝ) / 2) ^ m ≤ 1 / 4 * exp (-T ^ 8) := by
      have hhalf : (1 : ℝ) / 2 ≤ exp (-(1 / 2)) := by
        have h1 := Real.add_one_le_exp (-(1 / 2) : ℝ)
        linarith only [h1]
      calc ((1 : ℝ) / 2) ^ m ≤ exp (-(1 / 2)) ^ m := pow_le_pow_left₀ (by norm_num) hhalf _
        _ = exp ((m : ℝ) * -(1 / 2)) := (Real.exp_nat_mul _ _).symm
        _ ≤ exp (-2 + -T ^ 8) := exp_le_exp.2 (by linarith only [hm, hM, hT8pos])
        _ = exp (-2) * exp (-T ^ 8) := Real.exp_add _ _
        _ ≤ 1 / 4 * exp (-T ^ 8) := mul_le_mul_of_nonneg_right exp_neg_two_le (exp_pos _).le
    linarith only [hterm1, hterm2]
  unfold declineBound
  rw [← hT8]
  linarith only [hsumS, hlast]

/-- **prop::names (iii), the thresholds**: there is `N₀` (namely `2^(16 (r₀ + 1))`) such that
for `N ≥ N₀` the procedure passes its first test and the explicit bound is at most
`exp(-N^(2/3))`. (The bound is in fact `exp(-Ω(N / (log N)²))`: every `h` of the schedule is
at most `80 + 2 log log N`, every `r'` at most `(log N)/8`, and there are at most `log N`
sends.) -/
theorem declineBound_le :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, r₀ < Nat.log 2 N / 16 ∧
      declineBound N ≤ exp (-(N : ℝ) ^ ((2 : ℝ) / 3)) := by
  refine ⟨Nmin, fun N hNmin => ?_⟩
  have hN : r₀ < Nat.log 2 N / 16 := (large_iff N).2 hNmin
  exact ⟨hN, declineBound_le_aux hN⟩

/-- Sums over graphs are sums over bit vectors. -/
private theorem sum_graph_eq_sum_bits (g : Graph n → ℝ) :
    ∑ X, g X = ∑ x : Pair n → Bool, g (ofBits x) :=
  Fintype.sum_equiv bitsEquiv _ _ fun X => by
    show g X = g (ofBits (toBits X))
    rw [ofBits_toBits]

/-- The hypothesis of prop::names (iii) can be met: the weights of `G(n, θ)`
restricted to the pairs inside `W` satisfy the conditional bounds of def::reservoir whenever
`d/(4N) ≤ θ ≤ 4d/N` and `θ ≤ 1` (for `N > 0` this includes `θ = d/N` once `N ≥ d`). -/
theorem reservoir_weight_inf (W : Finset (Fin n)) {N : ℕ} {θ : ℝ} (h1 : θ ≤ 1)
    (hlo : (dAux : ℝ) / (4 * N) ≤ θ) (hhi : θ ≤ 4 * dAux / N) :
    Random.CondBounded (crossBlock W W)
      (fun X => if X ≤ crossBlock W W then θ ^ X.edgeSet.ncard *
        (1 - θ) ^ ((crossBlock W W).edgeSet.ncard - X.edgeSet.ncard) else 0)
      (dAux / (4 * N)) (4 * dAux / N) := by
  have h0 : 0 ≤ θ := le_trans (by positivity) hlo
  have h := (condBounded_iff_condBdd _ _ _ _).1 (condBounded_weight_inf (crossBlock W W) h0 h1)
  exact (condBounded_iff_condBdd _ _ _ _).2 ⟨h.1, h.2.mono_bounds hlo hhi⟩

/-- **prop::names (iii) with explicit constants**: for every `N ≥ Nmin = 2^(16 (r₀ + 1))`, every
set `W` with ordered cells `P` as in def::reservoir, every fixed graph `F` and every nonnegative
weight `w` on the subgraphs of the block of `W` with the one-bit conditional bounds
`[d/(4N), 4d/N]`, the graphs `X` for which the naming procedure declines on `F ∆ X` have weight
at most `exp(-N^(2/3))` times the total weight. -/
theorem names_decline_of_le {N : ℕ} (hN : Nmin ≤ N) {W : Finset (Fin n)} {P : Cells n}
    (F : Graph n) {w : Graph n → ℝ} (hR : Reservoir N W P)
    (hw : Random.CondBounded (crossBlock W W) w (dAux / (4 * N)) (4 * dAux / N)) :
    ∑ X, w X * (if batches (symmDiff F X) W P N = none then 1 else 0) ≤
      Real.exp (-(N : ℝ) ^ ((2 : ℝ) / 3)) * ∑ X, w X := by
  have hlarge : r₀ < Nat.log 2 N / 16 := (large_iff N).2 hN
  have hv := ((condBounded_iff_condBdd _ _ _ _).1 hw).2
  have h1 := decline_le hlarge hR hv F
  have e1 : ∑ X, w X * (if batches (symmDiff F X) W P N = none then 1 else 0) =
      wprob (fun x : Pair n → Bool => w (ofBits x)) {x | batches (seen F x) W P N = none} := by
    rw [sum_graph_eq_sum_bits]
    unfold wprob
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : batches (seen F x) W P N = none
    · have hx' : batches (symmDiff F (ofBits x)) W P N = none := hx
      simp [hx, hx']
    · have hx' : ¬ batches (symmDiff F (ofBits x)) W P N = none := hx
      simp [hx, hx']
  have e2 : ∑ X, w X = ∑ x : Pair n → Bool, w (ofBits x) := sum_graph_eq_sum_bits w
  rw [e1, e2]
  refine h1.trans (mul_le_mul_of_nonneg_right (declineBound_le_aux hlarge) ?_)
  exact Finset.sum_nonneg fun x _ => hv.1 x

/-- **prop::names (iii)** (propagation prop::names, "under the conditional bounds in
def::reservoir its probability of declining is at most `exp(-Ω(N^(2/3)))` for sufficiently
large `N`"). There are `c > 0` and `N₀` such that for all `N ≥ N₀`, every number `n` of
vertices, every set `W` with ordered cells `P` as in def::reservoir, every fixed graph `F` and
every nonnegative weight `w` on the subgraphs of the block of `W` with the one-bit conditional
bounds `[d/(4N), 4d/N]`: the graphs `X` for which the naming procedure declines on `F ∆ X` have
weight at most `exp(-c N^(2/3))` times the total weight. (With `c = 1` and `N₀ = Nmin`:
`names_decline_of_le`.) -/
theorem names_decline :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (n : ℕ) (W : Finset (Fin n)) (P : Cells n) (F : Graph n)
      (w : Graph n → ℝ), Reservoir N W P →
      Random.CondBounded (crossBlock W W) w (dAux / (4 * N)) (4 * dAux / N) →
      ∑ X, w X * (if batches (symmDiff F X) W P N = none then 1 else 0) ≤
        Real.exp (-c * (N : ℝ) ^ ((2 : ℝ) / 3)) * ∑ X, w X := by
  refine ⟨1, one_pos, Nmin, fun N hN n W P F w hR hw => ?_⟩
  rw [neg_mul, one_mul]
  exact names_decline_of_le hN F hR hw

end Naming

end GraphLinear
