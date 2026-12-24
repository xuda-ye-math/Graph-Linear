import GraphLinear.Renew.History
import GraphLinear.Renew.Supply
import GraphLinear.Renew.LastSend

/-!
# The explicit bound of prop::names (iii)

Under def::reservoir, for `N ≥ 2^(16 (r₀ + 1))`: round `t + 1` meets a shortage with weight at
most `stepBound N (h', r')` times the total, `(h', r')` the next pair of the schedule
(`short_le`, from lem::renew); the last send gives fewer than `η N` names with weight at most
`lastBound N` times the total (`few_le`); the procedure declines with weight at most
`declineBound N` times the total (`decline_le`).
-/

namespace GraphLinear

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

namespace Naming

open Trials Trials.Row Real

variable {n : ℕ}

/-- The bound of lem::renew for the send that prepares the pair `p = (h', r')`:
`(N + 1)^(2^r') exp(-(8/5) 2^(-h') N)`. (For a doubling update `s² N = 2^(-h') N`, for a
decreasing update `s N = 2^(-h') N / 2`.) -/
noncomputable def stepBound (N : ℕ) (p : ℕ × ℕ) : ℝ :=
  ((N : ℝ) + 1) ^ (2 ^ p.2) * exp (-(8 / 5) * N / 2 ^ p.1)

/-- The bound for the last send: `exp(-(125/64) η N) + (1/2)^⌊η N⌋`. -/
noncomputable def lastBound (N : ℕ) : ℝ :=
  exp (-(125 / 64) * N / etaInv) + (1 / 2) ^ (N / etaInv)

/-- The explicit bound of prop::names (iii): the sum of the bounds of lem::renew over the
sends, plus the bound for the last send. -/
noncomputable def declineBound (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range ((schedule N).length - 1), stepBound N (scheduleAt N (t + 1)) + lastBound N

/-- **prop::names, one send** ("in a doubling update the target is `s² N`, and in a
decreasing update it is `2 s N`; thus lem::renew provides enough receivers"): above the
threshold and under the reservoir bounds, round `t + 1` meets a shortage after a history of
`t` rounds with weight at most `stepBound N (h', r')` times the total. -/
theorem short_le {N : ℕ} {W : Finset (Fin n)} {P : Cells n} (hN : r₀ < Nat.log 2 N / 16)
    (hR : Reservoir N W P) {v : (Pair n → Bool) → ℝ}
    (hv : CondBdd (blockBits (crossBlock W W)) v ((dAux : ℝ) / (4 * N)) (4 * dAux / N))
    (F : Graph n) {t : ℕ} (ht : t + 1 < (schedule N).length) :
    wprob v {x | ShortAt (seen F x) N W P t} ≤ stepBound N (scheduleAt N (t + 1)) * ∑ x, v x := by
  have hw := hv.1
  have ht0 : t < (schedule N).length := by omega
  have hpar := schedule_paramOK hN _ (List.getElem_mem ht0)
  have hpar' := schedule_paramOK hN _ (List.getElem_mem ht)
  rw [scheduleAt_eq ht]
  let Ev : State n → Set (Pair n → Bool) := fun st =>
    {x | ∃ S, prefixCells N (schedule N)[t].1 (schedule N)[t].2 st.Q = some S ∧
      2 ^ (schedule N)[t + 1].1 *
        #(eligibleReceivers (seen F x) S (st.U \ verts S) N (schedule N)[t + 1].2) < N}
  have hsub : {x | ShortAt (seen F x) N W P t} ⊆
      {x | ∃ st, runTo (seen F x) N W P t = some st ∧ x ∈ Ev st} := by
    rintro x ⟨st, S, hst, hS, hlt⟩
    rw [scheduleAt_eq ht0] at hS
    rw [scheduleAt_eq ht] at hlt
    exact ⟨st, hst, S, hS, hlt⟩
  refine (wprob_mono hw hsub).trans ?_
  have hε : 0 ≤ stepBound N (schedule N)[t + 1] := by
    unfold stepBound
    positivity
  refine hist_le hR hv F t Ev hε ?_
  rintro st ⟨x₀, hx₀⟩ v' hv'
  have hw' := hv'.1
  have hsum : 0 ≤ ∑ x, v' x := Finset.sum_nonneg fun x _ => hw' x
  rcases hS : prefixCells N (schedule N)[t].1 (schedule N)[t].2 st.Q with _ | S
  · have hempty : Ev st = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨S, hS', -⟩
      rw [hS] at hS'
      cases hS'
    rw [hempty, wprob_empty]
    exact mul_nonneg hε hsum
  · have hs := sending_of_hist hN hR ht0 hx₀ hS hv'
    have hsub2 : Ev st ⊆ {x | 2 ^ (schedule N)[t + 1].1 *
        #(eligibleReceivers (seen F x) S (st.U \ verts S) N (schedule N)[t + 1].2) < N} := by
      rintro x ⟨S', hS', hlt⟩
      rw [hS] at hS'
      cases hS'
      exact hlt
    refine (wprob_mono hw' hsub2).trans ?_
    have hrN := pow_cap_le hN hpar'.2.2
    have h40 := h₀_eq
    rcases schedule_step N t ht with hd | hd
    · have h1 : (schedule N)[t + 1].1 = 2 * (schedule N)[t].1 := by
        rw [hd]
        rfl
      have h2' : (schedule N)[t + 1].2 = 2 * ((schedule N)[t].2 - (schedule N)[t].1) - 20 := by
        rw [hd]
        rfl
      have h2 : (schedule N)[t + 1].2 + 20 = 2 * ((schedule N)[t].2 - (schedule N)[t].1) := by
        have h3 := hpar'.2.1
        omega
      have key := renew hs F (Or.inr rfl) h2 hrN
      have hsub3 : {x | 2 ^ (schedule N)[t + 1].1 *
          #(eligibleReceivers (seen F x) S (st.U \ verts S) N (schedule N)[t + 1].2) < N} ⊆
          {x | 2 ^ (2 * (schedule N)[t].1) *
            #(eligibleReceivers (seen F x) S (st.U \ verts S) N (schedule N)[t + 1].2) <
              2 * N} := by
        intro x hx
        have hx' : 2 ^ (schedule N)[t + 1].1 *
          #(eligibleReceivers (seen F x) S (st.U \ verts S) N (schedule N)[t + 1].2) < N := hx
        rw [h1] at hx'
        show 2 ^ (2 * (schedule N)[t].1) *
          #(eligibleReceivers (seen F x) S (st.U \ verts S) N (schedule N)[t + 1].2) < 2 * N
        omega
      refine (wprob_mono hw' hsub3).trans (key.trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ hsum
      unfold stepBound
      rw [h1]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
      have h5 : (0 : ℝ) ≤ (N : ℝ) / 2 ^ (2 * (schedule N)[t].1) := by positivity
      have e1 : -(16 / 5 : ℝ) * N / 2 ^ (2 * (schedule N)[t].1) =
          -(16 / 5) * ((N : ℝ) / 2 ^ (2 * (schedule N)[t].1)) := by ring
      have e2 : -(8 / 5 : ℝ) * N / 2 ^ (2 * (schedule N)[t].1) =
          -(8 / 5) * ((N : ℝ) / 2 ^ (2 * (schedule N)[t].1)) := by ring
      rw [e1, e2]
      nlinarith
    · have h1 : (schedule N)[t + 1].1 = (schedule N)[t].1 - 1 := by
        rw [hd]
        rfl
      have h2' : (schedule N)[t + 1].2 = (schedule N)[t].2 - (schedule N)[t].1 - 20 := by
        rw [hd]
        rfl
      have h2 : (schedule N)[t + 1].2 + 20 = 1 * ((schedule N)[t].2 - (schedule N)[t].1) := by
        have h3 := hpar'.2.1
        omega
      have key := renew hs F (Or.inl rfl) h2 hrN
      have hp1 : 1 ≤ (schedule N)[t].1 := by
        have h3 := hpar.1
        omega
      have hpow : 2 ^ (1 * (schedule N)[t].1) = 2 * 2 ^ (schedule N)[t + 1].1 := by
        rw [h1, ← pow_succ']
        congr 1
        omega
      have hsub3 : {x | 2 ^ (schedule N)[t + 1].1 *
          #(eligibleReceivers (seen F x) S (st.U \ verts S) N (schedule N)[t + 1].2) < N} ⊆
          {x | 2 ^ (1 * (schedule N)[t].1) *
            #(eligibleReceivers (seen F x) S (st.U \ verts S) N (schedule N)[t + 1].2) <
              2 * N} := by
        intro x hx
        have hx' : 2 ^ (schedule N)[t + 1].1 *
          #(eligibleReceivers (seen F x) S (st.U \ verts S) N (schedule N)[t + 1].2) < N := hx
        show 2 ^ (1 * (schedule N)[t].1) *
          #(eligibleReceivers (seen F x) S (st.U \ verts S) N (schedule N)[t + 1].2) < 2 * N
        rw [hpow, mul_assoc]
        omega
      refine (wprob_mono hw' hsub3).trans (key.trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ hsum
      unfold stepBound
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (le_of_eq ?_)) (by positivity)
      have hpow' : (2 : ℝ) ^ (1 * (schedule N)[t].1) = 2 * 2 ^ (schedule N)[t + 1].1 := by
        exact_mod_cast hpow
      rw [hpow']
      have h6 : (0 : ℝ) < 2 ^ (schedule N)[t + 1].1 := by positivity
      field_simp
      ring

/-- `1/η ≤ 2^3851` (`2000 ≤ 2^11`, `128! ≤ 128^128 = 2^896`). -/
theorem Renew.etaInv_le : etaInv ≤ 2 ^ 3851 := by
  unfold etaInv
  have h1 : Nat.factorial 128 ≤ 2 ^ 896 := by
    calc Nat.factorial 128 ≤ 128 ^ 128 := Nat.factorial_le_pow 128
      _ = (2 ^ 7) ^ 128 := congrArg (· ^ 128) (by norm_num : (128 : ℕ) = 2 ^ 7)
      _ = 2 ^ 896 := by rw [← pow_mul]
  have h2 : 2000 ≤ 2 ^ 11 := by norm_num
  generalize Nat.factorial 128 = a at h1 ⊢
  calc 2000 * a * 2 ^ (23 * 128) ≤ 2 ^ 11 * 2 ^ 896 * 2 ^ (23 * 128) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h1)
    _ = 2 ^ 3851 := by rw [← pow_add, ← pow_add]

/-- prop::names ("each of its cells has at most `N^(1 - 1/32)` vertices; the probability of
a good row giving any specified word is at most `(4 d N^(-1/32))^128 = O(N^(-4))`"): for the
last exponent `r`, `(4 d 2^(-r))^128 ≤ 2^2692 / N^4`. -/
theorem pcol_le {N r : ℕ} (hN0 : 0 < N) (hr : Nat.log 2 N + 32 ≤ 32 * r) :
    (4 * (dAux : ℝ) / 2 ^ r) ^ 128 ≤ 2 ^ 2692 / (N : ℝ) ^ 4 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 : 2 ^ 31 * N ≤ 2 ^ (32 * r) := by
    calc 2 ^ 31 * N ≤ 2 ^ 31 * 2 ^ (Nat.log 2 N + 1) := Nat.mul_le_mul_left _ h1.le
      _ = 2 ^ (31 + (Nat.log 2 N + 1)) := (pow_add 2 31 _).symm
      _ ≤ 2 ^ (32 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (2 : ℝ) ^ 31 * N ≤ (2 : ℝ) ^ (32 * r) := by exact_mod_cast h2
  have e0 : 4 * (dAux : ℝ) = 2 ^ 22 := by
    rw [Renew.dAux_cast]
    norm_num
  have e : (4 * (dAux : ℝ) / 2 ^ r) ^ 128 = 2 ^ 2816 / ((2 : ℝ) ^ (32 * r)) ^ 4 := by
    rw [e0, div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 2
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : ((2 : ℝ) ^ 31 * N) ^ 4 ≤ ((2 : ℝ) ^ (32 * r)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h3 4
  have e2 : (2 : ℝ) ^ 2816 * (N : ℝ) ^ 4 = 2 ^ 2692 * ((2 : ℝ) ^ 31 * N) ^ 4 := by
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  rw [e2]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- Above the threshold the two smallness requirements of the last send hold. -/
theorem pcol_small {N r : ℕ} (hN : r₀ < Nat.log 2 N / 16)
    (hr : Nat.log 2 N + 32 ≤ 32 * r) :
    (4 * (dAux : ℝ) / 2 ^ r) ^ 128 ≤ 500 * η ∧
      (N : ℝ) ^ 2 * (4 * (dAux : ℝ) / 2 ^ r) ^ 128 ≤ 1 / 2 := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hN
  have hN0' : 0 < N := Nat.pos_of_ne_zero hN0
  have h0 := r₀_eq
  have hL : 1636 ≤ Nat.log 2 N := by omega
  have hNbig : (2 : ℝ) ^ 1636 ≤ N := by
    have key : ∀ m : ℕ, m = 1636 → (2 : ℝ) ^ m ≤ N := by
      intro m hm
      have hm' : m ≤ Nat.log 2 N := by omega
      exact_mod_cast Nat.pow_le_of_le_log hN0 hm'
    exact key 1636 rfl
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0'
  have hp := pcol_le hN0' hr
  have hN4 : (2 : ℝ) ^ 6544 ≤ (N : ℝ) ^ 4 := by
    calc (2 : ℝ) ^ 6544 = (2 ^ 1636) ^ 4 := by rw [← pow_mul]
      _ ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hNbig 4
  have hN2 : (2 : ℝ) ^ 3272 ≤ (N : ℝ) ^ 2 := by
    calc (2 : ℝ) ^ 3272 = (2 ^ 1636) ^ 2 := by rw [← pow_mul]
      _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hNbig 2
  have hE0 : (0 : ℝ) < etaInv := by exact_mod_cast etaInv_pos
  have hE : (etaInv : ℝ) ≤ 2 ^ 3851 := by exact_mod_cast Renew.etaInv_le
  constructor
  · refine hp.trans ?_
    unfold η
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hE0]
    have h5 : (2 : ℝ) ^ 2692 * etaInv ≤ 2 ^ 2692 * 2 ^ 3851 :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have h6 : (2 : ℝ) ^ 2692 * 2 ^ 3851 ≤ 2 ^ 6544 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h7 : (0 : ℝ) ≤ (N : ℝ) ^ 4 := by positivity
    exact h5.trans (h6.trans (hN4.trans (le_mul_of_one_le_left h7 (by norm_num))))
  · have h8 : (N : ℝ) ^ 2 * (4 * (dAux : ℝ) / 2 ^ r) ^ 128 ≤
        (N : ℝ) ^ 2 * (2 ^ 2692 / (N : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    refine h8.trans ?_
    have e : (N : ℝ) ^ 2 * (2 ^ 2692 / (N : ℝ) ^ 4) = 2 ^ 2692 / (N : ℝ) ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h9 : 2 * (2 : ℝ) ^ 2692 ≤ 2 ^ 3272 := by
      calc 2 * (2 : ℝ) ^ 2692 = 2 ^ 2693 := by rw [← pow_succ']
        _ ≤ 2 ^ 3272 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have key : ∀ X : ℝ, X = 1 / 2 * (2 * X) := fun X => by ring
    rw [key ((2 : ℝ) ^ 2692)]
    exact mul_le_mul_of_nonneg_left (h9.trans hN2) (by norm_num)

/-- **prop::names, the last send after its history**: above the threshold and under the
reservoir bounds, the last send gives fewer than `η N` names with weight at most
`lastBound N` times the total. -/
theorem few_le {N : ℕ} {W : Finset (Fin n)} {P : Cells n} (hN : r₀ < Nat.log 2 N / 16)
    (hR : Reservoir N W P) {v : (Pair n → Bool) → ℝ}
    (hv : CondBdd (blockBits (crossBlock W W)) v ((dAux : ℝ) / (4 * N)) (4 * dAux / N))
    (F : Graph n) :
    wprob v {x | FewAt (seen F x) N W P} ≤ lastBound N * ∑ x, v x := by
  have hw := hv.1
  have hpos := schedule_length_pos N
  have ht0 : (schedule N).length - 1 < (schedule N).length := by omega
  obtain ⟨r, hlast, hr32⟩ := schedule_last hN
  have hpair : (schedule N)[(schedule N).length - 1] = (h₀, r) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem ht0] at hlast
    exact Option.some.inj hlast
  obtain ⟨hcol, hcol2⟩ := pcol_small hN hr32
  have h0 := r₀_eq
  have hr48 : 48 ≤ r := by omega
  let Ev : State n → Set (Pair n → Bool) := fun st =>
    {x | ∃ S, prefixCells N h₀ r st.Q = some S ∧
      etaInv * #(uniqueReceivers (seen F x) S (st.U \ verts S)) < N}
  have hsub : {x | FewAt (seen F x) N W P} ⊆
      {x | ∃ st, runTo (seen F x) N W P ((schedule N).length - 1) = some st ∧ x ∈ Ev st} := by
    rintro x ⟨st, S, hst, hS, hlt⟩
    rw [scheduleAt_eq ht0, hpair] at hS
    exact ⟨st, hst, S, hS, hlt⟩
  refine (wprob_mono hw hsub).trans ?_
  have hε : 0 ≤ lastBound N := by
    unfold lastBound
    positivity
  refine hist_le hR hv F _ Ev hε ?_
  rintro st ⟨x₀, hx₀⟩ v' hv'
  have hw' := hv'.1
  have hsum : 0 ≤ ∑ x, v' x := Finset.sum_nonneg fun x _ => hw' x
  rcases hS : prefixCells N h₀ r st.Q with _ | S
  · have hempty : Ev st = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨S, hS', -⟩
      rw [hS] at hS'
      cases hS'
    rw [hempty, wprob_empty]
    exact mul_nonneg hε hsum
  · have hS' : prefixCells N (schedule N)[(schedule N).length - 1].1
        (schedule N)[(schedule N).length - 1].2 st.Q = some S := by
      rw [hpair]
      exact hS
    have hs := sending_of_hist hN hR ht0 hx₀ hS' hv'
    rw [hpair] at hs
    have hsub2 : Ev st ⊆
        {x | etaInv * #(uniqueReceivers (seen F x) S (st.U \ verts S)) < N} := by
      rintro x ⟨S', hS'', hlt⟩
      rw [hS] at hS''
      cases hS''
      exact hlt
    exact (wprob_mono hw' hsub2).trans (last_unique_few hs F hr48 hcol hcol2)

/-- **prop::names (iii), explicit form**: for every `N ≥ 2^(16 (r₀ + 1))`, under
def::reservoir (the set, the cells and the one-bit conditional bounds of the weight on the
bit vectors of the pairs inside `W`), the procedure declines on the graph `F ∆ X` with weight
at most `declineBound N` times the total. -/
theorem decline_le {N : ℕ} {W : Finset (Fin n)} {P : Cells n} (hN : r₀ < Nat.log 2 N / 16)
    (hR : Reservoir N W P) {v : (Pair n → Bool) → ℝ}
    (hv : CondBdd (blockBits (crossBlock W W)) v ((dAux : ℝ) / (4 * N)) (4 * dAux / N))
    (F : Graph n) :
    wprob v {x | batches (seen F x) W P N = none} ≤ declineBound N * ∑ x, v x := by
  have hw := hv.1
  have hsub : {x | batches (seen F x) W P N = none} ⊆
      (⋃ t ∈ Finset.range ((schedule N).length - 1), {x | ShortAt (seen F x) N W P t}) ∪
        {x | FewAt (seen F x) N W P} := by
    intro x hx
    rcases decline_subset hN hR hx with ⟨t, ht, hs⟩ | hf
    · exact Or.inl (Set.mem_iUnion₂.2 ⟨t, Finset.mem_range.2 (by omega), hs⟩)
    · exact Or.inr hf
  refine (wprob_mono hw hsub).trans ((wprob_union_le hw _ _).trans ?_)
  unfold declineBound
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ((wprob_biUnion_le hw _ _).trans (Finset.sum_le_sum fun t ht => ?_))
    (few_le hN hR hv F)
  exact short_le hN hR hv F (by have := Finset.mem_range.1 ht; omega)

end Naming

end GraphLinear
