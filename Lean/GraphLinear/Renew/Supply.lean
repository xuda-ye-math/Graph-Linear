import GraphLinear.Renew.Send
import GraphLinear.Trials.RowSeq
import GraphLinear.Propagation.Records
import GraphLinear.Naming.Batches

/-!
# lem::renew in explicit form

propagation lem::renew (a supply of small cells): after one send from a batch at `(h, r)`, for
`k ∈ {1, 2}` and `r' = k (r - h) - 20`, fewer than `2 s^k N` receivers are eligible at the cutoff
`2^(-r') N` with weight at most `(N + 1)^(2^r') exp(-(16/5) s^k N)` times the total (`renew`).
The proof: for a fixed set of representatives the sequential lower tail (`renew_fixed_rep`, step
R6); one representative for every heavy word (`exists_rep`, step R7) and the union over the
sets of representatives (`card_repSets_le`).
-/

namespace GraphLinear

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

namespace Naming

open Trials Trials.Row Real

variable {n : ℕ}

/-- **lem::renew, step R6** ("at least `N/40` rows remain; revealing them in sequence, their
success count dominates a binomial variable of mean at least `4 s^k N`; the lower tail costs
`exp(-Ω(N s^k))`"): for a fixed set of at most `2^r' ≤ N / 160` representatives, fewer than
`2 s^k N` of the other rows are successful with weight at most `exp(-(16/5) s^k N)` times
the total. (The mean is at least `25.6 d^(k-1) s^k N`.) -/
theorem renew_fixed_rep {N h r : ℕ} {U : Finset (Fin n)} {S : Cells n}
    {v : (Pair n → Bool) → ℝ} (hs : Sending N h r U S v) (F : Graph n) {k r' : ℕ}
    (hk : k = 1 ∨ k = 2) (hr' : r' + 20 = k * (r - h)) (hrN : 160 * 2 ^ r' ≤ N)
    {Rep : Finset (Fin n)} (hRepU : Rep ⊆ U) (hRep : #Rep ≤ 2 ^ r') :
    wprob v {x | 2 ^ (k * h) * #((U \ Rep).filter fun y => x ∈ RowSucc F S Rep y) < 2 * N} ≤
      exp (-(16 / 5) * N / 2 ^ (k * h)) * ∑ x, v x := by
  have hw := hs.bdd.1
  have hN0 := hs.pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hPk : (0 : ℝ) < 2 ^ (k * h) := by positivity
  have hd : (dAux : ℝ) = 2 ^ 20 := Renew.dAux_cast
  have hD1 : (2 : ℝ) ^ 20 ≤ (dAux : ℝ) ^ k := by
    rw [hd]
    rcases hk with rfl | rfl <;> norm_num
  have hD2 : (dAux : ℝ) ^ k ≤ 2 ^ (k * h) := by
    rw [hd, ← pow_mul]
    refine pow_le_pow_right₀ (by norm_num) ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left k (by have := hs.hh; omega)
  have hq0 : (0 : ℝ) ≤ (dAux : ℝ) ^ k / (1024 * 2 ^ (k * h)) := by positivity
  have hq1 : (dAux : ℝ) ^ k / (1024 * 2 ^ (k * h)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hdet : ∀ a ∈ U \ Rep, ∀ b ∈ U \ Rep, a ≠ b →
      DetBy (↑(rowOf (verts S) a) : Set (Pair n))ᶜ (· ∈ RowSucc F S Rep b) := by
    intro a ha b hb hab
    rw [Finset.mem_sdiff] at ha hb
    exact succ_detBy_compl F (hs.not_mem hb.1) (Ne.symm hab) fun z hz =>
      ⟨hs.not_mem (hRepU hz), fun h3 => ha.2 (h3 ▸ hz)⟩
  have key := seq_lower_tail_finset hw (U \ Rep) (fun y => rowOf (verts S) y)
    (fun y => RowSucc F S Rep y) hq0 hq1 hdet
    (fun y hy => row_succ_condGE hs F hk hr' hRepU hRep hy)
  have hm : (N : ℝ) / 40 ≤ (#(U \ Rep) : ℝ) := by
    have h1 : #U - #Rep ≤ #(U \ Rep) := Finset.le_card_sdiff _ _
    have h2 := hs.recv
    have h3 : N ≤ 40 * #(U \ Rep) := by omega
    have h4 : (N : ℝ) ≤ 40 * (#(U \ Rep) : ℝ) := by exact_mod_cast h3
    linarith
  have h5 : (N : ℝ) / 40 * 2 ^ 20 ≤ (#(U \ Rep) : ℝ) * (dAux : ℝ) ^ k :=
    mul_le_mul hm hD1 (by positivity) (Nat.cast_nonneg _)
  have hsub : {x | 2 ^ (k * h) * #((U \ Rep).filter fun y => x ∈ RowSucc F S Rep y) < 2 * N} ⊆
      {x | (#((U \ Rep).filter fun y => x ∈ RowSucc F S Rep y) : ℝ) ≤
        #(U \ Rep) * ((dAux : ℝ) ^ k / (1024 * 2 ^ (k * h))) / 2} := by
    intro x hx
    have hx' : 2 ^ (k * h) * #((U \ Rep).filter fun y => x ∈ RowSucc F S Rep y) < 2 * N := hx
    have hx'' : (2 : ℝ) ^ (k * h) * (#((U \ Rep).filter fun y => x ∈ RowSucc F S Rep y) : ℝ) <
        2 * N := by exact_mod_cast hx'
    show (#((U \ Rep).filter fun y => x ∈ RowSucc F S Rep y) : ℝ) ≤
      #(U \ Rep) * ((dAux : ℝ) ^ k / (1024 * 2 ^ (k * h))) / 2
    have e : (#(U \ Rep) : ℝ) * ((dAux : ℝ) ^ k / (1024 * 2 ^ (k * h))) / 2 =
        #(U \ Rep) * (dAux : ℝ) ^ k / (2048 * 2 ^ (k * h)) := by ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  refine (wprob_mono hw hsub).trans (key.trans ?_)
  refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (Finset.sum_nonneg fun x _ => hw x)
  have h6 : (16 / 5 : ℝ) * N ≤ (#(U \ Rep) : ℝ) * (dAux : ℝ) ^ k / 8192 := by
    norm_num at h5 ⊢
    linarith
  have h7 : (16 / 5 : ℝ) * N / 2 ^ (k * h) ≤
      (#(U \ Rep) : ℝ) * ((dAux : ℝ) ^ k / (1024 * 2 ^ (k * h))) / 8 := by
    have e2 : (#(U \ Rep) : ℝ) * ((dAux : ℝ) ^ k / (1024 * 2 ^ (k * h))) / 8 =
        (#(U \ Rep) : ℝ) * (dAux : ℝ) ^ k / 8192 / 2 ^ (k * h) := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right h6 hPk.le
  have e3 : -((#(U \ Rep) : ℝ) * ((dAux : ℝ) ^ k / (1024 * 2 ^ (k * h)))) / 8 =
      -((#(U \ Rep) : ℝ) * ((dAux : ℝ) ^ k / (1024 * 2 ^ (k * h))) / 8) := by ring
  have e4 : -(16 / 5 : ℝ) * N / 2 ^ (k * h) = -((16 / 5 : ℝ) * N / 2 ^ (k * h)) := by ring
  rw [e3, e4]
  exact neg_le_neg h7

/-- **lem::renew, step R7, deterministic part** ("one may take a representative for every
word whose multiplicity exceeds the cutoff"): for every graph there is a set `Rep` of at most
`2^r'` receivers such that every other receiver with a nonempty word different from the words
of `Rep` is eligible at the cutoff `2^(-r') N`. (One receiver for each nonempty word with
more than `2^(-r') N` receivers; there are fewer than `2^r'` such words because
`|U| ≤ N`.) -/
theorem exists_rep (G : Graph n) (S : Cells n) (U : Finset (Fin n)) {N : ℕ} (r' : ℕ)
    (hN : 0 < N) (hU : #U ≤ N) :
    ∃ Rep ⊆ U, #Rep ≤ 2 ^ r' ∧ ∀ y ∈ U \ Rep, word G S y ≠ [] →
      (∀ z ∈ Rep, word G S z ≠ word G S y) → y ∈ eligibleReceivers G S U N r' := by
  let Rep : Finset (Fin n) := U.filter fun y => word G S y ≠ [] ∧
    N < 2 ^ r' * #(wordClass G S U y) ∧ ∀ y' ∈ wordClass G S U y, y ≤ y'
  have hclass : ∀ {y z : Fin n}, word G S z = word G S y →
      wordClass G S U z = wordClass G S U y := by
    intro y z h
    unfold wordClass
    rw [h]
  have hheavy : ∀ y ∈ U, word G S y ≠ [] → N < 2 ^ r' * #(wordClass G S U y) →
      ∃ z ∈ Rep, word G S z = word G S y := by
    intro y hy hne hh
    have hmem : y ∈ wordClass G S U y := Finset.mem_filter.2 ⟨hy, rfl⟩
    have hz : (wordClass G S U y).min' ⟨y, hmem⟩ ∈ wordClass G S U y := Finset.min'_mem _ _
    have hzw : word G S ((wordClass G S U y).min' ⟨y, hmem⟩) = word G S y :=
      (Finset.mem_filter.1 hz).2
    refine ⟨(wordClass G S U y).min' ⟨y, hmem⟩,
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, ?_, ?_, ?_⟩, hzw⟩
    · rw [hzw]
      exact hne
    · rw [hclass hzw]
      exact hh
    · intro y' hy'
      rw [hclass hzw] at hy'
      exact Finset.min'_le _ _ hy'
  refine ⟨Rep, Finset.filter_subset _ _, ?_, ?_⟩
  · have hdisj : ∀ z ∈ Rep, ∀ z' ∈ Rep, z ≠ z' →
        Disjoint (wordClass G S U z) (wordClass G S U z') := by
      intro z hz z' hz' hne
      rw [Finset.disjoint_left]
      intro y hy hy'
      apply hne
      have h1 : word G S z = word G S z' :=
        (Finset.mem_filter.1 hy).2.symm.trans (Finset.mem_filter.1 hy').2
      have hz1 := Finset.mem_filter.1 hz
      have hz1' := Finset.mem_filter.1 hz'
      have m1 : z' ∈ wordClass G S U z := Finset.mem_filter.2 ⟨hz1'.1, h1.symm⟩
      have m2 : z ∈ wordClass G S U z' := Finset.mem_filter.2 ⟨hz1.1, h1⟩
      exact le_antisymm (hz1.2.2.2 z' m1) (hz1'.2.2.2 z m2)
    have hsum : ∑ z ∈ Rep, #(wordClass G S U z) ≤ N := by
      rw [← Finset.card_biUnion hdisj]
      refine (Finset.card_le_card ?_).trans hU
      intro y hy
      obtain ⟨z, -, hyz⟩ := Finset.mem_biUnion.1 hy
      exact (Finset.mem_filter.1 hyz).1
    have h2 : #Rep * N ≤ 2 ^ r' * N := by
      calc #Rep * N = ∑ _z ∈ Rep, N := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ Rep, 2 ^ r' * #(wordClass G S U z) :=
          Finset.sum_le_sum fun z hz => (Finset.mem_filter.1 hz).2.2.1.le
        _ = 2 ^ r' * ∑ z ∈ Rep, #(wordClass G S U z) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 ^ r' * N := Nat.mul_le_mul_left _ hsum
    exact Nat.le_of_mul_le_mul_right h2 hN
  · intro y hy hne hav
    rw [Finset.mem_sdiff] at hy
    unfold eligibleReceivers
    rw [Finset.mem_filter]
    refine ⟨hy.1, hne, ?_⟩
    by_contra hc
    obtain ⟨z, hz, hzw⟩ := hheavy y hy.1 hne (not_le.1 hc)
    exact hav z hz hzw

/-- The sets of at most `j` receivers (the possible sets of representatives). -/
noncomputable def repSets (U : Finset (Fin n)) (j : ℕ) : Finset (Finset (Fin n)) :=
  U.powerset.filter fun Rep => #Rep ≤ j

/-- lem::renew, step R7 ("there are at most `N^(2^r' + 1)` possible sets of
representatives"): at most `(|U| + 1)^j` sets of at most `j` receivers. -/
theorem card_repSets_le (U : Finset (Fin n)) (j : ℕ) : #(repSets U j) ≤ (#U + 1) ^ j := by
  have hsub : repSets U j ⊆ (Propagation.listsUpTo {a // a ∈ U} j).image
      (fun l => (l.map Subtype.val).toFinset) := by
    intro Rep hRep
    unfold repSets at hRep
    rw [Finset.mem_filter, Finset.mem_powerset] at hRep
    rw [Finset.mem_image]
    refine ⟨(Rep.subtype (· ∈ U)).toList, ?_, ?_⟩
    · rw [Propagation.mem_listsUpTo, Finset.length_toList, Finset.card_subtype]
      exact (Finset.card_filter_le _ _).trans hRep.2
    · ext a
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_toList, Finset.mem_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hRep.1 h, h⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  have h1 := Propagation.card_listsUpTo_le (α := {a // a ∈ U}) j
  rwa [Fintype.card_coe] at h1

/-- **lem::renew, explicit form** (a supply of small cells). One send from a batch `S` at
`(h, r)`, `s = 2^(-h)`, to at least `N/32` and at most `N` receivers, under the one-bit
conditional bounds on the pairs between receivers and senders; `k ∈ {1, 2}`,
`r' = k (r - h) - 20`, `2^r' ≤ N / 160`. Then fewer than `2 s^k N` receivers are eligible at
the cutoff `2^(-r') N` (nonempty word shared by at most `2^(-r') N` receivers) with weight at
most `(N + 1)^(2^r') exp(-(16/5) s^k N)` times the total. The bound `exp(-N^(2/3))` of
the stated form for `h ≤ C (1 + log log N)` and `2^r' ≤ N^(1/8)` follows (`renew_outline`);
the union bound of prop::names uses this explicit form. -/
theorem renew {N h r : ℕ} {U : Finset (Fin n)} {S : Cells n} {v : (Pair n → Bool) → ℝ}
    (hs : Sending N h r U S v) (F : Graph n) {k r' : ℕ} (hk : k = 1 ∨ k = 2)
    (hr' : r' + 20 = k * (r - h)) (hrN : 160 * 2 ^ r' ≤ N) :
    wprob v {x | 2 ^ (k * h) * #(eligibleReceivers (seen F x) S U N r') < 2 * N} ≤
      ((N : ℝ) + 1) ^ (2 ^ r') * exp (-(16 / 5) * N / 2 ^ (k * h)) * ∑ x, v x := by
  have hw := hs.bdd.1
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num [dAux]) hs.large
  have hsub : {x | 2 ^ (k * h) * #(eligibleReceivers (seen F x) S U N r') < 2 * N} ⊆
      ⋃ Rep ∈ repSets U (2 ^ r'),
        {x | 2 ^ (k * h) * #((U \ Rep).filter fun y => x ∈ RowSucc F S Rep y) < 2 * N} := by
    intro x hx
    obtain ⟨Rep, hRepU, hRep, hel⟩ := exists_rep (seen F x) S U r' hN0 hs.recv_le
    refine Set.mem_iUnion₂.2 ⟨Rep, ?_, ?_⟩
    · unfold repSets
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hRepU, hRep⟩
    · have hsubset : ((U \ Rep).filter fun y => x ∈ RowSucc F S Rep y) ⊆
          eligibleReceivers (seen F x) S U N r' := by
        intro y hy
        rw [Finset.mem_filter] at hy
        exact hel y hy.1 hy.2.1 hy.2.2
      have hc := Finset.card_le_card hsubset
      have hx' : 2 ^ (k * h) * #(eligibleReceivers (seen F x) S U N r') < 2 * N := hx
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) hx'
  refine (wprob_mono hw hsub).trans ((wprob_biUnion_le hw _ _).trans ?_)
  have hsum : 0 ≤ ∑ x, v x := Finset.sum_nonneg fun x _ => hw x
  have hterm : ∀ Rep ∈ repSets U (2 ^ r'),
      wprob v {x | 2 ^ (k * h) * #((U \ Rep).filter fun y => x ∈ RowSucc F S Rep y) < 2 * N} ≤
        exp (-(16 / 5) * N / 2 ^ (k * h)) * ∑ x, v x := by
    intro Rep hRep
    unfold repSets at hRep
    rw [Finset.mem_filter, Finset.mem_powerset] at hRep
    exact renew_fixed_rep hs F hk hr' hrN hRep.1 hRep.2
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (exp_pos _).le hsum)
  have h1 : (#(repSets U (2 ^ r')) : ℝ) ≤ ((#U + 1 : ℕ) : ℝ) ^ (2 ^ r') := by
    exact_mod_cast card_repSets_le U (2 ^ r')
  refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have h2 : (#U : ℝ) ≤ N := by exact_mod_cast hs.recv_le
  push_cast
  linarith

end Naming

end GraphLinear
