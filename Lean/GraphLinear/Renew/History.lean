import GraphLinear.Renew.Send
import GraphLinear.Naming.Names
import GraphLinear.Refine.PairTest

/-!
# The history of the sends

propagation prop::names (iii). A run that declines meets a shortage in some round after the
history of the earlier rounds, or its last send gives fewer than `η N` names
(`decline_subset`). The event that a run reaches a given state after `t` rounds depends only on
the pairs at retired vertices (`hist_detBy`); so the weight restricted to a history keeps its
one-bit conditional bounds on the pairs inside the unused set, and a bound that holds for every
such weight holds for the union over the disjoint histories (`hist_le`, lem::renew "given any
history of the earlier sends"). `sending_of_hist` gives the data of the send of a round after a
history.
-/

namespace GraphLinear

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

namespace Naming

open Trials Trials.Row Real

variable {n : ℕ}

/-- The pair `(h, r)` of round `t` of the schedule (the pair `(0, 0)` outside the schedule). -/
def scheduleAt (N t : ℕ) : ℕ × ℕ := (schedule N).getD t (0, 0)

theorem scheduleAt_eq {N t : ℕ} (ht : t < (schedule N).length) :
    scheduleAt N t = (schedule N)[t] := by
  unfold scheduleAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]

/-- prop::names: round `t + 1` meets a shortage after the history of `t` rounds: with the
state `st` after `t` rounds and its batch `S`, fewer than `2^(-h') N` receivers of
`U ∖ S` are eligible at the cutoff `2^(-r') N`, `(h', r')` the next pair of the schedule. -/
def ShortAt (G : Graph n) (N : ℕ) (W : Finset (Fin n)) (P : Cells n) (t : ℕ) : Prop :=
  ∃ st S, runTo G N W P t = some st ∧
    prefixCells N (scheduleAt N t).1 (scheduleAt N t).2 st.Q = some S ∧
    2 ^ (scheduleAt N (t + 1)).1 *
      #(eligibleReceivers G S (st.U \ verts S) N (scheduleAt N (t + 1)).2) < N

/-- prop::names: the last send gives fewer than `η N` names: with the state `st` before the
last round and its batch `S`, fewer than `η N` receivers of `U ∖ S` have a unique nonempty
word. -/
def FewAt (G : Graph n) (N : ℕ) (W : Finset (Fin n)) (P : Cells n) : Prop :=
  ∃ st S, runTo G N W P ((schedule N).length - 1) = some st ∧
    prefixCells N (scheduleAt N ((schedule N).length - 1)).1
      (scheduleAt N ((schedule N).length - 1)).2 st.Q = some S ∧
    etaInv * #(uniqueReceivers G S (st.U \ verts S)) < N

/-- **prop::names, the decline event** (deterministic; "a union bound over the conditional
failures is sufficient"): above the threshold and under def::reservoir, a run that declines
meets a shortage in some round `t + 1` after a history of `t` rounds, or its last send gives
fewer than `η N` names. (The first round never meets a shortage.) -/
theorem decline_subset {N : ℕ} {W : Finset (Fin n)} {P : Cells n}
    (hN : r₀ < Nat.log 2 N / 16) (hR : Reservoir N W P) {G : Graph n}
    (h : batches G W P N = none) :
    (∃ t, t + 1 < (schedule N).length ∧ ShortAt G N W P t) ∨ FewAt G N W P := by
  rcases (batches_eq_none_iff hN hR).1 h with ⟨t, ht, st, hst, hlt⟩ | ⟨st, hst, hlt⟩
  · left
    cases t with
    | zero =>
      exfalso
      rw [runTo_zero] at hst
      cases hst
      have h1 : (schedule N)[0] = (h₀, r₀) := rfl
      rw [h1] at hlt
      exact absurd (supply_init hR) (not_le.2 hlt)
    | succ t =>
      have ht' : t < (schedule N).length := by omega
      obtain ⟨st₀, S, hst₀, hS, -, -, -, -⟩ := runTo_succ_spec hR ht' hst
      have h2 := (shortage_succ_iff hN hR ht hst₀ hS).1 ⟨st, hst, hlt⟩
      refine ⟨t, ht, st₀, S, hst₀, ?_, ?_⟩
      · rw [scheduleAt_eq ht']
        exact hS
      · rw [scheduleAt_eq ht]
        exact h2
  · right
    have hpos := schedule_length_pos N
    have ht' : (schedule N).length - 1 < (schedule N).length := by omega
    have hst' : runTo G N W P ((schedule N).length - 1 + 1) = some st := by
      have hlen : (schedule N).length - 1 + 1 = (schedule N).length := by omega
      rw [hlen]
      exact hst
    obtain ⟨st₀, S, hst₀, hS, -, hU, -, hQ⟩ := runTo_succ_spec hR ht' hst'
    refine ⟨st₀, S, hst₀, ?_, ?_⟩
    · rw [scheduleAt_eq ht']
      exact hS
    · rw [hQ, length_names_wordClasses, hU] at hlt
      exact hlt

/-- lem::renew ("given any history of the earlier sends in which only incidences at retired
vertices have been inspected"): the history event `{the state after t rounds is st}`, as an
event of the auxiliary bits, depends only on the pairs that join a retired vertex to `W`. -/
theorem hist_detBy (F : Graph n) (N : ℕ) {W : Finset (Fin n)} {P : Cells n}
    (hP : ∀ C ∈ P, C ⊆ W) (t : ℕ) (st : State n) :
    DetBy (blockBits (crossBlock (W \ st.U) W))
      (fun x : Pair n → Bool => runTo (seen F x) N W P t = some st) := by
  have h1 := determinedBy_symmDiff (runTo_determinedBy N W P hP t st) F
  exact (determinedBy_iff_detBy _ _).1 h1

/-- The weight restricted to an event. -/
private theorem wprob_restrict {α : Type*} [Fintype α] (w : α → ℝ) (A E : Set α) :
    wprob (fun x => w x * A.indicator 1 x) E = wprob w (E ∩ A) := by
  unfold wprob
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ E <;> simp [h1, h2]

/-- **lem::renew, step R1, and the union over the histories** ("at the start of each batch no
edge between two unretired points has been inspected; by averaging, the conditional bounds
hold given any function of the other bits"): let `Ev st` be an event for each state. If, for
every state `st` that some run reaches after `t` rounds and every weight with the one-bit
conditional bounds on the pairs inside the unused set `st.U`, the event `Ev st` has weight at
most `ε` times the total, then under the reservoir weight the event "the state after `t`
rounds is some `st` and `Ev st` holds" has weight at most `ε` times the total. (The history
events are disjoint; the reservoir weight restricted to a history keeps its bounds on the
pairs between unused vertices.) -/
theorem hist_le {N : ℕ} {W : Finset (Fin n)} {P : Cells n} (hR : Reservoir N W P)
    {v : (Pair n → Bool) → ℝ} {lo hi : ℝ} (hv : CondBdd (blockBits (crossBlock W W)) v lo hi)
    (F : Graph n) (t : ℕ) (Ev : State n → Set (Pair n → Bool)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ st, (∃ x, runTo (seen F x) N W P t = some st) → ∀ v' : (Pair n → Bool) → ℝ,
      CondBdd (blockBits (crossBlock st.U st.U)) v' lo hi → wprob v' (Ev st) ≤ ε * ∑ x, v' x) :
    wprob v {x | ∃ st, runTo (seen F x) N W P t = some st ∧ x ∈ Ev st} ≤ ε * ∑ x, v x := by
  have hw := hv.1
  have hP : ∀ C ∈ P, C ⊆ W := fun C hC a ha => by
    rw [← hR.cover]
    exact mem_verts.2 ⟨C, hC, ha⟩
  have key := wprob_le_of_choice v (fun x => runTo (seen F x) N W P t)
    {x | ∃ st, runTo (seen F x) N W P t = some st ∧ x ∈ Ev st} (ε := ε) (fun _ => 0) ?_
  · simpa using key
  · intro c
    rw [add_zero]
    cases c with
    | none =>
      have hempty : {x | ∃ st, runTo (seen F x) N W P t = some st ∧ x ∈ Ev st} ∩
          {x | runTo (seen F x) N W P t = none} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨⟨st, hst, -⟩, hx⟩
        have hx' : runTo (seen F x) N W P t = none := hx
        rw [hx'] at hst
        cases hst
      rw [hempty, wprob_empty]
      exact mul_nonneg hε (wprob_nonneg hw _)
    | some st =>
      by_cases hne : ∃ x, runTo (seen F x) N W P t = some st
      · obtain ⟨x₀, hx₀⟩ := hne
        have hinv := runTo_inv hR hx₀
        have hsub : {x | ∃ st, runTo (seen F x) N W P t = some st ∧ x ∈ Ev st} ∩
            {x | runTo (seen F x) N W P t = some st} ⊆
              Ev st ∩ {x | runTo (seen F x) N W P t = some st} := by
          rintro x ⟨⟨st', hst', hxE⟩, hxA⟩
          have hxA' : runTo (seen F x) N W P t = some st := hxA
          rw [hxA'] at hst'
          cases hst'
          exact ⟨hxE, hxA⟩
        refine (wprob_mono hw hsub).trans ?_
        have hdet : DetBy (blockBits (crossBlock st.U st.U))ᶜ
            (· ∈ {x : Pair n → Bool | runTo (seen F x) N W P t = some st}) := by
          refine (hist_detBy F N hP t st).mono ?_
          intro e he hc
          have he1 : e.1 ∈ (crossBlock (W \ st.U) W).edgeSet := he
          have he2 : e.1 ∈ (crossBlock st.U st.U).edgeSet := hc
          rw [crossBlock, SimpleGraph.edgeSet_fromEdgeSet] at he1 he2
          obtain ⟨⟨u, hu, w, -, h1⟩, -⟩ := he1
          obtain ⟨⟨a, ha, b, hb, h2⟩, -⟩ := he2
          rw [h1, Sym2.eq_iff] at h2
          rcases h2 with ⟨h3, -⟩ | ⟨h3, -⟩
          · exact (Finset.mem_sdiff.1 hu).2 (h3 ▸ ha)
          · exact (Finset.mem_sdiff.1 hu).2 (h3 ▸ hb)
        have hsubset : blockBits (crossBlock st.U st.U) ⊆ blockBits (crossBlock W W) := by
          intro e he
          have he' : e.1 ∈ (crossBlock st.U st.U).edgeSet := he
          show e.1 ∈ (crossBlock W W).edgeSet
          rw [crossBlock, SimpleGraph.edgeSet_fromEdgeSet] at he' ⊢
          obtain ⟨⟨u, hu, w, hw', h4⟩, hd⟩ := he'
          exact ⟨⟨u, hinv.subset hu, w, hinv.subset hw', h4⟩, hd⟩
        have hv' := (hv.mono_set hsubset).restrict hdet
        have h1 := h st ⟨x₀, hx₀⟩ _ hv'
        rw [wprob_restrict] at h1
        exact h1
      · have hempty : {x | ∃ st, runTo (seen F x) N W P t = some st ∧ x ∈ Ev st} ∩
            {x | runTo (seen F x) N W P t = some st} = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro x ⟨-, hxA⟩
          exact hne ⟨x, hxA⟩
        rw [hempty, wprob_empty]
        exact mul_nonneg hε (wprob_nonneg hw _)

/-- Above the threshold, `2^r' ≤ N / 160` for every exponent `r' ≤ ⌊log N⌋ / 8` (in fact
`2^r' ≤ N^(1/8)`). -/
theorem pow_cap_le {N : ℕ} (hN : r₀ < Nat.log 2 N / 16) {r' : ℕ}
    (hr' : r' ≤ Nat.log 2 N / 8) : 160 * 2 ^ r' ≤ N := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hN
  have h0 := r₀_eq
  have hL : r' + 8 ≤ Nat.log 2 N := by omega
  have h1 := Nat.pow_le_of_le_log hN0 hL
  rw [pow_add] at h1
  have h2 : (2 : ℕ) ^ 8 = 256 := by norm_num
  rw [h2] at h1
  omega

/-- Above the threshold `N ≥ 4 d`. -/
theorem four_dAux_le {N : ℕ} (hN : r₀ < Nat.log 2 N / 16) : 4 * dAux ≤ N := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hN
  have h0 := r₀_eq
  have hL : 22 ≤ Nat.log 2 N := by omega
  have h1 := Nat.pow_le_of_le_log hN0 hL
  have h2 : 4 * dAux = 2 ^ 22 := by norm_num [dAux]
  rw [h2]
  exact h1

/-- The data of the send of round `t` after a history: the batch of a reachable state, with
any weight that has the one-bit conditional bounds on the pairs inside the unused set
(def::batch; prop::names: the receiver requirement holds throughout). -/
theorem sending_of_hist {N : ℕ} {W : Finset (Fin n)} {P : Cells n}
    (hN : r₀ < Nat.log 2 N / 16) (hR : Reservoir N W P) {t : ℕ}
    (ht : t < (schedule N).length) {st : State n} {G : Graph n}
    (hst : runTo G N W P t = some st) {S : Cells n}
    (hS : prefixCells N (schedule N)[t].1 (schedule N)[t].2 st.Q = some S)
    {v' : (Pair n → Bool) → ℝ}
    (hv' : CondBdd (blockBits (crossBlock st.U st.U)) v' ((dAux : ℝ) / (4 * N))
      (4 * dAux / N)) :
    Sending N (schedule N)[t].1 (schedule N)[t].2 (st.U \ verts S) S v' := by
  have hinv := runTo_inv hR hst
  have hbatch := prefixCells_isBatch hinv hS
  have hp := schedule_paramOK hN _ (List.getElem_mem ht)
  have hvS : verts S ⊆ st.U := by
    intro a ha
    obtain ⟨C, hC, haC⟩ := mem_verts.1 ha
    exact hbatch.cells C hC haC
  refine ⟨hv'.mono_set ?_, hbatch.disjoint, Finset.sdiff_disjoint, hbatch.lower, hbatch.upper,
    hbatch.cell, receivers_ok hN hR ht hst hS, ?_, four_dAux_le hN, ?_, hp.2.1⟩
  · intro e he
    have he' : e.1 ∈ (crossBlock (st.U \ verts S) (verts S)).edgeSet := he
    show e.1 ∈ (crossBlock st.U st.U).edgeSet
    rw [crossBlock, SimpleGraph.edgeSet_fromEdgeSet] at he' ⊢
    obtain ⟨⟨u, hu, w, hw, h4⟩, hd⟩ := he'
    exact ⟨⟨u, (Finset.mem_sdiff.1 hu).1, w, hvS hw, h4⟩, hd⟩
  · exact (Finset.card_le_card (Finset.sdiff_subset.trans hinv.subset)).trans hR.upper
  · have h1 := hp.1
    have h2 := h₀_eq
    omega

end Naming

end GraphLinear
