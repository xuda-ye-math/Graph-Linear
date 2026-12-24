import GraphLinear.Naming.Schedule

/-!
# The naming procedure `Batches`

propagation def::schedule = Algorithm batches. A run starts from the unused set `W` with its
ordered initial cells `P`; each pair `(h, r)` of `schedule N` gives one round, a prefix
(`prefixCells`) followed by a send; after the last round the receivers with unique nonempty
words are the names, in word order. The procedure declines if `⌊⌊log N⌋/16⌋ ≤ r₀`, on a failed
test of a round, or if fewer than `η N` names result.

* `round`, `runTo` (the state after `t` rounds), `names`, `batches`;
* `Reservoir` (the deterministic part of def::reservoir), the invariant `Inv` of the states,
  `IsBatch` (eq. (batch) of def::batch), `eligibleReceivers`, `uniqueReceivers`;
* the invariants of a send (`runTo_inv`, `runTo_succ_spec`);
* above the threshold and under `Reservoir` the parameter and receiver tests never fail: a round
  declines exactly on a shortage (`round_eq_none_iff`), and the shortage of the next round is
  the event bounded by lem::renew (`shortage_succ_iff`).
-/

namespace GraphLinear.Naming

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

variable {n : ℕ}

/-- One round: `Prefix` of the current cells at the pair `p = (h, r)`, then `Send`. -/
noncomputable def round (G : Graph n) (N : ℕ) (st : State n) (p : ℕ × ℕ) : Option (State n) :=
  (prefixCells N p.1 p.2 st.Q).bind (send G N st.U)

/-- The state after the first `t` rounds from the unused set `W` with the ordered cells `P`
(`none` after a decline). -/
noncomputable def runTo (G : Graph n) (N : ℕ) (W : Finset (Fin n)) (P : Cells n) (t : ℕ) :
    Option (State n) :=
  ((schedule N).take t).foldlM (round G N) ⟨W, P⟩

/-- The singleton cells in cell order: the names. -/
noncomputable def names (Q : Cells n) : List (Fin n) :=
  Q.flatMap fun C => if #C = 1 then C.toList else []

/-- **`Batches(G, W, P, N)`** (Algorithm batches; def::schedule): decline if `⌊⌊log N⌋/16⌋ ≤ r₀`;
run all rounds of the schedule; name the receivers of the last send with unique nonempty words,
in word order; decline if there are fewer than `η N` names. Reads only adjacency inside `W`. -/
noncomputable def batches (G : Graph n) (W : Finset (Fin n)) (P : Cells n) (N : ℕ) :
    Option (List (Fin n)) :=
  if Nat.log 2 N / 16 ≤ r₀ then none else
    (runTo G N W P (schedule N).length).bind fun st =>
      if N ≤ etaInv * (names st.Q).length then some (names st.Q) else none

/-- def::reservoir, deterministic part: `N/16 ≤ |W| ≤ N` and `P` is an ordered partition of `W`
into cells of size at most `2^(-r₀) N`. -/
structure Reservoir (N : ℕ) (W : Finset (Fin n)) (P : Cells n) : Prop where
  /-- `|W| ≥ N / 16`. -/
  lower : N ≤ 16 * #W
  /-- `|W| ≤ N`. -/
  upper : #W ≤ N
  /-- The cells cover `W`. -/
  cover : verts P = W
  /-- The cells are pairwise disjoint. -/
  disjoint : P.Pairwise Disjoint
  /-- Every cell has at most `2^(-r₀) N` vertices. -/
  cell : ∀ C ∈ P, 2 ^ r₀ * #C ≤ N

/-- The invariant of the states of a run inside `W`: the unused set is inside `W`, the cells are
pairwise disjoint sets of unused vertices. -/
structure Inv (W : Finset (Fin n)) (st : State n) : Prop where
  /-- The unused set lies in `W`. -/
  subset : st.U ⊆ W
  /-- The cells consist of unused vertices. -/
  cells : ∀ C ∈ st.Q, C ⊆ st.U
  /-- The cells are pairwise disjoint. -/
  disjoint : st.Q.Pairwise Disjoint

/-- def::batch, eq. (batch): `S` is a batch of unused senders at `(h, r)`: disjoint cells inside
`U`, `2^(-h) N ≤ |S| ≤ 2 · 2^(-h) N`, every cell of size at most `2^(-r) N`. -/
structure IsBatch (N h r : ℕ) (U : Finset (Fin n)) (S : Cells n) : Prop where
  /-- The cells consist of unused vertices. -/
  cells : ∀ C ∈ S, C ⊆ U
  /-- The cells are pairwise disjoint. -/
  disjoint : S.Pairwise Disjoint
  /-- `|S| ≥ 2^(-h) N`. -/
  lower : N ≤ 2 ^ h * size S
  /-- `|S| ≤ 2 · 2^(-h) N`. -/
  upper : 2 ^ h * size S ≤ 2 * N
  /-- Every cell has at most `2^(-r) N` vertices. -/
  cell : ∀ C ∈ S, 2 ^ r * #C ≤ N

/-- lem::renew: the receivers of `U` with a nonempty word whose class has at most `2^(-r) N`
elements (the eligible vertices for the next batch at cutoff `r`). -/
noncomputable def eligibleReceivers (G : Graph n) (S : Cells n) (U : Finset (Fin n)) (N r : ℕ) :
    Finset (Fin n) :=
  U.filter fun y => word G S y ≠ [] ∧ 2 ^ r * #(wordClass G S U y) ≤ N

/-- def::schedule: the receivers of `U` with a unique nonempty word. -/
noncomputable def uniqueReceivers (G : Graph n) (S : Cells n) (U : Finset (Fin n)) :
    Finset (Fin n) :=
  U.filter fun y => word G S y ≠ [] ∧ ∀ y' ∈ U, word G S y' = word G S y → y' = y

/-! ### The run -/

theorem runTo_zero (G : Graph n) (N : ℕ) (W : Finset (Fin n)) (P : Cells n) :
    runTo G N W P 0 = some ⟨W, P⟩ := by
  rfl

theorem runTo_succ (G : Graph n) (N : ℕ) (W : Finset (Fin n)) (P : Cells n) {t : ℕ}
    (ht : t < (schedule N).length) :
    runTo G N W P (t + 1) = (runTo G N W P t).bind fun st => round G N st (schedule N)[t] := by
  unfold runTo
  rw [List.take_add_one, List.getElem?_eq_getElem ht, List.foldlM_append]
  simp

/-- A round that does not decline: the batch and the new state. -/
theorem round_eq_some_iff {G : Graph n} {N : ℕ} {st st' : State n} {p : ℕ × ℕ} :
    round G N st p = some st' ↔ ∃ S, prefixCells N p.1 p.2 st.Q = some S ∧
      N ≤ 32 * #(st.U \ verts S) ∧ st'.U = st.U \ verts S ∧
      st'.Q = wordClasses G S (st.U \ verts S) := by
  unfold round
  simp only [Option.bind_eq_some_iff, send_eq_some_iff]

/-- A decline is final. -/
theorem runTo_none_mono {G : Graph n} {N : ℕ} {W : Finset (Fin n)} {P : Cells n} {t t' : ℕ}
    (h : runTo G N W P t = none) (htt : t ≤ t') (ht' : t' ≤ (schedule N).length) :
    runTo G N W P t' = none := by
  induction t' with
  | zero =>
    have h0 : t = 0 := by omega
    subst h0
    exact h
  | succ k ih =>
    rcases Nat.lt_or_ge t (k + 1) with h1 | h1
    · simp [runTo_succ G N W P (show k < (schedule N).length by omega),
        ih (by omega) (by omega)]
    · have h0 : t = k + 1 := by omega
      subst h0
      exact h

/-- A declining run has a first declining round. -/
theorem runTo_eq_none_iff {G : Graph n} {N : ℕ} {W : Finset (Fin n)} {P : Cells n} :
    runTo G N W P (schedule N).length = none ↔
      ∃ (t : ℕ) (ht : t < (schedule N).length) (st : State n),
        runTo G N W P t = some st ∧ round G N st (schedule N)[t] = none := by
  constructor
  · have key : ∀ t, t ≤ (schedule N).length → runTo G N W P t = none →
        ∃ (t' : ℕ) (ht : t' < (schedule N).length) (st : State n),
          runTo G N W P t' = some st ∧ round G N st (schedule N)[t'] = none := by
      intro t
      induction t with
      | zero =>
        intro _ h
        rw [runTo_zero] at h
        cases h
      | succ k ih =>
        intro hk h
        rcases hst : runTo G N W P k with _ | st
        · exact ih (by omega) hst
        · rw [runTo_succ G N W P (by omega), hst] at h
          exact ⟨k, by omega, st, hst, h⟩
    exact key _ le_rfl
  · rintro ⟨t, ht, st, hst, hr⟩
    have h1 : runTo G N W P (t + 1) = none := by
      rw [runTo_succ G N W P ht, hst]
      exact hr
    exact runTo_none_mono h1 (by omega) le_rfl

/-! ### The invariants of a send (def::batch; lem::renew, first paragraph) -/

theorem inv_init {N : ℕ} {W : Finset (Fin n)} {P : Cells n} (hR : Reservoir N W P) :
    Inv W ⟨W, P⟩ := by
  refine ⟨Finset.Subset.refl W, fun C hC v hv => ?_, hR.disjoint⟩
  show v ∈ W
  rw [← hR.cover]
  exact mem_verts.2 ⟨C, hC, hv⟩

/-- def::batch: the prefix of the cells of a state is a batch of unused senders. -/
theorem prefixCells_isBatch {W : Finset (Fin n)} {st : State n} (hst : Inv W st) {N h r : ℕ}
    {S : Cells n} (hS : prefixCells N h r st.Q = some S) : IsBatch N h r st.U S := by
  obtain ⟨-, hpre, hlo, hup, hcell⟩ := prefixCells_spec hS
  have hsub : S.Sublist st.Q := hpre.sublist.trans (eligible_sublist N r st.Q)
  exact ⟨fun C hC => hst.cells C (hsub.subset hC), List.Pairwise.sublist hsub hst.disjoint,
    hlo, hup, hcell⟩

/-- def::batch: a round keeps the invariant: the new cells are disjoint classes of receivers. -/
theorem round_inv {G : Graph n} {N : ℕ} {W : Finset (Fin n)} {st st' : State n} {p : ℕ × ℕ}
    (hst : Inv W st) (h : round G N st p = some st') : Inv W st' := by
  obtain ⟨S, hS, -, hU, hQ⟩ := round_eq_some_iff.1 h
  refine ⟨?_, ?_, ?_⟩
  · rw [hU]
    exact sdiff_subset.trans hst.subset
  · intro C hC
    rw [hQ] at hC
    obtain ⟨y, -, rfl⟩ := mem_wordClasses.1 hC
    rw [hU]
    exact filter_subset _ _
  · rw [hQ]
    exact wordClasses_pairwise_disjoint _ _ _

/-- The rounds along any list of pairs keep the invariant. -/
theorem foldlM_round_inv {G : Graph n} {N : ℕ} {W : Finset (Fin n)} (l : List (ℕ × ℕ))
    {st st' : State n} (hst : Inv W st) (h : l.foldlM (round G N) st = some st') :
    Inv W st' := by
  induction l generalizing st with
  | nil =>
    have h' : st = st' := by simpa using h
    subst h'
    exact hst
  | cons p l ih =>
    rw [List.foldlM_cons] at h
    rcases hr : round G N st p with _ | st1
    · rw [hr] at h
      exact absurd h (by simp)
    · rw [hr] at h
      exact ih (round_inv hst hr) h

theorem runTo_inv {G : Graph n} {N : ℕ} {W : Finset (Fin n)} {P : Cells n}
    (hR : Reservoir N W P) {t : ℕ} {st : State n} (h : runTo G N W P t = some st) :
    Inv W st := by
  exact foldlM_round_inv _ (inv_init hR) h

/-- **One send, in the form used by lem::renew**: the state after round `t + 1` consists of the
receivers `U' = U ∖ S` of the batch `S` (the prefix at the pair of index `t`) and of their word
classes; `S` satisfies eq. (batch) and at least `N / 32` receivers remain. -/
theorem runTo_succ_spec {G : Graph n} {N : ℕ} {W : Finset (Fin n)} {P : Cells n}
    (hR : Reservoir N W P) {t : ℕ} (ht : t < (schedule N).length) {st' : State n}
    (h : runTo G N W P (t + 1) = some st') :
    ∃ (st : State n) (S : Cells n), runTo G N W P t = some st ∧
      prefixCells N (schedule N)[t].1 (schedule N)[t].2 st.Q = some S ∧
      IsBatch N (schedule N)[t].1 (schedule N)[t].2 st.U S ∧ st'.U = st.U \ verts S ∧
      N ≤ 32 * #st'.U ∧ st'.Q = wordClasses G S st'.U := by
  rw [runTo_succ G N W P ht] at h
  obtain ⟨st, hst, hr⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨S, hS, h32, hU, hQ⟩ := round_eq_some_iff.1 hr
  refine ⟨st, S, hst, hS, prefixCells_isBatch (runTo_inv hR hst) hS, hU, ?_, ?_⟩
  · rw [hU]
    exact h32
  · rw [hQ, hU]

/-- lem::renew: the supply of the word classes at cutoff `r` is the number of eligible receivers
(`#{y ∈ U : word(y) ≠ ∅, |class(y)| ≤ 2^(-r) N}`, the quantity bounded below in lem::renew). -/
theorem supply_wordClasses (G : Graph n) (S : Cells n) (U : Finset (Fin n)) (N r : ℕ) :
    supply N r (wordClasses G S U) = #(eligibleReceivers G S U N r) := by
  have hd : (eligible N r (wordClasses G S U)).Pairwise Disjoint :=
    List.Pairwise.sublist (eligible_sublist _ _ _) (wordClasses_pairwise_disjoint G S U)
  have hc : #(verts (eligible N r (wordClasses G S U))) = size _ := card_groupUnion hd
  rw [supply, ← hc]
  congr 1
  ext v
  rw [mem_verts, eligibleReceivers, mem_filter]
  constructor
  · rintro ⟨C, hC, hv⟩
    obtain ⟨hC1, hC2⟩ := mem_eligible.1 hC
    obtain ⟨y, hy, rfl⟩ := mem_wordClasses.1 hC1
    rw [wordClass, mem_filter] at hv
    rw [reached, mem_filter] at hy
    have hcl : wordClass G S U v = wordClass G S U y := by
      unfold wordClass
      rw [hv.2]
    refine ⟨hv.1, ?_, ?_⟩
    · rw [hv.2]
      exact hy.2
    · rw [hcl]
      exact hC2
  · rintro ⟨hvU, hne, hsz⟩
    refine ⟨wordClass G S U v, mem_eligible.2 ⟨mem_wordClasses.2 ⟨v, ?_, rfl⟩, hsz⟩, ?_⟩
    · rw [reached, mem_filter]
      exact ⟨hvU, hne⟩
    · rw [wordClass, mem_filter]
      exact ⟨hvU, rfl⟩

/-! ### The tests never fail above the threshold (prop::names, second and third paragraph) -/

/-- prop::names (first prefix): under def::reservoir every initial cell is eligible, so the
first prefix has supply `|W| ≥ N/16 ≥ 2^(-h₀) N`. -/
theorem supply_init {N : ℕ} {W : Finset (Fin n)} {P : Cells n} (hR : Reservoir N W P) :
    N ≤ 2 ^ h₀ * supply N r₀ P := by
  have he : eligible N r₀ P = P := by
    unfold eligible
    exact List.filter_eq_self.2 fun C hC => by simpa using hR.cell C hC
  have hc : #(verts P) = size P := card_groupUnion hR.disjoint
  rw [supply, he, ← hc, hR.cover]
  have h2 : 16 ≤ 2 ^ h₀ := by norm_num [h₀]
  exact hR.lower.trans (Nat.mul_le_mul_right _ h2)

private theorem size_le_of_upper {N h : ℕ} {S : Cells n} (hup : 2 ^ h * size S ≤ 2 * N) :
    (size S : ℚ) ≤ 2 * N * (1 / 2 ^ h) := by
  have hp : (0 : ℚ) < 2 ^ h := by positivity
  rw [mul_one_div, le_div_iff₀ hp]
  have h1 : ((2 ^ h * size S : ℕ) : ℚ) ≤ ((2 * N : ℕ) : ℚ) := Nat.cast_le.2 hup
  push_cast at h1
  linarith

/-- Along any list of pairs the unused set shrinks, by at most the sum of the batch bounds. -/
theorem foldlM_round_retired {G : Graph n} {N : ℕ} (l : List (ℕ × ℕ)) {st st' : State n}
    (h : l.foldlM (round G N) st = some st') :
    st'.U ⊆ st.U ∧
      (#(st.U \ st'.U) : ℚ) ≤ 2 * N * (l.map fun p => (1 : ℚ) / 2 ^ p.1).sum := by
  induction l generalizing st with
  | nil =>
    have h' : st = st' := by simpa using h
    subst h'
    simp
  | cons p l ih =>
    rw [List.foldlM_cons] at h
    rcases hr : round G N st p with _ | st1
    · rw [hr] at h
      exact absurd h (by simp)
    · rw [hr] at h
      obtain ⟨h1, h2⟩ := ih h
      obtain ⟨S, hS, -, hU, -⟩ := round_eq_some_iff.1 hr
      obtain ⟨-, -, -, hup, -⟩ := prefixCells_spec hS
      have hsub : st1.U ⊆ st.U := by
        rw [hU]
        exact sdiff_subset
      refine ⟨h1.trans hsub, ?_⟩
      have hcov : st.U \ st'.U ⊆ verts S ∪ (st1.U \ st'.U) := by
        intro v hv
        rw [mem_sdiff] at hv
        rw [mem_union, mem_sdiff, hU, mem_sdiff]
        by_cases hvS : v ∈ verts S
        · exact Or.inl hvS
        · exact Or.inr ⟨⟨hv.1, hvS⟩, hv.2⟩
      have hc : #(st.U \ st'.U) ≤ size S + #(st1.U \ st'.U) :=
        (card_le_card hcov).trans
          ((card_union_le _ _).trans (Nat.add_le_add_right (card_verts_le S) _))
      have hS' := size_le_of_upper hup
      rw [List.map_cons, List.sum_cons, mul_add]
      have hc' : (#(st.U \ st'.U) : ℚ) ≤ (size S : ℚ) + (#(st1.U \ st'.U) : ℚ) := by
        exact_mod_cast hc
      linarith

/-- prop::names (totals), step 1: the retired vertices after `t` rounds are at most the sum of
the batch bounds `2 · 2^(-h) N` of the first `t` pairs. -/
theorem card_retired_le {G : Graph n} {N : ℕ} {W : Finset (Fin n)} {P : Cells n} {t : ℕ}
    {st : State n} (h : runTo G N W P t = some st) :
    (#(W \ st.U) : ℚ) ≤ 2 * N * (((schedule N).take t).map fun p => (1 : ℚ) / 2 ^ p.1).sum := by
  exact (foldlM_round_retired _ h).2

/-- prop::names (totals), step 2 ("fewer than `N/64` senders are used"): above the threshold,
the retired vertices and the next batch together have at most `N / 64` vertices. -/
theorem retired_add_batch_le {G : Graph n} {N : ℕ} {W : Finset (Fin n)} {P : Cells n}
    (hN : r₀ < Nat.log 2 N / 16) {t : ℕ} (ht : t < (schedule N).length) {st : State n}
    (h : runTo G N W P t = some st) {S : Cells n}
    (hS : prefixCells N (schedule N)[t].1 (schedule N)[t].2 st.Q = some S) :
    64 * (#(W \ st.U) + size S) ≤ N := by
  have h1 := card_retired_le h
  obtain ⟨-, -, -, hup, -⟩ := prefixCells_spec hS
  have hS' := size_le_of_upper hup
  have hsum : (((schedule N).take t).map fun p => (1 : ℚ) / 2 ^ p.1).sum +
      1 / 2 ^ (schedule N)[t].1 ≤ 5 / 2 ^ 40 := by
    have h2 := schedule_sum hN
    have h3 : (((schedule N).take (t + 1)).map fun p => (1 : ℚ) / 2 ^ p.1).sum ≤
        ((schedule N).map fun p => (1 : ℚ) / 2 ^ p.1).sum := by
      refine List.Sublist.sum_le_sum ((List.take_sublist _ _).map _) ?_
      intro a ha
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
      positivity
    rw [List.take_add_one, List.getElem?_eq_getElem ht] at h3
    simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    exact h3.trans h2
  have hN0 : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  have h4 := mul_le_mul_of_nonneg_left hsum (show (0 : ℚ) ≤ 2 * N by positivity)
  rw [mul_add] at h4
  have h640 : (64 : ℚ) * (2 * N * (5 / 2 ^ 40)) ≤ N := by
    have e : (64 : ℚ) * (2 * N * (5 / 2 ^ 40)) = N * (640 / 2 ^ 40) := by ring
    rw [e]
    exact mul_le_of_le_one_right hN0 (by norm_num)
  have hq : (64 * (#(W \ st.U) + size S) : ℚ) ≤ N := by linarith
  exact_mod_cast hq

/-- prop::names (totals), step 3: the receiver test `|U| ≥ N/32` of `Send` never fails above the
threshold under def::reservoir. -/
theorem receivers_ok {G : Graph n} {N : ℕ} {W : Finset (Fin n)} {P : Cells n}
    (hN : r₀ < Nat.log 2 N / 16) (hR : Reservoir N W P) {t : ℕ}
    (ht : t < (schedule N).length) {st : State n} (h : runTo G N W P t = some st) {S : Cells n}
    (hS : prefixCells N (schedule N)[t].1 (schedule N)[t].2 st.Q = some S) :
    N ≤ 32 * #(st.U \ verts S) := by
  have hinv := runTo_inv hR h
  have h64 := retired_add_batch_le hN ht h hS
  have hw : #W = #st.U + #(W \ st.U) := by
    rw [add_comm, card_sdiff_add_card_eq_card hinv.subset]
  have hu : #st.U ≤ #(st.U \ verts S) + #(verts S) := card_le_card_sdiff_add_card
  have hv := card_verts_le S
  have hl := hR.lower
  omega

/-- **The tests never fail above the threshold** (prop::names): for `N ≥ 2^(16(r₀+1))`
under def::reservoir, a round declines exactly on a shortage: the eligible cells of the current
state have fewer than `2^(-h) N` vertices. Neither a parameter test nor the receiver test
fails. -/
theorem round_eq_none_iff {G : Graph n} {N : ℕ} {W : Finset (Fin n)} {P : Cells n}
    (hN : r₀ < Nat.log 2 N / 16) (hR : Reservoir N W P) {t : ℕ}
    (ht : t < (schedule N).length) {st : State n} (h : runTo G N W P t = some st) :
    round G N st (schedule N)[t] = none ↔
      2 ^ (schedule N)[t].1 * supply N (schedule N)[t].2 st.Q < N := by
  have hp : ParamOK N (schedule N)[t].1 (schedule N)[t].2 :=
    schedule_paramOK hN _ (List.getElem_mem ht)
  constructor
  · intro hr
    rcases hS : prefixCells N (schedule N)[t].1 (schedule N)[t].2 st.Q with _ | S
    · rcases prefixCells_eq_none_iff.1 hS with h1 | h1
      · exact absurd hp h1
      · exact h1
    · rw [round, hS] at hr
      have h2 := receivers_ok hN hR ht h hS
      have h3 : 32 * #(st.U \ verts S) < N := send_eq_none_iff.1 hr
      omega
  · intro hs
    simp [round, prefixCells_eq_none_iff.2 (Or.inr hs)]

/-- The first round never declines above the threshold under def::reservoir. -/
theorem runTo_one_ne_none {G : Graph n} {N : ℕ} {W : Finset (Fin n)} {P : Cells n}
    (hN : r₀ < Nat.log 2 N / 16) (hR : Reservoir N W P) : runTo G N W P 1 ≠ none := by
  intro hc
  have h0 := schedule_length_pos N
  rw [runTo_succ G N W P h0, runTo_zero] at hc
  have h1 : (schedule N)[0] = (h₀, r₀) := rfl
  have h2 := (round_eq_none_iff hN hR h0 (runTo_zero G N W P)).1 hc
  rw [h1] at h2
  exact absurd (supply_init hR) (not_le.2 h2)

/-- **A round above the threshold** (prop::names): under def::reservoir a round whose prefix
does not meet a shortage never declines: the new state consists of the receivers `U ∖ S` and of
their word classes. -/
theorem runTo_succ_eq {G : Graph n} {N : ℕ} {W : Finset (Fin n)} {P : Cells n}
    (hN : r₀ < Nat.log 2 N / 16) (hR : Reservoir N W P) {t : ℕ}
    (ht : t < (schedule N).length) {st : State n} (h : runTo G N W P t = some st) {S : Cells n}
    (hS : prefixCells N (schedule N)[t].1 (schedule N)[t].2 st.Q = some S) :
    runTo G N W P (t + 1) = some ⟨st.U \ verts S, wordClasses G S (st.U \ verts S)⟩ := by
  have h32 := receivers_ok hN hR ht h hS
  rw [runTo_succ G N W P ht, h]
  show round G N st (schedule N)[t] = _
  rw [round, hS]
  show send G N st.U S = _
  rw [send]
  simp only [h32, ↓reduceIte]

/-- **The shortage of the next round, as bounded by lem::renew**: given the history
`runTo … t = some st` and its batch `S` (both constant on the history), round `t + 1` meets a
shortage exactly when fewer than `2^(-h') N` receivers of `U' = U ∖ S` have a nonempty word
whose class has at most `2^(-r') N` elements, where `(h', r')` is the next pair of the schedule
(by `schedule_step` it is `(2h, 2(r - h) - 20)` or `(h - 1, r - h - 20)`: the targets `s² N` and
`2 s N` of lem::renew with `k = 2`, `k = 1`). The event reads only the pairs between `S` and
`U'`, none of which belongs to the block of the history (`runTo_determinedBy`). -/
theorem shortage_succ_iff {G : Graph n} {N : ℕ} {W : Finset (Fin n)} {P : Cells n}
    (hN : r₀ < Nat.log 2 N / 16) (hR : Reservoir N W P) {t : ℕ}
    (ht : t + 1 < (schedule N).length) {st : State n} (h : runTo G N W P t = some st)
    {S : Cells n} (hS : prefixCells N (schedule N)[t].1 (schedule N)[t].2 st.Q = some S) :
    (∃ st', runTo G N W P (t + 1) = some st' ∧
        2 ^ (schedule N)[t + 1].1 * supply N (schedule N)[t + 1].2 st'.Q < N) ↔
      2 ^ (schedule N)[t + 1].1 *
        #(eligibleReceivers G S (st.U \ verts S) N (schedule N)[t + 1].2) < N := by
  have h1 := runTo_succ_eq hN hR (by omega) h hS
  constructor
  · rintro ⟨st', hst', hlt⟩
    rw [h1] at hst'
    cases hst'
    dsimp only at hlt
    rwa [supply_wordClasses] at hlt
  · intro hlt
    refine ⟨_, h1, ?_⟩
    dsimp only
    rw [supply_wordClasses]
    exact hlt

end GraphLinear.Naming
