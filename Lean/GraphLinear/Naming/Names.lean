import GraphLinear.Naming.Batches
import GraphLinear.Random.Exposure

/-!
# The names returned by `Batches`: outcome, locality and invariance

propagation def::schedule and prop::names, the deterministic facts about the outcome of
`batches G W P N`:

* the names are the receivers of the last send with a unique nonempty word, in word order
  (`mem_names_wordClasses`, `names_wordClasses_ordered`, `names_last`); they are distinct
  vertices of `W` and at least `η N` of them are returned (`batches_spec`);
* the procedure declines for every `N < 2^262160` (`batches_eq_none_of_lt`), and above the
  threshold under `Reservoir` exactly on a shortage of some round or on fewer than `η N` names
  (`batches_eq_none_iff`);
* locality (lem::renew, "only incidences at retired vertices have been inspected"): the state
  after `t` rounds is determined by the pairs meeting the retired vertices
  (`runTo_determinedBy`), and the outcome by the pairs inside `W` (`batches_determinedBy`);
* invariance under relabelling (`batches_smul`).
-/

namespace GraphLinear.Naming

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

variable {n : ℕ}

/-! ### The outcome -/

/-- A vertex is a name exactly when it forms a singleton cell. -/
theorem mem_names {Q : Cells n} {x : Fin n} : x ∈ names Q ↔ {x} ∈ Q := by
  unfold names
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨C, hC, hx⟩
    split_ifs at hx with h1
    · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
      have hx' : x = a := by simpa using hx
      subst hx'
      exact hC
    · simp at hx
  · intro h
    exact ⟨{x}, h, by simp⟩

/-- The names of disjoint cells are distinct. -/
theorem names_nodup {Q : Cells n} (hQ : Q.Pairwise Disjoint) : (names Q).Nodup := by
  unfold names
  rw [List.nodup_flatMap]
  constructor
  · intro C _
    split_ifs
    · exact Finset.nodup_toList C
    · exact List.nodup_nil
  · refine List.Pairwise.imp ?_ hQ
    intro C D hCD x hx hx'
    beta_reduce at hx hx'
    split_ifs at hx with h1
    · split_ifs at hx' with h2
      · exact disjoint_left.1 hCD (Finset.mem_toList.1 hx) (Finset.mem_toList.1 hx')
      · simp at hx'
    · simp at hx

/-- def::schedule: the names of a send are the receivers with a unique nonempty word. -/
theorem mem_names_wordClasses {G : Graph n} {S : Cells n} {U : Finset (Fin n)} {x : Fin n} :
    x ∈ names (wordClasses G S U) ↔ x ∈ uniqueReceivers G S U := by
  rw [mem_names, mem_wordClasses, uniqueReceivers, mem_filter]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [reached, mem_filter] at hy
    have hx : x ∈ wordClass G S U y := by
      rw [← hxy]
      exact mem_singleton_self x
    rw [wordClass, mem_filter] at hx
    refine ⟨hx.1, by rw [hx.2]; exact hy.2, fun y' hy' hw => ?_⟩
    have h1 : y' ∈ wordClass G S U y := by
      rw [wordClass, mem_filter]
      exact ⟨hy', hw.trans hx.2⟩
    rw [← hxy] at h1
    exact mem_singleton.1 h1
  · rintro ⟨hxU, hne, huniq⟩
    refine ⟨x, by rw [reached, mem_filter]; exact ⟨hxU, hne⟩, ?_⟩
    ext y'
    rw [mem_singleton, wordClass, mem_filter]
    constructor
    · rintro rfl
      exact ⟨hxU, rfl⟩
    · rintro ⟨h1, h2⟩
      exact huniq y' h1 h2

/-- def::schedule: the number of names is the number of unique nonempty words. -/
theorem length_names_wordClasses (G : Graph n) (S : Cells n) (U : Finset (Fin n)) :
    (names (wordClasses G S U)).length = #(uniqueReceivers G S U) := by
  have hn := names_nodup (wordClasses_pairwise_disjoint G S U)
  rw [← List.toFinset_card_of_nodup hn]
  congr 1
  ext x
  rw [List.mem_toFinset, mem_names_wordClasses]

/-- def::schedule: the names are listed in word order. -/
theorem names_wordClasses_ordered (G : Graph n) (S : Cells n) (U : Finset (Fin n)) :
    (names (wordClasses G S U)).Pairwise fun x y =>
      Lists.shortlexKey (word G S x) < Lists.shortlexKey (word G S y) := by
  unfold names
  rw [List.pairwise_flatMap]
  constructor
  · intro C _
    split_ifs with h1
    · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
      simp
    · exact List.Pairwise.nil
  · refine List.Pairwise.imp ?_ (wordClasses_ordered G S U)
    intro C D hCD x hx y hy
    split_ifs at hx with h1
    · split_ifs at hy with h2
      · exact hCD x (Finset.mem_toList.1 hx) y (Finset.mem_toList.1 hy)
      · simp at hy
    · simp at hx

/-- The threshold: the procedure declines on every input with `N < 2^(16 (r₀ + 1))`. -/
theorem batches_eq_none_of_lt (G : Graph n) (W : Finset (Fin n)) (P : Cells n) {N : ℕ}
    (hN : N < Nmin) : batches G W P N = none := by
  have h : Nat.log 2 N / 16 ≤ r₀ := by
    by_contra hc
    exact absurd ((large_iff N).1 (not_le.1 hc)) (not_le.2 hN)
  simp [batches, h]

/-- The outcome of a run that does not decline. -/
theorem batches_eq_some_iff {G : Graph n} {W : Finset (Fin n)} {P : Cells n} {N : ℕ}
    {K : List (Fin n)} : batches G W P N = some K ↔ r₀ < Nat.log 2 N / 16 ∧
      ∃ st, runTo G N W P (schedule N).length = some st ∧ K = names st.Q ∧
        N ≤ etaInv * K.length := by
  unfold batches
  split_ifs with h1
  · simp [not_lt.2 h1]
  · simp only [Option.bind_eq_some_iff, not_le.1 h1, true_and]
    constructor
    · rintro ⟨st, hst, h2⟩
      by_cases h3 : N ≤ etaInv * (names st.Q).length
      · simp only [h3, ↓reduceIte, Option.some.injEq] at h2
        exact ⟨st, hst, h2.symm, h2 ▸ h3⟩
      · simp only [h3, ↓reduceIte, reduceCtorEq] at h2
    · rintro ⟨st, hst, rfl, h3⟩
      exact ⟨st, hst, by simp [h3]⟩

/-- The names of a state are unused vertices (so they are disjoint from all batches). -/
theorem names_subset_unused {W : Finset (Fin n)} {st : State n} (hst : Inv W st) {x : Fin n}
    (hx : x ∈ names st.Q) : x ∈ st.U :=
  hst.cells _ (mem_names.1 hx) (mem_singleton_self x)

/-- **The last send** (def::schedule; prop::names, last paragraph): given the history before the
last round and its batch `S`, the run does not decline and the names are the receivers of
`U' = U ∖ S` with a unique nonempty word, in word order (`names_wordClasses_ordered`). The last
pair is `(h₀, r)` with `2^r ≥ N^(1/32)` (`schedule_last`). -/
theorem names_last {G : Graph n} {N : ℕ} {W : Finset (Fin n)} {P : Cells n}
    (hN : r₀ < Nat.log 2 N / 16) (hR : Reservoir N W P) {t : ℕ}
    (ht : t + 1 = (schedule N).length) {st : State n} (h : runTo G N W P t = some st)
    {S : Cells n} (hS : prefixCells N (schedule N)[t].1 (schedule N)[t].2 st.Q = some S) :
    ∃ st', runTo G N W P (schedule N).length = some st' ∧ st'.U = st.U \ verts S ∧
      names st'.Q = names (wordClasses G S (st.U \ verts S)) ∧
      (names st'.Q).length = #(uniqueReceivers G S (st.U \ verts S)) := by
  have h1 := runTo_succ_eq hN hR (by omega) h hS
  rw [ht] at h1
  exact ⟨_, h1, rfl, rfl, length_names_wordClasses G S _⟩

/-- prop::names (the return value): the names are distinct unused vertices of `W` (so disjoint
from all batches), and there are at least `η N` of them. -/
theorem batches_spec {G : Graph n} {W : Finset (Fin n)} {P : Cells n} {N : ℕ}
    (hR : Reservoir N W P) {K : List (Fin n)} (h : batches G W P N = some K) :
    K.Nodup ∧ (∀ x ∈ K, x ∈ W) ∧ N ≤ etaInv * K.length := by
  obtain ⟨-, st, hst, rfl, hK⟩ := batches_eq_some_iff.1 h
  have hinv := runTo_inv hR hst
  refine ⟨names_nodup hinv.disjoint, fun x hx => ?_, hK⟩
  exact hinv.subset (hinv.cells _ (mem_names.1 hx) (mem_singleton_self x))

/-- **The decline event of `Batches`** (prop::names, the event bounded in probability): above
the threshold and under def::reservoir, the procedure declines exactly when some round meets a
shortage (bounded by lem::renew given the history `runTo … t = some st`) or the last send gives
fewer than `η N` names. -/
theorem batches_eq_none_iff {G : Graph n} {W : Finset (Fin n)} {P : Cells n} {N : ℕ}
    (hN : r₀ < Nat.log 2 N / 16) (hR : Reservoir N W P) :
    batches G W P N = none ↔
      (∃ (t : ℕ) (ht : t < (schedule N).length) (st : State n),
          runTo G N W P t = some st ∧
            2 ^ (schedule N)[t].1 * supply N (schedule N)[t].2 st.Q < N) ∨
      ∃ st, runTo G N W P (schedule N).length = some st ∧
        etaInv * (names st.Q).length < N := by
  unfold batches
  simp only [not_le.2 hN, ↓reduceIte]
  constructor
  · intro h
    rcases hst : runTo G N W P (schedule N).length with _ | st
    · obtain ⟨t, ht, st, hst', hr⟩ := runTo_eq_none_iff.1 hst
      exact Or.inl ⟨t, ht, st, hst', (round_eq_none_iff hN hR ht hst').1 hr⟩
    · rw [hst] at h
      refine Or.inr ⟨st, rfl, ?_⟩
      by_contra hc
      simp [not_lt.1 hc] at h
  · rintro (⟨t, ht, st, hst, hs⟩ | ⟨st, hst, hlt⟩)
    · simp [runTo_eq_none_iff.2 ⟨t, ht, st, hst, (round_eq_none_iff hN hR ht hst).2 hs⟩]
    · rw [hst]
      simp [not_le.2 hlt]

/-! ### Locality: the history reads only the rows of the retired vertices -/

/-- Locality along any list of pairs: the final state depends only on the pairs of `W` with an
end among the vertices retired on the way. -/
theorem foldlM_round_congr {G G' : Graph n} {N : ℕ} {W : Finset (Fin n)} (l : List (ℕ × ℕ))
    {st st' : State n} (hU : st.U ⊆ W) (hQ : ∀ C ∈ st.Q, C ⊆ st.U)
    (h : l.foldlM (round G N) st = some st')
    (hG : ∀ a ∈ st.U \ st'.U, ∀ b ∈ W, (G.Adj a b ↔ G'.Adj a b)) :
    l.foldlM (round G' N) st = some st' := by
  induction l generalizing st with
  | nil => exact h
  | cons p l ih =>
    rw [List.foldlM_cons] at h ⊢
    rcases hr : round G N st p with _ | st1
    · rw [hr] at h
      exact absurd h (by simp)
    · rw [hr] at h
      obtain ⟨S, hS, h32, hU1, hQ1⟩ := round_eq_some_iff.1 hr
      have hsub1 := (foldlM_round_retired l h).1
      have hSU : verts S ⊆ st.U := by
        obtain ⟨-, hpre, -⟩ := prefixCells_spec hS
        intro v hv
        obtain ⟨C, hC, hvC⟩ := mem_verts.1 hv
        exact hQ C ((eligible_sublist _ _ _).subset (hpre.subset hC)) hvC
      have hsend : send G N st.U S = some st1 := by
        rw [round, hS] at hr
        exact hr
      have hr' : round G' N st p = some st1 := by
        rw [round, hS]
        show send G' N st.U S = some st1
        rw [← hsend]
        symm
        refine send_congr fun y hy x hx => ?_
        have hx' : x ∈ st.U \ st'.U := by
          rw [mem_sdiff]
          refine ⟨hSU hx, fun hc => ?_⟩
          have h3 := hsub1 hc
          rw [hU1, mem_sdiff] at h3
          exact h3.2 hx
        have h4 := hG x hx' y (hU (mem_sdiff.1 hy).1)
        exact ⟨fun hh => (h4.1 hh.symm).symm, fun hh => (h4.2 hh.symm).symm⟩
      rw [hr']
      show l.foldlM (round G' N) st1 = some st'
      refine ih (by rw [hU1]; exact sdiff_subset.trans hU) ?_ h ?_
      · intro C hC
        rw [hQ1] at hC
        obtain ⟨y, -, rfl⟩ := mem_wordClasses.1 hC
        rw [hU1]
        exact filter_subset _ _
      · intro a ha b hb
        refine hG a ?_ b hb
        rw [mem_sdiff] at ha ⊢
        rw [hU1, mem_sdiff] at ha
        exact ⟨ha.1.1, ha.2⟩

/-- lem::renew ("only incidences at retired vertices have been inspected"): the state after `t`
rounds depends only on the pairs of `W` with an end among the retired vertices `W ∖ U`. -/
theorem runTo_congr {G G' : Graph n} {N : ℕ} {W : Finset (Fin n)} {P : Cells n}
    (hP : ∀ C ∈ P, C ⊆ W) {t : ℕ} {st : State n} (h : runTo G N W P t = some st)
    (hG : ∀ a ∈ W \ st.U, ∀ b ∈ W, (G.Adj a b ↔ G'.Adj a b)) :
    runTo G' N W P t = some st := by
  exact foldlM_round_congr _ (Finset.Subset.refl W) hP h hG

/-- The same in the form of `Random.DeterminedBy`: the history event `{runTo … t = some st}` is
determined by the block of the pairs joining the retired vertices to `W`; no pair between two
unused vertices belongs to it. -/
theorem runTo_determinedBy (N : ℕ) (W : Finset (Fin n)) (P : Cells n) (hP : ∀ C ∈ P, C ⊆ W)
    (t : ℕ) (st : State n) :
    DeterminedBy (crossBlock (W \ st.U) W) fun G : Graph n => runTo G N W P t = some st := by
  intro G H hGH
  have key : ∀ G H : Graph n, G ⊓ crossBlock (W \ st.U) W = H ⊓ crossBlock (W \ st.U) W →
      ∀ a ∈ W \ st.U, ∀ b ∈ W, G.Adj a b → H.Adj a b := by
    intro G H hGH a ha b hb hab
    have h1 : (G ⊓ crossBlock (W \ st.U) W).Adj a b := by
      rw [SimpleGraph.inf_adj, crossBlock, SimpleGraph.fromEdgeSet_adj]
      exact ⟨hab, ⟨a, ha, b, hb, rfl⟩, hab.ne⟩
    rw [hGH, SimpleGraph.inf_adj] at h1
    exact h1.1
  exact propext ⟨fun h => runTo_congr hP h fun a ha b hb =>
      ⟨key G H hGH a ha b hb, key H G hGH.symm a ha b hb⟩,
    fun h => runTo_congr hP h fun a ha b hb =>
      ⟨key H G hGH.symm a ha b hb, key G H hGH a ha b hb⟩⟩

/-- prop::names: `Batches` reads only the adjacency inside `W`. -/
theorem batches_congr {G G' : Graph n} {W : Finset (Fin n)} {P : Cells n} (N : ℕ)
    (hP : ∀ C ∈ P, C ⊆ W) (hG : ∀ a ∈ W, ∀ b ∈ W, (G.Adj a b ↔ G'.Adj a b)) :
    batches G W P N = batches G' W P N := by
  have key : ∀ G G' : Graph n, (∀ a ∈ W, ∀ b ∈ W, (G.Adj a b ↔ G'.Adj a b)) → ∀ t st,
      runTo G N W P t = some st → runTo G' N W P t = some st := fun G G' hG t st h =>
    runTo_congr hP h fun a ha b hb => hG a (mem_sdiff.1 ha).1 b hb
  have heq : runTo G N W P (schedule N).length = runTo G' N W P (schedule N).length := by
    rcases h1 : runTo G N W P (schedule N).length with _ | st
    · rcases h2 : runTo G' N W P (schedule N).length with _ | st'
      · rfl
      · have h3 := key G' G (fun a ha b hb => (hG a ha b hb).symm) _ _ h2
        rw [h1] at h3
        cases h3
    · exact (key G G' hG _ _ h1).symm
  unfold batches
  rw [heq]

/-- Two graphs with the same pairs in the block between `T` and `S` have the same adjacency
between `T` and `S`. -/
theorem Names.adj_iff_of_inf_crossBlock {G H : Graph n} {T S : Finset (Fin n)}
    (hGH : G ⊓ crossBlock T S = H ⊓ crossBlock T S) {a b : Fin n} (ha : a ∈ T) (hb : b ∈ S) :
    G.Adj a b ↔ H.Adj a b := by
  have key : ∀ G H : Graph n, G ⊓ crossBlock T S = H ⊓ crossBlock T S → G.Adj a b → H.Adj a b := by
    intro G H hGH hab
    have h1 : (G ⊓ crossBlock T S).Adj a b := by
      rw [SimpleGraph.inf_adj, crossBlock, SimpleGraph.fromEdgeSet_adj]
      exact ⟨hab, ⟨a, ha, b, hb, rfl⟩, hab.ne⟩
    rw [hGH, SimpleGraph.inf_adj] at h1
    exact h1.1
  exact ⟨key G H hGH, key H G hGH.symm⟩

/-- prop::names / def::reservoir ("the graph on `W` is visible to the algorithm"): the outcome
of `Batches` is determined by the block of the pairs inside `W`, the block of the auxiliary bits
of def::reservoir. -/
theorem batches_determinedBy (W : Finset (Fin n)) (P : Cells n) (N : ℕ) (hP : ∀ C ∈ P, C ⊆ W) :
    DeterminedBy (crossBlock W W) fun G : Graph n => batches G W P N := by
  intro G H hGH
  exact batches_congr N hP fun a ha b hb => Names.adj_iff_of_inf_crossBlock hGH ha hb

/-! ### Invariance (prop::names, first claim) -/

/-- A round is carried by every relabelling. -/
theorem round_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (N : ℕ) (st : State n) (p : ℕ × ℕ) :
    round (σ • G) N (st.map σ) p = (round G N st p).map (State.map σ) := by
  unfold round
  show (prefixCells N p.1 p.2 (mapCells σ st.Q)).bind
    (send (σ • G) N (st.U.map σ.toEmbedding)) = _
  rw [prefixCells_mapCells]
  rcases prefixCells N p.1 p.2 st.Q with _ | S
  · rfl
  · exact send_smul σ G N st.U S

theorem foldlM_round_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (N : ℕ) (l : List (ℕ × ℕ))
    (st : State n) :
    l.foldlM (round (σ • G) N) (st.map σ) = (l.foldlM (round G N) st).map (State.map σ) := by
  induction l generalizing st with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldlM_cons, List.foldlM_cons, round_smul]
    rcases round G N st p with _ | st1
    · rfl
    · exact ih st1

/-- The state after `t` rounds is carried by every relabelling. -/
theorem runTo_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (N : ℕ) (W : Finset (Fin n))
    (P : Cells n) (t : ℕ) :
    runTo (σ • G) N (W.map σ.toEmbedding) (mapCells σ P) t =
      (runTo G N W P t).map (State.map σ) := by
  exact foldlM_round_smul σ G N _ ⟨W, P⟩

theorem names_mapCells (σ : Equiv.Perm (Fin n)) (Q : Cells n) :
    names (mapCells σ Q) = (names Q).map σ := by
  induction Q with
  | nil => rfl
  | cons C Q ih =>
    rw [mapCells_cons]
    simp only [names, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih, card_map]
    congr 1
    split_ifs with h1
    · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
      simp
    · rfl

/-- **prop::names, invariance**: relabelling the graph, the set and the cells relabels the list
of names, and the procedure declines on both or on none. -/
theorem batches_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (W : Finset (Fin n)) (P : Cells n)
    (N : ℕ) :
    batches (σ • G) (W.map σ.toEmbedding) (mapCells σ P) N =
      (batches G W P N).map (List.map σ) := by
  unfold batches
  rw [runTo_smul]
  split_ifs with h1
  · rfl
  · rcases runTo G N W P (schedule N).length with _ | st
    · rfl
    · have e : (State.map σ st).Q = mapCells σ st.Q := rfl
      by_cases h2 : N ≤ etaInv * (names st.Q).length <;>
        simp [e, names_mapCells, h2]

end GraphLinear.Naming
