import GraphLinear.Isolation.Parts
import GraphLinear.Trials.ProbeRun
import GraphLinear.Samples.Respects

/-!
# Isolation: the search of the third sample

`isolation lem::third`, steps T3 to T6. The search `search B V x` reads the third sample only
through queries of distinct points (`search_fresh`): it queries `x`, and then, while some queried
miss has no queried marked neighbour, an unqueried neighbour of such a miss. If `x ∈ U`, it
queries every point of the component of `x` in `B[U]` (`compAt_subset_asked`, so `b_x` is at most
the number of queries: `bOf_le_length`, step T3); after a missed start every hit blocks a
different queried miss, so the hits never exceed the misses (`SInv.hits_le_misses`, step T4).
The query lemma then gives `Pr(b_x ≥ r) ≤ (1/5)^r` for `r ≥ 1` (`prob_bOf_ge`, step T5,
`1/5 = 2 √ρ` with `ρ = 1/100`) and the maximum `prob_bOf_gt` (step T6).
-/

namespace GraphLinear

open Finset

namespace Isolation

open Blocks Samples Components Scales

open Probe ProbeRun

variable {n : ℕ}

/-! ### The search of `isolation lem::third`, as a `Probe` -/

/-- The queried misses that have a queried marked `B`-neighbour ("a known marked neighbour"):
the search does no further work at them. -/
def blocked (B : Mat n) (V : Finset (Fin n)) (h : List (Fin n × Bool)) : Finset (Fin n) :=
  V.filter fun u => (u, false) ∈ h ∧ ∃ w ∈ V, B u w = true ∧ (w, true) ∈ h

/-- The unqueried `B`-neighbours of the queried misses without a known marked neighbour. -/
def frontier (B : Mat n) (V : Finset (Fin n)) (h : List (Fin n × Bool)) : Finset (Fin n) :=
  V.filter fun w => w ∉ h.map Prod.fst ∧
    ∃ u ∈ V, (u, false) ∈ h ∧ u ∉ blocked B V h ∧ B u w = true

/-- The next query of the search from `x` after the history `h`: first `x`; then the least
unqueried neighbour of a queried miss without a known marked neighbour; none when there is no
such point. -/
def searchNext (B : Mat n) (V : Finset (Fin n)) (x : Fin n) (h : List (Fin n × Bool)) :
    Option (Fin n) :=
  if h = [] then some x
  else if hne : (frontier B V h).Nonempty then some ((frontier B V h).min' hne) else none

/-- `isolation lem::third`: the search from `x` in the third sample. Its state is the list of
the queries made so far with their answers. (The paper serves the pending misses through a
queue; the proof uses only that the queries are fresh, that each hit blocks a different queried
miss and that at the end every neighbour of an unblocked miss is queried, none of which depends
on the order, so the search asks the least pending point.) -/
def search (B : Mat n) (V : Finset (Fin n)) (x : Fin n) :
    Probe (Fin n) (List (Fin n × Bool)) where
  next := searchNext B V x
  adv h b :=
    match searchNext B V x h with
    | none => h
    | some w => h ++ [(w, b)]

/-! ### The search (T3, T4) -/

variable {B : Mat n} {V : Finset (Fin n)}

theorem mem_blocked {h : List (Fin n × Bool)} {u : Fin n} :
    u ∈ blocked B V h ↔ u ∈ V ∧ (u, false) ∈ h ∧ ∃ w ∈ V, B u w = true ∧ (w, true) ∈ h := by
  rw [blocked, mem_filter]

theorem mem_frontier {h : List (Fin n × Bool)} {w : Fin n} :
    w ∈ frontier B V h ↔ w ∈ V ∧ w ∉ h.map Prod.fst ∧
      ∃ u ∈ V, (u, false) ∈ h ∧ u ∉ blocked B V h ∧ B u w = true := by
  rw [frontier, mem_filter]

theorem searchNext_nil (x : Fin n) : searchNext B V x [] = some x := by
  simp [searchNext]

theorem searchNext_mem {x w : Fin n} {h : List (Fin n × Bool)} (hne : h ≠ [])
    (hn : searchNext B V x h = some w) : w ∈ frontier B V h := by
  unfold searchNext at hn
  rw [ite_eq_right hne] at hn
  split_ifs at hn with hf
  rw [Option.some.injEq] at hn
  rw [← hn]
  exact min'_mem _ _

theorem searchNext_eq_none {x : Fin n} {h : List (Fin n × Bool)} (hne : h ≠ []) :
    searchNext B V x h = none ↔ frontier B V h = ∅ := by
  unfold searchNext
  rw [ite_eq_right hne]
  split_ifs with hf
  · simp [hf.ne_empty]
  · simp [not_nonempty_iff_eq_empty.1 hf]

theorem search_adv {x w : Fin n} {h : List (Fin n × Bool)} (hn : searchNext B V x h = some w)
    (b : Bool) : (search B V x).adv h b = h ++ [(w, b)] := by
  show (match searchNext B V x h with
    | none => h
    | some w => h ++ [(w, b)]) = _
  rw [hn]

theorem blocked_mono {h h' : List (Fin n × Bool)} (hsub : ∀ q ∈ h, q ∈ h') :
    blocked B V h ⊆ blocked B V h' := fun u hu => by
  rw [mem_blocked] at hu ⊢
  obtain ⟨huV, huh, w, hw, hb, hwh⟩ := hu
  exact ⟨huV, hsub _ huh, w, hw, hb, hsub _ hwh⟩

/-- **The invariants of the search** from `x` (`lem::third`, steps T3, T4): the queried points
are distinct, the first query is `x`, and every hit after a missed start has blocked a
different queried miss. -/
structure SInv (B : Mat n) (V : Finset (Fin n)) (x : Fin n) (h : List (Fin n × Bool)) :
    Prop where
  /-- The queried points are distinct. -/
  nodup : (h.map Prod.fst).Nodup
  /-- The first query is `x`. -/
  head : h ≠ [] → ∃ b t, h = (x, b) :: t
  /-- T4: "each new mark stops work at a different queued vertex". -/
  hitsLe : h = [(x, true)] ∨ hits h ≤ #(blocked B V h)

theorem sinv_nil (x : Fin n) : SInv B V x [] :=
  ⟨List.nodup_nil, fun h => absurd rfl h, Or.inr (Nat.zero_le _)⟩

/-- One query keeps the invariants of the search. -/
theorem sinv_adv {x w : Fin n} {h : List (Fin n × Bool)} (hI : SInv B V x h)
    (hn : searchNext B V x h = some w) (b : Bool) : SInv B V x (h ++ [(w, b)]) := by
  by_cases hne : h = []
  · subst hne
    rw [searchNext_nil, Option.some.injEq] at hn
    subst hn
    refine ⟨by simp, fun _ => ⟨b, [], rfl⟩, ?_⟩
    cases b
    · exact Or.inr (Nat.zero_le _)
    · exact Or.inl rfl
  · obtain ⟨hwV, hwh, u, huV, huh, hub, hBuw⟩ := mem_frontier.1 (searchNext_mem hne hn)
    refine ⟨?_, fun _ => ?_, ?_⟩
    · rw [List.map_append, List.map_cons, List.map_nil]
      refine List.Nodup.append hI.nodup (List.nodup_singleton w) ?_
      intro a ha hb
      rw [List.mem_singleton] at hb
      subst hb
      exact hwh ha
    · obtain ⟨b₀, t, rfl⟩ := hI.head hne
      exact ⟨b₀, t ++ [(w, b)], rfl⟩
    · rcases hI.hitsLe with he | hle
      · rw [he, List.mem_singleton, Prod.mk.injEq] at huh
        exact absurd huh.2 (by decide)
      · refine Or.inr ?_
        have hmono : blocked B V h ⊆ blocked B V (h ++ [(w, b)]) :=
          blocked_mono fun q hq => List.mem_append_left _ hq
        rw [hits_append, hits_singleton]
        cases b
        · exact hle.trans (card_le_card hmono)
        · have hu' : u ∈ blocked B V (h ++ [(w, true)]) :=
            mem_blocked.2 ⟨huV, List.mem_append_left _ huh, w, hwV, hBuw,
              List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
          have hins : insert u (blocked B V h) ⊆ blocked B V (h ++ [(w, true)]) :=
            insert_subset hu' hmono
          have := card_le_card hins
          rw [card_insert_of_notMem hub] at this
          simp only [ite_true]
          omega

/-- `lem::third`, step T4: after a missed start, the hits are at most the misses in every
prefix of the search. -/
theorem SInv.hits_le_misses {x : Fin n} {h : List (Fin n × Bool)} (hI : SInv B V x h)
    (hne : h ≠ [(x, true)]) : hits h ≤ misses h := by
  classical
  rcases hI.hitsLe with he | hle
  · exact absurd he hne
  · refine hle.trans ?_
    have hsub : blocked B V h ⊆ ((h.filter fun q => !q.2).map Prod.fst).toFinset := by
      intro u hu
      rw [List.mem_toFinset]
      exact List.mem_map.2 ⟨(u, false), List.mem_filter.2 ⟨(mem_blocked.1 hu).2.1, rfl⟩, rfl⟩
    refine (card_le_card hsub).trans ((List.toFinset_card_le _).trans ?_)
    rw [List.length_map]
    exact le_rfl

/-- **The search queries distinct points.** -/
theorem search_fresh (B : Mat n) (V : Finset (Fin n)) (x : Fin n) :
    (search B V x).Fresh [] := by
  refine fresh_of_inv (search B V x) id (SInv B V x)
    (fun s v b hs hn => by rw [search_adv hn]; exact sinv_adv hs hn b)
    (fun s v b _ hn => search_adv hn b) (fun s v _ hn => ?_) [] (sinv_nil x) List.nodup_nil
  by_cases hne : s = []
  · subst hne
    simp
  · exact (mem_frontier.1 (searchNext_mem hne hn)).2.1

/-- The state of the search after `k` steps is its trace. -/
theorem search_run (x : Fin n) (M : Sample n) (k : ℕ) :
    (search B V x).run M k [] = (search B V x).trace M k [] := by
  have := run_hist (search B V x) M id (fun s v hn => search_adv hn (M v)) k []
  simpa using this

/-- The invariants hold for every trace of the search. -/
theorem sinv_trace (x : Fin n) (M : Sample n) (k : ℕ) :
    SInv B V x ((search B V x).trace M k []) := by
  rw [← search_run]
  exact run_induction (search B V x) M (SInv B V x)
    (fun s v hs hn => by rw [search_adv hn]; exact sinv_adv hs hn (M v)) k [] (sinv_nil x)

/-- The first query of the search is `x`. -/
theorem search_trace_succ (x : Fin n) (M : Sample n) (k : ℕ) :
    (search B V x).trace M (k + 1) [] =
      (x, M x) :: (search B V x).trace M k ((search B V x).adv [] (M x)) :=
  trace_succ_some (P := search B V x) (s := []) (v := x) (searchNext_nil (B := B) (V := V) x) M k

/-- `lem::third`, step T3: when the search has ended, it has queried every point of the
component of `x` in `B[U]` ("if `x ∈ U`, the search reaches every point of its component"). -/
theorem compAt_subset_asked (hB : IsSymmOn B V) {M : Sample n} {x : Fin n}
    {h : List (Fin n × Bool)} (hans : ∀ q ∈ h, q.2 = M q.1) (hx : (x, false) ∈ h)
    (hend : frontier B V h = ∅) :
    ∀ w ∈ compAt (offDiag B) (uncovered B V M) x, (w, false) ∈ h := by
  have key : ∀ {u w : Fin n}, (inducedOn (offDiag B) (uncovered B V M)).Walk u w →
      (u, false) ∈ h → (w, false) ∈ h := by
    intro u w p
    induction p with
    | nil => exact id
    | @cons a c d hadj _ ih =>
      intro ha
      refine ih ?_
      obtain ⟨hoff, haU, hcU⟩ := (inducedOn_adj _ _ a c).1 hadj
      obtain ⟨haV, -, hna⟩ := mem_uncovered.1 haU
      obtain ⟨hcV, hMc, -⟩ := mem_uncovered.1 hcU
      have hBac : B a c = true := by
        rcases ((offDiag_adj B a c).1 hoff).2 with h1 | h1
        · exact h1
        · rw [hB a haV c hcV]
          exact h1
      have hnb : a ∉ blocked B V h := fun hb => by
        obtain ⟨-, -, w', hw', hBw', hw'h⟩ := mem_blocked.1 hb
        have hMw' : M w' = true := (hans _ hw'h).symm
        rw [hna w' hw' hMw'] at hBw'
        exact Bool.false_ne_true hBw'
      have hch : c ∈ h.map Prod.fst := by
        by_contra hn
        have : c ∈ frontier B V h := mem_frontier.2 ⟨hcV, hn, a, haV, ha, hnb, hBac⟩
        rw [hend] at this
        exact absurd this (notMem_empty _)
      obtain ⟨⟨c', b⟩, hq, rfl⟩ := List.mem_map.1 hch
      have hb : b = M c' := hans _ hq
      rw [hMc] at hb
      rw [hb] at hq
      exact hq
  intro w hw
  obtain ⟨p⟩ := mem_compAt_iff.1 hw
  exact key p hx

/-- `lem::third`, step T3: `b_x` is at most the number of queries of the search from `x`. -/
theorem bOf_le_length (hB : IsSymmOn B V) (M : Sample n) (x : Fin n) :
    bOf B V M x ≤ ((search B V x).trace M (n + 1) []).length := by
  classical
  unfold bOf
  split_ifs with hxU
  swap
  · exact Nat.zero_le _
  set t := (search B V x).trace M (n + 1) [] with ht
  have hlen : t.length < n + 1 := by
    have := length_trace_le_card (search_fresh B V x) M (n + 1)
    rw [Fintype.card_fin] at this
    exact Nat.lt_succ_of_le this
  have hnone : searchNext B V x t = none := by
    have := next_run_of_length_lt (search B V x) M (n + 1) [] hlen
    rwa [search_run] at this
  have hhead : t = (x, M x) :: (search B V x).trace M n ((search B V x).adv [] (M x)) :=
    search_trace_succ x M n
  have htne : t ≠ [] := by
    rw [hhead]
    exact List.cons_ne_nil _ _
  have hMx : M x = false := (mem_uncovered.1 hxU).2.1
  have hx : (x, false) ∈ t := by
    rw [hhead, hMx]
    exact List.mem_cons_self
  have hans : ∀ q ∈ t, q.2 = M q.1 := trace_snd (search B V x) M (n + 1) []
  have hsub := compAt_subset_asked hB hans hx ((searchNext_eq_none htne).1 hnone)
  have hsub' : compAt (offDiag B) (uncovered B V M) x ⊆ (t.map Prod.fst).toFinset := by
    intro w hw
    rw [List.mem_toFinset]
    exact List.mem_map.2 ⟨(w, false), hsub w hw, rfl⟩
  refine (card_le_card hsub').trans ((List.toFinset_card_le _).trans ?_)
  rw [List.length_map]

/-! ### The tail and the maximum (T5, T6) -/

/-- **`lem::third`, step T5**: `Pr(b_x ≥ r) ≤ (2 √ρ)^r = (1/5)^r` for `r ≥ 1`. -/
theorem prob_bOf_ge (hB : IsSymmOn B V) (x : Fin n) {r : ℕ} (hr : 1 ≤ r) :
    sampleProb {M : Sample n | r ≤ bOf B V M x} ≤ (1 / 5 : ℝ) ^ r := by
  have hsub : {M : Sample n | r ≤ bOf B V M x} ⊆
      {M | ((search B V x).trace M r []).length = r ∧
        (r + 1) / 2 ≤ misses ((search B V x).trace M r [])} := by
    intro M hM
    have hM' : r ≤ bOf B V M x := hM
    have hlen := bOf_le_length hB M x
    have hn : ((search B V x).trace M (n + 1) []).length ≤ n := by
      have := length_trace_le_card (search_fresh B V x) M (n + 1)
      rwa [Fintype.card_fin] at this
    have hrn : r ≤ n + 1 := by omega
    have hlr : ((search B V x).trace M r []).length = r :=
      (length_trace_eq_iff (search B V x) M [] hrn).2 (hM'.trans hlen)
    refine ⟨hlr, ?_⟩
    have hxU : x ∈ uncovered B V M := by
      by_contra hx
      have h0 : bOf B V M x = 0 := by
        unfold bOf
        rw [ite_eq_right hx]
      omega
    have hMx : M x = false := (mem_uncovered.1 hxU).2.1
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hne : (search B V x).trace M (r' + 1) [] ≠ [(x, true)] := by
      rw [search_trace_succ, hMx]
      intro he
      rw [List.cons.injEq, Prod.mk.injEq] at he
      exact absurd he.1.2 (by decide)
    have h1 := (sinv_trace (B := B) (V := V) x M (r' + 1)).hits_le_misses hne
    have h2 := misses_add_hits ((search B V x).trace M (r' + 1) [])
    omega
  refine (sampleProb_mono hsub).trans ((sample_misses_le (search B V x) [] (search_fresh B V x)
    r ((r + 1) / 2)).trans ?_)
  have h1 : (1 / 100 : ℝ) ^ ((r + 1) / 2) ≤ (1 / 10 : ℝ) ^ r := by
    have e : (1 / 100 : ℝ) = (1 / 10) ^ 2 := by norm_num
    rw [e, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc (2 : ℝ) ^ r * (1 / 100) ^ ((r + 1) / 2) ≤ 2 ^ r * (1 / 10) ^ r :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 / 5) ^ r := by rw [← mul_pow]; norm_num

/-- **`lem::third`, step T6 (the maximum)**: `Pr(max_x b_x > t) ≤ n (1/5)^(t+1)`. -/
theorem prob_bOf_gt (hB : IsSymmOn B V) (t : ℕ) :
    sampleProb {M : Sample n | ∃ x, t < bOf B V M x} ≤ n * (1 / 5 : ℝ) ^ (t + 1) := by
  have hsub : {M : Sample n | ∃ x, t < bOf B V M x} ⊆
      ⋃ x ∈ (univ : Finset (Fin n)), {M | t + 1 ≤ bOf B V M x} := by
    intro M hM
    obtain ⟨x, hx⟩ := hM
    simp only [Set.mem_iUnion]
    exact ⟨x, mem_univ x, hx⟩
  refine (sampleProb_mono hsub).trans ((sampleProb_biUnion_le _ _).trans ?_)
  refine (sum_le_sum fun x _ => prob_bOf_ge hB x (Nat.succ_le_succ (Nat.zero_le t))).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Isolation

end GraphLinear
