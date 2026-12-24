import GraphLinear.Trials.Probe

/-!
# Runs of a probe

Generic facts about the runs of a `Probe` that use no probability: the unfolding of `trace` and
`run`, the trace of `r ≤ k` steps is the prefix of length `r` of the trace of `k` steps, a short
trace means that the search has ended, invariants along a run, the history recorded by the
states, freshness from an invariant, and the counts of hits and misses.
-/

namespace GraphLinear

namespace ProbeRun

open Probe

variable {ι σ : Type*}

theorem trace_succ_none {P : Probe ι σ} {s : σ} (h : P.next s = none) (x : ι → Bool) (k : ℕ) :
    P.trace x (k + 1) s = [] := by
  simp [trace, h]

theorem trace_succ_some {P : Probe ι σ} {s : σ} {v : ι} (h : P.next s = some v) (x : ι → Bool)
    (k : ℕ) : P.trace x (k + 1) s = (v, x v) :: P.trace x k (P.adv s (x v)) := by
  simp [trace, h]

theorem run_succ_none {P : Probe ι σ} {s : σ} (h : P.next s = none) (x : ι → Bool) (k : ℕ) :
    P.run x (k + 1) s = s := by
  simp [run, h]

theorem run_succ_some {P : Probe ι σ} {s : σ} {v : ι} (h : P.next s = some v) (x : ι → Bool)
    (k : ℕ) : P.run x (k + 1) s = P.run x k (P.adv s (x v)) := by
  simp [run, h]

/-- The trace of `r ≤ k` queries is the prefix of length `r` of the trace of `k` queries. -/
theorem trace_take (P : Probe ι σ) (x : ι → Bool) :
    ∀ (k r : ℕ) (s : σ), r ≤ k → P.trace x r s = (P.trace x k s).take r := by
  intro k
  induction k with
  | zero =>
    intro r s hr
    obtain rfl : r = 0 := Nat.le_zero.1 hr
    rfl
  | succ k ih =>
    intro r s hr
    cases r with
    | zero => simp [trace]
    | succ r =>
      cases hn : P.next s with
      | none => simp [trace_succ_none hn]
      | some v =>
        rw [trace_succ_some hn, trace_succ_some hn, List.take_succ_cons,
          ih r _ (Nat.le_of_succ_le_succ hr)]

/-- The number of queries among the first `r` steps, from the number among the first `k ≥ r`. -/
theorem length_trace_of_le (P : Probe ι σ) (x : ι → Bool) {k r : ℕ} (s : σ) (hr : r ≤ k) :
    (P.trace x r s).length = min r (P.trace x k s).length := by
  rw [trace_take P x k r s hr, List.length_take]

/-- At least `r` queries are made iff the trace of `r` steps has length `r`. -/
theorem length_trace_eq_iff (P : Probe ι σ) (x : ι → Bool) {k r : ℕ} (s : σ) (hr : r ≤ k) :
    (P.trace x r s).length = r ↔ r ≤ (P.trace x k s).length := by
  rw [length_trace_of_le P x s hr]
  omega

/-- A short trace: the search has ended. -/
theorem next_run_of_length_lt (P : Probe ι σ) (x : ι → Bool) :
    ∀ (k : ℕ) (s : σ), (P.trace x k s).length < k → P.next (P.run x k s) = none := by
  intro k
  induction k with
  | zero => intro s h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro s h
    cases hn : P.next s with
    | none => rw [run_succ_none hn]; exact hn
    | some v =>
      rw [run_succ_some hn]
      rw [trace_succ_some hn, List.length_cons] at h
      exact ih _ (Nat.lt_of_succ_lt_succ h)

/-- **Invariants along a run**, with the history: if `R s l` says that the state `s` is
reached with the history `l`, and one query with the answer of `x` keeps `R`, then `R` holds
for the run. -/
theorem run_trace_induction (P : Probe ι σ) (x : ι → Bool) (R : σ → List (ι × Bool) → Prop)
    (hstep : ∀ s l v, R s l → P.next s = some v → R (P.adv s (x v)) (l ++ [(v, x v)])) :
    ∀ (k : ℕ) (s : σ) (l : List (ι × Bool)), R s l → R (P.run x k s) (l ++ P.trace x k s) := by
  intro k
  induction k with
  | zero => intro s l h; simpa [run, trace] using h
  | succ k ih =>
    intro s l h
    cases hn : P.next s with
    | none => simpa [run_succ_none hn, trace_succ_none hn] using h
    | some v =>
      rw [run_succ_some hn, trace_succ_some hn]
      have := ih _ _ (hstep s l v h hn)
      simpa [List.append_assoc] using this

/-- **Invariants along a run.** -/
theorem run_induction (P : Probe ι σ) (x : ι → Bool) (Inv : σ → Prop)
    (hstep : ∀ s v, Inv s → P.next s = some v → Inv (P.adv s (x v))) (k : ℕ) (s : σ)
    (h : Inv s) : Inv (P.run x k s) :=
  run_trace_induction P x (fun s _ => Inv s) (fun s _ v hs hn => hstep s v hs hn) k s [] h

/-- If every state records its history (`hist`), the history after a run is the old history
followed by the trace. -/
theorem run_hist (P : Probe ι σ) (x : ι → Bool) (hist : σ → List (ι × Bool))
    (hadv : ∀ s v, P.next s = some v → hist (P.adv s (x v)) = hist s ++ [(v, x v)]) (k : ℕ)
    (s : σ) : hist (P.run x k s) = hist s ++ P.trace x k s :=
  run_trace_induction P x (fun s l => hist s = l)
    (fun s l v hs hn => by rw [hadv s v hn, hs]) k s (hist s) rfl

/-- **Freshness from an invariant**: if the states record their history, an invariant is kept by
every answer and the next query is never in the history, then the search is fresh. -/
theorem fresh_of_inv (P : Probe ι σ) (hist : σ → List (ι × Bool)) (Inv : σ → Prop)
    (hstep : ∀ s v b, Inv s → P.next s = some v → Inv (P.adv s b))
    (hadv : ∀ s v b, Inv s → P.next s = some v → hist (P.adv s b) = hist s ++ [(v, b)])
    (hnew : ∀ s v, Inv s → P.next s = some v → v ∉ (hist s).map Prod.fst) (s₀ : σ)
    (h0 : Inv s₀) (hnd : ((hist s₀).map Prod.fst).Nodup) : P.Fresh s₀ := by
  intro x k
  have key := run_trace_induction P x
    (fun s l => Inv s ∧ ∃ l₀, hist s = l₀ ++ l ∧ ((hist s).map Prod.fst).Nodup)
    (fun s l v hs hn => by
      obtain ⟨hI, l₀, hl, hnd⟩ := hs
      refine ⟨hstep s v (x v) hI hn, l₀, ?_, ?_⟩
      · rw [hadv s v (x v) hI hn, hl, List.append_assoc]
      · rw [hadv s v (x v) hI hn, List.map_append, List.map_cons, List.map_nil]
        exact List.Nodup.append hnd (List.nodup_singleton v) (by
          intro a ha hb
          rw [List.mem_singleton] at hb
          subst hb
          exact hnew s a hI hn ha))
    k s₀ [] ⟨h0, hist s₀, by simp, hnd⟩
  obtain ⟨-, l₀, hl, hnd'⟩ := key
  rw [hl, List.nil_append, List.map_append] at hnd'
  exact hnd'.of_append_right

/-- The number of hits (answers `true`) in a list of queries. -/
def hits (l : List (ι × Bool)) : ℕ := (l.filter fun q => q.2).length

theorem misses_add_hits (l : List (ι × Bool)) : misses l + hits l = l.length := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨v, b⟩ := q
    cases b <;> simp [misses, hits] at ih ⊢ <;> omega

theorem misses_append (l l' : List (ι × Bool)) : misses (l ++ l') = misses l + misses l' := by
  simp [misses]

theorem hits_append (l l' : List (ι × Bool)) : hits (l ++ l') = hits l + hits l' := by
  simp [hits]

@[simp] theorem misses_nil : misses ([] : List (ι × Bool)) = 0 := rfl

@[simp] theorem hits_nil : hits ([] : List (ι × Bool)) = 0 := rfl

@[simp] theorem misses_singleton (v : ι) (b : Bool) :
    misses [(v, b)] = if b then 0 else 1 := by
  cases b <;> simp [misses]

@[simp] theorem hits_singleton (v : ι) (b : Bool) : hits [(v, b)] = if b then 1 else 0 := by
  cases b <;> simp [hits]

/-- A fresh search makes at most `|ι|` queries. -/
theorem length_trace_le_card [Fintype ι] {P : Probe ι σ} {s : σ} (hP : P.Fresh s) (x : ι → Bool)
    (k : ℕ) : (P.trace x k s).length ≤ Fintype.card ι := by
  classical
  have h := (hP x k).length_le_card
  rwa [List.length_map] at h


end ProbeRun

end GraphLinear
