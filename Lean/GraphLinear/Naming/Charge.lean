import GraphLinear.Naming.Work

/-!
# The charge of the rounds of the naming procedure

propagation prop::names (cost), as it is paid on a machine: every round of `Batches` scans the
current cells for its prefix, and the send of the batch is paid by `sendWork`. The current cells
of a round are the word classes of the previous send (at most its counted work,
`length_send_le`) or the initial cells, so the scans of all prefixes are paid by the initial
cells and the sends (`sum_stepCost_le`, `sum_roundCost_le`); so are the cells after the last
round (`length_last_le`).
-/

namespace GraphLinear.Naming

open Finset GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- The charge of one round from the state `st` at the pair `p`: the prefix scans the cells;
the send, if the prefix gives a batch, is paid by `sendWork`. -/
noncomputable def stepCost (X : Graph n) (N : ℕ) (st : State n) (p : ℕ × ℕ) : ℕ :=
  st.Q.length + 1 + (prefixCells N p.1 p.2 st.Q).elim 0 (sendWork X)

/-- The charge of the round `k` of `Batches(X, W, P, N)` (`0` after a decline). -/
noncomputable def roundCost (X : Graph n) (N : ℕ) (W : Finset (Fin n)) (P : Cells n)
    (k : ℕ) : ℕ :=
  (runTo X N W P k).elim 0 fun st => stepCost X N st ((schedule N).getD k (0, 0))

/-- The cells after a send are paid by the send (`length_wordClasses_le`, `card_reached_le`). -/
theorem length_send_le (X : Graph n) {N : ℕ} {U : Finset (Fin n)} {S : Cells n}
    {st' : State n} (h : send X N U S = some st') : st'.Q.length ≤ sendWork X S := by
  obtain ⟨-, -, hQ⟩ := send_eq_some_iff.1 h
  rw [hQ]
  have h1 := length_wordClasses_le X S (U \ verts S)
  have h2 := card_reached_le X S (U \ verts S)
  unfold sendWork
  omega

/-- The charges along a list of pairs from a state are paid by the pairs, the cells of the
state and twice the counted work of the sends. -/
theorem sum_stepCost_le (X : Graph n) (N : ℕ) : ∀ (l : List (ℕ × ℕ)) (st : State n),
    ∑ k ∈ range l.length, ((l.take k).foldlM (round X N) st).elim 0
      (fun st' => stepCost X N st' (l.getD k (0, 0))) ≤
      l.length + st.Q.length + 2 * ((sent X N st l).map (sendWork X)).sum
  | [], st => by simp
  | p :: l, st => by
    have e : ∀ k, ((p :: l).take (k + 1)).foldlM (round X N) st =
        (round X N st p).bind fun st' => (l.take k).foldlM (round X N) st' := by
      intro k
      rw [List.take_succ_cons, List.foldlM_cons]
      rfl
    rw [List.length_cons, sum_range_succ']
    simp only [e, List.getD_cons_succ, List.take_zero, List.foldlM_nil, List.getD_cons_zero]
    have h0 : (pure st : Option (State n)).elim 0
        (fun st' => stepCost X N st' p) = stepCost X N st p := rfl
    rw [h0]
    rcases hS : prefixCells N p.1 p.2 st.Q with _ | S
    · have hr : round X N st p = none := by rw [round, hS]; rfl
      simp only [hr, Option.bind_none, Option.elim_none, sum_const_zero, zero_add]
      rw [sent_cons_none hS]
      simp [stepCost, hS]
    · rcases hs : send X N st.U S with _ | st'
      · have hr : round X N st p = none := by rw [round, hS]; exact hs
        simp only [hr, Option.bind_none, Option.elim_none, sum_const_zero, zero_add]
        rw [sent_cons_some_none hS hs]
        simp [stepCost, hS]
        omega
      · have hr : round X N st p = some st' := by rw [round, hS]; exact hs
        simp only [hr, Option.bind_some]
        have ih := sum_stepCost_le X N l st'
        have hq := length_send_le X hs
        rw [sent_cons_some_some hS hs, List.map_cons, List.sum_cons]
        have hc : stepCost X N st p = st.Q.length + 1 + sendWork X S := by simp [stepCost, hS]
        rw [hc]
        omega

/-- The charges of all rounds are paid by the counted work of `Batches`: the cells scanned by
a prefix are the word classes of the previous send or the initial cells. -/
theorem sum_roundCost_le (X : Graph n) {N : ℕ} {W : Finset (Fin n)} {P : Cells n} :
    ∑ k ∈ range (schedule N).length, roundCost X N W P k ≤
      (schedule N).length + P.length +
        2 * ((sent X N ⟨W, P⟩ (schedule N)).map (sendWork X)).sum :=
  sum_stepCost_le X N (schedule N) ⟨W, P⟩

/-- The cells after the last of the rounds along a list. -/
theorem length_foldlM_le (X : Graph n) (N : ℕ) : ∀ (l : List (ℕ × ℕ)) (st st' : State n),
    l.foldlM (round X N) st = some st' →
      st'.Q.length ≤ st.Q.length + ((sent X N st l).map (sendWork X)).sum
  | [], st, st', h => by
    simp only [List.foldlM_nil] at h
    obtain rfl := Option.some.inj h
    omega
  | p :: l, st, st', h => by
    rw [List.foldlM_cons] at h
    rcases hS : prefixCells N p.1 p.2 st.Q with _ | S
    · have hr : round X N st p = none := by rw [round, hS]; rfl
      rw [hr] at h
      exact absurd h (by simp)
    · rcases hs : send X N st.U S with _ | st₁
      · have hr : round X N st p = none := by rw [round, hS]; exact hs
        rw [hr] at h
        exact absurd h (by simp)
      · have hr : round X N st p = some st₁ := by rw [round, hS]; exact hs
        rw [hr] at h
        have ih := length_foldlM_le X N l st₁ st' h
        have hq := length_send_le X hs
        rw [sent_cons_some_some hS hs, List.map_cons, List.sum_cons]
        omega

/-- The cells after the last round are paid by the initial cells and the sends. -/
theorem length_last_le (X : Graph n) {N : ℕ} {W : Finset (Fin n)} {P : Cells n}
    {st : State n} (h : runTo X N W P (schedule N).length = some st) :
    st.Q.length ≤ P.length + ((sent X N ⟨W, P⟩ (schedule N)).map (sendWork X)).sum := by
  have h' : (schedule N).foldlM (round X N) ⟨W, P⟩ = some st := by
    rw [← h, runTo, List.take_length]
  exact length_foldlM_le X N _ _ _ h'

end GraphLinear.Naming
