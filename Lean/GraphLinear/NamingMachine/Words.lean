import GraphLinear.NamingMachine.SendLists

/-!
# The send of a batch on lists: first occurrences, incidences and the sort

Properties of the lists of a send that hold for every row function and every test: the first
occurrences of a list (`firstOcc`) list its entries once each (`mem_firstOcc`,
`nodup_firstOcc`, `length_firstOcc_le`); the incidences of one receiver list the cell indices
with multiplicities (`filter_incidL`); the stable sort of the incidences by the local index of
the receiver lists the concatenated family (`famL_flatten`) and its blocks have the offsets of
the family (`off_keyed`).
-/

namespace GraphLinear.NamingMachine

open Finset Structured Routines

namespace Words

/-! ### First occurrences -/

theorem firstOcc_nil : firstOcc [] = [] := by
  rw [firstOcc]

theorem firstOcc_cons (y : ℕ) (l : List ℕ) :
    firstOcc (y :: l) = y :: firstOcc (l.filter (· ≠ y)) := by
  rw [firstOcc]

/-- The first occurrences have the entries of the list. -/
theorem mem_firstOcc : ∀ (l : List ℕ) (a : ℕ), a ∈ firstOcc l ↔ a ∈ l
  | [], a => by simp [firstOcc_nil]
  | y :: l, a => by
    rw [firstOcc_cons, List.mem_cons, List.mem_cons, mem_firstOcc (l.filter (· ≠ y)) a,
      List.mem_filter]
    by_cases h : a = y <;> simp [h]
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The first occurrences list every entry once. -/
theorem nodup_firstOcc : ∀ l : List ℕ, (firstOcc l).Nodup
  | [] => by simp [firstOcc_nil]
  | y :: l => by
    rw [firstOcc_cons, List.nodup_cons, mem_firstOcc, List.mem_filter]
    exact ⟨by simp, nodup_firstOcc _⟩
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The first occurrences are at most the list. -/
theorem length_firstOcc_le : ∀ l : List ℕ, (firstOcc l).length ≤ l.length
  | [] => by simp [firstOcc_nil]
  | y :: l => by
    rw [firstOcc_cons, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ ((length_firstOcc_le _).trans (List.length_filter_le _ _))
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-! ### Lists indexed by their positions -/

theorem map_getD_range {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem?_eq_getElem h2]

theorem flatMap_range_getD {α β : Type*} (l : List α) (d : α) (h : α → List β) :
    (List.range l.length).flatMap (fun i => h (l.getD i d)) = l.flatMap h := by
  have e := congrArg (List.map h) (map_getD_range l d)
  rw [List.map_map] at e
  rw [List.flatMap_def, List.flatMap_def, ← e]
  rfl

theorem map_filter_range_getD {α β : Type*} (l : List α) (d : α) (p : α → Bool) (g : α → β) :
    ((List.range l.length).filter fun k => p (l.getD k d)).map (fun k => g (l.getD k d)) =
      (l.filter p).map g := by
  conv_rhs => rw [← map_getD_range l d]
  rw [List.filter_map, List.map_map]
  rfl

/-! ### The incidences -/

variable (R : ℕ → List ℕ) (inU : ℕ → Bool) (Sl : List (List ℕ))

/-- The receivers of the incidences are the entries of the rows of the senders that pass the
test. -/
theorem map_fst_incidL :
    (incidL R inU Sl).map Prod.fst = Sl.flatten.flatMap fun x => (R x).filter inU := by
  have e : ∀ L : List (List ℕ), L.flatten.flatMap (fun x => (R x).filter inU) =
      L.flatMap fun c => c.flatMap fun x => (R x).filter inU := by
    intro L
    induction L with
    | nil => rfl
    | cons c L ih => rw [List.flatten_cons, List.flatMap_append, ih, List.flatMap_cons]
  rw [incidL, List.map_flatMap, e,
    ← flatMap_range_getD Sl [] (fun c => c.flatMap fun x => (R x).filter inU)]
  congr 1
  funext i
  rw [List.map_flatMap]
  congr 1
  funext x
  rw [List.map_map]
  exact List.map_id _

theorem mem_incidL {p : ℕ × ℕ} (hp : p ∈ incidL R inU Sl) : inU p.1 = true ∧ p.2 < Sl.length := by
  simp only [incidL, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hp
  obtain ⟨i, hi, x, -, y, ⟨-, hy⟩, rfl⟩ := hp
  exact ⟨hy, hi⟩

theorem mem_recvL_iff {y : ℕ} : y ∈ recvL R inU Sl ↔ y ∈ (incidL R inU Sl).map Prod.fst := by
  rw [recvL, mem_firstOcc]

theorem nodup_recvL : (recvL R inU Sl).Nodup := nodup_firstOcc _

theorem length_recvL_le : (recvL R inU Sl).length ≤ (incidL R inU Sl).length :=
  (length_firstOcc_le _).trans_eq (List.length_map _)

private theorem map_snd_filter_pair (M : List ℕ) (i y : ℕ) :
    ((M.map fun z => (z, i)).filter fun p => p.1 = y).map Prod.snd =
      List.replicate (M.count y) i := by
  rw [List.filter_map, List.map_map]
  rw [show (Prod.snd ∘ fun z => (z, i)) = fun _ : ℕ => i from rfl, List.map_const',
    List.count_eq_length_filter]
  congr 2

/-- The incidences of one receiver list every cell index once for each incidence into the
cell. -/
theorem filter_incidL (y : ℕ) :
    ((incidL R inU Sl).filter fun p => p.1 = y).map Prod.snd =
      (List.range Sl.length).flatMap fun i =>
        List.replicate (((Sl.getD i []).flatMap fun x => (R x).filter inU).count y) i := by
  rw [incidL, List.filter_flatMap, List.map_flatMap]
  congr 1
  funext i
  rw [← map_snd_filter_pair]
  congr 2
  rw [List.map_flatMap]

/-! ### The receivers and their local indices -/

theorem mem_recvL_of_mem {p : ℕ × ℕ} (hp : p ∈ incidL R inU Sl) : p.1 ∈ recvL R inU Sl :=
  (mem_recvL_iff R inU Sl).2 (List.mem_map_of_mem hp)

theorem idxOf_eq_iff {p : ℕ × ℕ} (hp : p ∈ incidL R inU Sl) {c : ℕ}
    (hc : c < (recvL R inU Sl).length) :
    (recvL R inU Sl).idxOf p.1 = c ↔ p.1 = (recvL R inU Sl)[c] := by
  constructor
  · rintro rfl
    exact (List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_recvL_of_mem R inU Sl hp))).symm
  · intro h
    rw [h]
    exact (nodup_recvL R inU Sl).idxOf_getElem c hc

theorem pairLocs_lt {k : ℕ} (hk : k < (incidL R inU Sl).length) :
    (pairLocs R inU Sl).getD k 0 < (recvL R inU Sl).length := by
  rw [pairLocs, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  exact List.idxOf_lt_length_of_mem (mem_recvL_of_mem R inU Sl (List.getElem_mem hk))

/-- The incidences with local index `c`, in order, are those of the receiver `c`. -/
theorem block_eq {c : ℕ} (hc : c < (recvL R inU Sl).length) :
    ((List.range (incidL R inU Sl).length).filter fun k => (pairLocs R inU Sl).getD k 0 = c).map
        (fun k => ((incidL R inU Sl).map Prod.snd).getD k 0) =
      ((incidL R inU Sl).filter fun p => p.1 = (recvL R inU Sl)[c]).map Prod.snd := by
  set I := incidL R inU Sl
  have h1 : ((List.range I.length).filter fun k => (pairLocs R inU Sl).getD k 0 = c) =
      (List.range I.length).filter fun k =>
        (fun p : ℕ × ℕ => decide ((recvL R inU Sl).idxOf p.1 = c)) (I.getD k (0, 0)) := by
    refine List.filter_congr fun k hk => ?_
    rw [List.mem_range] at hk
    rw [pairLocs, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
      List.getD_eq_getElem _ _ hk]
  rw [h1, List.map_congr_left (g := fun k => (I.getD k (0, 0)).2) fun k hk => by
    have hk' := List.mem_range.1 (List.mem_of_mem_filter hk)
    rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map,
      List.getD_eq_getElem _ _ hk']]
  refine (map_filter_range_getD I (0, 0)
    (fun p : ℕ × ℕ => decide ((recvL R inU Sl).idxOf p.1 = c)) Prod.snd).trans ?_
  congr 1
  refine List.filter_congr fun p hp => ?_
  simp only [decide_eq_decide]
  exact idxOf_eq_iff R inU Sl hp hc

theorem getD_famL {c : ℕ} (hc : c < (recvL R inU Sl).length) :
    (famL R inU Sl).getD c [] =
      ((incidL R inU Sl).filter fun p => p.1 = (recvL R inU Sl)[c]).map Prod.snd := by
  rw [famL, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]

/-- **The sort of the incidences.** The stable sort by the local index lists the cell indices
of the family in order. -/
theorem famL_flatten :
    (sortIdx (fun k => (pairLocs R inU Sl).getD k 0) (recvL R inU Sl).length
        (incidL R inU Sl).length).map (fun k => ((incidL R inU Sl).map Prod.snd).getD k 0) =
      (famL R inU Sl).flatten := by
  rw [sortIdx, csort, List.map_flatMap, famL, ← List.flatMap_def,
    ← flatMap_range_getD (recvL R inU Sl) 0, List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [List.mem_range] at hc
  rw [block_eq R inU Sl hc, List.getD_eq_getElem _ _ hc]

/-- **The offsets of the sort.** The block ends of the stable sort are the offsets of the
family. -/
theorem off_keyed (j : ℕ) :
    Incidence.off (keyed (fun k => (pairLocs R inU Sl).getD k 0)
        (List.range (incidL R inU Sl).length)) j = offs (famL R inU Sl) j := by
  induction j with
  | zero => simp [offs]
  | succ j ih =>
    rw [Incidence.off_succ, ih, Incidence.deg, row_keyed]
    by_cases hj : j < (recvL R inU Sl).length
    · have hj' : j < (famL R inU Sl).length := by simpa [famL] using hj
      rw [offs_succ hj', len, getD_famL R inU Sl hj, ← block_eq R inU Sl hj, List.length_map]
    · have h0 : ((List.range (incidL R inU Sl).length).filter
          fun k => (pairLocs R inU Sl).getD k 0 = j) = [] := by
        refine List.filter_eq_nil_iff.2 fun k hk => ?_
        have := pairLocs_lt R inU Sl (List.mem_range.1 hk)
        simp only [decide_eq_true_eq]
        omega
      have hl : (famL R inU Sl).length ≤ j := by simp [famL]; omega
      rw [h0, List.length_nil, Nat.add_zero, offs, offs,
        List.take_of_length_le (by simpa using hl),
        List.take_of_length_le (by simp only [List.length_map]; omega)]

end Words

/-! ### The incidences of a graph -/

namespace Words

open GraphLinear.Refine Input

variable {n : ℕ}

/-- The row of a vertex has the degree as its length. -/
theorem length_rowsOf {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (x : Fin n) : (rowsOf es x).length = deg X x := by
  have h := Incidence.isNeighbourRows_rowsOf hes x
  rw [rowsOf, ← Incidence.map_val_rowsOf es x, List.length_map,
    ← List.toFinset_card_of_nodup h.1,
    show (Incidence.rowsOf es x).toFinset = nbrs X x from Finset.ext fun u => by simp [h.2]]
  rfl

/-- **The bound of the send.** The receivers are at most the incidences, which are at most the
degree sum of the batch. -/
theorem length_incidL_le {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (Sl : CellsL n) (inU : ℕ → Bool) :
    (recvL (rowsOf es) inU (Sl.map (·.map Fin.val))).length ≤
        (incidL (rowsOf es) inU (Sl.map (·.map Fin.val))).length ∧
      (incidL (rowsOf es) inU (Sl.map (·.map Fin.val))).length ≤
        (Sl.flatten.map fun x => deg X x).sum := by
  refine ⟨length_recvL_le _ _ _, ?_⟩
  have e := congrArg List.length (map_fst_incidL (rowsOf es) inU (Sl.map (·.map Fin.val)))
  rw [List.length_map] at e
  rw [e, List.length_flatMap, ← List.map_flatten, List.map_map]
  refine List.sum_le_sum fun x _ => ?_
  exact (List.length_filter_le _ _).trans_eq (length_rowsOf hes x)

end Words

end GraphLinear.NamingMachine
