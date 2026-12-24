import GraphLinear.NamingMachine.SendLists

/-!
# Facts on the lists of the send

The receivers of a batch are the distinct first components of its incidences (`mem_recvL`,
`nodup_recvL`) and lie in the tested set (`lt_of_mem_recvL`, `length_recvL_le`); the local
index of an incidence is below the number of receivers (`getD_pairLocs_lt`); the entries of the
family are cell indices of the batch (`lt_of_mem_famL`). The stable sort and the rows of keyed
items depend only on the keys of the items (`sortIdx_congr`, `keyed_congr`). The classes of a
duplicate-free list by a key are disjoint (`nodup_flatten_classes`). The degree sum of a batch of
disjoint cells is the sum over its concatenation (`sum_deg_flatten`).
-/

namespace GraphLinear.NamingMachine.SendFacts

open Finset Input Structured Routines GraphLinear.Refine GraphLinear.NamingMachine
open scoped Classical

variable {n : ℕ}

/-! ### First occurrences and receivers -/

theorem mem_firstOcc (y : ℕ) : ∀ l : List ℕ, y ∈ firstOcc l ↔ y ∈ l
  | [] => by simp [firstOcc]
  | z :: l => by
    have ih := mem_firstOcc y (l.filter (· ≠ z))
    rw [firstOcc, List.mem_cons, ih, List.mem_filter, List.mem_cons]
    by_cases h : y = z
    · simp [h]
    · simp [h]
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem nodup_firstOcc : ∀ l : List ℕ, (firstOcc l).Nodup
  | [] => by simp [firstOcc]
  | z :: l => by
    have ih := nodup_firstOcc (l.filter (· ≠ z))
    rw [firstOcc, List.nodup_cons]
    refine ⟨fun h => ?_, ih⟩
    have := (mem_firstOcc z _).1 h
    simp at this
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

variable {R : ℕ → List ℕ} {inU : ℕ → Bool} {Sl : List (List ℕ)}

theorem snd_lt_of_mem_incidL {p : ℕ × ℕ} (h : p ∈ incidL R inU Sl) : p.2 < Sl.length := by
  simp only [incidL, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at h
  obtain ⟨i, hi, x, -, y, -, rfl⟩ := h
  exact hi

theorem inU_of_mem_incidL {p : ℕ × ℕ} (h : p ∈ incidL R inU Sl) : inU p.1 = true := by
  simp only [incidL, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at h
  obtain ⟨i, -, x, -, y, ⟨-, hy⟩, rfl⟩ := h
  exact hy

theorem mem_recvL {y : ℕ} : y ∈ recvL R inU Sl ↔ ∃ p ∈ incidL R inU Sl, p.1 = y := by
  rw [recvL, mem_firstOcc, List.mem_map]

theorem fst_mem_recvL {p : ℕ × ℕ} (h : p ∈ incidL R inU Sl) : p.1 ∈ recvL R inU Sl :=
  mem_recvL.2 ⟨p, h, rfl⟩

theorem nodup_recvL : (recvL R inU Sl).Nodup := nodup_firstOcc _

/-- The local index of an incidence is below the number of receivers. -/
theorem getD_pairLocs_lt {k : ℕ} (hk : k < (incidL R inU Sl).length) :
    (pairLocs R inU Sl).getD k 0 < (recvL R inU Sl).length := by
  rw [pairLocs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  exact List.idxOf_lt_length_of_mem (fst_mem_recvL (List.getElem_mem hk))

theorem length_pairLocs : (pairLocs R inU Sl).length = (incidL R inU Sl).length := by
  simp [pairLocs]

theorem inU_of_mem_recvL {y : ℕ} (h : y ∈ recvL R inU Sl) : inU y = true := by
  obtain ⟨p, hp, rfl⟩ := mem_recvL.1 h
  exact inU_of_mem_incidL hp

theorem lt_of_mem_recvL {Y : Finset (Fin n)} {y : ℕ} (h : y ∈ recvL R (inSet Y) Sl) :
    ∃ hy : y < n, (⟨y, hy⟩ : Fin n) ∈ Y := by
  have := inU_of_mem_recvL h
  simpa [inSet] using this

/-- The receivers are at most the tested set. -/
theorem length_recvL_le (Y : Finset (Fin n)) :
    (recvL R (inSet Y) Sl).length ≤ #Y := by
  set l := recvL R (inSet Y) Sl
  have hlt : ∀ y ∈ l, y < n := fun y hy => (lt_of_mem_recvL hy).1
  have hmap := map_val_finL hlt
  have hnd : (finL l : List (Fin n)).Nodup := by
    refine List.Nodup.of_map Fin.val ?_
    rw [hmap]
    exact nodup_recvL
  have hlen : (finL l : List (Fin n)).length = l.length := by
    simpa using congrArg List.length hmap
  rw [← hlen, ← List.toFinset_card_of_nodup hnd]
  refine card_le_card fun x hx => ?_
  rw [toFinset_finL hlt, vset, mem_filter] at hx
  obtain ⟨_, hY⟩ := lt_of_mem_recvL hx.2
  exact hY

/-! ### The family -/

theorem length_famL : (famL R inU Sl).length = (recvL R inU Sl).length := by
  simp [famL]

theorem lt_of_mem_famL {l : List ℕ} (hl : l ∈ famL R inU Sl) {x : ℕ} (hx : x ∈ l) :
    x < Sl.length := by
  simp only [famL, List.mem_map] at hl
  obtain ⟨y, -, rfl⟩ := hl
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hx
  exact snd_lt_of_mem_incidL hp

/-! ### Sorts that depend only on the keys of the items -/

theorem csort_congr {key key' : ℕ → ℕ} {K : ℕ} {l : List ℕ} (h : ∀ x ∈ l, key x = key' x) :
    csort key K l = csort key' K l := by
  simp only [csort]
  congr 1
  funext c
  exact List.filter_congr fun x hx => by rw [h x hx]

theorem sortIdx_congr {key key' : ℕ → ℕ} {K N : ℕ} (h : ∀ i < N, key i = key' i) :
    sortIdx key K N = sortIdx key' K N :=
  csort_congr fun x hx => h x (List.mem_range.1 hx)

theorem keyed_congr {key key' : ℕ → ℕ} {l : List ℕ} (h : ∀ x ∈ l, key x = key' x) :
    keyed key l = keyed key' l :=
  List.map_congr_left fun x hx => by rw [h x hx]

/-! ### Classes and degree sums -/

/-- The classes of a duplicate-free list by a key are duplicate-free and disjoint. -/
theorem nodup_flatten_classes {RV : List ℕ} (hRV : RV.Nodup) (f : ℕ → ℕ) (K : ℕ) :
    (((List.range K).map fun k => RV.filter fun y => f y = k).filter (· ≠ [])).flatten.Nodup := by
  rw [List.nodup_flatten]
  constructor
  · intro l hl
    simp only [List.mem_filter, List.mem_map] at hl
    obtain ⟨⟨k, -, rfl⟩, -⟩ := hl
    exact hRV.filter _
  · refine List.Pairwise.filter _ ?_
    rw [List.pairwise_map]
    refine (List.nodup_range).imp fun {k k'} hk => ?_
    intro y hy hy'
    simp only [List.mem_filter, decide_eq_true_eq] at hy hy'
    exact hk (hy.2.symm.trans hy'.2)

theorem verts_toCells (Sl : CellsL n) : Naming.verts (toCells Sl) = Sl.flatten.toFinset := by
  ext x
  rw [Naming.mem_verts, List.mem_toFinset, List.mem_flatten]
  simp [toCells]

/-- The degree sum of a batch of disjoint cells is the sum over its concatenation. -/
theorem sum_deg_flatten (X : Graph n) {Sl : CellsL n} (h : WF Sl) :
    (Sl.flatten.map fun x => deg X x).sum = ∑ x ∈ Naming.verts (toCells Sl), deg X x := by
  rw [verts_toCells, List.sum_toFinset _ h]

theorem wf_eligibleL_take {ls : CellsL n} (h : WF ls) (N r j : ℕ) :
    WF (eligibleL N r (ls.take j)) := by
  unfold WF at h ⊢
  refine h.sublist (List.Sublist.flatten ?_)
  exact (List.filter_sublist).trans (List.take_sublist _ _)

theorem length_eligibleL_take_le (ls : CellsL n) (N r j : ℕ) :
    (eligibleL N r (ls.take j)).length ≤ j := by
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_take]
  exact min_le_left _ _

end GraphLinear.NamingMachine.SendFacts
