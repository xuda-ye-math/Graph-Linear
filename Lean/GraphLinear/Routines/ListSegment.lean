import GraphLinear.Routines.ListSetup

/-!
# The entries of one position in the sorted order

The ranking of a family of lists sorts all entries `e` of the concatenation by the pair
(position `posOf e`, value `valOf e`) once, by two stable counting sorts (`sorted ls M`). In that
order the entries of the position `p` form one block, starting at `start ls M p`, the number of
entries at positions below `p`, of length `(act ls p).length`, the number of lists longer than
`p` (`block_eq`, `start_succ`). The lists of the entries of the block, in order, are the lists
longer than `p` sorted stably by their entry `p` (`map_lstOf_block`). The block of `p` is
nonempty iff it starts before the end (`start_lt_iff`).

The general facts on stable sorts used here: a stable sort commutes with filters and maps
(`filter_csort_eq`, `map_csort_eq`), and the block of a key in a stable sort is the list of the
items of that key (`csort_block`).
-/

namespace GraphLinear.Routines

open Structured.Incidence

/-! ### Stable sorts -/

theorem filter_csort_eq (key : ℕ → ℕ) (K : ℕ) (l : List ℕ) (q : ℕ → Bool) :
    (csort key K l).filter q = csort key K (l.filter q) := by
  simp only [csort, List.filter_flatMap, List.filter_filter]
  congr 1
  funext c
  exact List.filter_congr fun x _ => Bool.and_comm _ _

theorem map_csort_eq {key key' : ℕ → ℕ} {K : ℕ} {l : List ℕ} {f : ℕ → ℕ}
    (h : ∀ x ∈ l, key x = key' (f x)) : (csort key K l).map f = csort key' K (l.map f) := by
  simp only [csort, List.map_flatMap, List.filter_map]
  refine List.flatMap_congr fun c _ => ?_
  congr 1
  exact List.filter_congr fun x hx => by simp [h x hx]

theorem length_flatMap_row (H : List (ℕ × ℕ)) (c : ℕ) :
    ((List.range c).flatMap (row H)).length = off H c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, off_succ]
    simp [deg]

/-- The block of the key `c` in a stable sort lists the items of key `c`. -/
theorem csort_block {key : ℕ → ℕ} {K c : ℕ} (l : List ℕ) (hc : c < K) :
    ((csort key K l).drop (off (keyed key l) c)).take (deg (keyed key l) c) =
      l.filter fun x => key x = c := by
  obtain ⟨m, rfl⟩ : ∃ m, K = c + 1 + m := ⟨K - c - 1, by omega⟩
  rw [csort_eq_rows, List.range_add, List.flatMap_append, List.range_succ, List.flatMap_append,
    List.flatMap_singleton, List.append_assoc, List.drop_left' (length_flatMap_row _ c)]
  rw [show deg (keyed key l) c = (row (keyed key l) c).length from rfl,
    List.take_left' rfl, row_keyed]

/-- The number of items of key below `c`. -/
theorem off_keyed (key : ℕ → ℕ) (l : List ℕ) (c : ℕ) :
    off (keyed key l) c = (l.filter fun x => key x < c).length := by
  rw [← (csort_perm_filter key c l).length_eq, csort_eq_rows, length_flatMap_row]

/-! ### The blocks of the positions -/

variable (ls : List (List ℕ)) (M : ℕ)

/-- The value of the entry `e` of the concatenation. -/
def valOf (e : ℕ) : ℕ := ls.flatten.getD e 0

/-- The entries sorted by value, stably. -/
def byVal : List ℕ := sortIdx (valOf ls) M ls.flatten.length

/-- The entries sorted by (position, value), stably. -/
def sorted : List ℕ := csort (posOf ls) ls.flatten.length (byVal ls M)

/-- The start of the block of the position `p` in `sorted`. -/
def start (p : ℕ) : ℕ := off (keyed (posOf ls) (byVal ls M)) p

variable {ls M}

theorem posOf_lt_length {e : ℕ} (he : e < ls.flatten.length) : posOf ls e < ls.flatten.length := by
  rw [← length_ents] at he
  have h₁ := posOf_lt he
  have h₂ := lstOf_lt he
  have h₃ : len ls (lstOf ls e) ≤ ls.flatten.length := by
    rw [← offs_length, offs_eq_sum le_rfl]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range.2 h₂)
  omega

theorem byVal_perm (hM : ∀ e < ls.flatten.length, valOf ls e < M) :
    (byVal ls M).Perm (List.range ls.flatten.length) :=
  sortIdx_perm hM

theorem deg_eq (hM : ∀ e < ls.flatten.length, valOf ls e < M) (p : ℕ) :
    deg (keyed (posOf ls) (byVal ls M)) p = (act ls p).length := by
  rw [deg, row_keyed, ((byVal_perm hM).filter _).length_eq, ← length_filter_posOf, length_ents]

theorem start_succ (hM : ∀ e < ls.flatten.length, valOf ls e < M) (p : ℕ) :
    start ls M (p + 1) = start ls M p + (act ls p).length := by
  rw [start, off_succ, deg_eq hM, ← start]

theorem start_eq (hM : ∀ e < ls.flatten.length, valOf ls e < M) (p : ℕ) :
    start ls M p = ((List.range ls.flatten.length).filter fun e => posOf ls e < p).length := by
  rw [start, off_keyed, ((byVal_perm hM).filter _).length_eq]

theorem start_le (hM : ∀ e < ls.flatten.length, valOf ls e < M) (p : ℕ) :
    start ls M p ≤ ls.flatten.length := by
  rw [start_eq hM]
  exact (List.length_filter_le _ _).trans (by simp)

/-- The block of `p` is nonempty iff some list is longer than `p`. -/
theorem start_lt_iff (hM : ∀ e < ls.flatten.length, valOf ls e < M) (p : ℕ) :
    start ls M p < ls.flatten.length ↔ act ls p ≠ [] := by
  have key := List.length_filter_lt_length_iff_exists (l := List.range ls.flatten.length)
    (p := fun e => decide (posOf ls e < p))
  rw [List.length_range] at key
  rw [start_eq hM, key]
  constructor
  · rintro ⟨e, he, hp⟩
    rw [List.mem_range] at he
    have he' : e < (ents ls).length := by rwa [length_ents]
    refine List.ne_nil_of_mem (a := lstOf ls e) (mem_act.2 ⟨lstOf_lt he', ?_⟩)
    have := posOf_lt he'
    simp only [decide_eq_true_eq] at hp
    omega
  · intro h
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ h
    rw [mem_act] at hi
    have hlt : offs ls i + p < ls.flatten.length := by
      have := offs_le (ls := ls) (i := i + 1) (by omega)
      rw [offs_succ hi.1] at this
      omega
    exact ⟨offs ls i + p, List.mem_range.2 hlt, by simp [posOf_offs hi.1 hi.2]⟩

/-- When the blocks end, every list is at most `p` long. -/
theorem len_le_of_start (hM : ∀ e < ls.flatten.length, valOf ls e < M) {p : ℕ}
    (h : ls.flatten.length ≤ start ls M p) {i : ℕ} (hi : i < ls.length) : len ls i ≤ p := by
  by_contra hc
  have := (start_lt_iff hM p).2 (List.ne_nil_of_mem (mem_act.2 ⟨hi, by omega⟩))
  omega

/-- **The block of a position.** The lists of the entries of the block of `p` in `sorted`, in
order, are the lists longer than `p` sorted stably by their entry `p`. -/
theorem map_lstOf_block (hM : ∀ e < ls.flatten.length, valOf ls e < M) {p : ℕ}
    (hp : p < ls.flatten.length) :
    (((sorted ls M).drop (start ls M p)).take (act ls p).length).map (lstOf ls) =
      csort (fun i => (ls.getD i []).getD p 0) M (act ls p) := by
  rw [sorted, start, ← deg_eq hM, csort_block _ hp, byVal, sortIdx, filter_csort_eq,
    map_csort_eq, ← length_ents, map_lstOf_filter_posOf]
  intro e he
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at he
  rw [valOf, getD_flatten (by rw [length_ents]; exact he.1), he.2]

theorem sorted_perm (hM : ∀ e < ls.flatten.length, valOf ls e < M) :
    (sorted ls M).Perm (List.range ls.flatten.length) :=
  (csort_perm fun _ hx => posOf_lt_length (List.mem_range.1 ((byVal_perm hM).mem_iff.1 hx))).trans
    (byVal_perm hM)

end GraphLinear.Routines
