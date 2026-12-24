import GraphLinear.Dense.Tables
import GraphLinear.Propagation.Compare
import GraphLinear.Routines.SortSpec

/-!
# One propagation step on lists: the cells, the batch and the kept vertices

A step of the propagation phase reads an enumeration `l` of the active set of the state `k`
through two functions on its indices: `vtx i`, the vertex at the index `i`, and `key i`, its
colour (`Enum`). The colours are below `|l|` (`colAt_lt_card`), so the indices are sorted
stably by colour with the alphabet `|l|` (`Routines.sortIdx`), and `cnt key s γ` counts the
indices of the colour `γ`.

* `wIdx key s`: the sorted indices of the singleton cells; their vertices are the batch of the
  step in colour order (`map_wIdx_eq_batch`);
* `kIdx key s`: the sorted indices of the other cells; their vertices form an enumeration
  `keptList` of the kept vertices, with their colours (`map_kIdx_vtx`, `map_kIdx_key`);
* `stCode` after appending a vertex, and the degree sum of the batch (`sum_deg_batch`).
-/

namespace GraphLinear.Dense.PropStep

open Finset Propagation Routines
open scoped Classical

variable {n : ℕ}

/-! ### Cells of the indices -/

/-- The number of indices below `s` with the key `γ`. -/
def cnt (key : ℕ → ℕ) (s γ : ℕ) : ℕ := #((range s).filter fun i => key i = γ)

theorem cnt_zero (key : ℕ → ℕ) (γ : ℕ) : cnt key 0 γ = 0 := by simp [cnt]

theorem cnt_succ (key : ℕ → ℕ) (s γ : ℕ) :
    cnt key (s + 1) γ = cnt key s γ + if key s = γ then 1 else 0 := by
  rw [cnt, cnt, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- Two distinct indices of the same key make a cell of at least two indices. -/
theorem two_le_cnt {key : ℕ → ℕ} {s i j : ℕ} (hi : i < s) (hj : j < s) (hij : i ≠ j)
    (h : key i = key j) : 2 ≤ cnt key s (key i) := by
  have hsub : ({i, j} : Finset ℕ) ⊆ (range s).filter fun x => key x = key i := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [*]
  have := card_le_card hsub
  rwa [card_pair hij] at this

/-- The sorted indices of the singleton cells. -/
def wIdx (key : ℕ → ℕ) (s : ℕ) : List ℕ :=
  (sortIdx key s s).filter fun i => cnt key s (key i) = 1

/-- The sorted indices of the cells of at least two indices. -/
def kIdx (key : ℕ → ℕ) (s : ℕ) : List ℕ :=
  (sortIdx key s s).filter fun i => cnt key s (key i) ≠ 1

theorem length_wIdx_add {key : ℕ → ℕ} {s : ℕ} (hk : ∀ i < s, key i < s) :
    (wIdx key s).length + (kIdx key s).length = s := by
  have h := List.length_eq_length_filter_add (l := sortIdx key s s)
    (fun i => decide (cnt key s (key i) = 1))
  rw [length_sortIdx hk] at h
  have e : (sortIdx key s s).filter (fun i => !decide (cnt key s (key i) = 1)) = kIdx key s :=
    List.filter_congr fun i _ => by simp
  rw [wIdx, ← e]
  omega

/-! ### Lists of vertices from lists of indices -/

/-- The vertices of `l` at the indices of `L`. -/
def atIdx (l : List (Fin n)) (L : List ℕ) : List (Fin n) := L.filterMap fun i => l[i]?

theorem map_atIdx {l : List (Fin n)} {L : List ℕ} (hL : ∀ i ∈ L, i < l.length)
    (g : Fin n → ℕ) (h : ℕ → ℕ) (hg : ∀ i (hi : i < l.length), h i = g l[i]) :
    (atIdx l L).map g = L.map h := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hi := hL i (by simp)
    simp only [atIdx, List.filterMap_cons, List.getElem?_eq_getElem hi, List.map_cons] at ih ⊢
    rw [ih fun j hj => hL j (by simp [hj]), hg i hi]

theorem atIdx_filter {l : List (Fin n)} {L : List ℕ} (hL : ∀ i ∈ L, i < l.length)
    (p : ℕ → Bool) (q : Fin n → Bool) (hpq : ∀ i (hi : i < l.length), p i = q l[i]) :
    atIdx l (L.filter p) = (atIdx l L).filter q := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hi := hL i (by simp)
    have ih' := ih fun j hj => hL j (by simp [hj])
    have e := hpq i hi
    cases h : p i
    · have h' : q l[i] = false := by rw [← e, h]
      simp only [atIdx] at ih' ⊢
      rw [List.filter_cons_of_neg (by simp [h]), List.filterMap_cons,
        List.getElem?_eq_getElem hi, List.filter_cons_of_neg (by simp [h']), ih']
    · have h' : q l[i] = true := by rw [← e, h]
      simp only [atIdx] at ih' ⊢
      rw [List.filter_cons_of_pos h, List.filterMap_cons, List.filterMap_cons,
        List.getElem?_eq_getElem hi, List.filter_cons_of_pos h', ih']

theorem mem_atIdx {l : List (Fin n)} {L : List ℕ} {x : Fin n} :
    x ∈ atIdx l L ↔ ∃ i ∈ L, ∃ hi : i < l.length, l[i] = x := by
  simp only [atIdx, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 h
    exact ⟨i, hi, hlt, rfl⟩
  · rintro ⟨i, hi, hlt, rfl⟩
    exact ⟨i, hi, List.getElem?_eq_getElem hlt⟩

theorem nodup_atIdx {l : List (Fin n)} {L : List ℕ} (hl : l.Nodup) (hL : L.Nodup) :
    (atIdx l L).Nodup := by
  refine hL.filterMap fun i j x hx hy => ?_
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 hy
  exact ((List.Nodup.getElem_inj_iff hl).1 e).symm

/-! ### Enumerations of the active set -/

/-- An enumeration `l` of the active set of the state `k`, read through the functions `vtx`
(the vertex at an index) and `key` (its colour). -/
structure Enum (X : Graph n) (c : Fin n → ℕ) (k : ℕ) (l : List (Fin n)) (vtx key : ℕ → ℕ) :
    Prop where
  nodup : l.Nodup
  set : l.toFinset = Sset X c k
  vtx : ∀ i (hi : i < l.length), vtx i = l[i].val
  key : ∀ i (hi : i < l.length), key i = colAt X c k l[i]

/-- The colours of the active vertices are below the number of active vertices. -/
theorem colAt_lt_card (X : Graph n) (c : Fin n → ℕ) (hc : ∀ x, c x < n) (k : ℕ) {v : Fin n}
    (hv : v ∈ Sset X c k) : colAt X c k v < #(Sset X c k) := by
  cases k with
  | zero => simpa [colAt_zero, Sset_zero] using hc v
  | succ k => exact colAt_lt X c k hv

variable {X : Graph n} {c : Fin n → ℕ} {k : ℕ} {l : List (Fin n)} {vtx key : ℕ → ℕ}

namespace Enum

theorem mem (h : Enum X c k l vtx key) {x : Fin n} : x ∈ l ↔ x ∈ Sset X c k := by
  rw [← h.set, List.mem_toFinset]

theorem card (h : Enum X c k l vtx key) : #(Sset X c k) = l.length := by
  rw [← h.set, List.toFinset_card_of_nodup h.nodup]

/-- The keys are below the number of indices. -/
theorem key_lt (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) {i : ℕ} (hi : i < l.length) :
    key i < l.length := by
  rw [h.key i hi, ← h.card]
  exact colAt_lt_card X c hc k (h.mem.1 (List.getElem_mem hi))

/-- The size of the cell of a key is the number of active vertices of that colour. -/
theorem cnt_eq (h : Enum X c k l vtx key) (γ : ℕ) :
    cnt key l.length γ = #((Sset X c k).filter fun w => colAt X c k w = γ) := by
  refine card_bij (fun i hi => l[i]'(by simp at hi; exact hi.1)) (fun i hi => ?_)
    (fun i hi j hj e => ?_) (fun x hx => ?_)
  · simp only [mem_filter, mem_range] at hi ⊢
    exact ⟨h.mem.1 (List.getElem_mem _), by rw [← h.key i hi.1]; exact hi.2⟩
  · exact (List.Nodup.getElem_inj_iff h.nodup).1 e
  · simp only [mem_filter] at hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (h.mem.2 hx.1)
    exact ⟨i, by simp only [mem_filter, mem_range]; exact ⟨hi, by rw [h.key i hi]; exact hx.2⟩,
      rfl⟩

/-- An index is in a singleton cell iff its vertex is not kept. -/
theorem single_iff (h : Enum X c k l vtx key) {i : ℕ} (hi : i < l.length) :
    cnt key l.length (key i) = 1 ↔ l[i] ∉ (stateAt X c k).kept := by
  have hmem : l[i] ∈ Sset X c k := h.mem.1 (List.getElem_mem hi)
  have hpos : 1 ≤ cnt key l.length (key i) := by
    rw [h.cnt_eq]
    exact card_pos.2 ⟨l[i], mem_filter.2 ⟨hmem, (h.key i hi).symm⟩⟩
  have hk : l[i] ∈ (stateAt X c k).kept ↔ 2 ≤ cnt key l.length (key i) := by
    rw [h.cnt_eq, h.key i hi]
    show l[i] ∈ nonsingletonsIn (Sset X c k) (colAt X c k) ↔ _
    rw [nonsingletonsIn, mem_filter]
    exact ⟨fun e => e.2, fun e => ⟨hmem, e⟩⟩
  rw [hk]
  omega

end Enum

/-! ### The batch -/

/-- A duplicate-free list of the members of `A`, strictly increasing in colour, is the list of
`A` sorted by colour. -/
theorem eq_sortByColour {col : Fin n → ℕ} {A : Finset (Fin n)} {L : List (Fin n)}
    (hmem : ∀ x, x ∈ L ↔ x ∈ A) (hs : L.Pairwise fun x y => col x < col y) :
    L = sortByColour col A := by
  set f : Fin n → ℕ ×ₗ Fin n := fun v => toLex (col v, v) with hf
  have hM : (L.map f).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact hs.imp fun h => Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  have hperm : (L.map f).Perm ((A.image f).sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (hM.imp ne_of_lt).nodup (sort_nodup _ _)).2 fun x => ?_
    simp only [List.mem_map, mem_sort, mem_image, hmem]
  have heq : L.map f = (A.image f).sort (· ≤ ·) :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
      (hM.imp le_of_lt) (pairwise_sort _ _) hperm
  rw [sortByColour, ← heq, List.map_map]
  conv_lhs => rw [← List.map_id L]
  rfl

/-- The vertices of the sorted indices of the singleton cells are the batch of the step. -/
theorem atIdx_wIdx (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) :
    atIdx l (wIdx key l.length) = (stateAt X c k).batch := by
  have hk : ∀ i < l.length, key i < l.length := fun i hi => h.key_lt hc hi
  have hO : ∀ i ∈ sortIdx key l.length l.length, i < l.length := fun i hi =>
    List.mem_range.1 ((sortIdx_perm hk).subset hi)
  have hW : ∀ i ∈ wIdx key l.length, i < l.length := fun i hi =>
    hO i (List.mem_of_mem_filter hi)
  refine eq_sortByColour (fun x => ?_) ?_
  · have e : atIdx l (wIdx key l.length) = (atIdx l (sortIdx key l.length l.length)).filter
        fun x => decide (x ∉ (stateAt X c k).kept) :=
      atIdx_filter hO _ _ fun i hi => by simp only [h.single_iff hi]
    rw [e, List.mem_filter, mem_atIdx, decide_eq_true_eq]
    show _ ↔ x ∈ Sset X c k \ (stateAt X c k).kept
    rw [mem_sdiff, ← h.mem]
    constructor
    · rintro ⟨⟨i, -, hi, rfl⟩, hx⟩
      exact ⟨List.getElem_mem hi, hx⟩
    · rintro ⟨hx, hk'⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨i, (sortIdx_perm hk).mem_iff.2 (List.mem_range.2 hi), hi, rfl⟩, hk'⟩
  · rw [atIdx, List.pairwise_filterMap]
    refine (List.Pairwise.and_mem.1 ((pairwise_sortIdx (key := key) (K := l.length)
      (N := l.length)).filter _)).imp fun {i j} ⟨hi, hj, hij⟩ x hx y hy => ?_
    have hi' := hW i hi
    have hj' := hW j hj
    simp only [List.getElem?_eq_getElem hi', Option.some.injEq] at hx
    simp only [List.getElem?_eq_getElem hj', Option.some.injEq] at hy
    subst hx hy
    show colAt X c k l[i] < colAt X c k l[j]
    rw [← h.key i hi', ← h.key j hj']
    rcases hij with hlt | ⟨heq, hlt⟩
    · exact hlt
    · have h1 : cnt key l.length (key i) = 1 := by
        simp only [List.mem_filter, decide_eq_true_eq] at hi
        exact hi.2
      have := two_le_cnt hi' hj' (ne_of_lt hlt) heq
      omega

/-- The vertices of the singleton cells, in sorted order, are the batch. -/
theorem map_wIdx_eq_batch (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) :
    (wIdx key l.length).map vtx = (stateAt X c k).batch.map Fin.val := by
  have hk : ∀ i < l.length, key i < l.length := fun i hi => h.key_lt hc hi
  rw [← atIdx_wIdx h hc, map_atIdx (L := wIdx key l.length) (fun i hi => List.mem_range.1
    ((sortIdx_perm hk).subset (List.mem_of_mem_filter hi))) Fin.val vtx h.vtx]

/-! ### The kept vertices -/

/-- The kept vertices in the order of the sorted indices. -/
def keptList (l : List (Fin n)) (key : ℕ → ℕ) : List (Fin n) := atIdx l (kIdx key l.length)

theorem nodup_keptList (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) :
    (keptList l key).Nodup :=
  nodup_atIdx h.nodup ((nodup_sortIdx fun _ hi => h.key_lt hc hi).filter _)

theorem toFinset_keptList (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) :
    (keptList l key).toFinset = (stateAt X c k).kept := by
  have hk : ∀ i < l.length, key i < l.length := fun i hi => h.key_lt hc hi
  have hO : ∀ i ∈ sortIdx key l.length l.length, i < l.length := fun i hi =>
    List.mem_range.1 ((sortIdx_perm hk).subset hi)
  ext x
  have e : keptList l key = (atIdx l (sortIdx key l.length l.length)).filter
      fun x => decide (x ∈ (stateAt X c k).kept) :=
    atIdx_filter hO _ _ fun i hi => by simp only [ne_eq, h.single_iff hi, not_not]
  rw [List.mem_toFinset, e, List.mem_filter, mem_atIdx, decide_eq_true_eq]
  constructor
  · exact fun e => e.2
  · intro hx
    have hS : x ∈ Sset X c k := (filter_subset _ _) hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (h.mem.2 hS)
    exact ⟨⟨i, (sortIdx_perm hk).mem_iff.2 (List.mem_range.2 hi), hi, rfl⟩, hx⟩

theorem lt_of_mem_kIdx (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) {i : ℕ}
    (hi : i ∈ kIdx key l.length) : i < l.length :=
  List.mem_range.1 ((sortIdx_perm fun _ hi => h.key_lt hc hi).subset (List.mem_of_mem_filter hi))

theorem lt_of_mem_wIdx (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) {i : ℕ}
    (hi : i ∈ wIdx key l.length) : i < l.length :=
  List.mem_range.1 ((sortIdx_perm fun _ hi => h.key_lt hc hi).subset (List.mem_of_mem_filter hi))

theorem map_kIdx_vtx (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) :
    (kIdx key l.length).map vtx = (keptList l key).map Fin.val :=
  (map_atIdx (fun _ hi => lt_of_mem_kIdx h hc hi) Fin.val vtx h.vtx).symm

theorem map_kIdx_key (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) :
    (kIdx key l.length).map key = (keptList l key).map (colAt X c k) :=
  (map_atIdx (fun _ hi => lt_of_mem_kIdx h hc hi) (colAt X c k) key h.key).symm

/-- The vertices of the sorted indices are distinct. -/
theorem nodup_map_sortIdx (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) :
    ((sortIdx key l.length l.length).map vtx).Nodup := by
  have hk : ∀ i < l.length, key i < l.length := fun i hi => h.key_lt hc hi
  rw [← map_atIdx (fun i hi => List.mem_range.1 ((sortIdx_perm hk).subset hi)) Fin.val vtx
    h.vtx]
  exact (nodup_atIdx h.nodup (nodup_sortIdx hk)).map Fin.val_injective

/-- The vertices of the sorted indices are the active vertices. -/
theorem mem_map_sortIdx (h : Enum X c k l vtx key) (hc : ∀ x, c x < n) {y : ℕ} :
    y ∈ (sortIdx key l.length l.length).map vtx ↔ y ∈ l.map Fin.val := by
  have hk : ∀ i < l.length, key i < l.length := fun i hi => h.key_lt hc hi
  simp only [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' := List.mem_range.1 ((sortIdx_perm hk).subset hi)
    exact ⟨l[i], List.getElem_mem hi', (h.vtx i hi').symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨i, (sortIdx_perm hk).mem_iff.2 (List.mem_range.2 hi), h.vtx i hi⟩

/-! ### Codes -/

theorem stCode_of_not_mem {L : List ℕ} {x : ℕ} (h : x ∉ L) : stCode L x = 0 := by
  simp [stCode, h]

theorem stCode_le (L : List ℕ) (x : ℕ) : stCode L x ≤ L.length := by
  unfold stCode
  split_ifs with h
  · exact List.idxOf_lt_length_of_mem h
  · exact Nat.zero_le _

/-- The code of a vertex after appending a new vertex to the list. -/
theorem stCode_append {L : List ℕ} {y : ℕ} (hy : y ∉ L) (x : ℕ) :
    stCode (L ++ [y]) x = if x = y then L.length + 1 else stCode L x := by
  unfold stCode
  by_cases hx : x = y
  · subst hx
    simp [hy, List.idxOf_append_of_notMem hy]
  · by_cases hL : x ∈ L
    · simp [hx, hL, List.idxOf_append_of_mem hL]
    · simp [hx, hL]

/-- A positive code determines the vertex. -/
theorem stCode_eq_succ {L : List ℕ} (hL : L.Nodup) {x q : ℕ} (hq : q < L.length) :
    stCode L x = q + 1 ↔ x = L[q] := by
  unfold stCode
  constructor
  · intro e
    split_ifs at e with hx
    · have hi : L.idxOf x = q := by omega
      subst hi
      exact (List.getElem_idxOf _).symm
  · rintro rfl
    simp only [List.getElem_mem hq, ↓reduceIte, hL.idxOf_getElem]

/-! ### The degree sum of the batch -/

/-- The degree of a vertex in the incidence lists of an edge list is its degree. -/
theorem deg_half_eq {es : List (Fin n × Fin n)} (hes : Input.IsEdgeList X es) (v : Fin n) :
    Structured.Incidence.deg (Structured.Incidence.half (Structured.Incidence.vals es)) v =
      Refine.deg X v := by
  have h := Structured.Incidence.isNeighbourRows_rowsOf hes v
  rw [Structured.Incidence.deg, ← Structured.Incidence.map_val_rowsOf es v, List.length_map,
    ← List.toFinset_card_of_nodup h.1, Refine.deg]
  congr 1
  ext u
  simp [h.2]

/-- The degree sum of the batch of the step `k` is the sum of the degrees of its list. -/
theorem sum_deg_batch {es : List (Fin n × Fin n)} (hes : Input.IsEdgeList X es) :
    ∑ x ∈ batchSet X c k, Refine.deg X x =
      (((stateAt X c k).batch.map Fin.val).map (Structured.Incidence.deg
        (Structured.Incidence.half (Structured.Incidence.vals es)))).sum := by
  have hb : batchSet X c k = (stateAt X c k).batch.toFinset := by
    ext x
    rw [List.mem_toFinset, State.batch, mem_sortByColour, batchSet, Sset_succ]
    rfl
  have hnd : (stateAt X c k).batch.Nodup := sortByColour_nodup _ _
  rw [hb, List.sum_toFinset _ hnd, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => (deg_half_eq hes x).symm

end GraphLinear.Dense.PropStep
