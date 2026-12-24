import GraphLinear.Routines.RankSpec
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.GetD

/-!
# Families of lists: entries, positions and prefix ranks

A family of lists `ls` (the lists `ls.getD i []`, `i < N`) is stored on the word RAM as the
concatenation `ls.flatten` of its lists (`L` entries) and the offsets `offs ls i`, the total
length of the first `i` lists. The entry at index `e` of the concatenation is the entry
`posOf ls e` of the list `lstOf ls e`: `ents ls` lists the pairs (list, position) in the order
of the concatenation (`getElem?_ents`, `flatten_eq_map_ents`).

The shortlex ranks of the lists (`lsRank`, the ranks of `Lists.listRank`, `lsRank_eq_listRank`)
are computed position by position (records lem::lists): `rk ls q i` is the rank of the prefix of
length `q` of the list `i` among the prefixes of length `q` of the lists of length at least
`q`. The rank at the next position is the rank of the pair (rank of the prefix, next entry)
among the lists that are long enough (`rk_succ`), and the shortlex rank is the rank of the pair
(length, rank of the whole list) (`lsRank_eq_rankBy`).
-/

namespace GraphLinear.Routines

open Finset

variable (ls : List (List ℕ))

/-- The length of the list `i` of the family. -/
def len (i : ℕ) : ℕ := (ls.getD i []).length

/-- The offset of the list `i` in the concatenation. -/
def offs (i : ℕ) : ℕ := ((ls.map List.length).take i).sum

/-- The pairs (list, position) of the entries, in the order of the concatenation. -/
def ents : List (ℕ × ℕ) :=
  ((List.range ls.length).map fun i => (List.range (len ls i)).map fun k => (i, k)).flatten

/-- The list of the entry `e` of the concatenation. -/
def lstOf (e : ℕ) : ℕ := ((ents ls).getD e (0, 0)).1

/-- The position of the entry `e` of the concatenation within its list. -/
def posOf (e : ℕ) : ℕ := ((ents ls).getD e (0, 0)).2

/-- The lists longer than `p`. -/
def act (p : ℕ) : List ℕ := (List.range ls.length).filter fun i => p < len ls i

/-- The rank of the prefix of length `q` of the list `i` among the prefixes of length `q` of the
lists of length at least `q`. -/
def rk (q i : ℕ) : ℕ :=
  rankBy (fun j => (ls.getD j []).take q) ((List.range ls.length).filter fun j => q ≤ len ls j) i

/-- The shortlex rank of the list `i` in the family. -/
def lsRank (i : ℕ) : ℕ :=
  rankBy (fun j => Lists.shortlexKey (ls.getD j [])) (List.range ls.length) i

variable {ls}

theorem range_map_getD : (List.range ls.length).map (fun i => ls.getD i []) = ls := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h₂

theorem map_length_ents_blocks :
    ((List.range ls.length).map fun i => (List.range (len ls i)).map fun k => (i, k)).map
      List.length = ls.map List.length := by
  conv_rhs => rw [← range_map_getD (ls := ls)]
  simp [Function.comp_def, len]

theorem length_ents : (ents ls).length = ls.flatten.length := by
  rw [ents, List.length_flatten, map_length_ents_blocks, List.length_flatten]

/-- The entry at the offset of a list plus a position. -/
theorem getElem?_flatten_offs {α : Type*} (L : List (List α)) {i k : ℕ} (hi : i < L.length)
    (hk : k < L[i].length) :
    L.flatten[((L.map List.length).take i).sum + k]? = some L[i][k] := by
  rw [← List.getElem?_drop, List.drop_sum_flatten, List.drop_eq_getElem_cons hi,
    List.flatten_cons, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

/-- The entry `k` of the list `i` is the entry `offs i + k` of the concatenation. -/
theorem getElem?_ents {i k : ℕ} (hi : i < ls.length) (hk : k < len ls i) :
    (ents ls)[offs ls i + k]? = some (i, k) := by
  have := getElem?_flatten_offs ((List.range ls.length).map fun i =>
    (List.range (len ls i)).map fun k => (i, k)) (i := i) (k := k) (by simpa using hi)
    (by simpa using hk)
  rw [map_length_ents_blocks] at this
  rw [ents, offs, this]
  simp

theorem getElem?_flatten {i k : ℕ} (hi : i < ls.length) (hk : k < len ls i) :
    ls.flatten[offs ls i + k]? = some ((ls.getD i []).getD k 0) := by
  have hk' : k < ls[i].length := by rw [len, List.getD_eq_getElem _ _ hi] at hk; exact hk
  rw [offs, getElem?_flatten_offs ls hi hk', List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ hk']

theorem mem_ents {p : ℕ × ℕ} : p ∈ ents ls ↔ p.1 < ls.length ∧ p.2 < len ls p.1 := by
  obtain ⟨i, k⟩ := p
  simp [ents]

/-- The concatenation, entry by entry. -/
theorem flatten_eq_map_ents :
    ls.flatten = (ents ls).map fun p => (ls.getD p.1 []).getD p.2 0 := by
  conv_lhs => rw [← range_map_getD (ls := ls)]
  rw [ents, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  refine List.ext_getElem (by simp [len]) fun k h₁ h₂ => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [len] using h₂)]

theorem lstOf_lt {e : ℕ} (he : e < (ents ls).length) : lstOf ls e < ls.length := by
  rw [lstOf, List.getD_eq_getElem _ _ he]
  exact (mem_ents.1 (List.getElem_mem he)).1

theorem posOf_lt {e : ℕ} (he : e < (ents ls).length) : posOf ls e < len ls (lstOf ls e) := by
  rw [posOf, lstOf, List.getD_eq_getElem _ _ he]
  exact (mem_ents.1 (List.getElem_mem he)).2

theorem lstOf_offs {i k : ℕ} (hi : i < ls.length) (hk : k < len ls i) :
    lstOf ls (offs ls i + k) = i := by
  simp [lstOf, List.getD_eq_getElem?_getD, getElem?_ents hi hk]

theorem posOf_offs {i k : ℕ} (hi : i < ls.length) (hk : k < len ls i) :
    posOf ls (offs ls i + k) = k := by
  simp [posOf, List.getD_eq_getElem?_getD, getElem?_ents hi hk]

/-- The entry of the concatenation at the index `e`. -/
theorem getD_flatten {e : ℕ} (he : e < (ents ls).length) :
    ls.flatten.getD e 0 = (ls.getD (lstOf ls e) []).getD (posOf ls e) 0 := by
  rw [flatten_eq_map_ents, List.getD_eq_getElem _ _ (by simpa using he), List.getElem_map]
  simp [lstOf, posOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]

theorem offs_succ {i : ℕ} (hi : i < ls.length) : offs ls (i + 1) = offs ls i + len ls i := by
  rw [offs, offs, List.take_add_one, List.sum_append, List.getElem?_map,
    List.getElem?_eq_getElem hi]
  simp [len, List.getElem?_eq_getElem hi]

theorem offs_length : offs ls ls.length = ls.flatten.length := by
  rw [offs, List.take_of_length_le (by simp), List.length_flatten]

/-! ### The entries at one position -/

theorem filter_range_eq (n p : ℕ) :
    (List.range n).filter (fun k => k = p) = if p < n then [p] else [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : p < n
    · simp [h, show p < n + 1 by omega, show n ≠ p by omega]
    · by_cases h' : p = n
      · subst h'; simp
      · simp [h, show ¬ p < n + 1 by omega, Ne.symm h']

theorem flatten_map_ite_singleton (c : ℕ → Prop) [DecidablePred c] (l : List ℕ) :
    (l.map fun i => if c i then [i] else []).flatten = l.filter c := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : c a <;> simp [h, ih]

/-- The lists of the entries at the position `p`, in increasing order, are the lists longer than
`p`. -/
theorem map_lstOf_filter_posOf (p : ℕ) :
    ((List.range (ents ls).length).filter fun e => posOf ls e = p).map (lstOf ls) = act ls p := by
  have hg : (List.range (ents ls).length).map (fun e => (ents ls).getD e (0, 0)) = ents ls := by
    refine List.ext_getElem (by simp) fun e h₁ h₂ => ?_
    simp [List.getElem?_eq_getElem h₂]
  have : ((List.range (ents ls).length).filter fun e => posOf ls e = p).map (lstOf ls) =
      (((List.range (ents ls).length).map fun e => (ents ls).getD e (0, 0)).filter
        fun q => q.2 = p).map Prod.fst := by
    rw [List.filter_map, List.map_map]
    rfl
  rw [this, hg, ents, List.filter_flatten, List.map_flatten, List.map_map, List.map_map, act,
    ← flatten_map_ite_singleton]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.filter_map, List.map_map]
  have h := filter_range_eq (len ls i) p
  simp only [Function.comp_def] at h ⊢
  rw [show (List.filter (fun k => decide ((i, k).2 = p)) (List.range (len ls i))) =
    (List.range (len ls i)).filter (fun k => k = p) from rfl, h]
  split_ifs <;> rfl

/-- The number of entries at the position `p` is the number of lists longer than `p`. -/
theorem length_filter_posOf (p : ℕ) :
    ((List.range (ents ls).length).filter fun e => posOf ls e = p).length = (act ls p).length := by
  rw [← map_lstOf_filter_posOf, List.length_map]

end GraphLinear.Routines
