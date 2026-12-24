import GraphLinear.Routines.SortSpec

/-!
# Dense ranks of a sorted list: the functional specification

`rankBy key l x` is the dense rank of the item `x` among the items of the list `l` ordered by
`key`: the number of distinct keys of items of `l` below the key of `x` (`Rank.rankIn` of
`GraphLinear.Refine.Rank`). On a list sorted by key the ranks are computed by one scan: the
first item has rank `0` (`rankBy_zero`), and every later item has the rank of its predecessor,
plus one if its key differs (`rankBy_succ`).

The ranks depend only on the set of items (`rankBy_of_perm`); a key that orders the items in
the same way gives the same ranks (`rankBy_eq_of_lt_iff`), in particular the diagonal pair key
`(f x, f x)` and `f` (`rankBy_diag`); and on the indices `0, …, N - 1` they are the dense
ranks `Rank.denseRank` of the family of keys (`rankBy_range`).
-/

namespace GraphLinear.Routines

open Finset

variable {β γ : Type*} [LinearOrder β] [LinearOrder γ]

/-- The dense rank of `x` among the items of `l` by `key`. -/
def rankBy (key : ℕ → β) (l : List ℕ) (x : ℕ) : ℕ := Rank.rankIn (l.toFinset.image key) (key x)

variable {key : ℕ → β} {l : List ℕ}

theorem rankBy_congr {x y : ℕ} (h : key x = key y) : rankBy key l x = rankBy key l y := by
  simp only [rankBy, h]

theorem mem_image_key {b : β} :
    b ∈ l.toFinset.image key ↔ ∃ i, ∃ h : i < l.length, key l[i] = b := by
  simp only [mem_image, List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨l[i], ⟨i, hi, rfl⟩, rfl⟩

/-- The first item of a sorted list has rank `0`. -/
theorem rankBy_zero (hs : l.Pairwise fun x y => key x ≤ key y) (h0 : 0 < l.length) :
    rankBy key l l[0] = 0 := by
  rw [rankBy, Rank.rankIn, card_eq_zero, filter_eq_empty_iff]
  intro b hb
  obtain ⟨i, hi, rfl⟩ := mem_image_key.1 hb
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact lt_irrefl _
  · exact not_lt.2 (List.pairwise_iff_getElem.1 hs 0 i h0 hi hi0)

/-- **The scan.** In a sorted list every later item has the rank of its predecessor, plus one if
its key differs. -/
theorem rankBy_succ (hs : l.Pairwise fun x y => key x ≤ key y) {j : ℕ}
    (hj : j + 1 < l.length) :
    rankBy key l l[j + 1] =
      rankBy key l l[j] + if key l[j + 1] = key l[j] then 0 else 1 := by
  have hsort := List.pairwise_iff_getElem.1 hs
  split_ifs with he
  · rw [rankBy_congr he, Nat.add_zero]
  have hlt : key l[j] < key l[j + 1] :=
    lt_of_le_of_ne (hsort j (j + 1) (by omega) hj (by omega)) (Ne.symm he)
  have hfil : (l.toFinset.image key).filter (· < key l[j + 1]) =
      insert (key l[j]) ((l.toFinset.image key).filter (· < key l[j])) := by
    ext b
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hb, hb'⟩
      obtain ⟨i, hi, rfl⟩ := mem_image_key.1 hb
      by_cases hij : i ≤ j
      · have hle : key l[i] ≤ key l[j] := by
          rcases Nat.lt_or_eq_of_le hij with h | h
          · exact hsort i j hi (by omega) h
          · subst h; exact le_rfl
        rcases lt_or_eq_of_le hle with h | h
        · exact Or.inr ⟨hb, h⟩
        · exact Or.inl h
      · exfalso
        rcases Nat.lt_or_eq_of_le (show j + 1 ≤ i by omega) with h | h
        · exact absurd hb' (not_lt.2 (hsort (j + 1) i hj hi h))
        · subst h; exact lt_irrefl _ hb'
    · rintro (rfl | ⟨hb, hb'⟩)
      · exact ⟨mem_image_key.2 ⟨j, by omega, rfl⟩, hlt⟩
      · exact ⟨hb, hb'.trans hlt⟩
  rw [rankBy, rankBy, Rank.rankIn, Rank.rankIn, hfil, card_insert_of_notMem]
  simp

theorem mem_image_of_mem_list {x : ℕ} (hx : x ∈ l) : key x ∈ l.toFinset.image key :=
  mem_image_of_mem key (List.mem_toFinset.2 hx)

/-- Ranks are below the length of the list. -/
theorem rankBy_lt_length {x : ℕ} (hx : x ∈ l) : rankBy key l x < l.length :=
  (Rank.rankIn_lt_card (mem_image_of_mem_list hx)).trans_le
    (card_image_le.trans (List.toFinset_card_le l))

/-- Ranks compare as the keys. -/
theorem rankBy_lt_iff {x y : ℕ} (hx : x ∈ l) : rankBy key l x < rankBy key l y ↔ key x < key y :=
  Rank.rankIn_lt_rankIn_iff (mem_image_of_mem_list hx)

/-- Equal ranks are equal keys. -/
theorem rankBy_eq_iff {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) :
    rankBy key l x = rankBy key l y ↔ key x = key y :=
  Rank.rankIn_inj (mem_image_of_mem_list hx) (mem_image_of_mem_list hy)

/-- The ranks depend only on the set of items. -/
theorem rankBy_of_perm {l' : List ℕ} (h : l.Perm l') (x : ℕ) :
    rankBy key l x = rankBy key l' x := by
  simp only [rankBy, List.toFinset_eq_of_perm _ _ h]

/-- Keys that order the items in the same way give the same ranks. -/
theorem rankBy_eq_of_lt_iff {f : ℕ → β} {g : ℕ → γ} (h : ∀ x ∈ l, ∀ y ∈ l, f x < f y ↔ g x < g y)
    {x : ℕ} (hx : x ∈ l) : rankBy f l x = rankBy g l x :=
  Rank.rankIn_image_eq_of_lt_iff (S := l.toFinset)
    (fun v hv w hw => h v (List.mem_toFinset.1 hv) w (List.mem_toFinset.1 hw))
    (List.mem_toFinset.2 hx)

/-- The diagonal pair key gives the ranks of the key. -/
theorem rankBy_diag (f : ℕ → ℕ) {x : ℕ} (hx : x ∈ l) :
    rankBy (fun x => toLex (f x, f x)) l x = rankBy f l x := by
  refine rankBy_eq_of_lt_iff (fun x _ y _ => ?_) hx
  rw [Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h | ⟨-, h⟩) <;> exact h
  · exact Or.inl

/-- On the indices `0, …, N - 1` the ranks are the dense ranks of the family of keys. -/
theorem rankBy_range {N : ℕ} (key : ℕ → β) {i : ℕ} (hi : i < N) :
    rankBy key (List.range N) i = Rank.denseRank (fun j : Fin N => key j) ⟨i, hi⟩ := by
  rw [rankBy, Rank.denseRank]
  congr 1
  ext b
  simp only [mem_image, List.mem_toFinset, List.mem_range, mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨⟨a, ha⟩, rfl⟩
    exact ⟨a, ha, rfl⟩

end GraphLinear.Routines
