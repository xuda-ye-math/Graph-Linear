import GraphLinear.NamingMachine.Words

/-!
# The send of a batch on lists: the words and the classes

For the rows of an edge list of a graph, the incidences of a receiver of the unused set list
the word `Naming.word` of the receiver (`filter_incidL_word`), so the family of the send is the
family of the words (`famL_eq`) and the receivers are the vertices reached
(`mem_recvL_iff_reached`). The shortlex ranks of the family are dense ranks, so grouping the
receivers by rank in increasing order gives the ordered word classes `Naming.wordClasses`
(`classes_by_rank`, `classL_eq`). Together with the list lemmas of the send this proves the
links `SendLinks` (`sendLinks`).
-/

namespace GraphLinear.NamingMachine

open Finset Input Structured Routines GraphLinear.Refine
open scoped Classical

namespace WordsClasses

/-! ### Grouping by a dense rank -/

variable {β : Type*} [LinearOrder β]

/-- The entry `k` of the sorted list of a finite set has rank `k` in the set. -/
theorem rankIn_sort_getElem (K : Finset β) {k : ℕ} (hk : k < (K.sort (· ≤ ·)).length) :
    Rank.rankIn K (K.sort (· ≤ ·))[k] = k := by
  set s := K.sort (· ≤ ·) with hs_def
  have hs : s.Pairwise (· < ·) := (Finset.pairwise_sort K _).imp₂
    (fun a b h1 h2 => lt_of_le_of_ne h1 h2) (Finset.sort_nodup K _)
  have hlt : ∀ i (hi : i < s.length), s[i] < s[k] ↔ i < k := by
    intro i hi
    rcases lt_trichotomy i k with h | rfl | h
    · exact ⟨fun _ => h, fun _ => List.pairwise_iff_getElem.1 hs i k hi hk h⟩
    · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · exact ⟨fun h' => absurd h' (lt_asymm (List.pairwise_iff_getElem.1 hs k i hk hi h)),
        fun h' => absurd h' (by omega)⟩
  have hf : K.filter (· < s[k]) = (s.take k).toFinset := by
    ext b
    simp only [mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hb, hbk⟩
      have hb' : b ∈ s := (Finset.mem_sort (· ≤ ·)).2 hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb'
      have hik := (hlt i hi).1 hbk
      exact List.mem_iff_getElem.2 ⟨i, by rw [List.length_take]; omega, List.getElem_take⟩
    · intro hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
      rw [List.length_take] at hi
      have hi' : i < s.length := by omega
      rw [List.getElem_take]
      exact ⟨(Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi'), (hlt i hi').2 (by omega)⟩
  rw [Rank.rankIn, hf, List.toFinset_card_of_nodup
    ((Finset.sort_nodup K _).sublist (List.take_sublist _ _)), List.length_take]
  omega

/-- **Grouping by a dense rank.** Grouping the items of a list by the rank of their key, in
increasing order of the rank and with the empty groups dropped, groups them by the key in
increasing order of the key. -/
theorem classes_by_rank [DecidableEq β] (l : List ℕ) (f : ℕ → β) {m : ℕ}
    (hm : #(l.toFinset.image f) ≤ m) :
    ((List.range m).map fun k =>
        l.filter fun y => Rank.rankIn (l.toFinset.image f) (f y) = k).filter (· ≠ []) =
      ((l.toFinset.image f).sort (· ≤ ·)).map fun b => l.filter fun y => f y = b := by
  set K := l.toFinset.image f with hK
  set s := K.sort (· ≤ ·) with hs
  have hsl : s.length = #K := Finset.length_sort _
  have hfK : ∀ y ∈ l, f y ∈ K := fun y hy => mem_image_of_mem f (List.mem_toFinset.2 hy)
  have hiff : ∀ y ∈ l, ∀ k (hk : k < s.length), Rank.rankIn K (f y) = k ↔ f y = s[k] := by
    intro y hy k hk
    rw [show (Rank.rankIn K (f y) = k) ↔ Rank.rankIn K (f y) = Rank.rankIn K s[k] by
      rw [rankIn_sort_getElem K hk]]
    exact Rank.rankIn_inj (hfK y hy) ((Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hk))
  obtain ⟨d, rfl⟩ : ∃ d, m = #K + d := ⟨m - #K, by omega⟩
  rw [List.range_add, List.map_append, List.filter_append, List.map_map]
  have h2 : ((List.range d).map ((fun k => l.filter fun y => Rank.rankIn K (f y) = k) ∘
      (#K + ·))).filter (· ≠ []) = [] := by
    refine List.filter_eq_nil_iff.2 fun x hx => ?_
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    simp only [Function.comp_apply, ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, not_not]
    refine List.filter_eq_nil_iff.2 fun y hy => ?_
    have := Rank.rankIn_lt_card (hfK y hy)
    simp only [decide_eq_true_eq]
    omega
  have h1 : ∀ k (hk : k < s.length),
      (l.filter fun y => Rank.rankIn K (f y) = k) = l.filter fun y => f y = s[k] :=
    fun k hk => List.filter_congr fun y hy => by simp only [hiff y hy k hk]
  have h3 : ((List.range #K).map fun k => l.filter fun y => Rank.rankIn K (f y) = k).filter
      (· ≠ []) = (List.range #K).map fun k => l.filter fun y => Rank.rankIn K (f y) = k := by
    refine List.filter_eq_self.2 fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range, ← hsl] at hk
    rw [h1 k hk]
    obtain ⟨y, hy, hyk⟩ := mem_image.1 ((Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hk))
    simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    exact List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_toFinset.1 hy, by simp [hyk]⟩)
  rw [h2, List.append_nil, h3]
  refine List.ext_getElem (by simp [hsl]) fun k hk1 hk2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact h1 k (by simpa using hk2)

/-! ### The shortlex ranks of the family -/

section Ranks

variable (R : ℕ → List ℕ) (inU : ℕ → Bool) (Sl : List (List ℕ))

/-- The key of a receiver: the shortlex key of its list in the family. -/
def recvKey (y : ℕ) : ℕ ×ₗ List ℕ :=
  Lists.shortlexKey ((famL R inU Sl).getD ((recvL R inU Sl).idxOf y) [])

/-- The shortlex rank of the list of a receiver is its dense rank among the keys of the
receivers. -/
theorem lsRank_idxOf (y : ℕ) :
    lsRank (famL R inU Sl) ((recvL R inU Sl).idxOf y) =
      Rank.rankIn ((recvL R inU Sl).toFinset.image (recvKey R inU Sl)) (recvKey R inU Sl y) := by
  rw [lsRank, rankBy]
  congr 1
  ext b
  simp only [mem_image, List.mem_toFinset, List.mem_range, famL, List.length_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(recvL R inU Sl)[j], List.getElem_mem hj, ?_⟩
    rw [recvKey, (Words.nodup_recvL R inU Sl).idxOf_getElem j hj]
    rfl
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, List.idxOf_lt_length_of_mem hy, rfl⟩

end Ranks

/-! ### The words of a graph -/

variable {n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}

private theorem nodup_getD {Sl : CellsL n} (hw : ∀ l ∈ Sl, l.Nodup) (i : ℕ) :
    (Sl.getD i []).Nodup := by
  rcases lt_or_ge i Sl.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact hw _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]
    exact List.nodup_nil

/-- The incidences of a receiver `y` of `W` from a cell are its neighbours in the cell. -/
theorem count_cell (hes : IsEdgeList X es) {W : Finset (Fin n)} {y : Fin n} (hy : y ∈ W)
    {c : List (Fin n)} (hc : c.Nodup) :
    ((c.map Fin.val).flatMap fun x => (rowsOf es x).filter (inSet W)).count y.val =
      nbrCount X c.toFinset y := by
  have hin : inSet W y.val = true := by simp [inSet, hy]
  rw [List.count_flatMap, List.map_map, nbrCount, Finset.card_filter, List.sum_toFinset _ hc]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  have hnd : (rowsOf es x.val).Nodup := by
    have h := ((Incidence.isNeighbourRows_rowsOf hes x).1).map Fin.val_injective
    rwa [Incidence.map_val_rowsOf] at h
  simp only [Function.comp_apply]
  rw [List.count_filter hin, List.nodup_iff_count_eq_ite.1 hnd]
  have hm : y.val ∈ rowsOf es x.val ↔ X.Adj y x := by
    rw [rowsOf, Incidence.mem_row_half_iff_adj hes x y.val]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨y.2, h.symm⟩⟩
  by_cases h : X.Adj y x
  · simp [hm.2 h, h]
  · simp [mt hm.1 h, h]

/-- **The words.** The incidences of a receiver `y` of `W` list its word `Naming.word`. -/
theorem filter_incidL_word (hes : IsEdgeList X es) {Sl : CellsL n} (hw : ∀ l ∈ Sl, l.Nodup)
    {W : Finset (Fin n)} {y : Fin n} (hy : y ∈ W) :
    ((incidL (rowsOf es) (inSet W) (Sl.map (·.map Fin.val))).filter fun p => p.1 = y.val).map
      Prod.snd = Naming.word X (toCells Sl) y := by
  rw [Words.filter_incidL, Naming.word, List.length_map, length_toCells]
  congr 1
  funext i
  have h1 : (Sl.map (·.map Fin.val)).getD i [] = (Sl.getD i []).map Fin.val := by
    rw [← List.getD_map (f := fun l : List (Fin n) => l.map Fin.val)]
    rfl
  have h2 : (toCells Sl).getD i ∅ = (Sl.getD i []).toFinset := by
    rw [toCells, ← List.getD_map (f := List.toFinset)]
    rfl
  rw [h1, h2, count_cell hes hy (nodup_getD hw i)]

theorem lt_of_mem_recvL {Sl : CellsL n} {W : Finset (Fin n)} {y : ℕ}
    (h : y ∈ recvL (rowsOf es) (inSet W) (Sl.map (·.map Fin.val))) :
    ∃ hy : y < n, (⟨y, hy⟩ : Fin n) ∈ W := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((Words.mem_recvL_iff _ _ _).1 h)
  simpa [inSet] using (Words.mem_incidL _ _ _ hp).1

/-- The receivers are the vertices of `W` reached by the batch. -/
theorem mem_recvL_iff_reached (hes : IsEdgeList X es) {Sl : CellsL n} (hw : ∀ l ∈ Sl, l.Nodup)
    (W : Finset (Fin n)) (x : Fin n) :
    x.val ∈ recvL (rowsOf es) (inSet W) (Sl.map (·.map Fin.val)) ↔
      x ∈ Naming.reached X (toCells Sl) W := by
  rw [Naming.reached, mem_filter]
  constructor
  · intro h
    obtain ⟨hxn, hxW⟩ := lt_of_mem_recvL h
    refine ⟨hxW, ?_⟩
    obtain ⟨p, hp, hp1⟩ := List.mem_map.1 ((Words.mem_recvL_iff _ _ _).1 h)
    rw [← filter_incidL_word hes hw hxW]
    exact List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨hp, by simp [hp1]⟩))
  · rintro ⟨hxW, hne⟩
    rw [← filter_incidL_word hes hw hxW] at hne
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨p, hp, -⟩ := List.mem_map.1 ha
    rw [List.mem_filter] at hp
    rw [Words.mem_recvL_iff]
    exact List.mem_map.2 ⟨p, hp.1, by simpa using hp.2⟩

/-- **The family of the send.** The list `j` of the family is the word of the receiver `j`. -/
theorem famL_eq (hes : IsEdgeList X es) {Sl : CellsL n} (hw : ∀ l ∈ Sl, l.Nodup)
    (W : Finset (Fin n)) {j : ℕ}
    (hj : j < (recvL (rowsOf es) (inSet W) (Sl.map (·.map Fin.val))).length) :
    ∃ y : Fin n, (recvL (rowsOf es) (inSet W) (Sl.map (·.map Fin.val)))[j]? = some y.val ∧
      (famL (rowsOf es) (inSet W) (Sl.map (·.map Fin.val))).getD j [] =
        Naming.word X (toCells Sl) y := by
  obtain ⟨hy, hyW⟩ := lt_of_mem_recvL (List.getElem_mem hj)
  refine ⟨⟨_, hy⟩, List.getElem?_eq_getElem hj, ?_⟩
  rw [Words.getD_famL _ _ _ hj]
  exact filter_incidL_word hes hw hyW

/-- The key of a receiver is the shortlex key of its word. -/
theorem recvKey_eq (hes : IsEdgeList X es) {Sl : CellsL n} (hw : ∀ l ∈ Sl, l.Nodup)
    (W : Finset (Fin n)) {x : Fin n}
    (hx : x.val ∈ recvL (rowsOf es) (inSet W) (Sl.map (·.map Fin.val))) :
    recvKey (rowsOf es) (inSet W) (Sl.map (·.map Fin.val)) x.val =
      Lists.shortlexKey (Naming.word X (toCells Sl) x) := by
  have hj := List.idxOf_lt_length_of_mem hx
  obtain ⟨y, hy, he⟩ := famL_eq hes hw W hj
  rw [List.getElem?_eq_getElem hj, List.getElem_idxOf hj, Option.some_inj] at hy
  rw [recvKey, he, show y = x from Fin.ext hy.symm]

/-- **The classes of the send.** The receivers grouped by the shortlex rank of their word are
the ordered word classes. -/
theorem classL_eq (hes : IsEdgeList X es) {Sl : CellsL n} (hw : ∀ l ∈ Sl, l.Nodup)
    (W : Finset (Fin n)) :
    (classL (rowsOf es) (inSet W) (Sl.map (·.map Fin.val))).map vset =
      Naming.wordClasses X (toCells Sl) W := by
  set R := rowsOf es
  set Sv := Sl.map (·.map Fin.val)
  set rc := recvL R (inSet W) Sv
  set f := recvKey R (inSet W) Sv
  have hf : ∀ x : Fin n, x.val ∈ rc → f x.val = Lists.shortlexKey (Naming.word X (toCells Sl) x) :=
    fun x hx => recvKey_eq hes hw W hx
  have hK : rc.toFinset.image f =
      (Naming.reached X (toCells Sl) W).image
        fun y => Lists.shortlexKey (Naming.word X (toCells Sl) y) := by
    ext b
    simp only [mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hyn, -⟩ := lt_of_mem_recvL hy
      exact ⟨⟨y, hyn⟩, (mem_recvL_iff_reached hes hw W _).1 hy, (hf ⟨y, hyn⟩ hy).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' := (mem_recvL_iff_reached hes hw W x).2 hx
      exact ⟨x.val, hx', hf x hx'⟩
  have hc : classL R (inSet W) Sv = ((List.range rc.length).map fun k =>
      rc.filter fun y => Rank.rankIn (rc.toFinset.image f) (f y) = k).filter (· ≠ []) := by
    simp only [classL, lsRank_idxOf]
    rfl
  rw [hc, classes_by_rank rc f (card_image_le.trans (List.toFinset_card_le rc)), List.map_map,
    Naming.wordClasses, ← hK]
  refine List.map_congr_left fun b hb => ?_
  rw [Finset.mem_sort, hK, mem_image] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  ext x
  simp only [Function.comp_apply, vset, mem_filter, mem_univ, true_and, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_filter.1 ((mem_recvL_iff_reached hes hw W x).1 h1)).1, (hf x h1).symm.trans h2⟩
  · rintro ⟨hxW, hkey⟩
    have hwx := Lists.shortlexKey_injective hkey
    have hx : x ∈ Naming.reached X (toCells Sl) W := by
      rw [Naming.reached, mem_filter] at hz ⊢
      exact ⟨hxW, hwx ▸ hz.2⟩
    have hx' := (mem_recvL_iff_reached hes hw W x).2 hx
    exact ⟨hx', (hf x hx').trans hkey⟩

end WordsClasses

/-- **The links of the send** (`famL_eq`, `classL_eq`, `length_incidL_le`, `famL_flatten_eq`,
`off_keyed_eq`). -/
theorem sendLinks : SendLinks where
  famL_eq hes _ hw _ _ hj := WordsClasses.famL_eq hes (fun _ hl => hw.nodup hl) _ hj
  classL_eq hes _ hw _ := WordsClasses.classL_eq hes (fun _ hl => hw.nodup hl) _
  length_incidL_le hes Sl inU := Words.length_incidL_le hes Sl inU
  famL_flatten_eq R inU Sl := Words.famL_flatten R inU Sl
  off_keyed_eq R inU Sl j := Words.off_keyed R inU Sl j

end GraphLinear.NamingMachine
