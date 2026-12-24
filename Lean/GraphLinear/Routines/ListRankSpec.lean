import GraphLinear.Routines.ListFamily

/-!
# Shortlex ranks position by position

The functional core of the ranking of a family of lists (records lem::lists): the rank of the
prefix of length `p + 1` of a list longer than `p` is the dense rank of the pair (rank of the
prefix of length `p`, entry `p`) among the lists longer than `p` (`rk_succ`), and the shortlex
rank of a list is the dense rank of the pair (length, rank of the whole list) among all lists
(`lsRank_eq_rankBy`), which is `Lists.listRank` (`lsRank_eq_listRank`).
-/

namespace GraphLinear.Routines

variable {ls : List (List ℕ)}

/-- Lists of one length extended by one entry compare lexicographically. -/
theorem append_single_lt_iff {u v : List ℕ} (h : u.length = v.length) (a b : ℕ) :
    u ++ [a] < v ++ [b] ↔ u < v ∨ u = v ∧ a < b := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [List.cons_lt_cons_iff]
    | cons => simp at h
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      simp only [List.cons_append, List.cons_lt_cons_iff, List.cons.injEq]
      rw [ih (by simpa using h)]
      tauto

theorem take_succ_getD {l : List ℕ} {p : ℕ} (hp : p < l.length) :
    l.take (p + 1) = l.take p ++ [l.getD p 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some,
    List.getD_eq_getElem _ _ hp]

theorem mem_act {p i : ℕ} : i ∈ act ls p ↔ i < ls.length ∧ p < len ls i := by
  simp [act]

/-- The number of lists of length at least `q`. -/
def cnt (ls : List (List ℕ)) (q : ℕ) : ℕ :=
  ((List.range ls.length).filter fun j => q ≤ len ls j).length

theorem filter_succ_le_eq_act (p : ℕ) :
    (List.range ls.length).filter (fun j => p + 1 ≤ len ls j) = act ls p :=
  List.filter_congr fun j _ => by simp only [decide_eq_decide]; omega

theorem cnt_succ (p : ℕ) : cnt ls (p + 1) = (act ls p).length := by
  rw [cnt, filter_succ_le_eq_act]

theorem cnt_zero : cnt ls 0 = ls.length := by
  simp [cnt]

/-- Prefix ranks are below the number of lists that are long enough. -/
theorem rk_lt {q i : ℕ} (hi : i < ls.length) (hq : q ≤ len ls i) : rk ls q i < cnt ls q :=
  rankBy_lt_length (by simp [hi, hq])

/-- **One position.** The rank of the prefix of length `p + 1` of a list longer than `p` is the
rank of the pair (rank of the prefix of length `p`, entry `p`) among the lists longer than
`p`. -/
theorem rk_succ {p i : ℕ} (hi : i ∈ act ls p) :
    rk ls (p + 1) i =
      rankBy (fun j => toLex (rk ls p j, (ls.getD j []).getD p 0)) (act ls p) i := by
  rw [rk, filter_succ_le_eq_act]
  refine rankBy_eq_of_lt_iff (fun j hj j' hj' => ?_) hi
  rw [mem_act] at hj hj'
  have mj : j ∈ (List.range ls.length).filter fun j => p ≤ len ls j := by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; omega
  have mj' : j' ∈ (List.range ls.length).filter fun j => p ≤ len ls j := by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; omega
  rw [Prod.Lex.toLex_lt_toLex, rk, rk, rankBy_lt_iff mj, rankBy_eq_iff mj mj',
    take_succ_getD hj.2, take_succ_getD hj'.2]
  exact append_single_lt_iff (by simp [len] at hj hj' ⊢; omega) _ _

/-- **Shortlex ranks.** The shortlex rank of a list is the rank of the pair (length, rank of the
whole list). -/
theorem lsRank_eq_rankBy {i : ℕ} (hi : i < ls.length) :
    lsRank ls i =
      rankBy (fun j => toLex (len ls j, rk ls (len ls j) j)) (List.range ls.length) i := by
  refine rankBy_eq_of_lt_iff (fun j hj j' hj' => ?_) (List.mem_range.2 hi)
  rw [List.mem_range] at hj hj'
  rw [Lists.shortlexKey_lt_iff, Prod.Lex.toLex_lt_toLex]
  refine or_congr Iff.rfl (and_congr_right fun h => ?_)
  have mj : j ∈ (List.range ls.length).filter fun k => len ls j ≤ len ls k := by simp [hj]
  have mj' : j' ∈ (List.range ls.length).filter fun k => len ls j ≤ len ls k := by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hj', le_of_eq h⟩
  change len ls j = len ls j' at h
  have e₁ : (ls.getD j []).take (len ls j) = ls.getD j [] := List.take_of_length_le le_rfl
  have e₂ : (ls.getD j' []).take (len ls j) = ls.getD j' [] :=
    List.take_of_length_le (le_of_eq h.symm)
  rw [rk, rk, ← h, rankBy_lt_iff mj, e₁, e₂]

/-- The shortlex ranks are the list ranks of `GraphLinear.Lists`. -/
theorem lsRank_eq_listRank {i : ℕ} (hi : i < ls.length) :
    lsRank ls i = Lists.listRank (fun j : Fin ls.length => ls[j]) ⟨i, hi⟩ := by
  rw [lsRank, rankBy_range _ hi, Lists.listRank]
  congr 1
  funext j
  rw [List.getD_eq_getElem _ _ j.2]
  rfl

end GraphLinear.Routines
