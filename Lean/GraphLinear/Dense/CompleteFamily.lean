import GraphLinear.Dense.CompleteBody
import GraphLinear.Dense.CompleteLabel
import GraphLinear.Routines.ListRankSpec

/-!
# The ranked family of the completion

After the loop over the components, the array `REC` of `B` cells holds the records of the `N`
lists one after the other, followed by zeros; with the offsets `ROFF` it is the family
`famOf` of `N + 1` lists: the `N` records and the unused rest (`flatten_famOf`, `offs_famOf`).
Its entries lie below `n + m + 1` (`lt_of_mem_famOf`). The components sorted stably by the
shortlex ranks of their records are in an order of nondecreasing records (`pairwise_sortIdx_key`).
-/

namespace GraphLinear.Dense.Complete

open Finset Input Residual Routines Routines.Tape
open scoped Classical

variable {n : ℕ} {X : Graph n} {I : Input n} {C : Relations.GraphCanonizer}
  {Ts : List (List (Fin n))}

/-- The family of the records of the lists, followed by the unused rest of `B` cells. -/
noncomputable def famOf (X : Graph n) (I : Input n) (C : Relations.GraphCanonizer)
    (Ts : List (List (Fin n))) (B : ℕ) : List (List ℕ) :=
  (List.range Ts.length).map (fun j => recList X I C (Ts.getD j [])) ++
    [List.replicate (B - recLen X I C Ts Ts.length) 0]

theorem length_famOf (B : ℕ) : (famOf X I C Ts B).length = Ts.length + 1 := by
  simp [famOf]

theorem flatten_famOf (B : ℕ) :
    (famOf X I C Ts B).flatten = padArr (recFlat X I C Ts Ts.length) B := by
  simp [famOf, padArr, recFlat, ← length_recFlat]

theorem getD_famOf (B : ℕ) {j : ℕ} (hj : j < Ts.length) :
    (famOf X I C Ts B).getD j [] = recList X I C (Ts.getD j []) := by
  rw [famOf, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa)]
  simp

theorem getD_famOf_last (B : ℕ) :
    (famOf X I C Ts B).getD Ts.length [] = List.replicate (B - recLen X I C Ts Ts.length) 0 := by
  rw [famOf, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
  simp

theorem offs_famOf (B : ℕ) {i : ℕ} (hi : i ≤ Ts.length) :
    offs (famOf X I C Ts B) i = recLen X I C Ts i := by
  induction i with
  | zero => simp [offs, recLen]
  | succ i ih =>
    rw [offs_succ (by rw [length_famOf]; omega), ih (by omega), len, getD_famOf B (by omega),
      recLen_succ]

theorem offs_famOf_last {B : ℕ} (hB : recLen X I C Ts Ts.length ≤ B) :
    offs (famOf X I C Ts B) (Ts.length + 1) = B := by
  rw [offs_succ (by rw [length_famOf]; omega), offs_famOf B le_rfl, len, getD_famOf_last,
    List.length_replicate]
  omega

/-- The entries of a record are below `n + m + 1`. -/
theorem lt_of_mem_recList {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    {T : List (Fin n)} (hT : T.Nodup) (hr : ∀ x ∈ T, x ∈ rest I) {x : ℕ}
    (hx : x ∈ recList X I C T) : x < n + es.length + 1 := by
  have hk : T.length ≤ n := by simpa using hT.length_le_card
  have hE := length_recEdges_le hes I C hT
  have hE' : #(edgesIn es T) ≤ es.length :=
    (card_filter_le _ _).trans ((List.toFinset_card_le _).trans_eq (List.length_map _))
  simp only [recList, recOf, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatten] at hx
  rcases hx with rfl | rfl | ⟨a, ha, rfl⟩ | ⟨l, hl, hxl⟩
  · omega
  · omega
  · have hia := invOf_lt X I C T ha
    rw [recVc, vcN_instOf X I T hia]
    have := sigRank_lt X I (hr _ (List.getElem_mem hia))
    omega
  · obtain ⟨a, b, hab, hb, -, rfl⟩ := mem_recEdges.1 hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxl
    omega

/-- The entries of the family are below `n + m + 1`. -/
theorem lt_of_mem_famOf {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) (hTs : Listing X I Ts)
    (B : ℕ) : ∀ l ∈ famOf X I C Ts B, ∀ x ∈ l, x < n + es.length + 1 := by
  intro l hl x hx
  simp only [famOf, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hl
  rcases hl with ⟨j, hj, rfl⟩ | rfl
  · exact lt_of_mem_recList hes (hTs.nodup_getD j)
      (fun y hy => hTs.mem_rest (Listing.getD_mem hj) hy) hx
  · rw [(List.mem_replicate.1 hx).2]
    omega

/-- **Sorting by the ranks sorts the records**: the indices `0, …, N - 1` sorted stably by the
shortlex ranks of a family of more than `N` lists are in an order of nondecreasing lists. -/
theorem pairwise_sortIdx_key {ls : List (List ℕ)} {N K : ℕ} (hN : N ≤ ls.length) :
    ((sortIdx (lsRank ls) K N).map fun j => Lists.shortlexKey (ls.getD j [])).Pairwise
      (· ≤ ·) := by
  rw [List.pairwise_map]
  refine (pairwise_sortIdx (key := lsRank ls) (K := K) (N := N)).imp_of_mem
    fun {x y} hx hy h => ?_
  have hy' : y ∈ List.range ls.length := by
    have := (mem_csort.1 hy).1
    rw [List.mem_range] at this ⊢
    omega
  have hle : lsRank ls x ≤ lsRank ls y := by
    rcases h with h | ⟨h, -⟩ <;> omega
  by_contra hlt
  rw [not_le] at hlt
  have := (rankBy_lt_iff (key := fun j => Lists.shortlexKey (ls.getD j [])) (y := x) hy').2 hlt
  exact absurd this (by unfold lsRank at hle; omega)

end GraphLinear.Dense.Complete
