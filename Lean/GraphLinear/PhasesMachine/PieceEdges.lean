import GraphLinear.PhasesMachine.PieceRows

/-!
# The edge list and the colours of the local instance: the functional side

records lem::pieces on the machine: the local instance of a phase is the compressed cut matrix
`M` on the removed set, a symmetric compact matrix of order `r`. Its graph (the off-diagonal
ones, `Pieces.graph M univ`) is listed by the upper entries of the rows, the pairs `(b, c)` with
`b < c` and `M b c` (`upEdges`, `isEdgeList_upEdges`), at most half of the ones
(`two_mul_length_upEdges_le`). A row lists its own point once exactly when the loop bit is set
(`count_rowN`), and the colours `rcolOf` of the local instance are the dense ranks of the keys
`2 q + loop bit` (`rcolOf_eq_rankBy`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Input
open scoped Classical

variable {r : ℕ}

/-- The upper entries of the row `b` as pairs of numbers: `(b, c)` for the entries `c > b`. -/
def upRow (M : Mat r) (b : ℕ) : List (ℕ × ℕ) :=
  ((rowN M b).filter fun c => decide (b < c)).map fun c => (b, c)

/-- The upper entries of the rows below `k`. -/
def upNat (M : Mat r) (k : ℕ) : List (ℕ × ℕ) := (List.range k).flatMap (upRow M)

/-- The edge list of a symmetric compact matrix: the upper ones, row by row. -/
def upEdges (M : Mat r) : List (Fin r × Fin r) :=
  (List.finRange r).flatMap fun b =>
    ((List.finRange r).filter fun c => decide (b < c ∧ M b c = true)).map fun c => (b, c)

namespace PieceEdges

theorem mem_upEdges {M : Mat r} {e : Fin r × Fin r} :
    e ∈ upEdges M ↔ e.1 < e.2 ∧ M e.1 e.2 = true := by
  simp only [upEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨b, c, hc, rfl⟩
    exact hc
  · intro h
    exact ⟨e.1, e.2, h, rfl⟩

theorem nodup_upEdges (M : Mat r) : (upEdges M).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun b _ => ?_, ?_⟩
  · exact ((List.nodup_finRange r).filter _).map fun c c' h => by simpa using h
  · refine (List.nodup_finRange r).pairwise_of_forall_ne fun a _ b _ hab => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨c, -, rfl⟩ ⟨c', -, h⟩
    exact hab (Prod.mk.inj h).1.symm

/-- The numbers of the upper edges are the upper entries of the rows. -/
theorem vals_upEdges (M : Mat r) : Incidence.vals (upEdges M) = upNat M r := by
  rw [Incidence.vals, upEdges, upNat, ← List.map_coe_finRange_eq_range, List.flatMap_map,
    List.map_flatMap]
  congr 1
  funext b
  simp only [upRow, rowN, b.2, ↓reduceDIte, rowL, List.map_map, List.filter_map]
  rw [List.filter_filter]
  congr 1

/-- **The upper ones list the graph of a symmetric compact matrix**, every edge once. -/
theorem isEdgeList_upEdges {M : Mat r} (hM : IsSymmOn M univ) :
    IsEdgeList (Pieces.graph M univ) (upEdges M) := by
  refine ⟨(nodup_upEdges M).map_on fun a ha b hb h => ?_, fun e => ?_⟩
  · rw [mem_upEdges] at ha hb
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (ha.1.trans (h2 ▸ h1 ▸ hb.1)) (lt_irrefl _)
  · induction e using Sym2.ind with
    | h x y =>
    rw [SimpleGraph.mem_edgeSet, Pieces.graph_adj, List.mem_map]
    constructor
    · rintro ⟨p, hp, he⟩
      rw [mem_upEdges] at hp
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hp.1.ne, Or.inl hp.2, mem_univ _, mem_univ _⟩
      · exact ⟨hp.1.ne', Or.inr hp.2, mem_univ _, mem_univ _⟩
    · rintro ⟨hne, hxy, -, -⟩
      have hxy' : M x y = true := hxy.elim id fun h => (hM x (mem_univ _) y (mem_univ _)).trans h
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨(x, y), mem_upEdges.2 ⟨h, hxy'⟩, rfl⟩
      · refine ⟨(y, x), mem_upEdges.2 ⟨h, ?_⟩, Sym2.eq_swap⟩
        rw [hM y (mem_univ _) x (mem_univ _)]
        exact hxy'

/-- An edge list of a symmetric matrix has at most half as many pairs as there are ones. -/
theorem two_mul_length_upEdges_le {M : Mat r} (hM : IsSymmOn M univ) :
    2 * (upEdges M).length ≤ onesOn M univ := by
  set U := (univ ×ˢ univ).filter fun e : Fin r × Fin r => e.1 < e.2 ∧ M e.1 e.2 = true
  have hU : (upEdges M).length = #U := by
    rw [← List.toFinset_card_of_nodup (nodup_upEdges M)]
    congr 1
    ext e
    simp [mem_upEdges, U]
  have hL : #(U.image Prod.swap) = #U := card_image_of_injective _ Prod.swap_injective
  have hdisj : Disjoint U (U.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he'
    simp only [U, mem_filter, mem_product, mem_univ, true_and, Prod.fst_swap,
      Prod.snd_swap] at he hp
    exact absurd (he.1.trans hp.1) (lt_irrefl _)
  have hsub : U ∪ U.image Prod.swap ⊆ (univ ×ˢ univ).filter fun e => M e.1 e.2 = true := by
    intro e he
    rcases mem_union.1 he with he | he
    · simp only [U, mem_filter] at he
      exact mem_filter.2 ⟨he.1, he.2.2⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 he
      simp only [U, mem_filter, mem_product, mem_univ, true_and] at hp
      refine mem_filter.2 ⟨by simp, ?_⟩
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [hM _ (mem_univ _) _ (mem_univ _)]
      exact hp.2
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hL, ← onesOn_eq_card] at this
  omega

/-- The row of `b` lists `b` once if the loop bit is set, else not at all. -/
theorem count_rowN (M : Mat r) (b : Fin r) :
    (rowN M b).count b.val = if M b b = true then 1 else 0 := by
  have hnd : (rowN M b).Nodup := by
    simp only [rowN, b.2, ↓reduceDIte]
    exact (rowL_sorted M b).imp ne_of_lt |>.nodup
  have hmem : b.val ∈ rowN M b ↔ M b b = true := by
    simp [rowN, mem_rowL]
  split_ifs with h
  · exact List.count_eq_one_of_mem hnd (hmem.2 h)
  · exact List.count_eq_zero_of_not_mem fun h' => h (hmem.1 h')

/-- The colours of a local instance are the dense ranks of the keys `2 q + loop bit` over the
points `0, …, r - 1`. -/
theorem rcolOf_eq_rankBy (M : Mat r) (q : Fin r → ℕ) (b : Fin r) :
    rcolOf M q b = rankBy (natCol (Pieces.loopCol M q)) (List.range r) b := by
  rw [rcolOf, rankBy, natCol_val]
  congr 1
  ext y
  simp only [mem_image, mem_univ, true_and, List.mem_toFinset, List.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, natCol_val _ a⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, (natCol_val _ ⟨a, ha⟩).symm⟩

theorem ofFn_rcolOf (M : Mat r) (q : Fin r → ℕ) :
    List.ofFn (rcolOf M q) = tab r (rankBy (natCol (Pieces.loopCol M q)) (List.range r)) := by
  rw [ofFn_eq_tab_natCol]
  refine tab_congr fun i hi => ?_
  rw [show i = (⟨i, hi⟩ : Fin r).val from rfl, natCol_val, rcolOf_eq_rankBy]

end PieceEdges

end GraphLinear.PhasesMachine
