import GraphLinear.Propagation.Steps
import GraphLinear.Refine.Cost

/-!
# The work of the propagation phase and the invariants compared with a second graph

propagation lem::active, the counting. The batches of distinct steps are disjoint, so the degree
terms of all steps add up to at most `2 m`, and the work of the `b` steps is at most
`b + ∑_{i<b} |S_{i-1}| + 2 m` on every graph.

In compare mode a second graph `H` is run against the record of `G`: the ordered cell sizes
after the selection and after each step (`propRecord`), and the order histogram of the
components handed to the completion. Equal entries give active sets of equal size, so the work
of the first `k` steps on `H` is bounded by the active sizes of `G` as soon as the entries below
`k` agree; equal records give equal active sums, and equal histograms give equal component
costs.

The alphabets of the counting sorts of the machine: the colours of the selection phase are
`0, …, k - 1` and hence below `n` (`selection_image`, `selection_lt`), the local ranks of a step
are below the size of the new active set (`colAt_lt`), and the colours handed to the
completion are below `n` (`coloursIn_residualInput`). The positions of the neighbours in a
batch are increasing and below its length (`pairwise_positionsIn`, `lt_of_mem_positionsIn`).
-/

namespace GraphLinear.Propagation

open Finset Scales GraphLinear.Refine
open scoped Classical

variable {n : ℕ} {G H : Graph n} {c c' : Fin n → ℕ}

/-! ### The compared invariants -/

/-- The first entry of the record is the list of cell sizes of the selection record. -/
theorem cellSizesOn_univ (d : Fin n → ℕ) : cellSizesOn univ d = cellSizeList d := rfl

/-- The ordered cell sizes on `S` add up to `|S|`. -/
theorem sum_cellSizesOn (S : Finset (Fin n)) (d : Fin n → ℕ) : (cellSizesOn S d).sum = #S := by
  rw [cellSizesOn, ← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset,
    card_eq_sum_card_image d S]

/-- lem::active, compare mode: when the ordered cell sizes after step `k` agree, the two graphs
have active sets of the same size (the active lengths of the next step agree). -/
theorem card_Sset_eq_of_cellSizesOn_eq {k : ℕ}
    (h : cellSizesOn (Sset H c' k) (colAt H c' k) = cellSizesOn (Sset G c k) (colAt G c k)) :
    #(Sset H c' k) = #(Sset G c k) := by
  rw [← sum_cellSizesOn, h, sum_cellSizesOn]

/-- lem::active, compare mode: equal records give equal active sums. -/
theorem activeSum_eq_of_propRecord_eq (h : propRecord H c' = propRecord G c) :
    activeSum H c' = activeSum G c := by
  unfold activeSum
  refine sum_congr rfl fun k hk => card_Sset_eq_of_cellSizesOn_eq ?_
  have hk' : k ∈ List.range (b n + 1) := List.mem_range.2 (by rw [mem_range] at hk; omega)
  exact List.map_inj_left.1 h k hk'

/-- Agreeing prefixes of the records give agreeing entries. -/
theorem cellSizesOn_eq_of_propRecord_take {k : ℕ}
    (h : (propRecord H c').take k = (propRecord G c).take k) {i : ℕ} (hi : i < k)
    (hib : i ≤ b n) :
    cellSizesOn (Sset H c' i) (colAt H c' i) = cellSizesOn (Sset G c i) (colAt G c i) := by
  have e1 : ((propRecord H c').take k)[i]? = ((propRecord G c).take k)[i]? := by rw [h]
  rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi] at e1
  simpa [propRecord, List.getElem?_map, List.getElem?_range (show i < b n + 1 by omega)] using e1

/-- The component cost is read from the component order histogram. -/
theorem componentCost_eq_histogram (f : ℕ → ℕ) (G : Graph n) (I : Residual.Input n) :
    Residual.componentCost f G I = ((Residual.histogram G I).map f).sum := by
  rw [Residual.componentCost, Residual.histogram, Multiset.map_map]
  rfl

/-- lem::active, compare mode: equal histograms give equal sums of the local time bounds. -/
theorem componentCost_eq_of_histogram_eq (f : ℕ → ℕ) {I I' : Residual.Input n}
    (h : Residual.histogram H I' = Residual.histogram G I) :
    Residual.componentCost f H I' = Residual.componentCost f G I := by
  rw [componentCost_eq_histogram, componentCost_eq_histogram, h]

/-! ### Counting the active work -/

/-- The batches `A_i` of distinct steps are disjoint. -/
theorem pairwiseDisjoint_batchSet (G : Graph n) (c : Fin n → ℕ) (N : ℕ) :
    ((range N : Finset ℕ) : Set ℕ).PairwiseDisjoint (batchSet G c) := by
  have key : ∀ i i', i < i' → Disjoint (batchSet G c i) (batchSet G c i') := by
    intro i i' h
    refine disjoint_left.2 fun x hx hx' => ?_
    rw [batchSet, mem_sdiff] at hx hx'
    exact hx.2 (Sset_antitone G c (show i + 1 ≤ i' by omega) hx'.1)
  intro i _ i' _ hii'
  rcases lt_or_gt_of_ne hii' with h | h
  · exact key i i' h
  · exact (key i' i h).symm

/-- lem::active: the batches are disjoint, so the degree terms of all steps sum to at most
`2 m`. -/
theorem sum_batch_deg_le (G : Graph n) (c : Fin n → ℕ) (N : ℕ) :
    ∑ i ∈ range N, ∑ x ∈ batchSet G c i, deg G x ≤ 2 * Input.edgeCount G := by
  rw [← sum_biUnion (pairwiseDisjoint_batchSet G c N), ← sum_deg_eq]
  exact sum_le_sum_of_subset (subset_univ _)

/-- lem::active, the counting: the work of the `b` steps is at most `b + ∑_{i<b} |S_{i-1}| + 2m`.
Together with the final naming (`O(n)`) and the completion (`O(n + m)` plus the local calls)
this is the bound `O(n + m + ∑_{i<b} |S_{i-1}|) + ∑_T f(|T|)` of the outline. -/
theorem sum_stepWork_le (G : Graph n) (c : Fin n → ℕ) :
    ∑ i ∈ range (b n), stepWork G c i ≤ b n + activeSum G c + 2 * Input.edgeCount G := by
  unfold stepWork activeSum
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
  have := sum_batch_deg_le G c (b n)
  omega

/-- lem::active, compare mode, prefix form: if the ordered cell sizes of a second graph `H` agree
with those of `G` before each of the first `k` steps, the work of these steps on `H` is at most
`k + ∑_{i<k} |S_{i-1}(G)| + 2 m_H`. -/
theorem sum_stepWork_le_of_cellSizesOn_eq {k : ℕ}
    (h : ∀ i < k, cellSizesOn (Sset H c' i) (colAt H c' i) =
      cellSizesOn (Sset G c i) (colAt G c i)) :
    ∑ i ∈ range k, stepWork H c' i ≤ k + ∑ i ∈ range k, #(Sset G c i) + 2 * Input.edgeCount H := by
  unfold stepWork
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
  have h1 := sum_batch_deg_le H c' k
  have h2 : ∑ i ∈ range k, #(Sset H c' i) = ∑ i ∈ range k, #(Sset G c i) :=
    sum_congr rfl fun i hi => card_Sset_eq_of_cellSizesOn_eq (h i (mem_range.1 hi))
  omega

/-- lem::active, compare mode, prefix form on the records: if the first `k ≤ b + 1` entries of
the records agree, the work of the first `k` steps on `H` is at most
`k + ∑_{i<k} |S_{i-1}(G)| + 2 m_H`. -/
theorem sum_stepWork_le_of_propRecord_take {k : ℕ} (hk : k ≤ b n + 1)
    (h : (propRecord H c').take k = (propRecord G c).take k) :
    ∑ i ∈ range k, stepWork H c' i ≤ k + ∑ i ∈ range k, #(Sset G c i) + 2 * Input.edgeCount H :=
  sum_stepWork_le_of_cellSizesOn_eq fun i hi =>
    cellSizesOn_eq_of_propRecord_take h hi (by omega)

/-- The active sum is `n` plus the sizes of `S_0, …, S_{b-2}`; it is at most `n` plus the sum of
the sizes of `S_0, …, S_{b-1}`. -/
theorem activeSum_le (G : Graph n) (c : Fin n → ℕ) :
    activeSum G c ≤ n + ∑ i ∈ range (b n), #(Sset G c (i + 1)) := by
  unfold activeSum
  calc ∑ k ∈ range (b n), #(Sset G c k) ≤ ∑ k ∈ range (b n + 1), #(Sset G c k) :=
        sum_le_sum_of_subset (range_subset_range.2 (Nat.le_succ _))
    _ = _ := by rw [sum_range_succ', Sset_zero, card_univ, Fintype.card_fin, add_comm]

/-! ### Alphabets -/

/-- The local ranks of a step are below the size of the new active set (the alphabet of the
counting sorts of records lem::lists). -/
theorem colAt_lt (G : Graph n) (c : Fin n → ℕ) (k : ℕ) {v : Fin n} (hv : v ∈ Sset G c (k + 1)) :
    colAt G c (k + 1) v < #(Sset G c (k + 1)) := by
  set s := stateAt G c k
  have hS : Sset G c (k + 1) = s.kept := by rw [Sset, stateAt_succ]; rfl
  rw [colAt_succ]
  rw [hS] at hv ⊢
  exact (Rank.rankIn_lt_card (mem_image_of_mem _ hv)).trans_le card_image_le

/-- The colours handed to the completion are below `n` on the remaining vertices. -/
theorem coloursIn_residualInput (G : Graph n) (c : Fin n → ℕ) :
    Residual.ColoursIn (residualInput G c) := by
  intro v hv
  rw [rest_residualInput, finalSet_eq] at hv
  obtain ⟨k, hk⟩ : ∃ k, b n = k + 1 := ⟨b n - 1, by have := one_le_b n; omega⟩
  show colAt G c (b n) v < n
  rw [hk] at hv ⊢
  exact (colAt_lt G c k (Sset_succ_subset G c _ hv)).trans_le
    ((card_le_univ _).trans_eq (Fintype.card_fin n))

/-- The dense ranks of a family are `0, …, k - 1` with `k` the number of distinct values. -/
theorem image_denseRank {β ι : Type*} [LinearOrder β] [Fintype ι] (x : ι → β) :
    univ.image (Rank.denseRank x) = range #(univ.image x) := by
  refine eq_of_subset_of_card_le (fun r hr => ?_) ?_
  · obtain ⟨v, -, rfl⟩ := mem_image.1 hr
    exact mem_range.2 (Rank.denseRank_lt_card_image x v)
  · have h : univ.image (Rank.denseRank x) =
        (univ.image x).image (Rank.rankIn (univ.image x)) := by
      rw [image_image]
      rfl
    rw [card_range, h, card_image_of_injOn fun a ha b hb hab => (Rank.rankIn_inj ha hb).1 hab]

/-- The selection loop keeps the colours an initial segment of the naturals. -/
theorem selectFrom_image (G : Graph n) (c : Fin n → ℕ) (z : ℕ) {d : Fin n → ℕ}
    (hc : univ.image c = range #(univ.image c)) (h : (selectFrom G c z).1 = some d) :
    univ.image d = range #(univ.image d) := by
  by_cases hT : SizeTest c z
  · by_cases hnz : n ≤ z
    · rw [selectFrom_of_le hT hnz, Option.some.injEq] at h
      subst h
      exact hc
    · by_cases hz1 : z ≤ 1
      · rw [selectFrom_of_le_one hT hnz hz1] at h
        exact absurd h (by simp)
      · cases hA : selectCells G c z with
        | none =>
          rw [selectFrom_of_selectCells_none hT hnz hz1 hA] at h
          exact absurd h (by simp)
        | some A =>
          rw [selectFrom_of_selectCells_some hT hnz hz1 hA] at h
          refine selectFrom_image G (refineBy G c A) (min n (z ^ 2)) ?_ h
          rw [image_refineBy, card_range]
  · rw [selectFrom_of_not_sizeTest hT] at h
    exact absurd h (by simp)
termination_by n - z
decreasing_by
  have h2 : z * 2 ≤ z ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left z (by omega)
  omega

/-- The colours of the selection phase are `0, …, k - 1` for the number `k` of its cells. -/
theorem selection_image {G : Graph n} {c : Fin n → ℕ} (h : selection G = some c) :
    univ.image c = range #(univ.image c) := by
  refine selectFrom_image G (rounds G 2) (startScale n) ?_ h
  rw [rounds_succ, refine, image_denseRank, card_range]

/-- The colours of the selection phase are below `n` (the alphabet of the first step). -/
theorem selection_lt {G : Graph n} {c : Fin n → ℕ} (h : selection G = some c) (v : Fin n) :
    c v < n := by
  have hv : c v ∈ univ.image c := mem_image_of_mem c (mem_univ v)
  rw [selection_image h, mem_range] at hv
  exact hv.trans_le ((card_image_le).trans_eq (by rw [card_univ, Fintype.card_fin]))

end GraphLinear.Propagation
