import GraphLinear.Random.Flips
import GraphLinear.Random.Signed
import GraphLinear.Refine.ClassSize
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# Records of cells and column groups, and pair blocks

The probability arguments of lem::start and lem::square take a union bound over records: maps
`r : [n] → {blank} ⊔ [a] ⊔ [b]` that mark `a` cells and `b` column groups. There are
`(a + b + 1)ⁿ` of them. A fixed rule derives pairs from a record: consecutive vertices in index
order within each recorded cell, the cells taken in index order; the groups are the nonempty
group classes. The derived pairs are vertex-disjoint pairs of distinct vertices, the groups are
pairwise disjoint and avoid the endpoints, and at most one vertex of each recorded cell is left
unpaired.

The pair block of a pair `(x, y)` and a vertex set `U` consists of the pairs `{x, u}` and
`{y, u}` with `u ∈ U`. After flips `F` of a template `T`, the number of neighbours of `x ∉ U` in
`U` is the template count plus a signed count of the flips in the star block of `x` and `U`.
-/

namespace GraphLinear.Refine

open Finset GraphLinear.Random
open scoped symmDiff

variable {n : ℕ}

/-! ### Consecutive pairs -/

/-- Consecutive pairs of a list: `[v₀, v₁, v₂, v₃, …] ↦ [(v₀, v₁), (v₂, v₃), …]`; a last
unpaired element is dropped. -/
def consecPairs {α : Type*} : List α → List (α × α)
  | x :: y :: t => (x, y) :: consecPairs t
  | _ => []

/-- The endpoints of the consecutive pairs, in order, form a sublist of the list. -/
theorem consecPairs_flatMap_sublist {α : Type*} :
    ∀ l : List α, ((consecPairs l).flatMap (fun xy => [xy.1, xy.2])).Sublist l
  | [] => by simp [consecPairs]
  | [_] => by simp [consecPairs]
  | x :: y :: t => by
    simp only [consecPairs, List.flatMap_cons, List.cons_append, List.nil_append]
    exact ((consecPairs_flatMap_sublist t).cons_cons y).cons_cons x

/-- Half of the elements are paired. -/
theorem length_consecPairs {α : Type*} : ∀ l : List α, (consecPairs l).length = l.length / 2
  | [] => by simp [consecPairs]
  | [_] => by simp [consecPairs]
  | x :: y :: t => by
    simp only [consecPairs, List.length_cons, length_consecPairs t]
    omega

theorem mem_of_mem_consecPairs {α : Type*} {l : List α} {xy : α × α}
    (h : xy ∈ consecPairs l) : xy.1 ∈ l ∧ xy.2 ∈ l := by
  have hs := (consecPairs_flatMap_sublist l).subset
  exact ⟨hs (List.mem_flatMap.2 ⟨xy, h, by simp⟩), hs (List.mem_flatMap.2 ⟨xy, h, by simp⟩)⟩

/-- A list of pairs has twice as many endpoints, counted with multiplicity. -/
theorem length_flatMap_pairs {α : Type*} (prs : List (α × α)) :
    (prs.flatMap (fun xy => [xy.1, xy.2])).length = 2 * prs.length := by
  induction prs with
  | nil => simp
  | cons xy prs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    ring

/-! ### Records -/

/-- The vertices with record value `some i`. -/
def classOf {ι : Type*} [DecidableEq ι] (r : Fin n → Option ι) (i : ι) : Finset (Fin n) :=
  univ.filter (fun v => r v = some i)

section Records

variable {a b : ℕ}

/-- The recorded cells of a record `r : [n] → {blank} ⊔ [a] ⊔ [b]`: the classes `Sum.inl i`, in
increasing order of `i`. -/
def recCells (r : Fin n → Option (Fin a ⊕ Fin b)) : List (Finset (Fin n)) :=
  (List.finRange a).map (fun i => classOf r (Sum.inl i))

/-- The recorded column groups: the nonempty classes `Sum.inr j`, in increasing order of
`j`. -/
def recGroups (r : Fin n → Option (Fin a ⊕ Fin b)) : List (Finset (Fin n)) :=
  ((List.finRange b).map (fun j => classOf r (Sum.inr j))).filter (fun g => decide g.Nonempty)

/-- The pairs derived from a record by the fixed rule: consecutive vertices in index order
within each recorded cell, the cells taken in index order. -/
def recPairs (r : Fin n → Option (Fin a ⊕ Fin b)) : List (Fin n × Fin n) :=
  (recCells r).flatMap (fun C => consecPairs C.sort)

/-- The endpoints of a list of pairs. -/
def endpoints (prs : List (Fin n × Fin n)) : Finset (Fin n) :=
  (prs.flatMap (fun xy => [xy.1, xy.2])).toFinset

/-- The union of a list of groups. -/
def groupUnion (gs : List (Finset (Fin n))) : Finset (Fin n) := gs.foldr (· ∪ ·) ∅

/-- The pairs are vertex-disjoint and each consists of two distinct vertices. -/
def IsPairing (prs : List (Fin n × Fin n)) : Prop :=
  (prs.flatMap (fun xy => [xy.1, xy.2])).Nodup

/-- The groups are pairwise disjoint. -/
def IsGrouping (gs : List (Finset (Fin n))) : Prop := gs.Pairwise Disjoint

/-- There are `(a + b + 1)^n` records. -/
theorem card_record : Fintype.card (Fin n → Option (Fin a ⊕ Fin b)) = (a + b + 1) ^ n := by
  simp

/-- A prefix of a pairing is a pairing. -/
theorem IsPairing.take {prs : List (Fin n × Fin n)} (h : IsPairing prs) (k : ℕ) :
    IsPairing (prs.take k) :=
  h.sublist ((List.take_sublist k prs).flatMap _)

theorem mem_groupUnion {gs : List (Finset (Fin n))} {v : Fin n} :
    v ∈ groupUnion gs ↔ ∃ g ∈ gs, v ∈ g := by
  unfold groupUnion
  induction gs with
  | nil => simp
  | cons g gs ih => simp [ih]

/-- The endpoints of the derived pairs are recorded in cells. -/
theorem exists_of_mem_endpoints_recPairs {r : Fin n → Option (Fin a ⊕ Fin b)} {v : Fin n}
    (hv : v ∈ endpoints (recPairs r)) : ∃ i, r v = some (Sum.inl i) := by
  unfold endpoints recPairs at hv
  rw [List.mem_toFinset, List.flatMap_assoc, List.mem_flatMap] at hv
  obtain ⟨C, hC, hvC⟩ := hv
  have h := (consecPairs_flatMap_sublist _).subset hvC
  rw [Finset.mem_sort] at h
  unfold recCells at hC
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hC
  exact ⟨i, (mem_filter.1 h).2⟩

/-- The vertices of the recorded groups are recorded in groups. -/
theorem exists_of_mem_groupUnion_recGroups {r : Fin n → Option (Fin a ⊕ Fin b)} {v : Fin n}
    (hv : v ∈ groupUnion (recGroups r)) : ∃ j, r v = some (Sum.inr j) := by
  obtain ⟨g, hg, hvg⟩ := mem_groupUnion.1 hv
  unfold recGroups at hg
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hg).1
  exact ⟨j, (mem_filter.1 hvg).2⟩

/-- The derived pairs form a pairing. -/
theorem isPairing_recPairs (r : Fin n → Option (Fin a ⊕ Fin b)) : IsPairing (recPairs r) := by
  unfold IsPairing recPairs
  rw [List.flatMap_assoc, List.nodup_flatMap]
  refine ⟨fun C _ => (Finset.sort_nodup C _).sublist (consecPairs_flatMap_sublist _), ?_⟩
  unfold recCells
  rw [List.pairwise_map]
  refine (List.nodup_finRange a).imp fun {i j} hij => ?_
  intro v hv hv'
  have h1 := (consecPairs_flatMap_sublist _).subset hv
  have h2 := (consecPairs_flatMap_sublist _).subset hv'
  rw [Finset.mem_sort, classOf, mem_filter] at h1 h2
  exact hij (Sum.inl_injective (Option.some_injective _ (h1.2.symm.trans h2.2)))

/-- The recorded groups form a grouping. -/
theorem isGrouping_recGroups (r : Fin n → Option (Fin a ⊕ Fin b)) :
    IsGrouping (recGroups r) := by
  unfold IsGrouping recGroups
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_map]
  refine (List.nodup_finRange b).imp fun {i j} hij => ?_
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [classOf, mem_filter, mem_univ, true_and] at hv hv'
  exact hij (Sum.inr_injective (Option.some_injective _ (hv.symm.trans hv')))

/-- The endpoints of the derived pairs avoid the recorded groups. -/
theorem disjoint_endpoints_groupUnion (r : Fin n → Option (Fin a ⊕ Fin b)) :
    Disjoint (endpoints (recPairs r)) (groupUnion (recGroups r)) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨i, hi⟩ := exists_of_mem_endpoints_recPairs hv
  obtain ⟨j, hj⟩ := exists_of_mem_groupUnion_recGroups hv'
  rw [hi] at hj
  exact Sum.inl_ne_inr (Option.some_injective _ hj)

/-- Both vertices of a derived pair lie in the same recorded cell. -/
theorem recPairs_mem {r : Fin n → Option (Fin a ⊕ Fin b)} {xy : Fin n × Fin n}
    (h : xy ∈ recPairs r) : ∃ i, r xy.1 = some (Sum.inl i) ∧ r xy.2 = some (Sum.inl i) := by
  unfold recPairs at h
  obtain ⟨C, hC, hxy⟩ := List.mem_flatMap.1 h
  obtain ⟨h1, h2⟩ := mem_of_mem_consecPairs hxy
  unfold recCells at hC
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hC
  rw [Finset.mem_sort] at h1 h2
  exact ⟨i, (mem_filter.1 h1).2, (mem_filter.1 h2).2⟩

/-- The derived pairs have twice as many endpoints. -/
theorem two_mul_length_recPairs (r : Fin n → Option (Fin a ⊕ Fin b)) :
    2 * (recPairs r).length = #(endpoints (recPairs r)) := by
  unfold endpoints
  rw [List.toFinset_card_of_nodup (isPairing_recPairs r), length_flatMap_pairs]

/-- The number of derived pairs, cell by cell. -/
theorem length_recPairs (r : Fin n → Option (Fin a ⊕ Fin b)) :
    (recPairs r).length = ∑ i : Fin a, #(classOf r (Sum.inl i)) / 2 := by
  rw [recPairs, List.length_flatMap, recCells, List.map_map, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, length_consecPairs, Finset.length_sort]

theorem sum_card_recCells (r : Fin n → Option (Fin a ⊕ Fin b)) :
    ((recCells r).map Finset.card).sum = ∑ i : Fin a, #(classOf r (Sum.inl i)) := by
  rw [recCells, List.map_map, Fin.sum_univ_def]
  rfl

/-- At most one vertex of each recorded cell is left unpaired. -/
theorem sum_card_recCells_le (r : Fin n → Option (Fin a ⊕ Fin b)) :
    ((recCells r).map Finset.card).sum ≤ #(endpoints (recPairs r)) + a := by
  rw [← two_mul_length_recPairs, length_recPairs, sum_card_recCells, mul_sum]
  calc ∑ i : Fin a, #(classOf r (Sum.inl i))
      ≤ ∑ i : Fin a, (2 * (#(classOf r (Sum.inl i)) / 2) + 1) :=
        sum_le_sum fun i _ => by omega
    _ = ∑ i : Fin a, 2 * (#(classOf r (Sum.inl i)) / 2) + a := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- In recorded cells with at least two vertices, at least half of the vertices are paired. -/
theorem sum_card_recCells_le_two_mul (r : Fin n → Option (Fin a ⊕ Fin b))
    (h : ∀ C ∈ recCells r, C.Nonempty → 2 ≤ #C) :
    ((recCells r).map Finset.card).sum ≤ 2 * #(endpoints (recPairs r)) := by
  rw [← two_mul_length_recPairs, length_recPairs, sum_card_recCells, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hC : classOf r (Sum.inl i) ∈ recCells r :=
    List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
  rcases (classOf r (Sum.inl i)).eq_empty_or_nonempty with h0 | h0
  · rw [h0, card_empty]
    omega
  · have := h _ hC h0
    omega

end Records

/-! ### Pair blocks -/

/-- The block of a pair `(x, y)` and a vertex set `U`: the pairs `{x, u}` and `{y, u}`,
`u ∈ U`. -/
def pairStarBlock (x y : Fin n) (U : Finset (Fin n)) : Graph n := starBlock x U ⊔ starBlock y U

open Classical in
/-- The effect of a flip of the pair `e` on the template `T`: `-1` on an edge of `T`, `+1` on
a non-edge. -/
noncomputable def flipSign (T : Graph n) (e : Sym2 (Fin n)) : ℤ :=
  if e ∈ T.edgeSet then -1 else 1

theorem mem_edgeSet_starBlock {x : Fin n} {U : Finset (Fin n)} (hx : x ∉ U) {e : Sym2 (Fin n)} :
    e ∈ (starBlock x U).edgeSet ↔ ∃ w ∈ U, e = s(x, w) := by
  rw [starBlock, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨w, hw, rfl⟩ := h
  rw [Sym2.mem_diagSet, Sym2.mk_isDiag_iff]
  exact fun hxw => hx (hxw ▸ hw)

/-- After the flips `F`, the number of neighbours of `x ∉ U` in `U` is the template count plus a
signed count of the flips in the star block of `x` and `U`. -/
theorem nbrCount_symmDiff (T F : Graph n) {x : Fin n} {U : Finset (Fin n)} (hx : x ∉ U) :
    (nbrCount (T ∆ F) U x : ℤ) = nbrCount T U x + blockSum (starBlock x U) (flipSign T) F := by
  classical
  have hsum : blockSum (starBlock x U) (flipSign T) F =
      ∑ w ∈ U, if F.Adj x w then flipSign T s(x, w) else 0 := by
    rw [blockSum]
    symm
    refine sum_nbij (fun w => s(x, w)) (fun w hw => ?_) (fun w _ w' _ h => ?_)
      (fun e he => ?_) (fun w _ => ?_)
    · rw [SimpleGraph.mem_edgeFinset, mem_edgeSet_starBlock hx]
      exact ⟨w, hw, rfl⟩
    · exact Sym2.congr_right.1 h
    · rw [mem_coe, SimpleGraph.mem_edgeFinset, mem_edgeSet_starBlock hx] at he
      obtain ⟨w, hw, rfl⟩ := he
      exact ⟨w, hw, rfl⟩
    · by_cases h : F.Adj x w <;> simp [h]
  rw [hsum, nbrCount, nbrCount, card_filter, card_filter, Nat.cast_sum, Nat.cast_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases hT : T.Adj x w <;> by_cases hF : F.Adj x w <;> simp [hT, hF, flipSign, symmDiff_adj]

/-- Star blocks of distinct vertices outside `U` are disjoint. -/
theorem disjoint_starBlock {x y : Fin n} (hxy : x ≠ y) {U : Finset (Fin n)} (hx : x ∉ U) :
    Disjoint (starBlock x U) (starBlock y U) := by
  rw [← SimpleGraph.disjoint_edgeSet, Set.disjoint_left]
  intro e he he'
  rw [mem_edgeSet_starBlock hx] at he
  obtain ⟨w, hw, rfl⟩ := he
  rw [starBlock, SimpleGraph.edgeSet_fromEdgeSet] at he'
  obtain ⟨⟨w', hw', h⟩, -⟩ := he'
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hxy h1
  · exact hx (h1 ▸ hw')

/-- The star block of `x` and `U ∌ x` has `|U|` pairs; the pair block has `2|U|` pairs. -/
theorem ncard_edgeSet_pairBlock {x y : Fin n} (hxy : x ≠ y) {U : Finset (Fin n)} (hx : x ∉ U)
    (hy : y ∉ U) : (pairStarBlock x y U).edgeSet.ncard = 2 * #U := by
  rw [pairStarBlock, ncard_edgeSet_sup (disjoint_starBlock hxy hx), ncard_edgeSet_starBlock hx,
    ncard_edgeSet_starBlock hy]
  ring

/-- Pair blocks of vertex-disjoint pairs, both outside `U`, are disjoint. -/
theorem pairwise_disjoint_pairBlock {prs : List (Fin n × Fin n)} (hprs : IsPairing prs)
    {U : Finset (Fin n)} (hU : ∀ xy ∈ prs, xy.1 ∉ U ∧ xy.2 ∉ U) :
    prs.Pairwise (fun xy xy' =>
      Disjoint (pairStarBlock xy.1 xy.2 U) (pairStarBlock xy'.1 xy'.2 U)) := by
  refine List.Pairwise.imp_of_mem (fun {xy xy'} hxy _ hd => ?_) (List.nodup_flatMap.1 hprs).2
  have hne : ∀ a ∈ [xy.1, xy.2], ∀ a' ∈ [xy'.1, xy'.2], a ≠ a' :=
    fun a ha a' ha' h => hd ha (h ▸ ha')
  have h1 := (hU xy hxy).1
  have h2 := (hU xy hxy).2
  rw [pairStarBlock, pairStarBlock, disjoint_sup_left, disjoint_sup_right, disjoint_sup_right]
  refine ⟨⟨disjoint_starBlock ?_ h1, disjoint_starBlock ?_ h1⟩,
    ⟨disjoint_starBlock ?_ h2, disjoint_starBlock ?_ h2⟩⟩ <;>
    exact hne _ (by simp) _ (by simp)

end GraphLinear.Refine
