import GraphLinear.Refine.Records
import GraphLinear.Refine.RefineBy

/-!
# Building records from cells and column groups

Tools for the deterministic extractions of lem::start and lem::square.

* Unions of lists of groups: the union of a grouping has the sum of the sizes as its size.
* Greedy grouping: whole cells of size at most `n / z`, taken in a fixed order, are accumulated
  into groups that close as soon as they reach `n / z`; the closed groups have sizes in
  `[n/z, 2n/z]` and the leftover has fewer than `n / z` vertices.
* Big cells: the cells of size greater than `n / a` number at most `a`.
* Records: a set `B` of vertices whose colours take at most `a` values and a grouping of at most
  `b` nonempty groups avoiding `B` are written as a record `[n] → {blank} ⊔ [a] ⊔ [b]`; the
  recorded cells are the colour classes of `B`, so the derived pairs have equal colours, and the
  recorded groups are the given groups.
-/

namespace GraphLinear.Refine

open Finset

variable {n : ℕ}

/-! ### Unions of lists of groups -/

@[simp] theorem groupUnion_nil : groupUnion ([] : List (Finset (Fin n))) = ∅ := rfl

@[simp] theorem groupUnion_cons (g : Finset (Fin n)) (gs : List (Finset (Fin n))) :
    groupUnion (g :: gs) = g ∪ groupUnion gs := rfl

theorem groupUnion_append (gs hs : List (Finset (Fin n))) :
    groupUnion (gs ++ hs) = groupUnion gs ∪ groupUnion hs := by
  induction gs with
  | nil => simp
  | cons g gs ih => rw [List.cons_append, groupUnion_cons, groupUnion_cons, ih, union_assoc]

theorem subset_groupUnion {gs : List (Finset (Fin n))} {g : Finset (Fin n)} (hg : g ∈ gs) :
    g ⊆ groupUnion gs :=
  fun _ hv => mem_groupUnion.2 ⟨g, hg, hv⟩

theorem groupUnion_subset {gs : List (Finset (Fin n))} {U : Finset (Fin n)}
    (h : ∀ g ∈ gs, g ⊆ U) : groupUnion gs ⊆ U := fun v hv => by
  obtain ⟨g, hg, hvg⟩ := mem_groupUnion.1 hv
  exact h g hg hvg

theorem disjoint_groupUnion {gs : List (Finset (Fin n))} {U : Finset (Fin n)}
    (h : ∀ g ∈ gs, Disjoint U g) : Disjoint U (groupUnion gs) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨g, hg, hvg⟩ := mem_groupUnion.1 hv'
  exact Finset.disjoint_left.1 (h g hg) hv hvg

/-- The union of a grouping has the sum of the sizes of the groups as its size. -/
theorem card_groupUnion {gs : List (Finset (Fin n))} (h : IsGrouping gs) :
    #(groupUnion gs) = (gs.map card).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [IsGrouping, List.pairwise_cons] at h
    rw [groupUnion_cons, card_union_of_disjoint (disjoint_groupUnion h.1), ih h.2, List.map_cons,
      List.sum_cons]

/-- Groups with `m ≤ z |g|` number at most `z |∪ gs| / m`. -/
theorem length_mul_le_of_le {gs : List (Finset (Fin n))} (h : IsGrouping gs) {z m : ℕ}
    (hg : ∀ g ∈ gs, m ≤ z * #g) : gs.length * m ≤ z * #(groupUnion gs) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [IsGrouping, List.pairwise_cons] at h
    rw [groupUnion_cons, card_union_of_disjoint (disjoint_groupUnion h.1), List.length_cons]
    have h1 := ih h.2 fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')
    have h2 := hg g List.mem_cons_self
    calc (gs.length + 1) * m = gs.length * m + m := by ring
      _ ≤ z * #(groupUnion gs) + z * #g := add_le_add h1 h2
      _ = z * (#g + #(groupUnion gs)) := by ring

/-- Groups with `z |g| ≤ M` have `z |∪ gs| ≤ M · #gs`. -/
theorem mul_le_length_mul {gs : List (Finset (Fin n))} (h : IsGrouping gs) {z M : ℕ}
    (hg : ∀ g ∈ gs, z * #g ≤ M) : z * #(groupUnion gs) ≤ gs.length * M := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [IsGrouping, List.pairwise_cons] at h
    rw [groupUnion_cons, card_union_of_disjoint (disjoint_groupUnion h.1), List.length_cons]
    have h1 := ih h.2 fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')
    have h2 := hg g List.mem_cons_self
    calc z * (#g + #(groupUnion gs)) = z * #(groupUnion gs) + z * #g := by ring
      _ ≤ gs.length * M + M := add_le_add h1 h2
      _ = (gs.length + 1) * M := by ring

/-! ### Greedy grouping -/

/-- Greedy grouping with a leftover: pairwise disjoint cells, each with `z |C| ≤ n`, taken in
list order and accumulated into groups closed as soon as `n ≤ z |g|`. The groups and the
leftover consist of whole cells and together cover the cells. -/
private theorem exists_groups_aux (z : ℕ) : ∀ Cs : List (Finset (Fin n)),
    Cs.Pairwise Disjoint → (∀ C ∈ Cs, z * #C ≤ n) →
    ∃ gs : List (Finset (Fin n)), ∃ L : Finset (Fin n), IsGrouping gs ∧
      (∀ g ∈ gs, (∀ C ∈ Cs, C ⊆ g ∨ Disjoint C g) ∧ n ≤ z * #g ∧ z * #g ≤ 2 * n) ∧
      groupUnion gs ∪ L = groupUnion Cs ∧ Disjoint (groupUnion gs) L ∧ z * #L ≤ n ∧
      (∀ C ∈ Cs, C ⊆ L ∨ Disjoint C L)
  | [], _, _ => ⟨[], ∅, List.Pairwise.nil, by simp, by simp, by simp, by simp, by simp⟩
  | C :: Cs, hd, hs => by
    rw [List.pairwise_cons] at hd
    obtain ⟨gs, L, hgs, hg, hU, hdL, hL, hLC⟩ :=
      exists_groups_aux z Cs hd.2 fun C' hC' => hs C' (List.mem_cons_of_mem C hC')
    have hC : z * #C ≤ n := hs C List.mem_cons_self
    have hCU : Disjoint C (groupUnion Cs) := disjoint_groupUnion hd.1
    have hCU' : Disjoint C (groupUnion gs ∪ L) := hU ▸ hCU
    rw [disjoint_union_right] at hCU'
    have hCg : ∀ g ∈ gs, Disjoint C g :=
      fun g hg' => disjoint_of_subset_right (subset_groupUnion hg') hCU'.1
    have hLC' : ∀ C' ∈ C :: Cs, C' ⊆ L ∪ C ∨ Disjoint C' (L ∪ C) := by
      intro C' hC'
      rcases List.mem_cons.1 hC' with rfl | hC'
      · exact Or.inl subset_union_right
      · rcases hLC C' hC' with h | h
        · exact Or.inl (h.trans subset_union_left)
        · exact Or.inr (disjoint_union_right.2 ⟨h, (hd.1 C' hC').symm⟩)
    have hcard : z * #(L ∪ C) ≤ 2 * n := by
      have := card_union_le L C
      nlinarith
    have hU' : groupUnion (C :: Cs) = (L ∪ C) ∪ groupUnion gs := by
      rw [groupUnion_cons, ← hU]
      ext v
      simp only [mem_union]
      tauto
    by_cases hclose : n ≤ z * #(L ∪ C)
    · refine ⟨(L ∪ C) :: gs, ∅, ?_, ?_, ?_, by simp, by simp, by simp⟩
      · rw [IsGrouping, List.pairwise_cons]
        refine ⟨fun g hg' => disjoint_union_left.2 ⟨?_, (hCg g hg')⟩, hgs⟩
        exact disjoint_of_subset_right (subset_groupUnion hg') hdL.symm
      · intro g hg'
        rcases List.mem_cons.1 hg' with h | hgs'
        · rw [h]
          exact ⟨hLC', hclose, hcard⟩
        · refine ⟨fun C' hC' => ?_, (hg g hgs').2⟩
          rcases List.mem_cons.1 hC' with h | hC''
          · rw [h]
            exact Or.inr (hCg g hgs')
          · exact (hg g hgs').1 C' hC''
      · rw [union_empty, groupUnion_cons, hU']
    · refine ⟨gs, L ∪ C, hgs, fun g hg' => ⟨fun C' hC' => ?_, (hg g hg').2⟩, ?_,
        disjoint_union_right.2 ⟨hdL, hCU'.1.symm⟩, by omega, hLC'⟩
      · rcases List.mem_cons.1 hC' with h | hC''
        · rw [h]
          exact Or.inr (hCg g hg')
        · exact (hg g hg').1 C' hC''
      · rw [hU']
        ext v
        simp only [mem_union]
        tauto

/-- Greedy grouping: pairwise disjoint cells, each with `z |C| ≤ n`, are accumulated into
pairwise disjoint groups of whole cells with `n ≤ z |g| ≤ 2n`, which cover all of the cells
except fewer than `n / z` vertices: `z |∪ Cs| ≤ z |∪ gs| + n`. -/
theorem exists_groups (z : ℕ) (Cs : List (Finset (Fin n))) (hd : Cs.Pairwise Disjoint)
    (hs : ∀ C ∈ Cs, z * #C ≤ n) :
    ∃ gs : List (Finset (Fin n)), IsGrouping gs ∧
      (∀ g ∈ gs, g ⊆ groupUnion Cs ∧ (∀ C ∈ Cs, C ⊆ g ∨ Disjoint C g) ∧ n ≤ z * #g ∧
        z * #g ≤ 2 * n) ∧
      z * #(groupUnion Cs) ≤ z * #(groupUnion gs) + n := by
  obtain ⟨gs, L, hgs, hg, hU, hdL, hL, -⟩ := exists_groups_aux z Cs hd hs
  refine ⟨gs, hgs, fun g hg' => ⟨?_, hg g hg'⟩, ?_⟩
  · exact (subset_groupUnion hg').trans (hU ▸ subset_union_left)
  · rw [← hU, card_union_of_disjoint hdL, mul_add]
    omega

/-! ### The cells of a union of cells -/

/-- The cells of `c` that meet `A`, in increasing order of colour. -/
def cellsOf (c : Fin n → ℕ) (A : Finset (Fin n)) : List (Finset (Fin n)) :=
  ((A.image c).sort (· ≤ ·)).map (cell c)

theorem mem_cellsOf {c : Fin n → ℕ} {A : Finset (Fin n)} {C : Finset (Fin n)} :
    C ∈ cellsOf c A ↔ ∃ v ∈ A, C = cellAt c v := by
  rw [cellsOf, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨v, hv, rfl⟩ := mem_image.1 ((mem_sort _).1 hk)
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨c v, (mem_sort _).2 (mem_image_of_mem c hv), rfl⟩

/-- The cells of distinct colours are disjoint. -/
theorem pairwise_disjoint_cellsOf (c : Fin n → ℕ) (A : Finset (Fin n)) :
    (cellsOf c A).Pairwise Disjoint := by
  rw [cellsOf, List.pairwise_map]
  refine (sort_nodup _ _).imp fun {k k'} hkk' => ?_
  rw [Finset.disjoint_left]
  intro v hv hv'
  rw [mem_cell] at hv hv'
  exact hkk' (hv.symm.trans hv')

/-- A union of cells is the union of its cells. -/
theorem groupUnion_cellsOf {c : Fin n → ℕ} {A : Finset (Fin n)} (hA : IsUnionOfCells c A) :
    groupUnion (cellsOf c A) = A := by
  ext v
  rw [mem_groupUnion]
  constructor
  · rintro ⟨C, hC, hvC⟩
    obtain ⟨w, hw, rfl⟩ := mem_cellsOf.1 hC
    exact (hA v w (mem_cellAt.1 hvC)).2 hw
  · intro hv
    exact ⟨cellAt c v, mem_cellsOf.2 ⟨v, hv, rfl⟩, mem_cellAt.2 rfl⟩

/-- A subset of `A` that contains or avoids each cell of `A` is a union of cells. -/
theorem isUnionOfCells_of_cellsOf {c : Fin n → ℕ} {A g : Finset (Fin n)} (hgA : g ⊆ A)
    (hg : ∀ C ∈ cellsOf c A, C ⊆ g ∨ Disjoint C g) : IsUnionOfCells c g := by
  have key : ∀ v w, c v = c w → v ∈ g → w ∈ g := by
    intro v w hvw hv
    have hC : cellAt c v ∈ cellsOf c A := mem_cellsOf.2 ⟨v, hgA hv, rfl⟩
    rcases hg _ hC with h | h
    · exact h (mem_cellAt.2 hvw.symm)
    · exact absurd hv (Finset.disjoint_left.1 h (mem_cellAt.2 rfl))
  exact fun v w hvw => ⟨key v w hvw, key w v hvw.symm⟩

/-- Greedy grouping of the cells of a union `A` of cells, each of size at most `n / z`: pairwise
disjoint groups inside `A`, each a union of cells with `n ≤ z |g| ≤ 2n`, covering all of `A`
except fewer than `n / z` vertices. -/
theorem exists_groups_of_cells {c : Fin n → ℕ} {A : Finset (Fin n)} (hA : IsUnionOfCells c A)
    {z : ℕ} (hs : ∀ v ∈ A, z * #(cellAt c v) ≤ n) :
    ∃ gs : List (Finset (Fin n)), IsGrouping gs ∧
      (∀ g ∈ gs, g ⊆ A ∧ IsUnionOfCells c g ∧ n ≤ z * #g ∧ z * #g ≤ 2 * n) ∧
      z * #A ≤ z * #(groupUnion gs) + n := by
  have hs' : ∀ C ∈ cellsOf c A, z * #C ≤ n := by
    intro C hC
    obtain ⟨v, hv, rfl⟩ := mem_cellsOf.1 hC
    exact hs v hv
  obtain ⟨gs, hgs, hg, hcov⟩ := exists_groups z _ (pairwise_disjoint_cellsOf c A) hs'
  rw [groupUnion_cellsOf hA] at hcov hg
  refine ⟨gs, hgs, fun g hg' => ?_, hcov⟩
  obtain ⟨hgA, hgC, h1, h2⟩ := hg g hg'
  exact ⟨hgA, isUnionOfCells_of_cellsOf hgA hgC, h1, h2⟩

/-! ### Big cells -/

/-- The cells of the colours in a set `K` have at most `n` vertices in all. -/
theorem sum_card_cell_le (c : Fin n → ℕ) (K : Finset ℕ) : ∑ k ∈ K, #(cell c k) ≤ n := by
  classical
  have h : ∑ k ∈ K, #(cell c k) = #(univ.filter (c · ∈ K)) := by
    rw [card_eq_sum_card_fiberwise (s := univ.filter (c · ∈ K)) (f := c) (t := K)
      fun v hv => (mem_filter.1 hv).2]
    refine sum_congr rfl fun k hk => ?_
    congr 1
    ext v
    simp only [mem_cell, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ hk, h⟩, fun h => h.2⟩
  rw [h]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- If every vertex of `B` lies in a cell of size greater than `n / a`, the vertices of `B` have
at most `a` colours. -/
theorem card_image_le_of_big {c : Fin n → ℕ} {B : Finset (Fin n)} {a : ℕ}
    (hB : ∀ v ∈ B, n < a * #(cellAt c v)) : #(B.image c) ≤ a := by
  rcases (B.image c).eq_empty_or_nonempty with h | h
  · rw [h, card_empty]
    exact Nat.zero_le a
  · have hlt : ∑ _k ∈ B.image c, n < ∑ k ∈ B.image c, a * #(cell c k) := by
      refine sum_lt_sum_of_nonempty h fun k hk => ?_
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hk
      exact hB v hv
    rw [sum_const, smul_eq_mul, ← mul_sum] at hlt
    have := Nat.mul_le_mul_left a (sum_card_cell_le c (B.image c))
    have h2 : #(B.image c) * n < a * n := lt_of_lt_of_le hlt this
    exact (Nat.lt_of_mul_lt_mul_right h2).le

/-! ### Records -/

section Records

variable {a b : ℕ}

/-- A vertex lies in at most one group of a grouping. -/
private theorem eq_of_mem_get {gs : List (Finset (Fin n))} (hgs : IsGrouping gs)
    {i j : Fin gs.length} {v : Fin n} (hi : v ∈ gs.get i) (hj : v ∈ gs.get j) : i = j := by
  by_contra hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact Finset.disjoint_left.1 (List.pairwise_iff_get.1 hgs i j h) hi hj
  · exact Finset.disjoint_left.1 (List.pairwise_iff_get.1 hgs j i h) hj hi

open Classical in
/-- Writing a set `B` of vertices whose colours take at most `a` values, and at most `b`
nonempty pairwise disjoint groups avoiding `B`, as a record: the recorded cells are the colour
classes of `B` (so the derived pairs have equal colours and the recorded cells have `|B|`
vertices in all) and the recorded groups are the given groups. -/
theorem exists_record (col : Fin n → ℕ) (B : Finset (Fin n)) (hB : #(B.image col) ≤ a)
    (gs : List (Finset (Fin n))) (hgs : IsGrouping gs) (hne : ∀ g ∈ gs, g.Nonempty)
    (hlen : gs.length ≤ b) (hdisj : ∀ g ∈ gs, Disjoint B g) :
    ∃ r : Fin n → Option (Fin a ⊕ Fin b),
      (∀ xy ∈ recPairs r, xy.1 ∈ B ∧ xy.2 ∈ B ∧ col xy.1 = col xy.2) ∧
      (∀ C ∈ recCells r, C.Nonempty → ∃ v ∈ B, C = B.filter (col · = col v)) ∧
      ((recCells r).map card).sum = #B ∧ recGroups r = gs := by
  set K := B.image col with hK
  have hidx : ∀ v ∈ B, Rank.rankIn K (col v) < a := fun v hv =>
    (Rank.rankIn_lt_card (mem_image_of_mem col hv)).trans_le hB
  let gi : Fin n → Option (Fin gs.length) := fun v =>
    if h : ∃ j : Fin gs.length, v ∈ gs.get j then some h.choose else none
  have hgi : ∀ v (j : Fin gs.length), gi v = some j ↔ v ∈ gs.get j := by
    intro v j
    simp only [gi]
    split_ifs with h
    · rw [Option.some.injEq]
      exact ⟨fun hj => hj ▸ h.choose_spec, fun hj => eq_of_mem_get hgs h.choose_spec hj⟩
    · exact ⟨fun h' => absurd h' (by simp), fun hj => absurd ⟨j, hj⟩ h⟩
  let r : Fin n → Option (Fin a ⊕ Fin b) := fun v =>
    if hv : v ∈ B then some (Sum.inl ⟨Rank.rankIn K (col v), hidx v hv⟩)
    else (gi v).map fun j => Sum.inr (Fin.castLE hlen j)
  have hrl : ∀ v (i : Fin a), r v = some (Sum.inl i) ↔ v ∈ B ∧ Rank.rankIn K (col v) = i := by
    intro v i
    simp only [r]
    split_ifs with hv
    · simp [Fin.ext_iff, hv]
    · simp [hv]
  have hrr : ∀ v (j : Fin b), r v = some (Sum.inr j) ↔
      ∃ h : j.val < gs.length, v ∈ gs.get ⟨j, h⟩ := by
    intro v j
    simp only [r]
    split_ifs with hv
    · simp only [Option.some.injEq, reduceCtorEq, false_iff, not_exists]
      intro h hvg
      exact Finset.disjoint_left.1 (hdisj _ (List.get_mem gs _)) hv hvg
    · simp only [Option.map_eq_some_iff, Sum.inr.injEq]
      constructor
      · rintro ⟨j', hj', rfl⟩
        exact ⟨j'.isLt, (hgi v j').1 hj'⟩
      · rintro ⟨h, hvg⟩
        exact ⟨⟨j, h⟩, (hgi v _).2 hvg, rfl⟩
  have hclass : ∀ i : Fin a,
      classOf r (Sum.inl i) = B.filter (fun v => Rank.rankIn K (col v) = i) := by
    intro i
    ext v
    simp only [classOf, mem_filter, mem_univ, true_and, hrl]
  refine ⟨r, fun xy hxy => ?_, fun C hC hne' => ?_, ?_, ?_⟩
  · obtain ⟨i, h1, h2⟩ := recPairs_mem hxy
    rw [hrl] at h1 h2
    refine ⟨h1.1, h2.1, ?_⟩
    exact (Rank.rankIn_inj (mem_image_of_mem col h1.1) (mem_image_of_mem col h2.1)).1
      (h1.2.trans h2.2.symm)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hC
    obtain ⟨v, hv⟩ := hne'
    rw [hclass, mem_filter] at hv
    refine ⟨v, hv.1, ?_⟩
    rw [hclass]
    ext w
    simp only [mem_filter]
    refine and_congr_right fun hw => ?_
    rw [← hv.2]
    exact Rank.rankIn_inj (mem_image_of_mem col hw) (mem_image_of_mem col hv.1)
  · rw [sum_card_recCells, card_eq_sum_card_fiberwise (f := fun v => Rank.rankIn K (col v))
      (t := range a) fun v hv => mem_range.2 (hidx v hv), ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by rw [hclass]
  · have hmap : (List.finRange b).map (fun j => classOf r (Sum.inr j)) =
        gs ++ List.replicate (b - gs.length) ∅ := by
      refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
      rw [List.getElem_map, List.getElem_finRange]
      have hj : j < b := by simpa using h1
      by_cases hjl : j < gs.length
      · rw [List.getElem_append_left hjl]
        ext v
        simp only [classOf, mem_filter, mem_univ, true_and, hrr, Fin.cast_mk]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hjl, h⟩⟩
      · rw [List.getElem_append_right (by omega), List.getElem_replicate]
        ext v
        simp only [classOf, mem_filter, mem_univ, true_and, hrr, Fin.cast_mk]
        exact ⟨fun ⟨h, _⟩ => absurd h hjl, fun h => absurd h (Finset.notMem_empty v)⟩
    rw [recGroups, hmap, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2,
      List.append_nil]
    · intro g hg
      rw [List.eq_of_mem_replicate hg]
      simp
    · intro g hg
      simpa using hne g hg

end Records

/-! ### Equal colours after a full round -/

/-- The neighbour colours in all of `[n]` are the neighbour colours. -/
theorem nbrColoursIn_univ (G : Graph n) (c : Fin n → ℕ) (v : Fin n) :
    nbrColoursIn G c univ v = nbrColours G c v := by
  rw [nbrColoursIn, nbrColours, filter_true_of_mem fun _ _ => mem_univ _]

/-- Equal colours after a full round give equal numbers of neighbours in every union of old
cells. -/
theorem nbrCount_eq_of_refine_eq {G : Graph n} {c : Fin n → ℕ} {U : Finset (Fin n)}
    (hU : IsUnionOfCells c U) {v w : Fin n} (h : refine G c v = refine G c w) :
    nbrCount G U v = nbrCount G U w := by
  rw [nbrCount_eq_countP hU (subset_univ U), nbrCount_eq_countP hU (subset_univ U),
    nbrColoursIn_univ, nbrColoursIn_univ, ((refine_eq_iff G c v w).1 h).2]

end GraphLinear.Refine
