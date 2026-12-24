import GraphLinear.Refine.Select
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The counting facts of the selection phase

refinement lem::cost, its counting part; no running time occurs here. Fewer than half of the
vertices have degree above `4m / n` (the degree sum is `2m`). Once the colouring refines the
degree partition, a vertex outside the eligible cells lies in a cell larger than `n / z` or has
degree above `4m / n`; so after a passed size test the eligible cells hold at least
`n / 2 - δ n ≥ n / ℓ` vertices and the selection completes, for every `n ≥ 1`. A completed
selection `A` is a union of eligible cells with `n / ℓ ≤ |A| < 2n / ℓ` and degree sum at most
`8m / ℓ` once `z ≥ ℓ`. On every input, including runs that fail, the restricted rounds happen at
scales `ℓ⁶ ≤ z < n`, there are at most `ℓ` of them, and their selected sets have total degree at
most `8m`.
-/

namespace GraphLinear.Refine

open Finset Scales

variable {n : ℕ}

/-! ### Degrees -/

/-- The degree sum is twice the number of edges. -/
theorem sum_deg_eq (G : Graph n) : ∑ v, deg G v = 2 * Input.edgeCount G := by
  classical
  rw [Finset.sum_congr rfl fun v _ => deg_eq_degree G v,
    SimpleGraph.sum_degrees_eq_twice_card_edges, Input.edgeCount, SimpleGraph.edgeFinset,
    Set.ncard_eq_toFinset_card']

/-- lem::cost, proof step 1 (degree sum): at most half of the vertices have degree above
`4m / n`. -/
theorem two_mul_card_highDeg_le (G : Graph n) :
    2 * #(univ.filter (fun v => 4 * Input.edgeCount G < n * deg G v)) ≤ n := by
  set m := Input.edgeCount G
  set Hs := univ.filter (fun v => 4 * m < n * deg G v)
  have h1 : #Hs * (4 * m + 1) ≤ ∑ v ∈ Hs, n * deg G v := by
    rw [card_eq_sum_ones, sum_mul]
    exact sum_le_sum fun v hv => by rw [one_mul]; exact (mem_filter.1 hv).2
  have h2 : ∑ v ∈ Hs, n * deg G v ≤ n * (2 * m) := by
    rw [← sum_deg_eq, mul_sum]
    exact sum_le_sum_of_subset (filter_subset _ _)
  by_contra hc
  push Not at hc
  have h3 : 2 * m * (n + 1) ≤ 2 * m * (2 * #Hs) := Nat.mul_le_mul_left _ hc
  nlinarith

open Classical in
/-- The vertices whose cell is eligible at scale `z`. -/
noncomputable def eligibleSet (G : Graph n) (c : Fin n → ℕ) (z : ℕ) : Finset (Fin n) :=
  univ.filter (fun v => Eligible G c z (c v))

/-- lem::cost, proof step 2: once `c` refines the degree partition, a vertex outside the
eligible cells lies in a cell larger than `n / z` or has degree above `4m / n`; with step 1 the
eligible cells cover at least `n / 2 - bigCellMass c z` vertices. -/
theorem le_two_mul_card_eligibleSet {G : Graph n} {c : Fin n → ℕ} (hc : Refines c (rounds G 1))
    (z : ℕ) : n ≤ 2 * #(eligibleSet G c z) + 2 * bigCellMass c z := by
  classical
  have hcover : (univ : Finset (Fin n)) ⊆ eligibleSet G c z ∪
      univ.filter (fun v => n < z * #(cellAt c v)) ∪
      univ.filter (fun v => 4 * Input.edgeCount G < n * deg G v) := by
    intro v _
    by_contra h
    simp only [mem_union, mem_filter, mem_univ, true_and, eligibleSet, not_or, not_lt] at h
    obtain ⟨⟨hne, hbig⟩, hdeg⟩ := h
    refine hne ⟨hbig, fun w hw => ?_⟩
    rw [(rounds_one_eq_iff G w v).1 (hc w v (mem_cell.1 hw))]
    exact hdeg
  have h1 := card_le_card hcover
  have h2 : #(eligibleSet G c z ∪ univ.filter (fun v => n < z * #(cellAt c v)) ∪
      univ.filter (fun v => 4 * Input.edgeCount G < n * deg G v)) ≤
      #(eligibleSet G c z) + #(univ.filter (fun v => n < z * #(cellAt c v))) +
        #(univ.filter (fun v => 4 * Input.edgeCount G < n * deg G v)) :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  rw [card_univ, Fintype.card_fin] at h1
  have h3 := two_mul_card_highDeg_le G
  unfold bigCellMass
  omega

/-! ### The accumulation -/

/-- lem::cost, proof step 3: the accumulation succeeds when all the offered cells together are
large enough. -/
theorem accumulate_isSome {ℓ' : ℕ} (Cs : List (Finset (Fin n))) (acc : Finset (Fin n))
    (hacc : ℓ' * #acc < n) (h : n ≤ ℓ' * #(acc ∪ Cs.foldr (· ∪ ·) ∅)) :
    (accumulate n ℓ' Cs acc).isSome := by
  induction Cs generalizing acc with
  | nil =>
    simp only [List.foldr_nil, Finset.union_empty] at h
    exact absurd h (not_le.2 hacc)
  | cons C Cs ih =>
    simp only [accumulate]
    split_ifs with hC
    · rfl
    · apply ih
      · exact not_le.1 hC
      · rwa [List.foldr_cons, ← Finset.union_assoc] at h

/-- The shape of a completed accumulation: it contains the start, each of its vertices lies in
the start or in an offered cell contained in it, it is large enough, and it is a set that was
too small (or the start) joined with one offered cell. -/
theorem accumulate_spec {ℓ' : ℕ} : ∀ (Cs : List (Finset (Fin n))) (acc A : Finset (Fin n)),
    accumulate n ℓ' Cs acc = some A →
      acc ⊆ A ∧ (∀ v ∈ A, v ∈ acc ∨ ∃ C ∈ Cs, v ∈ C ∧ C ⊆ A) ∧ n ≤ ℓ' * #A ∧
        ∃ acc' C, C ∈ Cs ∧ A = acc' ∪ C ∧ (acc' = acc ∨ ℓ' * #acc' < n)
  | [], _, _, h => by simp [accumulate] at h
  | C :: Cs, acc, A, h => by
    simp only [accumulate] at h
    split_ifs at h with hC
    · rw [Option.some.injEq] at h
      subst h
      refine ⟨subset_union_left, fun v hv => ?_, hC, acc, C, List.mem_cons.2 (Or.inl rfl), rfl,
        Or.inl rfl⟩
      rcases mem_union.1 hv with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨C, List.mem_cons.2 (Or.inl rfl), h', subset_union_right⟩
    · obtain ⟨h1, h2, h3, acc', C', hC', hA, h4⟩ := accumulate_spec Cs (acc ∪ C) A h
      refine ⟨subset_union_left.trans h1, fun v hv => ?_, h3, acc', C',
        List.mem_cons.2 (Or.inr hC'), hA, ?_⟩
      · rcases h2 v hv with h' | ⟨C'', hC'', hv'', hsub⟩
        · rcases mem_union.1 h' with h'' | h''
          · exact Or.inl h''
          · exact Or.inr ⟨C, List.mem_cons.2 (Or.inl rfl), h'', subset_union_right.trans h1⟩
        · exact Or.inr ⟨C'', List.mem_cons.2 (Or.inr hC''), hv'', hsub⟩
      · rcases h4 with h4 | h4
        · right
          rw [h4]
          omega
        · exact Or.inr h4

theorem mem_foldr_union (L : List (Finset (Fin n))) (v : Fin n) :
    v ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ L, v ∈ s := by
  induction L with
  | nil => simp
  | cons s L ih => simp [ih]

open Classical in
/-- The offered cells of the selection together are the eligible set. -/
theorem foldr_union_offered (G : Graph n) (c : Fin n → ℕ) (z : ℕ) :
    (((colours c).filter (fun k => decide (Eligible G c z k))).map (cell c)).foldr (· ∪ ·) ∅ =
      eligibleSet G c z := by
  ext v
  rw [mem_foldr_union]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, eligibleSet, mem_filter,
    mem_univ, true_and, colours, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨s, ⟨k, ⟨⟨w, -, rfl⟩, hk⟩, rfl⟩, hv⟩
    rw [mem_cell] at hv
    rwa [hv]
  · intro hv
    exact ⟨cell c (c v), ⟨c v, ⟨⟨v, rfl⟩, hv⟩, rfl⟩, mem_cell.2 rfl⟩

/-! ### Completed selections -/

/-- lem::cost, feasibility: after a passed size test the selection can be completed whenever
the colouring refines the degree partition: the eligible vertices number at least
`n / 2 - δ n`, which is at least `n / ℓ` (for `n < 16` a passed test leaves no big cell, and
from `n = 16` on `ℓ ≥ 3`). -/
theorem selectCells_isSome {G : Graph n} (hn : 1 ≤ n) {c : Fin n → ℕ} {z : ℕ}
    (hc : Refines c (rounds G 1)) (hT : SizeTest c z) : (selectCells G c z).isSome := by
  unfold selectCells
  refine accumulate_isSome _ _ (by simp only [card_empty, mul_zero]; omega) ?_
  rw [Finset.empty_union, foldr_union_offered]
  have h1 := le_two_mul_card_eligibleSet hc z
  have hℓ := two_le_ℓ n
  have hℓ3 : 16 ≤ n → 3 ≤ ℓ n := fun h => lt_ℓ_of_le (B := 2) (by simpa using h)
  unfold SizeTest at hT
  rcases Nat.eq_zero_or_pos (bigCellMass c z) with hb | hb
  · rw [hb] at h1
    nlinarith
  · have h16 : 16 ≤ n := by nlinarith
    have := hℓ3 h16
    nlinarith

/-- lem::cost, the shape of a completed selection, on every input: `A` is a union of whole
eligible cells, it has at least `n / ℓ` vertices, and before its last cell it had fewer, so
`ℓ z |A| < n (z + ℓ)`. -/
theorem selectCells_spec {G : Graph n} {c : Fin n → ℕ} {z : ℕ} {A : Finset (Fin n)}
    (h : selectCells G c z = some A) :
    IsUnionOfCells c A ∧
      (∀ v ∈ A, z * #(cellAt c v) ≤ n ∧ n * deg G v ≤ 4 * Input.edgeCount G) ∧
      n ≤ ℓ n * #A ∧ ℓ n * z * #A < n * (z + ℓ n) := by
  classical
  obtain ⟨-, hcov, hA1, acc', C, hC, hA, hacc⟩ := accumulate_spec _ _ _ h
  have hmem : ∀ C ∈ ((colours c).filter (fun k => decide (Eligible G c z k))).map (cell c),
      ∃ k, k ∈ colours c ∧ Eligible G c z k ∧ C = cell c k := by
    intro C hC
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hC
    obtain ⟨hk1, hk2⟩ := List.mem_filter.1 hk
    exact ⟨k, hk1, of_decide_eq_true hk2, rfl⟩
  have hcells : ∀ v ∈ A, ∃ k, Eligible G c z k ∧ cell c k ⊆ A ∧ c v = k := by
    intro v hv
    rcases hcov v hv with h' | ⟨C', hC', hv', hsub⟩
    · exact absurd h' (Finset.notMem_empty v)
    · obtain ⟨k, -, hk, rfl⟩ := hmem C' hC'
      exact ⟨k, hk, hsub, mem_cell.1 hv'⟩
  refine ⟨fun v w hvw => ⟨fun hv => ?_, fun hw => ?_⟩, fun v hv => ?_, hA1, ?_⟩
  · obtain ⟨k, -, hsub, rfl⟩ := hcells v hv
    exact hsub (mem_cell.2 hvw.symm)
  · obtain ⟨k, -, hsub, rfl⟩ := hcells w hw
    exact hsub (mem_cell.2 hvw)
  · obtain ⟨k, hk, -, rfl⟩ := hcells v hv
    exact ⟨hk.1, hk.2 v (mem_cell.2 rfl)⟩
  · obtain ⟨k, hkc, hk, rfl⟩ := hmem C hC
    have hn : 0 < n := by
      simp only [colours, Finset.mem_sort, mem_image] at hkc
      obtain ⟨v, -, -⟩ := hkc
      exact v.pos
    have hacc' : ℓ n * #acc' < n := by
      rcases hacc with h0 | h0
      · rw [h0, card_empty, mul_zero]
        exact hn
      · exact h0
    have hcard : #A ≤ #acc' + #(cell c k) := hA ▸ card_union_le _ _
    have hz : z * #(cell c k) ≤ n := hk.1
    have hℓ := two_le_ℓ n
    have e1 : ℓ n * z * #A ≤ z * (ℓ n * #acc') + ℓ n * (z * #(cell c k)) := by
      have := Nat.mul_le_mul_left (ℓ n * z) hcard
      nlinarith
    have e2 : ℓ n * (z * #(cell c k)) ≤ ℓ n * n := Nat.mul_le_mul_left _ hz
    rcases Nat.eq_zero_or_pos z with hz0 | hz0
    · subst hz0
      nlinarith
    · have e3 : z * (ℓ n * #acc') < z * n := Nat.mul_lt_mul_of_pos_left hacc' hz0
      nlinarith

/-- lem::cost, `|A| < 2n / ℓ`, on every input once the selection completes at a scale
`z ≥ ℓ`. -/
theorem selectCells_card_lt {G : Graph n} {c : Fin n → ℕ} {z : ℕ} {A : Finset (Fin n)}
    (h : selectCells G c z = some A) (hz : ℓ n ≤ z) : ℓ n * #A < 2 * n := by
  obtain ⟨-, -, -, h4⟩ := selectCells_spec h
  have hℓ : 2 ≤ ℓ n := two_le_ℓ n
  by_contra hc
  rw [not_lt] at hc
  have h6 : 2 * n * z ≤ ℓ n * z * #A := by
    calc 2 * n * z ≤ (ℓ n * #A) * z := Nat.mul_le_mul_right z hc
      _ = ℓ n * z * #A := by ring
  have h7 : n * (z + ℓ n) ≤ 2 * n * z := by
    calc n * (z + ℓ n) ≤ n * (z + z) := Nat.mul_le_mul_left n (by omega)
      _ = 2 * n * z := by ring
  exact absurd (lt_of_le_of_lt h6 (lt_of_lt_of_le h4 h7)) (lt_irrefl _)

/-- lem::cost, `∑_{v ∈ A} deg v ≤ 8m / ℓ`, on every input once the selection completes at a
scale `z ≥ ℓ`. -/
theorem selectCells_degSum_le {G : Graph n} {c : Fin n → ℕ} {z : ℕ} {A : Finset (Fin n)}
    (h : selectCells G c z = some A) (hz : ℓ n ≤ z) :
    ℓ n * ∑ v ∈ A, deg G v ≤ 8 * Input.edgeCount G := by
  obtain ⟨-, hA, hA1, -⟩ := selectCells_spec h
  have hlt := selectCells_card_lt h hz
  set m := Input.edgeCount G
  have h1 : n * ∑ v ∈ A, deg G v ≤ #A * (4 * m) := by
    rw [mul_sum, card_eq_sum_ones, sum_mul]
    exact sum_le_sum fun v hv => by rw [one_mul]; exact (hA v hv).2
  have hn : 0 < n := by
    have := two_le_ℓ n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp at hlt
    · exact h0
  have h2 : n * (ℓ n * ∑ v ∈ A, deg G v) ≤ n * (8 * m) := by
    have e1 : n * (ℓ n * ∑ v ∈ A, deg G v) = ℓ n * (n * ∑ v ∈ A, deg G v) := by ring
    have e2 : ℓ n * (#A * (4 * m)) = (ℓ n * #A) * (4 * m) := by ring
    have e3 : (ℓ n * #A) * (4 * m) ≤ (2 * n) * (4 * m) := Nat.mul_le_mul_right _ hlt.le
    rw [e1]
    calc ℓ n * (n * ∑ v ∈ A, deg G v) ≤ ℓ n * (#A * (4 * m)) := Nat.mul_le_mul_left _ h1
      _ ≤ n * (8 * m) := by rw [e2]; nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hn

/-! ### The restricted rounds -/

/-- The restricted rounds of the loop from a scale `z` with `ℓ⁶ ≤ z` or `n ≤ z` and a colouring
that refines the two-round colouring happen at scales `ℓ⁶ ≤ z' < n`, on colourings that passed the
size test and refine the two-round colouring, and their selected sets are those of
`selectCells`. -/
theorem selectFrom_steps_spec (G : Graph n) (c : Fin n → ℕ) (z : ℕ)
    (hc : Refines c (rounds G 2)) (hz : ℓ n ^ 6 ≤ z ∨ n ≤ z)
    {s : ℕ × (Fin n → ℕ) × Finset (Fin n)} (hs : s ∈ (selectFrom G c z).2) :
    ℓ n ^ 6 ≤ s.1 ∧ s.1 < n ∧ SizeTest s.2.1 s.1 ∧ Refines s.2.1 (rounds G 2) ∧
      selectCells G s.2.1 s.1 = some s.2.2 := by
  by_cases hT : SizeTest c z
  · by_cases hnz : n ≤ z
    · rw [selectFrom_of_le hT hnz] at hs
      simp at hs
    · by_cases hz1 : z ≤ 1
      · rw [selectFrom_of_le_one hT hnz hz1] at hs
        simp at hs
      · cases hA : selectCells G c z with
        | none =>
          rw [selectFrom_of_selectCells_none hT hnz hz1 hA] at hs
          simp at hs
        | some A =>
          rw [selectFrom_of_selectCells_some hT hnz hz1 hA, List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact ⟨hz.resolve_right hnz, not_le.1 hnz, hT, hc, hA⟩
          · have hz' : ℓ n ^ 6 ≤ min n (z ^ 2) ∨ n ≤ min n (z ^ 2) := by
              rcases le_or_gt n (z ^ 2) with h2 | h2
              · exact Or.inr (le_of_eq (min_eq_left h2).symm)
              · rw [min_eq_right h2.le]
                exact Or.inl ((hz.resolve_right hnz).trans (Nat.le_self_pow (by norm_num) z))
            exact selectFrom_steps_spec G (refineBy G c A) (min n (z ^ 2))
              ((refineBy_refines G c A).trans hc) hz' hs
  · rw [selectFrom_of_not_sizeTest hT] at hs
    simp at hs
termination_by n - z
decreasing_by
  have h2 : z * 2 ≤ z ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left z (by omega)
  omega

/-- The start scale is `n` or at least `ℓ⁶`. -/
theorem startScale_cases (n : ℕ) : ℓ n ^ 6 ≤ startScale n ∨ n ≤ startScale n := by
  rcases le_total n (ℓ n ^ 6) with h | h
  · exact Or.inr (le_of_eq (min_eq_left h).symm)
  · exact Or.inl (le_of_eq (min_eq_right h).symm)

/-- The restricted rounds happen at scales `ℓ⁶ ≤ z < n`, on colourings that passed the size
test and refine the two-round colouring, and their selected sets are those of
`selectCells`. -/
theorem selectionSteps_spec {G : Graph n} {s : ℕ × (Fin n → ℕ) × Finset (Fin n)}
    (hs : s ∈ selectionSteps G) :
    ℓ n ^ 6 ≤ s.1 ∧ s.1 < n ∧ SizeTest s.2.1 s.1 ∧ Refines s.2.1 (rounds G 2) ∧
      selectCells G s.2.1 s.1 = some s.2.2 :=
  selectFrom_steps_spec G _ _ (Refines.refl _) (startScale_cases n) hs

/-- lem::cost, each selected set has between `n / ℓ` and `2n / ℓ` vertices, on every input. -/
theorem selectionSteps_card {G : Graph n} {s : ℕ × (Fin n → ℕ) × Finset (Fin n)}
    (hs : s ∈ selectionSteps G) : n ≤ ℓ n * #s.2.2 ∧ ℓ n * #s.2.2 < 2 * n := by
  obtain ⟨h6, -, -, -, hA⟩ := selectionSteps_spec hs
  exact ⟨(selectCells_spec hA).2.2.1,
    selectCells_card_lt hA ((Nat.le_self_pow (by norm_num) _).trans h6)⟩

/-- From a scale `z ≥ 2` with `n ≤ z ^ (2 ^ k)` the loop performs at most `k` restricted
rounds. -/
theorem length_selectFrom_le (G : Graph n) :
    ∀ (k : ℕ) (c : Fin n → ℕ) (z : ℕ), (2 ≤ z ∨ n ≤ z) → n ≤ z ^ 2 ^ k →
      (selectFrom G c z).2.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro c z _ hn
    rw [pow_zero, pow_one] at hn
    by_cases hT : SizeTest c z
    · rw [selectFrom_of_le hT hn]
      simp
    · rw [selectFrom_of_not_sizeTest hT]
      simp
  | succ k ih =>
    intro c z hz hn
    by_cases hT : SizeTest c z
    · by_cases hnz : n ≤ z
      · rw [selectFrom_of_le hT hnz]
        simp
      · by_cases hz1 : z ≤ 1
        · rw [selectFrom_of_le_one hT hnz hz1]
          simp
        · cases hA : selectCells G c z with
          | none =>
            rw [selectFrom_of_selectCells_none hT hnz hz1 hA]
            simp
          | some A =>
            rw [selectFrom_of_selectCells_some hT hnz hz1 hA, List.length_cons]
            have h2 : 2 ≤ z := by omega
            have hrec : (selectFrom G (refineBy G c A) (min n (z ^ 2))).2.length ≤ k := by
              rcases le_or_gt n (z ^ 2) with h | h
              · rw [min_eq_left h]
                exact ih _ _ (Or.inr le_rfl) (Nat.le_self_pow (by positivity) n)
              · rw [min_eq_right h.le]
                refine ih _ _ (Or.inl (le_trans h2 (Nat.le_self_pow (by norm_num) z))) ?_
                rw [← pow_mul, ← pow_succ']
                exact hn
            omega
    · rw [selectFrom_of_not_sizeTest hT]
      simp

/-- lem::cost, the number of restricted rounds is at most `ℓ`: the start scale is at least `2`
when it is below `n`, and the uncapped scale after `ℓ` squarings would be at least
`2 ^ 2 ^ ℓ ≥ 2 ^ b ≥ n`. On every input, including runs that fail. -/
theorem length_selectionSteps_le (G : Graph n) : (selectionSteps G).length ≤ ℓ n := by
  have h2 : 2 ≤ ℓ n ^ 6 := (two_le_ℓ n).trans (Nat.le_self_pow (by norm_num) _)
  refine length_selectFrom_le G (ℓ n) _ _ ?_ ?_
  · rcases startScale_cases n with h | h
    · exact Or.inl (h2.trans h)
    · exact Or.inr h
  · rcases le_total n (ℓ n ^ 6) with h | h
    · rw [startScale, min_eq_left h]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0]
        exact Nat.zero_le _
      · exact Nat.le_self_pow (by positivity) n
    · rw [startScale, min_eq_right h]
      calc n ≤ n + 2 := Nat.le_add_right n 2
        _ ≤ 2 ^ b n := add_two_le_two_pow_b n
        _ ≤ 2 ^ 2 ^ ℓ n := Nat.pow_le_pow_right (by norm_num) (b_le_two_pow_ℓ n)
        _ ≤ (ℓ n ^ 6) ^ 2 ^ ℓ n := Nat.pow_le_pow_left h2 _

/-- lem::cost, the selected sets of all restricted rounds have total degree at most `8m`, on
every input. With `length_selectionSteps_le` this is the counting content of the bound
`O(nℓ + m)`: each restricted round reads `O(n)` cells and the lists of its selected
vertices. -/
theorem sum_selectionSteps_degSum_le (G : Graph n) :
    ((selectionSteps G).map (fun s => ∑ v ∈ s.2.2, deg G v)).sum ≤ 8 * Input.edgeCount G := by
  set m := Input.edgeCount G
  set L := selectionSteps G
  have hstep : ∀ s ∈ L, ℓ n * ∑ v ∈ s.2.2, deg G v ≤ 8 * m := fun s hs => by
    obtain ⟨h6, -, -, -, hA⟩ := selectionSteps_spec hs
    exact selectCells_degSum_le hA ((Nat.le_self_pow (by norm_num) _).trans h6)
  have h1 : ℓ n * (L.map fun s => ∑ v ∈ s.2.2, deg G v).sum ≤ L.length * (8 * m) := by
    rw [← List.sum_map_mul_left]
    have := List.sum_le_length_nsmul (L.map fun s => ℓ n * ∑ v ∈ s.2.2, deg G v) (8 * m)
      fun x hx => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
        exact hstep s hs
    simpa using this
  have h2 : L.length * (8 * m) ≤ ℓ n * (8 * m) :=
    Nat.mul_le_mul_right _ (length_selectionSteps_le G)
  exact Nat.le_of_mul_le_mul_left (h1.trans h2) (by have := two_le_ℓ n; omega)

end GraphLinear.Refine
