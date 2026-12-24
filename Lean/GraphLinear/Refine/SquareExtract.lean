import GraphLinear.Refine.RecordBuild
import GraphLinear.Refine.Square

/-!
# The record of a failed squaring

refinement lem::square, step 2 (deterministic). Let `A` be a union of cells of `c`, each of size
at most `n / z`, with `n / ℓ ≤ |A| ≤ 2n / ℓ`, and suppose that refinement by `A` fails the size
test at `z' = min(n, z²)`.

* The column groups: whole cells of `A` are accumulated into groups that close as soon as they
  reach `n / z`; the last incomplete group is dropped. There are at most `z` groups, of sizes in
  `[n/z, 2n/z]`, covering at least `n/ℓ - n/z ≥ n/(2ℓ)` vertices (`2ℓ ≤ z`).
* The record: the new cells larger than `n / z'` outside `A` (fewer than `z'` of them, each with
  at least two vertices since `z' ≤ n`) and the groups are recorded. The derived pairs have at
  least `γ n = δn/4` endpoints, because more than `δn/2` vertices lie in such cells and at least
  half of the vertices of each recorded cell are paired; the two vertices of a pair have equal
  numbers of neighbours in every group, because the groups are unions of old cells inside `A`.
-/

namespace GraphLinear.Refine

open Finset Real Scales GraphLinear.Random

variable {n : ℕ}

/-- lem::square, step 2b, the column groups (deterministic): whole selected cells (each of size
at most `n / z`) accumulated into groups that end as soon as they reach `n / z`, the last
incomplete group omitted: at most `z` disjoint groups of sizes in `[n/z, 2n/z]` covering at
least `n/ℓ - n/z ≥ n/(2ℓ)` vertices (`2ℓ ≤ z`). -/
theorem square_groups {c : Fin n → ℕ} {A : Finset (Fin n)} (hA : IsUnionOfCells c A) {z : ℕ}
    (hz : 2 * ℓ n ≤ z) (hsmall : ∀ v ∈ A, z * #(cellAt c v) ≤ n) (hA1 : n ≤ ℓ n * #A) :
    ∃ gs : List (Finset (Fin n)), IsGrouping gs ∧ gs.length ≤ z ∧
      (∀ g ∈ gs, g ⊆ A ∧ IsUnionOfCells c g ∧ n ≤ z * #g ∧ z * #g ≤ 2 * n) ∧
      n ≤ 2 * ℓ n * #(groupUnion gs) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    exact ⟨[], List.Pairwise.nil, Nat.zero_le _, by simp, Nat.zero_le _⟩
  obtain ⟨gs, hgs, hg, hcov⟩ := exists_groups_of_cells hA hsmall
  have hz0 : 0 < z := by have := two_le_ℓ n; omega
  refine ⟨gs, hgs, ?_, hg, ?_⟩
  · have h1 := length_mul_le_of_le hgs fun g hg' => (hg g hg').2.2.1
    have h2 : #(groupUnion gs) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    exact Nat.le_of_mul_le_mul_right (h1.trans (Nat.mul_le_mul_left _ h2)) h0
  · set U := groupUnion gs
    have h1 : 2 * ℓ n * (z * #A) ≤ 2 * ℓ n * (z * #U + n) := Nat.mul_le_mul_left _ hcov
    have h2 : 2 * z * n ≤ 2 * z * (ℓ n * #A) := Nat.mul_le_mul_left _ hA1
    have h3 : 2 * ℓ n * n ≤ z * n := Nat.mul_le_mul_right _ hz
    have h4 : z * n ≤ z * (2 * ℓ n * #U) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h4 hz0

/-- `4 < δ ℓ` for sufficiently large `n`. -/
theorem exists_four_lt_δ_mul_ℓ : ∃ N₀ : ℕ, ∀ n ≥ N₀, 4 < δ * ℓ n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (tendsto_ℓ.eventually_ge_atTop (4 * 10 ^ 10 + 1))
  refine ⟨N, fun n hn => ?_⟩
  have h : ((4 * 10 ^ 10 + 1 : ℕ) : ℝ) ≤ ℓ n := by exact_mod_cast hN n hn
  push_cast at h
  rw [show δ = 1 / 10 ^ 10 from rfl, one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
  linarith

/-- lem::square, step 2, the record (deterministic): the large new cells outside `A` (at most
`z'` of them) and the column groups (at most `z`) form a good record; the derived pairs have at
least `γ n` endpoints, and the two vertices of a pair have equal counts into every group (the
groups being unions of old cells inside `A`). -/
theorem square_extract : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G : Graph n) (z : ℕ), ℓ n ^ 6 ≤ z → z < n →
    ∀ (c : Fin n → ℕ) (A : Finset (Fin n)), IsUnionOfCells c A →
    (∀ v ∈ A, z * #(cellAt c v) ≤ n) → n ≤ ℓ n * #A → ℓ n * #A ≤ 2 * n →
    ¬ SizeTest (refineBy G c A) (min n (z ^ 2)) →
    ∃ r : Fin n → Option (Fin (min n (z ^ 2)) ⊕ Fin z), GoodRecord z r ∧
      ∀ xy ∈ recPairs r, ∀ g ∈ recGroups r, nbrCount G g xy.1 = nbrCount G g xy.2 := by
  obtain ⟨N, hN⟩ := exists_four_lt_δ_mul_ℓ
  refine ⟨max N 1, fun n hn G z hz6 _ c A hA hsmall hA1 hA2 hT => ?_⟩
  obtain ⟨hout, hAU⟩ := square_outside hA hA2 (hN n (by omega)) hT
  have hz : 2 * ℓ n ≤ z := by
    have h2 := two_le_ℓ n
    have : 2 * ℓ n ≤ ℓ n ^ 6 := by
      calc 2 * ℓ n ≤ ℓ n * ℓ n := Nat.mul_le_mul_right _ h2
        _ = ℓ n ^ 2 := (sq _).symm
        _ ≤ ℓ n ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  obtain ⟨gs, hgs, hlen, hg, hcov⟩ := square_groups hA hz hsmall hA1
  set c' := refineBy G c A with hc'
  set z' := min n (z ^ 2) with hz'
  set B := univ.filter (fun v => v ∉ A ∧ n < z' * #(cellAt c' v)) with hB
  have hK : #(B.image c') ≤ z' := card_image_le_of_big fun v hv => (mem_filter.1 hv).2.2
  have hne : ∀ g ∈ gs, g.Nonempty := by
    intro g hg'
    rw [← card_pos]
    have := (hg g hg').2.2.1
    rcases Nat.eq_zero_or_pos #g with h | h
    · rw [h] at this
      omega
    · exact h
  have hdisj : ∀ g ∈ gs, Disjoint B g := by
    intro g hg'
    rw [Finset.disjoint_left]
    intro v hv hvg
    exact (mem_filter.1 hv).2.1 ((hg g hg').1 hvg)
  obtain ⟨r, hpairs, hcells, hsum, hgr⟩ := exists_record c' B hK gs hgs hne hlen hdisj
  refine ⟨r, ⟨?_, ?_, ?_⟩, ?_⟩
  · have h2 : ∀ C ∈ recCells r, C.Nonempty → 2 ≤ #C := by
      intro C hC hCne
      obtain ⟨v, hv, rfl⟩ := hcells C hC hCne
      have hv' := (mem_filter.1 hv).2
      have heq : B.filter (fun w => c' w = c' v) = cellAt c' v := by
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_cellAt, hB]
        refine ⟨fun h => h.2, fun h => ⟨⟨fun hwA => hv'.1 ((hAU w v h).1 hwA), ?_⟩, h⟩⟩
        have hcell : cellAt c' w = cellAt c' v := by rw [cellAt, cellAt, h]
        rw [hcell]
        exact hv'.2
      rw [heq]
      by_contra hlt
      have h1 : z' * #(cellAt c' v) ≤ z' * 1 := Nat.mul_le_mul_left _ (by omega)
      have h3 : z' ≤ n := min_le_left _ _
      omega
    have h3 := sum_card_recCells_le_two_mul r h2
    rw [hsum] at h3
    have h3' : (#B : ℝ) ≤ 2 * #(endpoints (recPairs r)) := by exact_mod_cast h3
    rw [show γ = δ / 4 from rfl]
    linarith
  · rw [hgr]
    exact hcov
  · rw [hgr]
    exact fun g hg' => (hg g hg').2.2
  · rw [hgr]
    intro xy hxy g hg'
    exact nbrCount_eq_of_refineBy_eq (hg g hg').2.1 (hg g hg').1 (hpairs xy hxy).2.2

end GraphLinear.Refine
