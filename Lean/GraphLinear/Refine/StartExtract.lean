import GraphLinear.Refine.RecordBuild
import GraphLinear.Refine.Start

/-!
# The records of the initial size test

refinement lem::start, the deterministic extractions, with `w = ⌊λ^{1/100}⌋`.

* Step 1: when at least half of the vertices lie in degree cells larger than `n / w`, these
  cells (fewer than `w` of them) are recorded; for `n ≥ 4w` the derived pairs number at least
  `⌊n/8⌋`, and the two vertices of a pair have the same degree.
* Step 2, the column groups: otherwise more than half of the vertices lie in degree cells of size
  at most `n / w`; whole such cells are accumulated greedily into groups of sizes in
  `[n/w, 2n/w]`, and the shortest prefix of groups whose union has at least `δn/8` vertices has
  at most `δn/4` vertices and at least `δw/16` groups (for `w ≥ 16/δ`).
* Step 2, the record: when the first size test fails, the large second-round cells outside the
  groups (fewer than `ℓ⁶` of them) and the groups are recorded; the derived pairs number at
  least `δn/4` (for `ℓ⁶ ≤ δn/4`) and the two vertices of a pair have equal numbers of
  neighbours in every group, because the groups are unions of degree cells.
-/

namespace GraphLinear.Refine

open Finset Real Scales GraphLinear.Random

variable {n : ℕ}

/-! ### Growth of the scales -/

/-- `w = ⌊λ^{1/100}⌋` exceeds every bound for sufficiently large `n`. -/
theorem exists_le_wStart (M : ℕ) : ∃ N₀ : ℕ, ∀ n ≥ N₀, M ≤ wStart n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (tendsto_ℓ.eventually_ge_atTop (M ^ 100))
  refine ⟨N, fun n hn => ?_⟩
  have hℓ : (M : ℝ) ^ 100 ≤ flipScale n := by
    have h1 : ((M ^ 100 : ℕ) : ℝ) ≤ ℓ n := by exact_mod_cast hN n hn
    have h2 : (ℓ n : ℝ) ≤ flipScale n := by
      rw [flipScale, show D = 10 ^ 15 from rfl]
      have : (0 : ℝ) ≤ ℓ n := Nat.cast_nonneg _
      nlinarith
    push_cast at h1
    linarith
  rw [wStart]
  apply Nat.le_floor
  calc (M : ℝ) = ((M : ℝ) ^ 100) ^ (1 / 100 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
    _ ≤ flipScale n ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hℓ (by norm_num)

/-- `ℓ⁶ ≤ δn/4` for sufficiently large `n`. -/
theorem exists_ℓ_pow_six_le : ∃ N₀ : ℕ, ∀ n ≥ N₀, ((ℓ n ^ 6 : ℕ) : ℝ) ≤ δ * n / 4 := by
  obtain ⟨N₁, h₁⟩ := exists_b_pow_le 7
  obtain ⟨N₂, h₂⟩ := Filter.eventually_atTop.1 (tendsto_b.eventually_ge_atTop (4 * 10 ^ 10))
  refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hb7 := h₁ n (by omega)
  have hb : ((4 * 10 ^ 10 : ℕ) : ℝ) ≤ b n := by exact_mod_cast h₂ n (by omega)
  have hℓb : (ℓ n : ℝ) ≤ b n := by exact_mod_cast ℓ_le_b (by omega)
  have hℓ0 : (0 : ℝ) ≤ ℓ n := Nat.cast_nonneg _
  have h6 : (ℓ n : ℝ) ^ 6 ≤ (b n : ℝ) ^ 6 := pow_le_pow_left₀ hℓ0 hℓb 6
  have hb6 : (0 : ℝ) ≤ (b n : ℝ) ^ 6 := by positivity
  push_cast at hb ⊢
  have h7 : 4 * 10 ^ 10 * (b n : ℝ) ^ 6 ≤ (b n : ℝ) ^ 7 := by
    rw [pow_succ]
    nlinarith
  rw [show δ = 1 / 10 ^ 10 from rfl]
  linarith

/-! ### Step 1 -/

/-- lem::start, step 1, the record (deterministic): the degree cells larger than `n / w` are
recorded with indices in `[w]`; when they hold at least half of the vertices and `n ≥ 4w`, the
derived pairs number at least `⌊n/8⌋`, and both vertices of a pair have the same degree. -/
theorem start_step1_extract : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ G : Graph n, StartDegBad G →
    ∃ r : Fin n → Option (Fin (wStart n) ⊕ Fin 0),
      n / 8 ≤ (recPairs r).length ∧ ∀ xy ∈ recPairs r, deg G xy.1 = deg G xy.2 := by
  obtain ⟨N, hN⟩ := wStart_bounds
  refine ⟨N, fun n hn G hG => ?_⟩
  obtain ⟨-, -, hw4⟩ := hN n hn
  set B := univ.filter (fun v => n < wStart n * #(cellAt (rounds G 1) v)) with hB
  have hK : #(B.image (rounds G 1)) ≤ wStart n :=
    card_image_le_of_big fun v hv => (mem_filter.1 hv).2
  obtain ⟨r, hpairs, -, hsum, -⟩ := exists_record (b := 0) (rounds G 1) B hK []
    List.Pairwise.nil (by simp) (by simp) (by simp)
  refine ⟨r, ?_, fun xy hxy => (rounds_one_eq_iff G _ _).1 (hpairs xy hxy).2.2⟩
  have h1 := sum_card_recCells_le r
  rw [hsum, ← two_mul_length_recPairs] at h1
  have h2 : n ≤ 2 * #B := hG
  omega

/-! ### Step 2 -/

/-- The vertices in degree cells of size at most `n / w` are more than half of the vertices
when the case of step 1 does not hold. -/
private theorem lt_two_mul_card_small {G : Graph n} (hG : ¬ StartDegBad G) :
    n < 2 * #(univ.filter (fun v => wStart n * #(cellAt (rounds G 1) v) ≤ n)) := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun v => wStart n * #(cellAt (rounds G 1) v) ≤ n)
  have hbig : univ.filter (fun v => ¬ wStart n * #(cellAt (rounds G 1) v) ≤ n) =
      univ.filter (fun v => n < wStart n * #(cellAt (rounds G 1) v)) :=
    filter_congr fun v _ => not_le
  rw [hbig, card_univ, Fintype.card_fin] at h
  have h2 : ¬ n ≤ 2 * #(univ.filter (fun v => n < wStart n * #(cellAt (rounds G 1) v))) := hG
  omega

/-- lem::start, step 2, the column groups (deterministic): when more than half of the vertices
lie in degree cells of size at most `n / w`, accumulating whole such cells gives disjoint
groups of sizes in `[n/w, 2n/w]`, stopped when the total first reaches `δn/8`; the total is at
most `δn/4` and there are at least `δw/16` groups (for large `n`, `2n/w ≤ δn/8`). -/
theorem start_step2_groups : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ G : Graph n, ¬ StartDegBad G →
    ∃ gs : List (Finset (Fin n)), IsGrouping gs ∧
      (∀ g ∈ gs, IsUnionOfCells (rounds G 1) g ∧ n ≤ wStart n * #g ∧ wStart n * #g ≤ 2 * n) ∧
      δ * n / 8 ≤ #(groupUnion gs) ∧ (#(groupUnion gs) : ℝ) ≤ δ * n / 4 ∧
      δ * wStart n / 16 ≤ gs.length := by
  obtain ⟨N, hN⟩ := exists_le_wStart (16 * 10 ^ 10)
  refine ⟨max N 1, fun n hn G hG => ?_⟩
  have hw : 16 * 10 ^ 10 ≤ wStart n := hN n (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set w := wStart n with hw_def
  set c := rounds G 1
  set S := univ.filter (fun v => w * #(cellAt c v) ≤ n) with hS
  have hSU : IsUnionOfCells c S := by
    intro v v' hvv'
    have : cellAt c v = cellAt c v' := by rw [cellAt, cellAt, hvv']
    simp only [hS, mem_filter, mem_univ, true_and, this]
  obtain ⟨gs₀, hgs₀, hg₀, hcov⟩ := exists_groups_of_cells hSU fun v hv => (mem_filter.1 hv).2
  have hS2 : n < 2 * #S := lt_two_mul_card_small hG
  have hwR : (16 * 10 ^ 10 : ℝ) ≤ w := by exact_mod_cast hw
  have hδ : δ = 1 / 10 ^ 10 := rfl
  have hδw : 16 ≤ δ * w := by
    rw [hδ, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hδ0 : 0 < δ := δ_pos
  have hδ1 : δ ≤ 1 := δ_lt_one.le
  -- the greedy groups cover at least `δn/8` vertices
  have hU₀ : δ * n / 8 ≤ (#(groupUnion gs₀) : ℝ) := by
    have h1 : (w : ℝ) * #S ≤ w * #(groupUnion gs₀) + n := by exact_mod_cast hcov
    have h2 : (n : ℝ) < 2 * #S := by exact_mod_cast hS2
    have h3 : (w : ℝ) * n ≤ 2 * (w * #S) := by nlinarith
    have h4 : (4 : ℝ) * n ≤ w * n := by nlinarith
    have h5 : δ * (w * n) ≤ w * n := by
      have : (0 : ℝ) ≤ w * n := by positivity
      nlinarith
    have hw0 : (0 : ℝ) < w := by linarith
    refine le_of_mul_le_mul_left ?_ hw0
    nlinarith
  classical
  have hex : ∃ k, δ * n / 8 ≤ (#(groupUnion (gs₀.take k)) : ℝ) :=
    ⟨gs₀.length, by rw [List.take_length]; exact hU₀⟩
  obtain ⟨k, hk_def⟩ : ∃ k, k = Nat.find hex := ⟨_, rfl⟩
  have hk : δ * n / 8 ≤ (#(groupUnion (gs₀.take k)) : ℝ) := hk_def ▸ Nat.find_spec hex
  have hkle : k ≤ gs₀.length :=
    hk_def ▸ Nat.find_min' hex (by rw [List.take_length]; exact hU₀)
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, List.take_zero, groupUnion_nil, card_empty, Nat.cast_zero] at hk
    have : 0 < δ * n / 8 := by positivity
    linarith
  have hkmin : ¬ δ * n / 8 ≤ (#(groupUnion (gs₀.take (k - 1))) : ℝ) :=
    Nat.find_min hex (by omega : k - 1 < Nat.find hex)
  have hlen : (gs₀.take k).length = k := by rw [List.length_take, min_eq_left hkle]
  have hmem : ∀ g ∈ gs₀.take k, g ∈ gs₀ := fun g hg => List.mem_of_mem_take hg
  have hgs : IsGrouping (gs₀.take k) := List.Pairwise.sublist (List.take_sublist k gs₀) hgs₀
  have hg : ∀ g ∈ gs₀.take k, IsUnionOfCells c g ∧ n ≤ w * #g ∧ w * #g ≤ 2 * n :=
    fun g hg' => (hg₀ g (hmem g hg')).2
  -- each group has at most `δn/8` vertices
  have hsmall : ∀ g ∈ gs₀, (#g : ℝ) ≤ δ * n / 8 := by
    intro g hg'
    have h1 : (w : ℝ) * #g ≤ 2 * n := by exact_mod_cast (hg₀ g hg').2.2.2
    have h2 : (16 : ℝ) * #g ≤ δ * w * #g := by
      have : (0 : ℝ) ≤ #g := Nat.cast_nonneg _
      nlinarith
    nlinarith
  refine ⟨gs₀.take k, hgs, hg, hk, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : j < gs₀.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, groupUnion_append,
      groupUnion_cons, groupUnion_nil, union_empty]
    have h1 := card_union_le (groupUnion (gs₀.take j)) gs₀[j]
    have h1' : (#(groupUnion (gs₀.take j) ∪ gs₀[j]) : ℝ) ≤
        #(groupUnion (gs₀.take j)) + #gs₀[j] := by exact_mod_cast h1
    have h2 := hsmall _ (List.getElem_mem hj)
    simp only [Nat.add_sub_cancel] at hkmin
    linarith
  · rw [hlen]
    have h1 := mul_le_length_mul hgs fun g hg' => (hg g hg').2.2
    rw [hlen] at h1
    have h1' : (w : ℝ) * #(groupUnion (gs₀.take k)) ≤ k * (2 * n) := by exact_mod_cast h1
    have h2 : (w : ℝ) * (δ * n / 8) ≤ w * #(groupUnion (gs₀.take k)) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    have h3 : δ * w / 16 * n ≤ k * n := by nlinarith
    exact le_of_mul_le_mul_right h3 hn0

/-- lem::start, step 2, the record (deterministic): the large second-round cells outside the
column groups (fewer than `ℓ⁶` of them) and the groups (at most `w`) are recorded; the derived
pairs number at least `δn/4`, there are at least `δw/16` groups, each of size at least `n / w`,
and the two vertices of a pair have equal numbers of neighbours in every group. -/
theorem start_step2_extract : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ G : Graph n, ¬ StartDegBad G →
    ¬ SizeTest (rounds G 2) (ℓ n ^ 6) →
    ∃ r : Fin n → Option (Fin (ℓ n ^ 6) ⊕ Fin (wStart n)),
      δ * n / 4 ≤ (recPairs r).length ∧ δ * wStart n / 16 ≤ (recGroups r).length ∧
      (∀ g ∈ recGroups r, n ≤ wStart n * #g) ∧
      ∀ xy ∈ recPairs r, ∀ g ∈ recGroups r, nbrCount G g xy.1 = nbrCount G g xy.2 := by
  obtain ⟨N₁, h₁⟩ := start_step2_groups
  obtain ⟨N₂, h₂⟩ := exists_ℓ_pow_six_le
  refine ⟨max (max N₁ N₂) 1, fun n hn G hG hT => ?_⟩
  obtain ⟨gs, hgs, hg, -, hW2, hlen⟩ := h₁ n (by omega) G hG
  have hℓ : ((ℓ n ^ 6 : ℕ) : ℝ) ≤ δ * n / 4 := h₂ n (by omega)
  obtain ⟨hout, -⟩ := start_step2_outside (fun g hg' => (hg g hg').1) hW2 hT
  set B := univ.filter
    (fun v => v ∉ groupUnion gs ∧ n < ℓ n ^ 6 * #(cellAt (rounds G 2) v)) with hB
  have hK : #(B.image (rounds G 2)) ≤ ℓ n ^ 6 :=
    card_image_le_of_big fun v hv => (mem_filter.1 hv).2.2
  have hne : ∀ g ∈ gs, g.Nonempty := by
    intro g hg'
    rw [← card_pos]
    have := (hg g hg').2.1
    rcases Nat.eq_zero_or_pos #g with h | h
    · rw [h] at this
      omega
    · exact h
  have hlenw : gs.length ≤ wStart n := by
    have h1 := length_mul_le_of_le hgs fun g hg' => (hg g hg').2.1
    have h2 : #(groupUnion gs) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    exact Nat.le_of_mul_le_mul_right (h1.trans (Nat.mul_le_mul_left _ h2)) (by omega)
  have hdisj : ∀ g ∈ gs, Disjoint B g := by
    intro g hg'
    rw [Finset.disjoint_left]
    intro v hv hvg
    exact (mem_filter.1 hv).2.1 (subset_groupUnion hg' hvg)
  obtain ⟨r, hpairs, -, hsum, hgr⟩ := exists_record (rounds G 2) B hK gs hgs hne hlenw hdisj
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · have h1 := sum_card_recCells_le r
    rw [hsum, ← two_mul_length_recPairs] at h1
    have h1' : (#B : ℝ) ≤ 2 * (recPairs r).length + ((ℓ n ^ 6 : ℕ) : ℝ) := by
      exact_mod_cast h1
    linarith
  · rw [hgr]
    exact hlen
  · rw [hgr]
    exact fun g hg' => (hg g hg').2.1
  · rw [hgr]
    intro xy hxy g hg'
    exact nbrCount_eq_of_refine_eq (hg g hg').1 (hpairs xy hxy).2.2

end GraphLinear.Refine
