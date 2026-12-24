import GraphLinear.Trials.RowCond

/-!
# Good rows

A row is a finite set `R` of trials, each in a cell `cell e : ℕ`. The row is good
(`Row.Good R cell k`) when exactly `k` of its trials are ones and these lie in `k` distinct cells
(propagation lem::renew). The good rows are the disjoint union of the patterns `goodSets`; if
every cell has at most `B` positions and `2 (k - 1) B ≤ |R|`, there are at least
`(|R|/2)^k / k!` patterns (`card_goodSets_ge`), and under one-bit conditional bounds `[lo, hi]`
the row is good, given the trials outside it, with conditional weight at least
`((|R|/2)^k / k!) lo^k (1 - |R| hi)` (`Row.good_condGE`, step R3).
-/

namespace GraphLinear

open Finset
open scoped Classical

namespace Trials

namespace Row

open Random Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positions of the row `R` whose trial is a one. -/
def ones (R : Finset ι) (x : ι → Bool) : Finset ι := R.filter fun e => x e = true

/-- lem::renew, "good row": exactly `k` ones among the trials of the row, in `k` distinct
cells. -/
def Good (R : Finset ι) (cell : ι → ℕ) (k : ℕ) : Set (ι → Bool) :=
  {x | #(ones R x) = k ∧ Set.InjOn cell (ones R x : Set ι)}

/-- The sets of `k` positions of the row in `k` distinct cells: the patterns of the good
rows. -/
noncomputable def goodSets (R : Finset ι) (cell : ι → ℕ) (k : ℕ) : Finset (Finset ι) :=
  (R.powersetCard k).filter fun T => Set.InjOn cell (T : Set ι)

omit [Fintype ι] [DecidableEq ι] in
theorem ones_congr {R : Finset ι} {x y : ι → Bool} (h : ∀ i ∈ (↑R : Set ι), x i = y i) :
    ones R x = ones R y := by
  unfold ones
  exact Finset.filter_congr fun e he => by rw [h e (Finset.mem_coe.2 he)]

omit [Fintype ι] [DecidableEq ι] in
/-- Being good depends only on the trials of the row. -/
theorem good_detBy (R : Finset ι) (cell : ι → ℕ) (k : ℕ) :
    DetBy (↑R : Set ι) (· ∈ Good R cell k) := by
  intro x y h
  show (#(ones R x) = k ∧ Set.InjOn cell (ones R x : Set ι)) =
    (#(ones R y) = k ∧ Set.InjOn cell (ones R y : Set ι))
  rw [ones_congr h]

omit [Fintype ι] in
theorem ones_eq_of_mem_cyl {R T : Finset ι} (hT : T ⊆ R) {x : ι → Bool}
    (hx : x ∈ cyl R fun i => decide (i ∈ T)) : ones R x = T := by
  ext i
  unfold ones
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hi, hxi⟩
    have := hx i hi
    rw [hxi] at this
    simpa using this.symm
  · intro hi
    refine ⟨hT hi, ?_⟩
    rw [hx i (hT hi)]
    simpa using hi

omit [Fintype ι] in
/-- The good rows are the rows whose ones form one of the patterns `goodSets`. -/
theorem good_eq_biUnion (R : Finset ι) (cell : ι → ℕ) (k : ℕ) :
    Good R cell k = ⋃ T ∈ goodSets R cell k, cyl R fun i => decide (i ∈ T) := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hk, hinj⟩
    refine ⟨ones R x, ?_, ?_⟩
    · unfold goodSets
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.filter_subset _ _, hk⟩, hinj⟩
    · intro i hi
      by_cases hxi : x i = true
      · have : i ∈ ones R x := Finset.mem_filter.2 ⟨hi, hxi⟩
        simp [this, hxi]
      · have : i ∉ ones R x := fun hm => hxi (Finset.mem_filter.1 hm).2
        simpa [this] using hxi
  · rintro ⟨T, hT, hx⟩
    unfold goodSets at hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    have e := ones_eq_of_mem_cyl hT.1.1 hx
    show #(ones R x) = k ∧ Set.InjOn cell (ones R x : Set ι)
    rw [e]
    exact ⟨hT.1.2, hT.2⟩

omit [Fintype ι] [DecidableEq ι] in
/-- lem::renew, step R3 (counting): a `k`-pattern in distinct cells extends in at least
`|R| - k B` ways when every cell has at most `B` positions, and every `(k+1)`-pattern arises
at most `k + 1` times. -/
theorem card_goodSets_step (R : Finset ι) (cell : ι → ℕ) (B : ℕ)
    (hB : ∀ i, #(R.filter fun e => cell e = i) ≤ B) (k : ℕ) :
    (#R - k * B) * #(goodSets R cell k) ≤ (k + 1) * #(goodSets R cell (k + 1)) := by
  let P : Finset (Σ _ : Finset ι, ι) :=
    (goodSets R cell k).sigma fun T => R.filter fun e => cell e ∉ T.image cell
  have hlow : (#R - k * B) * #(goodSets R cell k) ≤ #P := by
    rw [Finset.card_sigma, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun T hT => ?_
    have hT' := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT).1
    have hsplit := Finset.card_filter_add_card_filter_not (s := R)
      (p := fun e => cell e ∈ T.image cell)
    have hin : #(R.filter fun e => cell e ∈ T.image cell) ≤ k * B := by
      have hsub : (R.filter fun e => cell e ∈ T.image cell) ⊆
          (T.image cell).biUnion fun i => R.filter fun e => cell e = i := by
        intro e he
        rw [Finset.mem_filter] at he
        exact Finset.mem_biUnion.2 ⟨cell e, he.2, Finset.mem_filter.2 ⟨he.1, rfl⟩⟩
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine (Finset.sum_le_sum fun i _ => hB i).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right B (Finset.card_image_le.trans hT'.2.le)
    omega
  have hmem : ∀ p ∈ P, p.1 ∈ goodSets R cell k ∧ p.2 ∈ R ∧ p.2 ∉ p.1 ∧
      insert p.2 p.1 ∈ goodSets R cell (k + 1) := by
    intro p hp
    rw [Finset.mem_sigma] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [Finset.mem_filter] at hp2
    have hT := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hp1).1
    have hinj : Set.InjOn cell (p.1 : Set ι) := (Finset.mem_filter.1 hp1).2
    have hnot : p.2 ∉ p.1 := fun hm => hp2.2 (Finset.mem_image_of_mem cell hm)
    refine ⟨hp1, hp2.1, hnot, ?_⟩
    unfold goodSets
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset hp2.1 hT.1, by
      rw [Finset.card_insert_of_notMem hnot, hT.2]⟩, ?_⟩
    rw [Finset.coe_insert, Set.injOn_insert (by simpa using hnot)]
    refine ⟨hinj, ?_⟩
    rintro ⟨e, he, hce⟩
    exact hp2.2 (Finset.mem_image.2 ⟨e, he, hce⟩)
  have hup : #P ≤ (k + 1) * #(goodSets R cell (k + 1)) := by
    have h1 := Finset.card_le_mul_card_image (f := fun p : Σ _ : Finset ι, ι => insert p.2 p.1)
      P (k + 1) ?_
    · refine h1.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
      intro T' hT'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hT'
      exact (hmem p hp).2.2.2
    · intro T' hT'
      obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.1 hT'
      have hcard : #(insert p₀.2 p₀.1) = k + 1 :=
        (Finset.mem_powersetCard.1 (Finset.mem_filter.1 (hmem p₀ hp₀).2.2.2).1).2
      refine (Finset.card_le_card_of_injOn (fun p => p.2) ?_ ?_).trans hcard.le
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter] at hp
        rw [Finset.mem_coe, ← hp.2]
        exact Finset.mem_insert_self _ _
      · rintro ⟨T, e⟩ hp ⟨T2, e2⟩ hp' heq
        rw [Finset.mem_coe, Finset.mem_filter] at hp hp'
        have heq' : e = e2 := heq
        subst heq'
        have hn1 : e ∉ T := (hmem _ hp.1).2.2.1
        have hn2 : e ∉ T2 := (hmem _ hp'.1).2.2.1
        have h3 : insert e T = insert e T2 := hp.2.trans hp'.2.symm
        have h4 : T = T2 := by
          rw [← Finset.erase_insert hn1, ← Finset.erase_insert hn2, h3]
        rw [h4]
  exact hlow.trans hup

omit [Fintype ι] [DecidableEq ι] in
/-- lem::renew, step R3 (counting; "after choosing one position there are at least `sN/2`
choices outside its cell"): if every cell has at most `B` positions and
`2 (k - 1) B ≤ |R|`, there are at least `(|R|/2)^k / k!` patterns of `k` positions in
distinct cells. -/
theorem card_goodSets_ge (R : Finset ι) (cell : ι → ℕ) (B : ℕ)
    (hB : ∀ i, #(R.filter fun e => cell e = i) ≤ B) (k : ℕ) (hk : 2 * (k - 1) * B ≤ #R) :
    ((#R : ℝ) / 2) ^ k / (k.factorial : ℝ) ≤ #(goodSets R cell k) := by
  have key : ∀ j, j ≤ k → ((#R : ℝ) / 2) ^ j ≤ (j.factorial : ℝ) * #(goodSets R cell j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : goodSets R cell 0 = {∅} := by
        unfold goodSets
        rw [Finset.powersetCard_zero]
        ext T
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl
          exact ⟨rfl, by simp⟩
      rw [h0]
      simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := card_goodSets_step R cell B hB j
      have hjB : 2 * (j * B) ≤ #R := by
        have h5 : j * B ≤ (k - 1) * B := Nat.mul_le_mul_right B (by omega)
        calc 2 * (j * B) ≤ 2 * ((k - 1) * B) := by omega
          _ = 2 * (k - 1) * B := by ring
          _ ≤ #R := hk
      have h3 : (#R : ℝ) / 2 ≤ ((#R - j * B : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have h6 : ((2 * (j * B) : ℕ) : ℝ) ≤ #R := by exact_mod_cast hjB
        push_cast at h6 ⊢
        linarith
      have h2' : ((#R - j * B : ℕ) : ℝ) * #(goodSets R cell j) ≤
          ((j : ℝ) + 1) * #(goodSets R cell (j + 1)) := by exact_mod_cast h2
      have hf : (0 : ℝ) ≤ (j.factorial : ℝ) := by positivity
      calc ((#R : ℝ) / 2) ^ (j + 1) = ((#R : ℝ) / 2) ^ j * ((#R : ℝ) / 2) := pow_succ _ _
        _ ≤ ((j.factorial : ℝ) * #(goodSets R cell j)) * ((#R - j * B : ℕ) : ℝ) :=
          mul_le_mul h1 h3 (by positivity) (by positivity)
        _ = (j.factorial : ℝ) * (((#R - j * B : ℕ) : ℝ) * #(goodSets R cell j)) := by ring
        _ ≤ (j.factorial : ℝ) * (((j : ℝ) + 1) * #(goodSets R cell (j + 1))) :=
          mul_le_mul_of_nonneg_left h2' hf
        _ = ((j + 1).factorial : ℝ) * #(goodSets R cell (j + 1)) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf]
  linarith [key k le_rfl]

/-- lem::renew, step R3 (each pattern "one bit at a time"): given the trials outside the
row, the row is good with conditional weight at least the number of patterns times
`lo^k (1 - hi)^(|R| - k)`. -/
theorem good_condGE_card {s : Set ι} {w : (ι → Bool) → ℝ} {lo hi : ℝ} (h : CondBdd s w lo hi)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) {R : Finset ι} (hR : ↑R ⊆ s) (cell : ι → ℕ) (k : ℕ) :
    CondGE R w (Good R cell k) (#(goodSets R cell k) * (lo ^ k * (1 - hi) ^ (#R - k))) := by
  rw [good_eq_biUnion]
  refine CondGE.biUnion_disjoint h.1 _ _ ?_ ?_
  · intro T hT T' hT' hne
    rw [Set.disjoint_left]
    intro x hx hx'
    have hTR : T ⊆ R := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT).1).1
    have hTR' : T' ⊆ R := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT').1).1
    exact hne ((ones_eq_of_mem_cyl hTR hx).symm.trans (ones_eq_of_mem_cyl hTR' hx'))
  · intro T hT
    have hT' := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT).1
    have h1 := h.condGE_cyl hlo hhi (Finset.Subset.refl R) hR (fun i => decide (i ∈ T))
    have e1 : R.filter (fun i => decide (i ∈ T) = true) = T := by
      ext i
      simp only [Finset.mem_filter, decide_eq_true_eq]
      exact ⟨fun hi => hi.2, fun hi => ⟨hT'.1 hi, hi⟩⟩
    have e2 : R.filter (fun i => decide (i ∈ T) = false) = R \ T := by
      ext i
      simp [Finset.mem_sdiff]
    rw [e1, e2, Finset.card_sdiff_of_subset hT'.1, hT'.2] at h1
    exact h1

/-- **lem::renew, step R3** for an abstract row: if every cell has at most `B` positions and
`2 (k - 1) B ≤ |R|`, then given the trials outside the row, the row is good with conditional
weight at least `((|R|/2)^k / k!) lo^k (1 - |R| hi)`. -/
theorem good_condGE {s : Set ι} {w : (ι → Bool) → ℝ} {lo hi : ℝ} (h : CondBdd s w lo hi)
    (hlo : 0 ≤ lo) (hhi0 : 0 ≤ hi) (hhi : hi ≤ 1) {R : Finset ι} (hR : ↑R ⊆ s) (cell : ι → ℕ)
    (B : ℕ) (hB : ∀ i, #(R.filter fun e => cell e = i) ≤ B) (k : ℕ)
    (hk : 2 * (k - 1) * B ≤ #R) :
    CondGE R w (Good R cell k)
      (((#R : ℝ) / 2) ^ k / (k.factorial : ℝ) * lo ^ k * (1 - #R * hi)) := by
  have hw := h.1
  have hc := card_goodSets_ge R cell B hB k hk
  have h1 := good_condGE_card h hlo hhi hR cell k
  refine h1.mono_bound hw ?_
  have hA0 : (0 : ℝ) ≤ ((#R : ℝ) / 2) ^ k / (k.factorial : ℝ) := by positivity
  have hpow : 1 - (#R : ℝ) * hi ≤ (1 - hi) ^ (#R - k) := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -hi by linarith) (#R - k)
    have hle : ((#R - k : ℕ) : ℝ) ≤ #R := by exact_mod_cast Nat.sub_le _ _
    have h5 : ((#R - k : ℕ) : ℝ) * hi ≤ #R * hi := mul_le_mul_of_nonneg_right hle hhi0
    calc 1 - (#R : ℝ) * hi ≤ 1 + ((#R - k : ℕ) : ℝ) * (-hi) := by linarith
      _ ≤ (1 + -hi) ^ (#R - k) := hb
      _ = (1 - hi) ^ (#R - k) := by ring_nf
  have hp0 : (0 : ℝ) ≤ (1 - hi) ^ (#R - k) := pow_nonneg (by linarith) _
  have hl0 : (0 : ℝ) ≤ lo ^ k := pow_nonneg hlo k
  calc ((#R : ℝ) / 2) ^ k / (k.factorial : ℝ) * lo ^ k * (1 - #R * hi)
      ≤ ((#R : ℝ) / 2) ^ k / (k.factorial : ℝ) * lo ^ k * (1 - hi) ^ (#R - k) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hA0 hl0)
    _ ≤ #(goodSets R cell k) * lo ^ k * (1 - hi) ^ (#R - k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hl0) hp0
    _ = #(goodSets R cell k) * (lo ^ k * (1 - hi) ^ (#R - k)) := by ring

end Row

end Trials

end GraphLinear
