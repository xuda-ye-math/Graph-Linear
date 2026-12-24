import GraphLinear.Transfer.Marks
import GraphLinear.Trials.Patch

/-!
# Independent rows with a requirement on each row (`anchors prop::transfer`)

After the choice and all other entries are fixed, the random positions are the rows of the
unnamed vertices; the rows are independent, each conditioned on its own requirement (its
prescribed parity). `Rows` records the rows, the requirements `ok`, the good rows and the
collision events; `Rows.Valid` states the estimates for one row: a row is bad with conditional
probability at most `δ` given its requirement, and good and colliding with a given other row
with probability at most `β` times the probability of its requirement. Given all requirements
the indicators of the good rows are independent with the rates `Rows.rate`
(`Rows.expect_sample`); a violating colouring whose equal colours are collisions either has a
pairing of `l / 3 + 1` collisions with good first rows, or the sample of the good rows is in the
event of the erased samples (`Rows.viol_subset`).
-/

namespace GraphLinear

open Finset

namespace Transfer

open Random Samples Trials Real Scales
open scoped Classical

noncomputable section

variable {n : ℕ}

/-- Rows of trials indexed by the vertices of an active set. -/
structure Rows (ι : Type*) (n : ℕ) where
  /-- The vertices that have a row (the unnamed vertices). -/
  act : Finset (Fin n)
  /-- The trials of the row of a vertex. -/
  row : Fin n → Finset ι
  /-- The requirement on the row of a vertex (its prescribed parity). -/
  ok : Fin n → Set (ι → Bool)
  /-- The row of the vertex is good (it has at least twelve ones). -/
  good : Fin n → Set (ι → Bool)
  /-- The collision event of two vertices (same side, the same reserved columns). -/
  coll : Fin n → Fin n → Set (ι → Bool)

namespace Rows

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rows ι n)

/-- The indicator that every row meets its requirement. -/
def okAll (y : ι → Bool) : ℝ := ∏ v ∈ R.act, (R.ok v).indicator 1 y

/-- The sample of the vertices with a good row (the vertices without a row count as good). -/
def goodSample (y : ι → Bool) : Sample n := fun v => decide (v ∈ R.act → y ∈ R.good v)

/-- There are `a` vertex-disjoint ordered pairs of active vertices that collide, each with a
good first row. -/
def Paired (a : ℕ) : Set (ι → Bool) :=
  {y | ∃ prs : List (Fin n × Fin n), prs.length = a ∧ Refine.IsPairing prs ∧
    ∀ p ∈ prs, p.1 ∈ R.act ∧ p.2 ∈ R.act ∧ y ∈ R.good p.1 ∧ y ∈ R.coll p.1 p.2}

/-- The conditional rate of a good row given its requirement. -/
def rate (θ : ι → ℝ) (v : Fin n) : ℝ :=
  if v ∈ R.act then prob θ (R.ok v ∩ R.good v) / prob θ (R.ok v) else 1

/-- The hypotheses on the rows: they are disjoint; requirement and goodness of a vertex are
events of its row, a collision is an event of the two rows; a row is bad with conditional
probability at most `δ` given its requirement; and given all other rows, a row is
good and collides with a given other row with probability at most `β` times the probability of
its requirement. -/
structure Valid (θ : ι → ℝ) (δ β : ℝ) : Prop where
  disj : (R.act : Set (Fin n)).PairwiseDisjoint fun v => (R.row v : Set ι)
  ok_det : ∀ v ∈ R.act, DetBy (↑(R.row v)) (· ∈ R.ok v)
  good_det : ∀ v ∈ R.act, DetBy (↑(R.row v)) (· ∈ R.good v)
  coll_det : ∀ v ∈ R.act, ∀ w ∈ R.act, DetBy (↑(R.row v) ∪ ↑(R.row w)) (· ∈ R.coll v w)
  ok_pos : ∀ v ∈ R.act, 0 < prob θ (R.ok v)
  bad_le : ∀ v ∈ R.act, prob θ (R.ok v \ R.good v) ≤ δ * prob θ (R.ok v)
  coll_le : ∀ v ∈ R.act, ∀ w ∈ R.act, v ≠ w → ∀ x,
    condExpect θ (R.row v) ((R.ok v ∩ R.good v ∩ R.coll v w).indicator 1) x ≤
      β * prob θ (R.ok v)

omit [Fintype ι] [DecidableEq ι] in
theorem okAll_nonneg (y : ι → Bool) : 0 ≤ R.okAll y :=
  Finset.prod_nonneg fun _ _ => indicator_one_nonneg _ _

variable {R}

/-- The rows are independent: the requirements of the rows are independent. -/
theorem expect_okAll {θ : ι → ℝ} {δ β : ℝ} (hR : R.Valid θ δ β) :
    expect θ R.okAll = ∏ v ∈ R.act, prob θ (R.ok v) :=
  expect_prod_of_disjoint θ R.act (fun v => (R.row v : Set ι)) hR.disj
    (fun v => (R.ok v).indicator 1) (fun v hv => detBy_indicator (hR.ok_det v hv))

theorem expect_okAll_nonneg {θ : ι → ℝ} (hθ : IsRates θ) : 0 ≤ expect θ R.okAll :=
  Finset.sum_nonneg fun y _ => mul_nonneg (weight_nonneg hθ y) (R.okAll_nonneg y)

/-- The conditional rates of the good rows are probabilities, and at least `1 - δ`. -/
theorem rate_ge {θ : ι → ℝ} (hθ : IsRates θ) {δ β : ℝ} (hR : R.Valid θ δ β) (hδ : 0 ≤ δ) :
    IsRates (R.rate θ) ∧ ∀ v, 1 - δ ≤ R.rate θ v := by
  have key : ∀ v ∈ R.act, prob θ (R.ok v ∩ R.good v) + prob θ (R.ok v \ R.good v) =
      prob θ (R.ok v) := by
    intro v _
    unfold Trials.prob wprob
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_add]
    congr 1
    by_cases h1 : y ∈ R.ok v <;> by_cases h2 : y ∈ R.good v <;> simp [h1, h2]
  have hrate : ∀ v, 1 - δ ≤ R.rate θ v ∧ 0 ≤ R.rate θ v ∧ R.rate θ v ≤ 1 := by
    intro v
    unfold rate
    split_ifs with hv
    · have hp := hR.ok_pos v hv
      have h1 := hR.bad_le v hv
      have h2 := key v hv
      have h3 : 0 ≤ prob θ (R.ok v ∩ R.good v) := prob_nonneg hθ _
      have h4 : 0 ≤ prob θ (R.ok v \ R.good v) := prob_nonneg hθ _
      refine ⟨?_, div_nonneg h3 hp.le, ?_⟩
      · rw [le_div_iff₀ hp]
        nlinarith
      · rw [div_le_one hp]
        linarith
    · exact ⟨by linarith, zero_le_one, le_rfl⟩
  exact ⟨fun v => (hrate v).2, fun v => (hrate v).1⟩

/-- The weight of a sample under the conditional rates: the vertices without a row are in the
sample. -/
theorem weight_rate (θ : ι → ℝ) (Γ : Sample n) :
    Trials.weight (R.rate θ) Γ =
      (if ∀ v, v ∉ R.act → Γ v = true then (1 : ℝ) else 0) *
        ∏ v ∈ R.act, (if Γ v then R.rate θ v else 1 - R.rate θ v) := by
  unfold Trials.weight
  rw [← Finset.prod_mul_prod_compl R.act, mul_comm]
  congr 1
  by_cases h : ∀ v, v ∉ R.act → Γ v = true
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun v hv => ?_
    have hv' : v ∉ R.act := Finset.mem_compl.1 hv
    simp [rate, hv', h v hv']
  · rw [ite_eq_right h]
    obtain ⟨v, hv⟩ := not_forall.1 h
    obtain ⟨hv1, hv2⟩ := Classical.not_imp.1 hv
    refine Finset.prod_eq_zero (Finset.mem_compl.2 hv1) ?_
    simp [rate, hv1, hv2]

/-- **The good rows are independent indicators**: given the requirements of
all rows, the indicators of the good rows are independent with the rates `R.rate θ`. -/
theorem expect_sample {θ : ι → ℝ} {δ β : ℝ} (hR : R.Valid θ δ β) (S : Set (Sample n)) :
    expect θ (fun y => R.okAll y * S.indicator 1 (R.goodSample y)) =
      expect θ R.okAll * prob (R.rate θ) S := by
  have hdec : ∀ y, R.okAll y * S.indicator 1 (R.goodSample y) =
      ∑ Γ : Sample n, S.indicator 1 Γ * ((if ∀ v, v ∉ R.act → Γ v = true then (1 : ℝ) else 0) *
        ∏ v ∈ R.act, ((R.ok v).indicator 1 y *
          (if decide (y ∈ R.good v) = Γ v then (1 : ℝ) else 0))) := by
    intro y
    have hgs : ∀ v, R.goodSample y v = true ↔ (v ∈ R.act → y ∈ R.good v) :=
      fun v => decide_eq_true_iff
    rw [Finset.sum_eq_single (R.goodSample y)]
    · have h1 : ∀ v, v ∉ R.act → R.goodSample y v = true :=
        fun v hv => (hgs v).2 fun h => absurd h hv
      have h2 : ∀ v ∈ R.act, decide (y ∈ R.good v) = R.goodSample y v := fun v hv => by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, hgs]
        exact ⟨fun h _ => h, fun h => h hv⟩
      rw [ite_eq_left h1, one_mul, mul_comm]
      congr 1
      unfold okAll
      refine Finset.prod_congr rfl fun v hv => ?_
      rw [ite_eq_left (h2 v hv), mul_one]
    · intro Γ _ hΓ
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hΓ
      by_cases hva : v ∈ R.act
      · have hz : (∏ v ∈ R.act, ((R.ok v).indicator 1 y *
            (if decide (y ∈ R.good v) = Γ v then (1 : ℝ) else 0))) = 0 := by
          refine Finset.prod_eq_zero hva ?_
          have hne : ¬ (decide (y ∈ R.good v) = Γ v) := fun h => hv (by
            rw [← h, Bool.eq_iff_iff, decide_eq_true_iff, hgs]
            exact ⟨fun h _ => h, fun h => h hva⟩)
          rw [ite_eq_right hne, mul_zero]
        rw [hz, mul_zero, mul_zero]
      · have hne : ¬ (∀ v, v ∉ R.act → Γ v = true) := fun h => hv (by
          rw [h v hva]
          exact ((hgs v).2 fun h' => absurd h' hva).symm)
        rw [ite_eq_right hne, zero_mul, mul_zero]
    · intro h
      exact absurd (mem_univ _) h
  have hg : ∀ Γ : Sample n, ∀ v ∈ R.act, DetBy (↑(R.row v)) (fun y : ι → Bool =>
      (R.ok v).indicator (1 : (ι → Bool) → ℝ) y *
        (if decide (y ∈ R.good v) = Γ v then (1 : ℝ) else 0)) := by
    intro Γ v hv x y hxy
    have h1 := detBy_indicator (hR.ok_det v hv) x y hxy
    have h2 : (x ∈ R.good v) = (y ∈ R.good v) := hR.good_det v hv x y hxy
    simp only [h1, h2]
  have hval : ∀ Γ : Sample n, ∀ v ∈ R.act, expect θ (fun y : ι → Bool =>
      (R.ok v).indicator (1 : (ι → Bool) → ℝ) y *
        (if decide (y ∈ R.good v) = Γ v then (1 : ℝ) else 0)) =
      prob θ (R.ok v) * (if Γ v then R.rate θ v else 1 - R.rate θ v) := by
    intro Γ v hv
    have hp := hR.ok_pos v hv
    have hadd := prob_inter_add_diff θ (R.ok v) (R.good v)
    have hrate : R.rate θ v = prob θ (R.ok v ∩ R.good v) / prob θ (R.ok v) := by
      unfold rate
      rw [ite_eq_left hv]
    have h3 : prob θ (R.ok v) * (prob θ (R.ok v ∩ R.good v) / prob θ (R.ok v)) =
        prob θ (R.ok v ∩ R.good v) := by
      field_simp
    cases hΓ : Γ v
    · have e : (fun y : ι → Bool => (R.ok v).indicator (1 : (ι → Bool) → ℝ) y *
          (if decide (y ∈ R.good v) = false then (1 : ℝ) else 0)) =
          (R.ok v \ R.good v).indicator 1 := by
        funext y
        by_cases h1 : y ∈ R.ok v <;> by_cases h2 : y ∈ R.good v <;> simp [h1, h2]
      rw [e]
      show prob θ (R.ok v \ R.good v) = _
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hrate, mul_sub, mul_one, h3]
      linarith
    · have e : (fun y : ι → Bool => (R.ok v).indicator (1 : (ι → Bool) → ℝ) y *
          (if decide (y ∈ R.good v) = true then (1 : ℝ) else 0)) =
          (R.ok v ∩ R.good v).indicator 1 := by
        funext y
        by_cases h1 : y ∈ R.ok v <;> by_cases h2 : y ∈ R.good v <;> simp [h1, h2]
      rw [e]
      show prob θ (R.ok v ∩ R.good v) = _
      simp only [↓reduceIte]
      rw [hrate, h3]
  have hprod : ∀ Γ : Sample n, expect θ (fun y => ∏ v ∈ R.act,
      ((R.ok v).indicator (1 : (ι → Bool) → ℝ) y *
        (if decide (y ∈ R.good v) = Γ v then (1 : ℝ) else 0))) =
      (∏ v ∈ R.act, prob θ (R.ok v)) *
        ∏ v ∈ R.act, (if Γ v then R.rate θ v else 1 - R.rate θ v) := by
    intro Γ
    rw [expect_prod_of_disjoint θ R.act (fun v => (R.row v : Set ι)) hR.disj _ (hg Γ),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (hval Γ)
  have hE : expect θ (fun y => R.okAll y * S.indicator 1 (R.goodSample y)) =
      ∑ Γ : Sample n, S.indicator 1 Γ * ((if ∀ v, v ∉ R.act → Γ v = true then (1 : ℝ) else 0) *
        expect θ (fun y => ∏ v ∈ R.act, ((R.ok v).indicator (1 : (ι → Bool) → ℝ) y *
          (if decide (y ∈ R.good v) = Γ v then (1 : ℝ) else 0)))) := by
    unfold Trials.expect wexpect
    simp_rw [hdec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Γ _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hE, expect_okAll hR]
  show _ = _ * ∑ Γ : Sample n, Trials.weight (R.rate θ) Γ * S.indicator 1 Γ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  rw [hprod Γ, weight_rate]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Deterministic: a violating colouring whose equal colours are collisions
either has a pairing of `l / 3 + 1` collisions with good first rows, or the sample of the good
rows is in the event of the erased samples. -/
theorem viol_subset (R : Rows ι n) (V : (Fin n → ℕ) → Prop) (χ : (ι → Bool) → Fin n → ℕ)
    (hχ : ∀ y, ∀ v ∈ R.act, ∀ w ∈ R.act, v ≠ w → χ y v = χ y w → y ∈ R.coll v w) (l : ℕ)
    (y : ι → Bool) (hV : V (χ y)) :
    R.goodSample y ∈ erasedViol R.act V l ∨ y ∈ R.Paired (l / 3 + 1) := by
  by_cases hl : #(collSet R.act (R.goodSample y) (χ y)) ≤ l
  · exact Or.inl (mem_erasedViol_of_card_collSet_le hV hl)
  · obtain ⟨prs, hlen, hpair, hp⟩ := exists_pairing_of_collSet (not_le.1 hl)
    refine Or.inr ⟨prs, hlen, hpair, fun p hp' => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hp p hp'
    have hg : y ∈ R.good p.1 := by
      have := of_decide_eq_true h3
      exact this h1
    exact ⟨h1, h2, hg, hχ y p.1 h1 p.2 h2 (hpair.fst_ne_snd hp') h4⟩

end Rows

end

end Transfer

end GraphLinear
