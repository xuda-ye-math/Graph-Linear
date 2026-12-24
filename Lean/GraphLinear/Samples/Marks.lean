import GraphLinear.Samples.Basic

/-!
# The four mark sets

`anchors def::marks`. The marks are four independent samples `M : Fin 4 → Sample n`: all `4 n`
membership trials are independent with probability `99/100`. `markProb` is their law; it is the
law of independent trials on `Fin 4 × Fin n` (`markProb_eq_prob`). The probability of an event
is the average of its conditional probability when one sample is drawn again
(`markProb_eq_sum_update`), which gives the two-stage bound `markProb_le_stage`. The union of
the four sets is one sample with the membership probability `1 - 10⁻⁸`
(`markProb_markUnion`).
-/

namespace GraphLinear

open Finset

namespace Samples

open Random Real

variable {n : ℕ}

/-! ### The four mark sets -/

/-- `anchors def::marks`: the four mark sets; `M i v` says whether `v` is in the set number
`i`. -/
abbrev Marks (n : ℕ) := Fin 4 → Sample n

/-- The probability of an outcome of the four mark sets. -/
noncomputable def markWeight (M : Marks n) : ℝ := ∏ i, Trials.weight (fun _ => markRate) (M i)

/-- The probability of a set of outcomes of the marks: all `4 n` membership trials are
independent with probability `99/100`. -/
noncomputable def markProb (E : Set (Marks n)) : ℝ := wprob markWeight E

/-- The expectation of a function of the marks. -/
noncomputable def markExpect (g : Marks n → ℝ) : ℝ := wexpect markWeight g

theorem markWeight_nonneg (M : Marks n) : 0 ≤ markWeight M :=
  Finset.prod_nonneg fun i _ => Trials.weight_nonneg isRates_markRate (M i)

/-- Total mass one. -/
theorem sum_markWeight : ∑ M : Marks n, markWeight M = 1 := by
  have h := Fintype.prod_sum (fun (_ : Fin 4) (x : Sample n) =>
    Trials.weight (fun _ => markRate) x)
  unfold markWeight
  rw [← h]
  simp [Trials.sum_weight]

theorem markProb_nonneg (E : Set (Marks n)) : 0 ≤ markProb E :=
  wprob_nonneg markWeight_nonneg E

theorem markProb_mono {E F : Set (Marks n)} (h : E ⊆ F) : markProb E ≤ markProb F :=
  wprob_mono markWeight_nonneg h

theorem markProb_univ : markProb (Set.univ : Set (Marks n)) = 1 := by
  rw [markProb, wprob_univ, sum_markWeight]

theorem markProb_le_one (E : Set (Marks n)) : markProb E ≤ 1 :=
  (wprob_le_total markWeight_nonneg E).trans_eq sum_markWeight

theorem markProb_union_le (E F : Set (Marks n)) : markProb (E ∪ F) ≤ markProb E + markProb F :=
  wprob_union_le markWeight_nonneg E F

theorem markProb_biUnion_le {κ : Type*} (s : Finset κ) (E : κ → Set (Marks n)) :
    markProb (⋃ k ∈ s, E k) ≤ ∑ k ∈ s, markProb (E k) :=
  wprob_biUnion_le markWeight_nonneg s E

theorem markProb_compl (E : Set (Marks n)) : markProb Eᶜ = 1 - markProb E := by
  rw [markProb, wprob_compl, sum_markWeight]
  rfl

/-- The marks are one family of `4 n` independent trials: every tool for independent trials
applies to them with `ι = Fin 4 × Fin n`. -/
theorem markProb_eq_prob (E : Set (Marks n)) :
    markProb E =
      Trials.prob (fun _ : Fin 4 × Fin n => markRate) {x | (fun i v => x (i, v)) ∈ E} := by
  unfold markProb Trials.prob wprob
  refine Fintype.sum_equiv (Equiv.curry (Fin 4) (Fin n) Bool).symm _ _ fun M => ?_
  have hw : markWeight M = Trials.weight (fun _ : Fin 4 × Fin n => markRate)
      ((Equiv.curry (Fin 4) (Fin n) Bool).symm M) := by
    unfold markWeight Trials.weight
    rw [Fintype.prod_prod_type]
    rfl
  rw [hw]
  rfl

private theorem indicator_preimage_one {α β : Type*} (f : α → β) (E : Set β) (y : α) :
    ({x | f x ∈ E} : Set α).indicator (1 : α → ℝ) y = E.indicator 1 (f y) := by
  by_cases h : f y ∈ E
  · rw [Set.indicator_of_mem (show y ∈ {x | f x ∈ E} from h), Set.indicator_of_mem h]
    rfl
  · rw [Set.indicator_of_notMem (show y ∉ {x | f x ∈ E} from h), Set.indicator_of_notMem h]

/-- Exchanging the sample number `i` of the marks with another sample. -/
theorem Marks.weight_update_mul (M : Marks n) (i : Fin 4) (N : Sample n) :
    markWeight (Function.update M i N) * Trials.weight (fun _ => markRate) (M i) =
      markWeight M * Trials.weight (fun _ => markRate) N := by
  unfold markWeight
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i
    (fun j => Trials.weight (fun _ => markRate) (M j))]
  have h : ∏ j ∈ {i}ᶜ, Trials.weight (fun _ => markRate) (Function.update M i N j) =
      ∏ j ∈ {i}ᶜ, Trials.weight (fun _ => markRate) (M j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (by simpa using hj)]
  rw [h, Function.update_self]
  ring

/-- **Fubini for the marks**: the probability of an event is the average, over the marks, of
its conditional probability when the sample number `i` is drawn again. -/
theorem markProb_eq_sum_update (i : Fin 4) (E : Set (Marks n)) :
    markProb E = ∑ M, markWeight M * sampleProb {N | Function.update M i N ∈ E} := by
  let e : Marks n × Sample n ≃ Marks n × Sample n :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 : ∑ M, markWeight M * sampleProb {N | Function.update M i N ∈ E} =
      ∑ p : Marks n × Sample n, markWeight p.1 * Trials.weight (fun _ => markRate) p.2 *
        E.indicator 1 (Function.update p.1 i p.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun M _ => ?_
    unfold sampleProb Trials.prob wprob
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [indicator_preimage_one (fun N => Function.update M i N) E N]
    ring
  have h2 : ∑ p : Marks n × Sample n, markWeight p.1 * Trials.weight (fun _ => markRate) p.2 *
        E.indicator 1 (Function.update p.1 i p.2) =
      ∑ p : Marks n × Sample n, markWeight p.1 * Trials.weight (fun _ => markRate) p.2 *
        E.indicator 1 p.1 := by
    refine Fintype.sum_equiv e _ _ fun p => ?_
    show _ = markWeight (Function.update p.1 i p.2) * Trials.weight (fun _ => markRate) (p.1 i) *
      E.indicator 1 (Function.update p.1 i p.2)
    rw [Marks.weight_update_mul]
  rw [h1, h2, Fintype.sum_prod_type]
  unfold markProb wprob
  refine Finset.sum_congr rfl fun M _ => ?_
  show _ = ∑ N : Sample n, markWeight M * Trials.weight (fun _ => markRate) N * E.indicator 1 M
  rw [← Finset.sum_mul, ← Finset.mul_sum, Trials.sum_weight, mul_one]

/-- **Two stages for the marks** (`disparity lem::up`: `M₂` given `M₁`; `components
lem::active`: `M₃` given `(M₁, M₂)` and `M₄` given the first three): if outside a bad event `B`
the event `E` has conditional probability at most `ε₂` when the sample number `i` is drawn
again, then `Pr(E) ≤ Pr(B) + ε₂`. (When `B` does not depend on the sample number `i` and
`B ⊆ E`, the conditional probability is that of `E \ B` given the other samples.) -/
theorem markProb_le_stage (i : Fin 4) (E B : Set (Marks n)) {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hB : markProb B ≤ ε₁)
    (h : ∀ M, M ∉ B → sampleProb {N | Function.update M i N ∈ E} ≤ ε₂) :
    markProb E ≤ ε₁ + ε₂ := by
  rw [markProb_eq_sum_update i E]
  have key : ∀ M : Marks n, markWeight M * sampleProb {N | Function.update M i N ∈ E} ≤
      markWeight M * B.indicator 1 M + markWeight M * ε₂ := by
    intro M
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (markWeight_nonneg M)
    by_cases hM : M ∈ B
    · have h1 : B.indicator (1 : Marks n → ℝ) M = 1 := by simp [hM]
      have h2 := sampleProb_le_one {N | Function.update M i N ∈ E}
      rw [h1]
      linarith
    · have h1 : B.indicator (1 : Marks n → ℝ) M = 0 := by simp [hM]
      rw [h1, zero_add]
      exact h M hM
  refine (Finset.sum_le_sum fun M _ => key M).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_markWeight, one_mul]
  exact add_le_add hB le_rfl

/-! ### The union of the marks -/

/-- The union of the four mark sets. -/
def markUnion (M : Marks n) : Sample n := fun v => decide (∃ i, M i v = true)

theorem markUnion_eq_true_iff (M : Marks n) (v : Fin n) :
    markUnion M v = true ↔ ∃ i, M i v = true := by
  simp [markUnion]

/-- The probability that a vertex is in the union of the marks: `1 - 100⁻⁴ = 1 - 10⁻⁸`. -/
noncomputable def unionRate : ℝ := 1 - (1 / 100) ^ 4

/-- The law of the union at one vertex: the four memberships fail together with probability
`(1/100)^4`. -/
theorem Marks.sum_weight_union (b : Bool) :
    ∑ c : Fin 4 → Bool, Trials.weight (fun _ => markRate) c *
      (if decide (∃ i, c i = true) = b then (1 : ℝ) else 0) =
      if b then unionRate else 1 - unionRate := by
  have h0 : Trials.weight (fun _ : Fin 4 => markRate) (fun _ => false) = (1 / 100) ^ 4 := by
    unfold Trials.weight markRate
    simp only [Bool.false_eq_true, ite_false, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  have key : ∀ c : Fin 4 → Bool, (decide (∃ i, c i = true) = false) ↔ c = fun _ => false := by
    intro c
    simp only [decide_eq_false_iff_not, not_exists, Bool.not_eq_true, funext_iff]
  cases b
  · have e : ∀ c : Fin 4 → Bool, (if decide (∃ i, c i = true) = false then (1 : ℝ) else 0) =
        if c = (fun _ => false) then 1 else 0 := fun c => by simp only [key]
    simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, h0]
    unfold unionRate
    simp
  · have e : ∀ c : Fin 4 → Bool, (if decide (∃ i, c i = true) = true then (1 : ℝ) else 0) =
        1 - if c = (fun _ => false) then 1 else 0 := fun c => by
      by_cases hc : c = fun _ => false
      · rw [(key c).2 hc]
        simp [hc]
      · have h : decide (∃ i, c i = true) = true := by
          cases hd : decide (∃ i, c i = true)
          · exact absurd ((key c).1 hd) hc
          · rfl
        rw [h]
        simp [hc]
    simp only [e, mul_sub, mul_one, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, h0, Trials.sum_weight]
    unfold unionRate
    simp

/-- The union of the four mark sets is one sample with the membership probability
`1 - 10⁻⁸`, the trials being independent (`anchors prop::transfer`, step X6). -/
theorem markProb_markUnion (S : Set (Sample n)) :
    markProb {M | markUnion M ∈ S} = Trials.prob (fun _ => unionRate) S := by
  classical
  have hpt : ∀ x : Sample n, ∑ M : Marks n, markWeight M *
      (if markUnion M = x then (1 : ℝ) else 0) = Trials.weight (fun _ => unionRate) x := by
    intro x
    have e1 : ∀ M : Marks n, markWeight M * (if markUnion M = x then (1 : ℝ) else 0) =
        ∏ v, (Trials.weight (fun _ => markRate) (fun i => M i v) *
          (if decide (∃ i, M i v = true) = x v then (1 : ℝ) else 0)) := by
      intro M
      rw [Finset.prod_mul_distrib]
      congr 1
      · unfold markWeight Trials.weight
        exact Finset.prod_comm
      · by_cases h : markUnion M = x
        · rw [ite_eq_left h]
          exact (Finset.prod_eq_one fun v _ => ite_eq_left (congrFun h v)).symm
        · rw [ite_eq_right h]
          obtain ⟨v, hv⟩ : ∃ v, markUnion M v ≠ x v := by
            by_contra hc
            exact h (funext fun v => not_not.1 (not_exists.1 hc v))
          exact (Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)).symm
    simp_rw [e1]
    refine (Fintype.sum_equiv (Equiv.piComm fun (_ : Fin 4) (_ : Fin n) => Bool) _
      (fun g : Fin n → Fin 4 → Bool => ∏ v, (Trials.weight (fun _ => markRate) (g v) *
          (if decide (∃ i, g v i = true) = x v then (1 : ℝ) else 0))) (fun M => rfl)).trans ?_
    rw [← Fintype.prod_sum (fun v (c : Fin 4 → Bool) => Trials.weight (fun _ => markRate) c *
      (if decide (∃ i, c i = true) = x v then (1 : ℝ) else 0))]
    refine (Finset.prod_congr rfl fun v _ => Marks.sum_weight_union (x v)).trans ?_
    rfl
  unfold markProb Trials.prob wprob
  have e3 : ∀ M : Marks n,
      ({M | markUnion M ∈ S} : Set (Marks n)).indicator (1 : Marks n → ℝ) M =
        ∑ x, S.indicator 1 x * (if markUnion M = x then (1 : ℝ) else 0) := by
    intro M
    rw [Finset.sum_eq_single (markUnion M)]
    · rw [ite_eq_left rfl, mul_one]
      exact indicator_preimage_one markUnion S M
    · intro x _ hx
      rw [ite_eq_right (Ne.symm hx), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [e3, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hpt x, Finset.sum_mul]
  exact Finset.sum_congr rfl fun M _ => by ring

end Samples

end GraphLinear
