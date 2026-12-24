import GraphLinear.Random.Gnp
import GraphLinear.Seeds.Exposure
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.FieldSimp

/-!
# The conditional law of the attachments (`seeds def::exposure`, `seeds lem::occupancy`)

Given the revealed data `r`, with `I` the vertices isolated outside the core `C` and `c = |C|`,
the attachments of the vertices of `I` are independent: each vertex of `I` has no core neighbour
with probability `(1 - p)/(1 - p + c p)` and a given core neighbour with probability
`p/(1 - p + c p)`. The conditional probability `condProb p r S` of a set `S` of attachment maps
is the sum of the product weights over the allowed maps in `S`; it is a probability law for
`0 ≤ p < 1`.

The exposure lemma `Pr(revealed G = r ∧ G ∈ E) = Pr(revealed G = r) · Pr_r(attach r f ∈ E)` is
the open step of `ExposureSteps`; from it follow the law of total probability over the revealed
data and the averaging bound `Pr(E) ≤ Pr(¬ good (revealed G)) + ε` used by every conditional
argument of `seeds.md`.
-/

namespace GraphLinear.Seeds

open Finset Decomp GraphLinear.Random
open scoped Classical

variable {n : ℕ}

/-- The weight of one attachment in `G(n, p)`: no core neighbour has weight `(1 - p) ^ c`, a
given core neighbour has weight `p (1 - p) ^ (c - 1)`, where `c = |C|`. -/
noncomputable def attachRawWeight (p : ℝ) (c : ℕ) : Option (Fin n) → ℝ
  | none => (1 - p) ^ c
  | some _ => p * (1 - p) ^ (c - 1)

/-- The conditional law of one attachment (`seeds lem::occupancy`): no core neighbour with
probability `(1 - p)/(1 - p + c p)`, each core vertex with probability `p/(1 - p + c p)`. -/
noncomputable def attachMass (p : ℝ) (c : ℕ) : Option (Fin n) → ℝ
  | none => (1 - p) / (1 - p + c * p)
  | some _ => p / (1 - p + c * p)

/-- The conditional probability of an attachment map: independent attachments of the vertices
of `I`. -/
noncomputable def attachWeight (p : ℝ) (r : Graph n) (f : Fin n → Option (Fin n)) : ℝ :=
  ∏ i ∈ isoSet r, attachMass p #(core r) (f i)

/-- The conditional probability, given the revealed data `r`, of a set of attachment maps. -/
noncomputable def condProb (p : ℝ) (r : Graph n) (S : Set (Fin n → Option (Fin n))) : ℝ :=
  ∑ f ∈ attachments r, S.indicator (attachWeight p r) f

theorem attachMass_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (c : ℕ) (o : Option (Fin n)) :
    0 ≤ attachMass p c o := by
  have hc : 0 < 1 - p + c * p := by
    have : (0 : ℝ) ≤ c * p := by positivity
    linarith
  cases o with
  | none => exact div_nonneg (by linarith) hc.le
  | some _ => exact div_nonneg hp0 hc.le

theorem condProb_nonneg {r : Graph n} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (S : Set (Fin n → Option (Fin n))) : 0 ≤ condProb p r S :=
  sum_nonneg fun f _ => Set.indicator_nonneg
    (fun _ _ => prod_nonneg fun _ _ => attachMass_nonneg hp0 hp1 _ _) f

/-- Only allowed attachment maps matter. -/
theorem condProb_congr {r : Graph n} {p : ℝ} {S S' : Set (Fin n → Option (Fin n))}
    (h : ∀ f ∈ attachments r, (f ∈ S ↔ f ∈ S')) : condProb p r S = condProb p r S' := by
  unfold condProb
  refine sum_congr rfl fun f hf => ?_
  by_cases hS : f ∈ S
  · rw [Set.indicator_of_mem hS, Set.indicator_of_mem ((h f hf).mp hS)]
  · rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem fun h' => hS ((h f hf).mpr h')]

theorem condProb_mono {r : Graph n} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {S S' : Set (Fin n → Option (Fin n))} (h : S ⊆ S') : condProb p r S ≤ condProb p r S' :=
  sum_le_sum fun f _ => Set.indicator_le_indicator_of_subset h
    (fun _ => prod_nonneg fun _ _ => attachMass_nonneg hp0 hp1 _ _) f

/-- The allowed attachment maps form a product set: each vertex of `I` has the choices `none`
and the core vertices, every other vertex the choice `none`. -/
theorem attachments_eq (r : Graph n) : attachments r = Fintype.piFinset fun i =>
    if i ∈ isoSet r then insert none ((core r).image some) else {none} := by
  ext f
  simp only [attachments, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ isoSet r
  · simp only [hi, not_true_eq_false, false_imp_iff, true_and, ite_true, mem_insert, mem_image]
    cases f i with
    | none => simp
    | some c => simp
  · simp only [hi, not_false_eq_true, forall_const, ite_false, mem_singleton]
    constructor
    · rintro ⟨h, -⟩
      exact h
    · intro h
      exact ⟨h, fun c hc => by rw [h] at hc; simp at hc⟩

/-- The conditional law is a probability law. -/
theorem condProb_univ {r : Graph n} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    condProb p r Set.univ = 1 := by
  have hD : 0 < 1 - p + #(core r) * p := by
    have : (0 : ℝ) ≤ #(core r) * p := by positivity
    linarith
  unfold condProb attachWeight
  simp only [Set.indicator_univ]
  rw [attachments_eq]
  have h : ∀ f : Fin n → Option (Fin n), ∏ i ∈ isoSet r, attachMass p #(core r) (f i) =
      ∏ i, (if i ∈ isoSet r then attachMass p #(core r) (f i) else 1) := fun f => by
    rw [prod_ite_mem, univ_inter]
  simp only [h]
  have key := (Finset.prod_univ_sum
    (fun i => if i ∈ isoSet r then insert none ((core r).image some) else {none})
    (fun i (o : Option (Fin n)) => if i ∈ isoSet r then attachMass p #(core r) o else 1)).symm
  beta_reduce at key
  rw [key]
  refine prod_eq_one fun i _ => ?_
  by_cases hi : i ∈ isoSet r
  · simp only [hi, ite_true]
    rw [sum_insert (by simp), sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
    simp only [attachMass, sum_const, nsmul_eq_mul]
    field_simp
  · simp [hi]

theorem condProb_le_one {r : Graph n} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (S : Set (Fin n → Option (Fin n))) : condProb p r S ≤ 1 :=
  (condProb_mono hp0 hp1 (Set.subset_univ S)).trans (condProb_univ hp0 hp1).le

/-- Partition of the graphs by their revealed data. -/
theorem prob_eq_sum_revealed (p : ℝ) (E : Set (Graph n)) :
    prob n p E = ∑ r : Graph n, prob n p {G | revealed G = r ∧ G ∈ E} := by
  simp only [prob_def, expect_def]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [← mul_sum]
  congr 1
  rw [sum_eq_single (revealed G)]
  · by_cases h : G ∈ E <;> simp [Set.indicator, h]
  · intro r _ hr
    have : G ∉ {G' : Graph n | revealed G' = r ∧ G' ∈ E} := fun h => hr h.1.symm
    simp [Set.indicator_of_notMem this]
  · simp

/-- The open step of `seeds def::exposure`. -/
structure ExposureSteps : Prop where
  /-- THE EXPOSURE LEMMA (`seeds def::exposure` with the first step of `seeds lem::occupancy`):
  given the revealed data `r`, the attachments of the vertices of `I` are independent with the
  law `attachMass`. For `0 ≤ p < 1`,
  `Pr(revealed G = r ∧ G ∈ E) = Pr(revealed G = r) · Pr_r(attach r f ∈ E)`. Both sides vanish
  when `r` is not revealed data. Proof: the fibre of `r` is the image of `attach r` on
  `attachments r` (`revealed_attach`, `attach_attachOf`, `attach_injOn`), and the weights factor
  through `attachRawWeight` (the weight of `attach r f` times `(1 - p)^(|I| |C|)` is the weight
  of `r` times the product of the raw weights); the normalizing constant is
  `(1 - p + c p)^|I| (1 - p)^((c - 1)|I|)` for `c ≥ 1`, and `1` for `c = 0`. -/
  prob_revealed_inter : ∀ {n : ℕ} (r : Graph n) {p : ℝ}, 0 ≤ p → p < 1 → ∀ E : Set (Graph n),
    prob n p {G | revealed G = r ∧ G ∈ E} =
      prob n p {G | revealed G = r} * condProb p r {f | attach r f ∈ E}

namespace ExposureSteps

variable (hS : ExposureSteps)
include hS

/-- The law of total probability over the revealed data. -/
theorem prob_eq_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (E : Set (Graph n)) :
    prob n p E = ∑ r : Graph n,
      prob n p {G | revealed G = r} * condProb p r {f | attach r f ∈ E} := by
  rw [prob_eq_sum_revealed p E]
  exact sum_congr rfl fun r _ => hS.prob_revealed_inter r hp0 hp1 E

/-- Averaging over the revealed data: if every revealed `r` with the property `good` gives
conditional probability at most `ε`, then `Pr(E) ≤ Pr(¬ good (revealed G)) + ε`. -/
theorem prob_le_of_condProb_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (good : Graph n → Prop)
    (E : Set (Graph n)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ r, IsRevealed r → good r → condProb p r {f | attach r f ∈ E} ≤ ε) :
    prob n p E ≤ prob n p {G | ¬ good (revealed G)} + ε := by
  have hp1' : p ≤ 1 := hp1.le
  have hone := hS.prob_eq_sum hp0 hp1 (Set.univ : Set (Graph n))
  rw [prob_univ] at hone
  have hbad := prob_eq_sum_revealed p {G : Graph n | ¬ good (revealed G)}
  rw [hS.prob_eq_sum hp0 hp1 E]
  have hterm : ∀ r : Graph n, prob n p {G | revealed G = r} * condProb p r {f | attach r f ∈ E}
      ≤ ε * (prob n p {G | revealed G = r} * condProb p r {f | attach r f ∈ Set.univ}) +
        prob n p {G | revealed G = r ∧ G ∈ {G : Graph n | ¬ good (revealed G)}} := by
    intro r
    have hP := prob_nonneg hp0 hp1' {G : Graph n | revealed G = r}
    rw [show {f | attach r f ∈ (Set.univ : Set (Graph n))} = Set.univ from rfl,
      condProb_univ hp0 hp1, mul_one]
    by_cases hr : IsRevealed r
    · by_cases hg : good r
      · have h1 := mul_le_mul_of_nonneg_left (h r hr hg) hP
        have h2 := prob_nonneg hp0 hp1'
          {G : Graph n | revealed G = r ∧ G ∈ {G : Graph n | ¬ good (revealed G)}}
        linarith
      · have hset : {G : Graph n | revealed G = r ∧ G ∈ {G : Graph n | ¬ good (revealed G)}} =
            {G | revealed G = r} := by
          ext G
          simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
          intro e
          rw [e]
          exact hg
        rw [hset]
        have h1 := mul_le_mul_of_nonneg_left (condProb_le_one (r := r) hp0 hp1
          {f | attach r f ∈ E}) hP
        nlinarith
    · have hempty : {G : Graph n | revealed G = r} = ∅ := by
        ext G
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro e
        exact hr (e ▸ isRevealed_revealed G)
      rw [hempty, prob_empty]
      have h2 := prob_nonneg hp0 hp1'
        {G : Graph n | revealed G = r ∧ G ∈ {G : Graph n | ¬ good (revealed G)}}
      simp only [zero_mul, mul_zero, zero_add]
      exact h2
  calc ∑ r : Graph n, prob n p {G | revealed G = r} * condProb p r {f | attach r f ∈ E}
      ≤ ∑ r : Graph n, (ε * (prob n p {G | revealed G = r} *
          condProb p r {f | attach r f ∈ Set.univ}) +
          prob n p {G | revealed G = r ∧ G ∈ {G : Graph n | ¬ good (revealed G)}}) :=
        sum_le_sum fun r _ => hterm r
    _ = prob n p {G | ¬ good (revealed G)} + ε := by
        rw [sum_add_distrib, ← mul_sum, ← hone, ← hbad]
        ring

end ExposureSteps

end GraphLinear.Seeds
