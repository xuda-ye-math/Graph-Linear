import GraphLinear.Random.Exposure
import Mathlib.Analysis.Real.Sqrt

/-!
# Finner's inequality for two-fold covers (`seeds lem::isolated`, step 4)

Let the nonnegative functions `g i` of the graph be determined by blocks of pairs `K i` such that
every pair of vertices lies in at most two of the blocks. Then under `G(n, p)`
`E ∏ g_i ≤ ∏ (E g_i²)^(1/2)`.

The proof integrates out one pair `e` at a time. Averaging over the one-pair block of `e`, the
factors whose block misses `e` come out of the average, and the at most two other factors are
bounded by the Cauchy–Schwarz inequality for the law of the pair:
`E_e ∏ g_i ≤ ∏ (E_e g_i²)^(1/2)`. The new factors `(E_e g_i²)^(1/2)` are determined by the blocks
`K i` minus `e` and have the same second moments, so the statement for fewer pairs applies.
-/

namespace GraphLinear.Seeds

open Finset GraphLinear.Random
open scoped Classical

variable {n : ℕ} {p : ℝ}

/-! ### Finite sums -/

/-- The Cauchy–Schwarz inequality for a sum with nonnegative weights:
`∑ w a b ≤ (∑ w a²)^(1/2) (∑ w b²)^(1/2)`. -/
theorem sum_mul_mul_le_sqrt_mul_sqrt {α : Type*} (t : Finset α) {w : α → ℝ}
    (hw : ∀ x ∈ t, 0 ≤ w x) (a b : α → ℝ) :
    ∑ x ∈ t, w x * (a x * b x) ≤
      √(∑ x ∈ t, w x * a x ^ 2) * √(∑ x ∈ t, w x * b x ^ 2) := by
  have e1 : ∀ x ∈ t, w x * (a x * b x) = (√(w x) * a x) * (√(w x) * b x) := fun x hx => by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw x hx)]
  have e2 : ∀ (c : α → ℝ), ∀ x ∈ t, (√(w x) * c x) ^ 2 = w x * c x ^ 2 := fun c x hx => by
    rw [mul_pow, Real.sq_sqrt (hw x hx)]
  calc ∑ x ∈ t, w x * (a x * b x) = ∑ x ∈ t, (√(w x) * a x) * (√(w x) * b x) :=
        sum_congr rfl e1
    _ ≤ √(∑ x ∈ t, (√(w x) * a x) ^ 2) * √(∑ x ∈ t, (√(w x) * b x) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt t _ _
    _ = √(∑ x ∈ t, w x * a x ^ 2) * √(∑ x ∈ t, w x * b x ^ 2) := by
        rw [sum_congr rfl (e2 a), sum_congr rfl (e2 b)]

/-- Hölder's inequality for at most two factors under a finite probability law: if the weights
`w` are nonnegative with sum one and `A` has at most two elements, then
`∑ w ∏_{i ∈ A} f_i ≤ ∏_{i ∈ A} (∑ w f_i²)^(1/2)`. -/
theorem sum_mul_prod_le_prod_sqrt {α ι : Type*} (t : Finset α) {w : α → ℝ}
    (hw : ∀ x ∈ t, 0 ≤ w x) (hw1 : ∑ x ∈ t, w x = 1) {A : Finset ι} (hA : #A ≤ 2)
    (f : ι → α → ℝ) :
    ∑ x ∈ t, w x * ∏ i ∈ A, f i x ≤ ∏ i ∈ A, √(∑ x ∈ t, w x * f i x ^ 2) := by
  obtain h | h | h : #A = 0 ∨ #A = 1 ∨ #A = 2 := by omega
  · rw [card_eq_zero.mp h]
    simp [hw1]
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h
    simpa [hw1] using sum_mul_mul_le_sqrt_mul_sqrt t hw (f a) (fun _ => 1)
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h
    simpa [prod_pair hab] using sum_mul_mul_le_sqrt_mul_sqrt t hw (f a) (f b)

/-! ### Averages over a block -/

/-- A function that does not depend on the pairs of `K` keeps its value when the pairs of `K` are
replaced by those of a subgraph `B ≤ K`. -/
theorem apply_sup_sdiff_of_determinedBy_compl {β : Type*} {K B : Graph n} {f : Graph n → β}
    (hf : DeterminedBy Kᶜ f) (hB : B ≤ K) (G : Graph n) : f (B ⊔ G \ K) = f G := by
  refine hf _ _ (inf_eq_inf_iff.mpr fun u v huv => ?_)
  simp only [SimpleGraph.compl_adj] at huv
  simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
  have := @hB u v
  tauto

/-- The average over `K` of a function that does not depend on the pairs of `K` is the function
itself. -/
theorem expectOn_eq_of_determinedBy_compl {K : Graph n} {f : Graph n → ℝ}
    (hf : DeterminedBy Kᶜ f) (G : Graph n) : expectOn p K f G = f G := by
  rw [expectOn]
  calc ∑ B ∈ subgraphs K, weightOn p K B * f (B ⊔ G \ K)
      = ∑ B ∈ subgraphs K, weightOn p K B * f G := sum_congr rfl fun B hB => by
        rw [apply_sup_sdiff_of_determinedBy_compl hf (mem_subgraphs.mp hB)]
    _ = f G := by rw [← sum_mul, sum_weightOn, one_mul]

/-- Finner's inequality for one block: if all the nonnegative factors `g i` with `i ∉ A` do not
depend on the pairs of `K` and `A` has at most two elements, then at every graph
`E_K ∏ g_i ≤ ∏ (E_K g_i²)^(1/2)`. -/
theorem expectOn_prod_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : Graph n) {ι : Type*}
    (s A : Finset ι) (hA : #A ≤ 2) {g : ι → Graph n → ℝ} (hg0 : ∀ i G, 0 ≤ g i G)
    (hout : ∀ i ∈ s, i ∉ A → DeterminedBy Kᶜ (g i)) (G : Graph n) :
    expectOn p K (fun H => ∏ i ∈ s, g i H) G ≤
      ∏ i ∈ s, √(expectOn p K (fun H => g i H ^ 2) G) := by
  have hfix : ∀ i ∈ s.filter (· ∉ A), ∀ B ∈ subgraphs K, g i (B ⊔ G \ K) = g i G := by
    intro i hi B hB
    rw [mem_filter] at hi
    exact apply_sup_sdiff_of_determinedBy_compl (hout i hi.1 hi.2) (mem_subgraphs.mp hB) G
  have hsq : ∀ i ∈ s.filter (· ∉ A), √(expectOn p K (fun H => g i H ^ 2) G) = g i G := by
    intro i hi
    rw [mem_filter] at hi
    have hd : DeterminedBy Kᶜ (fun H => g i H ^ 2) := (hout i hi.1 hi.2).comp (· ^ 2)
    rw [expectOn_eq_of_determinedBy_compl hd, Real.sqrt_sq (hg0 i G)]
  have hl : expectOn p K (fun H => ∏ i ∈ s, g i H) G =
      (∑ B ∈ subgraphs K, weightOn p K B * ∏ i ∈ s.filter (· ∈ A), g i (B ⊔ G \ K)) *
        ∏ i ∈ s.filter (· ∉ A), g i G := by
    rw [expectOn, sum_mul]
    refine sum_congr rfl fun B hB => ?_
    rw [← prod_filter_mul_prod_filter_not s (· ∈ A), prod_congr rfl fun i hi => hfix i hi B hB]
    ring
  have hr : ∏ i ∈ s, √(expectOn p K (fun H => g i H ^ 2) G) =
      (∏ i ∈ s.filter (· ∈ A), √(∑ B ∈ subgraphs K, weightOn p K B * g i (B ⊔ G \ K) ^ 2)) *
        ∏ i ∈ s.filter (· ∉ A), g i G := by
    rw [← prod_filter_mul_prod_filter_not s (· ∈ A), prod_congr rfl hsq]
    rfl
  rw [hl, hr]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hg0 i G)
  exact sum_mul_prod_le_prod_sqrt _ (fun B _ => weightOn_nonneg hp0 hp1 K B) (sum_weightOn p K)
    ((card_le_card fun i hi => (mem_filter.mp hi).2).trans hA) _

/-! ### Integrating out the pairs one at a time -/

/-- If every block is empty, the functions are constants and equality holds. -/
theorem expect_prod_eq_of_bot {ι : Type*} (s : Finset ι) (K : ι → Graph n)
    (g : ι → Graph n → ℝ) (hg0 : ∀ i G, 0 ≤ g i G) (hdet : ∀ i ∈ s, DeterminedBy (K i) (g i))
    (hK : ∀ i ∈ s, K i = ⊥) :
    expect n p (fun G => ∏ i ∈ s, g i G) = ∏ i ∈ s, √(expect n p fun G => g i G ^ 2) := by
  have hc : ∀ i ∈ s, ∀ G, g i G = g i ⊥ := fun i hi G =>
    hdet i hi G ⊥ (by rw [hK i hi]; simp)
  rw [expect_congr fun G => prod_congr rfl fun i hi => hc i hi G, expect_const]
  refine prod_congr rfl fun i hi => ?_
  have h2 : ∀ G, g i G ^ 2 = g i ⊥ ^ 2 := fun G => by rw [hc i hi G]
  rw [expect_congr h2, expect_const, Real.sqrt_sq (hg0 i ⊥)]

/-- One pair `e` integrated out: if at most two of the blocks `K i` contain `e`, then
`E ∏ g_i ≤ E ∏ (E_e g_i²)^(1/2)`, where `E_e` is the average over the one-pair block of `e`. -/
theorem expect_prod_le_expect_prod_sqrt (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e : Sym2 (Fin n))
    {ι : Type*} (s : Finset ι) (K : ι → Graph n) (g : ι → Graph n → ℝ)
    (hg0 : ∀ i G, 0 ≤ g i G) (hdet : ∀ i ∈ s, DeterminedBy (K i) (g i))
    (hcov : #(s.filter fun i => e ∈ (K i).edgeSet) ≤ 2) :
    expect n p (fun G => ∏ i ∈ s, g i G) ≤ expect n p (fun G =>
      ∏ i ∈ s, √(expectOn p (SimpleGraph.fromEdgeSet {e}) (fun H => g i H ^ 2) G)) := by
  calc expect n p (fun G => ∏ i ∈ s, g i G)
      = expect n p (expectOn p (SimpleGraph.fromEdgeSet {e}) fun G => ∏ i ∈ s, g i G) :=
        (expect_expectOn _ _).symm
    _ ≤ _ := expect_mono hp0 hp1 fun G => expectOn_prod_le hp0 hp1 _ s _ hcov hg0
        (fun i hi hiA => ?_) G
  refine (hdet i hi).mono ?_
  intro u v huv
  rw [SimpleGraph.compl_adj, SimpleGraph.fromEdgeSet_adj]
  refine ⟨(K i).ne_of_adj huv, fun h => hiA (mem_filter.mpr ⟨hi, ?_⟩)⟩
  rw [← Set.mem_singleton_iff.mp h.1]
  exact huv

/-- Finner's inequality for two-fold covers (`seeds lem::isolated`, step 4): if the nonnegative
functions `g i` are determined by the blocks `K i` and every pair of vertices lies in at most two
of the blocks, then `E ∏ g_i ≤ ∏ (E g_i²)^(1/2)` under `G(n, p)`. -/
theorem expect_prod_le_of_cover {n : ℕ} {ι : Type} (s : Finset ι) (K : ι → Graph n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : ι → Graph n → ℝ) (hg0 : ∀ i G, 0 ≤ g i G)
    (hdet : ∀ i ∈ s, DeterminedBy (K i) (g i))
    (hcov : ∀ u w : Fin n, #(s.filter fun i => (K i).Adj u w) ≤ 2) :
    expect n p (fun G => ∏ i ∈ s, g i G) ≤ ∏ i ∈ s, √(expect n p fun G => g i G ^ 2) := by
  suffices h : ∀ F : Finset (Sym2 (Fin n)), ∀ (K : ι → Graph n) (g : ι → Graph n → ℝ),
      (∀ i G, 0 ≤ g i G) → (∀ i ∈ s, DeterminedBy (K i) (g i)) →
      (∀ u w : Fin n, #(s.filter fun i => (K i).Adj u w) ≤ 2) →
      (∀ i ∈ s, (K i).edgeSet ⊆ ↑F) →
      expect n p (fun G => ∏ i ∈ s, g i G) ≤ ∏ i ∈ s, √(expect n p fun G => g i G ^ 2) from
    h univ K g hg0 hdet hcov fun i _ => by simp
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro K g hg0 hdet _ hF
    refine (expect_prod_eq_of_bot s K g hg0 hdet fun i hi => ?_).le
    rw [← SimpleGraph.edgeSet_eq_empty]
    simpa using hF i hi
  | insert e F _ ih =>
    intro K g hg0 hdet hcov hF
    have hcov' : #(s.filter fun i => e ∈ (K i).edgeSet) ≤ 2 :=
      Sym2.ind (fun u w => hcov u w) e
    refine (expect_prod_le_expect_prod_sqrt hp0 hp1 e s K g hg0 hdet hcov').trans
      ((ih (fun i => K i \ SimpleGraph.fromEdgeSet {e})
        (fun i G => √(expectOn p (SimpleGraph.fromEdgeSet {e}) (fun H => g i H ^ 2) G))
        ?_ ?_ ?_ ?_).trans_eq ?_)
    · exact fun i G => Real.sqrt_nonneg _
    · intro i hi
      exact (((hdet i hi).comp (· ^ 2)).expectOn (K := SimpleGraph.fromEdgeSet {e})
        (p := p)).comp Real.sqrt
    · intro u w
      refine (card_le_card fun i hi => ?_).trans (hcov u w)
      simp only [mem_filter, SimpleGraph.sdiff_adj] at hi ⊢
      exact ⟨hi.1, hi.2.1⟩
    · intro i hi x hx
      rw [SimpleGraph.edgeSet_sdiff, SimpleGraph.edgeSet_fromEdgeSet] at hx
      have h1 := hF i hi hx.1
      rw [coe_insert, Set.mem_insert_iff] at h1
      rcases h1 with rfl | h1
      · exact absurd ⟨Set.mem_singleton _, (K i).not_isDiag_of_mem_edgeSet hx.1⟩ hx.2
      · exact h1
    · refine prod_congr rfl fun i _ => ?_
      congr 1
      exact (expect_congr fun G => Real.sq_sqrt
        (expectOn_nonneg hp0 hp1 _ (fun H => sq_nonneg (g i H)) G)).trans (expect_expectOn _ _)

end GraphLinear.Seeds
