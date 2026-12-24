import GraphLinear.Random.Gnp
import Mathlib.Data.Nat.Choose.Sum

/-!
# Sums over subgraphs and the law of a restriction

A set of pairs of distinct vertices of `[n]` is the edge set of a graph `K` on `[n]`, so blocks of
potential edges are represented by graphs, and the restriction of a graph `G` to the block `K` is
`G ⊓ K`. Two blocks are disjoint when the graphs are disjoint in the lattice of graphs.

This file proves the product structure of `G(n, p)` in its basic form. The restriction `G ⊓ K` has
the law of `G(n, p)` on the pairs of `K`: a subgraph `A ≤ K` with `a` edges has probability
`p ^ a * (1 - p) ^ (k - a)`, where `k` is the number of edges of `K`. For disjoint blocks the
subgraphs of `K₁ ⊔ K₂` are the joins of subgraphs of `K₁` and `K₂`, and the weights factor. As
consequences, `P(F ≤ G) = p ^ |E(F)|` for every graph `F`, and each pair is an edge with
probability `p`.
-/

namespace GraphLinear.Random

open Finset

variable {n : ℕ} {p : ℝ}

open Classical in
/-- The subgraphs `A ≤ K` of a graph `K` on `[n]`, as a finite set. -/
noncomputable def subgraphs (K : Graph n) : Finset (Graph n) := univ.filter (· ≤ K)

/-- Membership in `subgraphs K` is the relation `A ≤ K`. -/
@[simp] theorem mem_subgraphs {A K : Graph n} : A ∈ subgraphs K ↔ A ≤ K := by
  classical
  simp [subgraphs]

/-- Every graph on `[n]` is a subgraph of the complete graph. -/
@[simp] theorem subgraphs_top : subgraphs (⊤ : Graph n) = univ := by
  ext A
  simp

/-- A subgraph has at most as many edges as the graph. -/
theorem ncard_edgeSet_mono {A K : Graph n} (h : A ≤ K) : A.edgeSet.ncard ≤ K.edgeSet.ncard :=
  Set.ncard_le_ncard (SimpleGraph.edgeSet_subset_edgeSet.mpr h)

/-- The number of edges of the join of disjoint graphs is the sum. -/
theorem ncard_edgeSet_sup {A B : Graph n} (h : Disjoint A B) :
    (A ⊔ B).edgeSet.ncard = A.edgeSet.ncard + B.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_sup]
  exact Set.ncard_union_eq (SimpleGraph.disjoint_edgeSet.mpr h)

/-- The complete graph on `[n]` has `n.choose 2` edges. -/
theorem ncard_edgeSet_top : (⊤ : Graph n).edgeSet.ncard = n.choose 2 := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  simpa using (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))

/-- A sum over the subgraphs of `K` of a function of the number of edges: there are
`k.choose j` subgraphs with `j` edges, where `k` is the number of edges of `K`. -/
theorem sum_subgraphs_ncard {M : Type*} [AddCommMonoid M] (K : Graph n) (h : ℕ → M) :
    ∑ A ∈ subgraphs K, h A.edgeSet.ncard =
      ∑ j ∈ range (K.edgeSet.ncard + 1), K.edgeSet.ncard.choose j • h j := by
  classical
  have hsum : ∑ A ∈ subgraphs K, h A.edgeSet.ncard = ∑ s ∈ K.edgeFinset.powerset, h #s := by
    refine Finset.sum_nbij' (fun A => A.edgeFinset) (fun s => SimpleGraph.fromEdgeSet ↑s)
      ?_ ?_ ?_ ?_ ?_
    · intro A hA
      simpa using SimpleGraph.edgeFinset_mono (mem_subgraphs.mp hA)
    · intro s hs
      rw [Finset.mem_powerset] at hs
      rw [mem_subgraphs, SimpleGraph.fromEdgeSet_le]
      intro e he
      simpa using hs he.1
    · intro A _
      simp
    · intro s hs
      rw [Finset.mem_powerset] at hs
      rw [← Finset.coe_inj, SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      refine ⟨fun he => he.1, fun he => ⟨he, fun hd => ?_⟩⟩
      have := hs he
      rw [SimpleGraph.mem_edgeFinset] at this
      exact K.edgeSet_subset_compl_diagSet this hd
    · intro A _
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hsum, Finset.sum_powerset_apply_card, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- For disjoint graphs `K₁` and `K₂`, the subgraphs of `K₁ ⊔ K₂` are the joins `A₁ ⊔ A₂` of a
subgraph of `K₁` and a subgraph of `K₂`, each obtained once. -/
theorem sum_subgraphs_sup {M : Type*} [AddCommMonoid M] {K₁ K₂ : Graph n} (h : Disjoint K₁ K₂)
    (F : Graph n → M) :
    ∑ A ∈ subgraphs (K₁ ⊔ K₂), F A = ∑ A₁ ∈ subgraphs K₁, ∑ A₂ ∈ subgraphs K₂, F (A₁ ⊔ A₂) := by
  rw [← Finset.sum_product']
  have key : ∀ {A₁ A₂ : Graph n}, A₁ ≤ K₁ → A₂ ≤ K₂ →
      (A₁ ⊔ A₂) ⊓ K₁ = A₁ ∧ (A₁ ⊔ A₂) ⊓ K₂ = A₂ := by
    intro A₁ A₂ h₁ h₂
    refine ⟨?_, ?_⟩
    · rw [inf_sup_right, inf_eq_left.mpr h₁, (h.symm.mono_left h₂).eq_bot, sup_bot_eq]
    · rw [inf_sup_right, inf_eq_left.mpr h₂, (h.mono_left h₁).eq_bot, bot_sup_eq]
  refine Finset.sum_nbij' (fun A => (A ⊓ K₁, A ⊓ K₂)) (fun x => x.1 ⊔ x.2) ?_ ?_ ?_ ?_ ?_
  · intro A _
    simp
  · intro x hx
    simp only [Finset.mem_product, mem_subgraphs] at hx ⊢
    exact sup_le_sup hx.1 hx.2
  · intro A hA
    simp only [mem_subgraphs] at hA
    rw [← inf_sup_left, inf_eq_left.mpr hA]
  · intro x hx
    simp only [Finset.mem_product, mem_subgraphs] at hx
    obtain ⟨e₁, e₂⟩ := key hx.1 hx.2
    exact Prod.ext e₁ e₂
  · intro A hA
    simp only [mem_subgraphs] at hA
    rw [← inf_sup_left, inf_eq_left.mpr hA]

/-- The weight of a subgraph `A` of `K` in the restriction of `G(n, p)` to the pairs of `K`:
`p ^ a * (1 - p) ^ (k - a)`, where `a` and `k` are the numbers of edges of `A` and `K`. -/
noncomputable def weightOn (p : ℝ) (K A : Graph n) : ℝ :=
  p ^ A.edgeSet.ncard * (1 - p) ^ (K.edgeSet.ncard - A.edgeSet.ncard)

/-- For `0 ≤ p ≤ 1` the restricted weights are nonnegative. -/
theorem weightOn_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K A : Graph n) : 0 ≤ weightOn p K A :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- The weight of `G(n, p)` is the restricted weight on the complete graph. -/
theorem weight_eq_weightOn_top (G : Graph n) : weight n p G = weightOn p ⊤ G := by
  rw [weight, weightOn, ncard_edgeSet_top]

/-- The restricted weight of `K` itself is `p ^ |E(K)|`. -/
@[simp] theorem weightOn_self (K : Graph n) : weightOn p K K = p ^ K.edgeSet.ncard := by
  simp [weightOn]

/-- The weights of the subgraphs of `K` sum to one, for every real `p`. -/
theorem sum_weightOn (p : ℝ) (K : Graph n) : ∑ A ∈ subgraphs K, weightOn p K A = 1 := by
  have h := sum_subgraphs_ncard K (fun j => p ^ j * (1 - p) ^ (K.edgeSet.ncard - j))
  simp only [weightOn]
  rw [h]
  have := (add_pow p (1 - p) K.edgeSet.ncard).symm
  rw [add_sub_cancel, one_pow] at this
  refine (Finset.sum_congr rfl fun j _ => ?_).trans this
  rw [nsmul_eq_mul]
  ring

/-- The weights of `G(n, p)` factor over disjoint blocks. -/
theorem weightOn_sup {K₁ K₂ A₁ A₂ : Graph n} (h : Disjoint K₁ K₂) (h₁ : A₁ ≤ K₁)
    (h₂ : A₂ ≤ K₂) :
    weightOn p (K₁ ⊔ K₂) (A₁ ⊔ A₂) = weightOn p K₁ A₁ * weightOn p K₂ A₂ := by
  have hA : Disjoint A₁ A₂ := h.mono h₁ h₂
  have e₁ := ncard_edgeSet_mono h₁
  have e₂ := ncard_edgeSet_mono h₂
  simp only [weightOn, ncard_edgeSet_sup h, ncard_edgeSet_sup hA]
  rw [show K₁.edgeSet.ncard + K₂.edgeSet.ncard - (A₁.edgeSet.ncard + A₂.edgeSet.ncard) =
      (K₁.edgeSet.ncard - A₁.edgeSet.ncard) + (K₂.edgeSet.ncard - A₂.edgeSet.ncard) by omega,
    pow_add, pow_add]
  ring

/-- The law of the restriction `G ⊓ K`: the expectation of a function of `G ⊓ K` is the
weighted sum over the subgraphs of `K`. -/
theorem expect_comp_inf (K : Graph n) (h : Graph n → ℝ) :
    expect n p (fun G => h (G ⊓ K)) = ∑ A ∈ subgraphs K, weightOn p K A * h A := by
  have hd : Disjoint K Kᶜ := disjoint_compl_right
  rw [expect_def, ← subgraphs_top, ← sup_compl_eq_top (x := K)]
  simp_rw [weight_eq_weightOn_top, ← sup_compl_eq_top (x := K)]
  rw [sum_subgraphs_sup hd]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [mem_subgraphs] at hA
  have hB : ∀ B ∈ subgraphs Kᶜ, weightOn p (K ⊔ Kᶜ) (A ⊔ B) * h ((A ⊔ B) ⊓ K) =
      weightOn p K A * h A * weightOn p Kᶜ B := by
    intro B hB
    rw [mem_subgraphs] at hB
    rw [weightOn_sup hd hA hB, inf_sup_right, inf_eq_left.mpr hA,
      (hd.symm.mono_left hB).eq_bot, sup_bot_eq]
    ring
  rw [Finset.sum_congr rfl hB, ← Finset.mul_sum, sum_weightOn, mul_one]

/-- The restriction `G ⊓ K` equals a given subgraph `A ≤ K` with probability `weightOn p K A`. -/
theorem prob_inf_eq {K A : Graph n} (hA : A ≤ K) : prob n p {G | G ⊓ K = A} = weightOn p K A := by
  have hi : ({G | G ⊓ K = A} : Set (Graph n)).indicator (1 : Graph n → ℝ) =
      fun G => ({A} : Set (Graph n)).indicator (1 : Graph n → ℝ) (G ⊓ K) := by
    ext G
    by_cases hG : G ⊓ K = A <;> simp [hG]
  rw [prob_def, hi, expect_comp_inf, Finset.sum_eq_single A]
  · simp
  · intro B _ hB
    simp [hB]
  · intro h
    exact absurd (mem_subgraphs.mpr hA) h

/-- A graph `F` is contained in `G(n, p)` with probability `p ^ |E(F)|`. -/
theorem prob_le (F : Graph n) : prob n p {G | F ≤ G} = p ^ F.edgeSet.ncard := by
  have : {G : Graph n | F ≤ G} = {G | G ⊓ F = F} := by
    ext G
    simp [inf_eq_right]
  rw [this, prob_inf_eq le_rfl, weightOn_self]

/-- Each pair of distinct vertices is an edge of `G(n, p)` with probability `p`. -/
theorem prob_mem_edgeSet {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    prob n p {G | e ∈ G.edgeSet} = p := by
  have hs : ({e} : Set (Sym2 (Fin n))) \ Sym2.diagSet = {e} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Sym2.mem_diagSet]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ he⟩⟩
  have : {G : Graph n | e ∈ G.edgeSet} = {G | SimpleGraph.fromEdgeSet {e} ≤ G} := by
    ext G
    simp [SimpleGraph.fromEdgeSet_le, hs]
  rw [this, prob_le, SimpleGraph.edgeSet_fromEdgeSet, hs, Set.ncard_singleton, pow_one]

end GraphLinear.Random
