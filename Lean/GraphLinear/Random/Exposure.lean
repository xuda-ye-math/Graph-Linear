import GraphLinear.Random.Subgraphs

/-!
# Exposure of a block of pairs

A block of potential edges is a graph `K` on `[n]` (its edge set). A function `f` of the graph is
*determined by* `K` when `f G` depends only on the restriction `G ⊓ K`. The *average over `K`*,
`expectOn p K f G`, draws the pairs of `K` from `G(n, p)` and keeps the other pairs as in `G`:
it is the conditional expectation of `f` given the pairs outside `K`.

This file proves the rules of this exposure calculus:
* the tower rule `E[E_K f] = E[f]`;
* `E_K f = E[f]` when `f` is determined by `K`;
* `E_K f` is determined by `L \ K` when `f` is determined by `L`;
* for disjoint blocks `K₁, K₂`, if `f` does not depend on the pairs of `K₂` and `g` does not
  depend on the pairs of `K₁`, then `E_{K₁ ⊔ K₂}[f g] = E_{K₁}[f] E_{K₂}[g]`.
-/

namespace GraphLinear.Random

open Finset

variable {n : ℕ} {p : ℝ}

/-- Two graphs have the same restriction to `K` iff they have the same adjacency on the pairs
of `K`. -/
theorem inf_eq_inf_iff {G H K : Graph n} :
    G ⊓ K = H ⊓ K ↔ ∀ u v, K.Adj u v → (G.Adj u v ↔ H.Adj u v) := by
  constructor
  · intro h u v hK
    have := congrArg (fun X : Graph n => X.Adj u v) h
    simp only [SimpleGraph.inf_adj, eq_iff_iff] at this
    exact ⟨fun hG => (this.mp ⟨hG, hK⟩).1, fun hH => (this.mpr ⟨hH, hK⟩).1⟩
  · intro h
    ext u v
    simp only [SimpleGraph.inf_adj]
    exact ⟨fun ⟨hG, hK⟩ => ⟨(h u v hK).mp hG, hK⟩, fun ⟨hH, hK⟩ => ⟨(h u v hK).mpr hH, hK⟩⟩

/-- A function of the graph is determined by the block `K` when it depends only on the pairs
of `K`, that is, only on `G ⊓ K`. -/
def DeterminedBy {β : Type*} (K : Graph n) (f : Graph n → β) : Prop :=
  ∀ G H, G ⊓ K = H ⊓ K → f G = f H

section DeterminedBy

variable {β γ : Type*} {K L : Graph n} {f : Graph n → β}

/-- A function determined by `K` is determined by every larger block. -/
theorem DeterminedBy.mono (hf : DeterminedBy K f) (hKL : K ≤ L) : DeterminedBy L f := by
  intro G H h
  refine hf G H ?_
  rw [inf_eq_inf_iff] at h ⊢
  exact fun u v hK => h u v (hKL hK)

/-- A function determined by `K` takes the same value on `G` and `G ⊓ K`. -/
theorem DeterminedBy.apply_inf (hf : DeterminedBy K f) (G : Graph n) : f (G ⊓ K) = f G :=
  hf _ _ (by rw [inf_assoc, inf_idem])

/-- Every function is determined by the block of all pairs. -/
theorem determinedBy_top (f : Graph n → β) : DeterminedBy ⊤ f := fun G H h => by
  rw [inf_top_eq, inf_top_eq] at h
  rw [h]

/-- A constant function is determined by every block. -/
theorem determinedBy_const (K : Graph n) (c : β) : DeterminedBy K (fun _ => c) :=
  fun _ _ _ => rfl

/-- A function of the restriction `G ⊓ K` is determined by `K`. -/
theorem determinedBy_comp_inf (K : Graph n) (φ : Graph n → β) :
    DeterminedBy K (fun G => φ (G ⊓ K)) := fun G H h => by simp only [h]

/-- A function of a function determined by `K` is determined by `K`. -/
theorem DeterminedBy.comp (hf : DeterminedBy K f) (g : β → γ) : DeterminedBy K (g ∘ f) :=
  fun G H h => by simp only [Function.comp, hf G H h]

/-- The product of two real functions determined by `K` is determined by `K`. -/
theorem DeterminedBy.mul {f g : Graph n → ℝ} (hf : DeterminedBy K f) (hg : DeterminedBy K g) :
    DeterminedBy K (fun G => f G * g G) := fun G H h => by
  show f G * g G = f H * g H
  rw [hf G H h, hg G H h]

/-- A finite product of real functions determined by `K` is determined by `K`. -/
theorem determinedBy_prod {ι : Type*} (s : Finset ι) {f : ι → Graph n → ℝ}
    (hf : ∀ i ∈ s, DeterminedBy K (f i)) : DeterminedBy K (fun G => ∏ i ∈ s, f i G) :=
  fun G H h => Finset.prod_congr rfl fun i hi => hf i hi G H h

/-- If `f` is determined by `K` and by `L`, it is determined by `K ⊓ L`. -/
theorem DeterminedBy.inf (hK : DeterminedBy K f) (hL : DeterminedBy L f) :
    DeterminedBy (K ⊓ L) f := by
  intro G H h
  rw [inf_eq_inf_iff] at h
  have hM : ∀ u v, (G ⊓ K ⊔ H \ K).Adj u v ↔ (G.Adj u v ∧ K.Adj u v ∨ H.Adj u v ∧ ¬K.Adj u v) :=
    fun u v => by simp
  refine (hK G (G ⊓ K ⊔ H \ K) ?_).trans (hL (G ⊓ K ⊔ H \ K) H ?_)
  · rw [inf_eq_inf_iff]
    intro u v hKuv
    rw [hM]
    tauto
  · rw [inf_eq_inf_iff]
    intro u v hLuv
    rw [hM]
    have := h u v
    simp only [SimpleGraph.inf_adj] at this
    by_cases hKuv : K.Adj u v
    · have := this ⟨hKuv, hLuv⟩
      tauto
    · tauto

/-- If `f` does not depend on the pairs of `K j` for every `j ∈ s`, it does not depend on the
pairs of their union. -/
theorem determinedBy_compl_sup {ι : Type*} (s : Finset ι) (Q : ι → Graph n)
    (hf : ∀ j ∈ s, DeterminedBy (Q j)ᶜ f) : DeterminedBy (s.sup Q)ᶜ f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using determinedBy_top f
  | insert a s _ ih =>
    rw [Finset.sup_insert, compl_sup]
    exact (hf a (Finset.mem_insert_self a s)).inf
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end DeterminedBy

/-- The average of `f` over the pairs of the block `K`: the pairs of `K` are drawn from
`G(n, p)` and the other pairs are those of `G`. -/
noncomputable def expectOn (p : ℝ) (K : Graph n) (f : Graph n → ℝ) (G : Graph n) : ℝ :=
  ∑ A ∈ subgraphs K, weightOn p K A * f (A ⊔ G \ K)

/-- The average of a constant over a block is the constant. -/
theorem expectOn_const (K : Graph n) (c : ℝ) (G : Graph n) :
    expectOn p K (fun _ => c) G = c := by
  rw [expectOn, ← Finset.sum_mul, sum_weightOn, one_mul]

/-- For `0 ≤ p ≤ 1` the average of a nonnegative function is nonnegative. -/
theorem expectOn_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : Graph n) {f : Graph n → ℝ}
    (hf : ∀ G, 0 ≤ f G) (G : Graph n) : 0 ≤ expectOn p K f G :=
  Finset.sum_nonneg fun A _ => mul_nonneg (weightOn_nonneg hp0 hp1 K A) (hf _)

/-- For `0 ≤ p ≤ 1` the average of a function bounded by `c` is at most `c`. -/
theorem expectOn_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : Graph n) {f : Graph n → ℝ} {c : ℝ}
    (hf : ∀ G, f G ≤ c) (G : Graph n) : expectOn p K f G ≤ c := by
  calc expectOn p K f G ≤ expectOn p K (fun _ => c) G :=
        Finset.sum_le_sum fun A _ =>
          mul_le_mul_of_nonneg_left (hf _) (weightOn_nonneg hp0 hp1 K A)
    _ = c := expectOn_const K c G

/-- The average over `K` depends only on the pairs outside `K`; more precisely, if `f` is
determined by `L`, then its average over `K` is determined by `L \ K`. -/
theorem DeterminedBy.expectOn {K L : Graph n} {f : Graph n → ℝ} (hf : DeterminedBy L f) :
    DeterminedBy (L \ K) (expectOn p K f) := by
  intro G H h
  rw [inf_eq_inf_iff] at h
  refine Finset.sum_congr rfl fun A _ => ?_
  congr 1
  refine hf _ _ (inf_eq_inf_iff.mpr fun u v hL => ?_)
  simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
  have := fun hK => h u v ((SimpleGraph.sdiff_adj L K u v).mpr ⟨hL, hK⟩)
  tauto

/-- The average over `K` depends only on the pairs outside `K`. -/
theorem determinedBy_expectOn_compl (K : Graph n) (f : Graph n → ℝ) :
    DeterminedBy Kᶜ (expectOn p K f) := by
  simpa [sdiff_eq] using (determinedBy_top f).expectOn (K := K) (p := p)

/-- The average over `K` of a function determined by `K` is its expectation. -/
theorem expectOn_of_determinedBy {K : Graph n} {f : Graph n → ℝ} (hf : DeterminedBy K f)
    (G : Graph n) : expectOn p K f G = expect n p f := by
  rw [← expect_congr (fun H => hf.apply_inf H), expect_comp_inf, expectOn]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [mem_subgraphs] at hA
  congr 1
  refine hf _ _ (inf_eq_inf_iff.mpr fun u v hK => ?_)
  simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
  have := @hA u v
  tauto

/-- The tower rule: averaging over a block does not change the expectation. -/
theorem expect_expectOn (K : Graph n) (f : Graph n → ℝ) :
    expect n p (expectOn p K f) = expect n p f := by
  have hd : Disjoint K Kᶜ := disjoint_compl_right
  have h1 : expectOn p K f = fun G => (fun B => ∑ A ∈ subgraphs K, weightOn p K A * f (A ⊔ B))
      (G ⊓ Kᶜ) := by
    ext G
    rw [expectOn, sdiff_eq]
  rw [h1]
  refine (expect_comp_inf Kᶜ (fun B => ∑ A ∈ subgraphs K, weightOn p K A * f (A ⊔ B))).trans ?_
  rw [expect_def, ← subgraphs_top, ← sup_compl_eq_top (x := K)]
  simp_rw [weight_eq_weightOn_top, ← sup_compl_eq_top (x := K)]
  rw [sum_subgraphs_sup hd, Finset.sum_comm]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [mem_subgraphs] at hA hB
  rw [weightOn_sup hd hA hB]
  ring

/-- The average over two disjoint blocks of a product factors, when the first factor does not
depend on the pairs of the second block and the second factor does not depend on the pairs of
the first block. -/
theorem expectOn_sup_mul {K₁ K₂ : Graph n} (h : Disjoint K₁ K₂) {f g : Graph n → ℝ}
    (hf : DeterminedBy K₂ᶜ f) (hg : DeterminedBy K₁ᶜ g) (G : Graph n) :
    expectOn p (K₁ ⊔ K₂) (fun H => f H * g H) G = expectOn p K₁ f G * expectOn p K₂ g G := by
  rw [expectOn, sum_subgraphs_sup h, expectOn, expectOn, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun A₁ hA₁ => Finset.sum_congr rfl fun A₂ hA₂ => ?_
  rw [mem_subgraphs] at hA₁ hA₂
  have hK : ∀ u v, K₁.Adj u v → ¬ K₂.Adj u v := fun u v h₁ h₂ => by
    have := congrArg (fun X : Graph n => X.Adj u v) h.eq_bot
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, eq_iff_iff, iff_false] at this
    exact this ⟨h₁, h₂⟩
  have e₁ : f (A₁ ⊔ A₂ ⊔ G \ (K₁ ⊔ K₂)) = f (A₁ ⊔ G \ K₁) := by
    refine hf _ _ (inf_eq_inf_iff.mpr fun u v hc => ?_)
    simp only [SimpleGraph.compl_adj] at hc
    simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
    have := @hA₂ u v
    tauto
  have e₂ : g (A₁ ⊔ A₂ ⊔ G \ (K₁ ⊔ K₂)) = g (A₂ ⊔ G \ K₂) := by
    refine hg _ _ (inf_eq_inf_iff.mpr fun u v hc => ?_)
    simp only [SimpleGraph.compl_adj] at hc
    simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
    have := @hA₁ u v
    have := hK u v
    tauto
  rw [weightOn_sup h hA₁ hA₂, e₁, e₂]
  ring

end GraphLinear.Random
