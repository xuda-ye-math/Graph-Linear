import GraphLinear.Trials.CondWeights
import GraphLinear.Trials.Bits

/-!
# Conditional one-bit bounds for a weight on the subgraphs of a block

The graph form `CondBounded` of the conditional one-bit bounds (`propagation def::reservoir`),
its equivalence with the form for trials on the pairs (`condBounded_iff_condBdd`), and the
weights of `G(n, θ)` restricted to a block (`condBounded_weight_inf`).
-/

namespace GraphLinear

open Finset

namespace Random

variable {n : ℕ}

/-- **One-bit conditional bounds for a weight on the subgraphs of `K`**
(`propagation def::reservoir`, with `K` the pairs inside `W`): `w` is nonnegative, vanishes
outside the subgraphs of `K`, and for every pair `e` of `K` and every `X ≤ K` the conditional
probability of `e` given the other pairs is in `[lo, hi]`. -/
def CondBounded (K : Graph n) (w : Graph n → ℝ) (lo hi : ℝ) : Prop :=
  (∀ X, 0 ≤ w X) ∧ (∀ X, ¬ X ≤ K → w X = 0) ∧
    ∀ e ∈ K.edgeSet, ∀ X : Graph n, X ≤ K →
      lo * (w (X \ SimpleGraph.fromEdgeSet {e}) + w (X ⊔ SimpleGraph.fromEdgeSet {e})) ≤
          w (X ⊔ SimpleGraph.fromEdgeSet {e}) ∧
        w (X ⊔ SimpleGraph.fromEdgeSet {e}) ≤
          hi * (w (X \ SimpleGraph.fromEdgeSet {e}) + w (X ⊔ SimpleGraph.fromEdgeSet {e}))

/-- Setting the trial of a pair to one adds the pair to the graph. -/
theorem CondBounded.ofBits_update_true (x : Pair n → Bool) (e : Pair n) :
    ofBits (Function.update x e true) = ofBits x ⊔ SimpleGraph.fromEdgeSet {e.1} := by
  apply SimpleGraph.edgeSet_injective
  ext f
  rw [SimpleGraph.edgeSet_sup, Set.mem_union, SimpleGraph.edgeSet_fromEdgeSet]
  by_cases hf : f.IsDiag
  · exact iff_of_false (fun h' => SimpleGraph.not_isDiag_of_mem_edgeSet _ h' hf)
      (by simp [hf])
  · rw [mem_edgeSet_ofBits _ ⟨f, hf⟩, mem_edgeSet_ofBits _ ⟨f, hf⟩]
    by_cases hfe : (⟨f, hf⟩ : Pair n) = e
    · subst hfe
      simp [hf]
    · have hfe' : f ≠ e.1 := fun h' => hfe (Subtype.ext h')
      simp [Function.update_of_ne hfe, hfe']

/-- Setting the trial of a pair to zero removes the pair from the graph. -/
theorem CondBounded.ofBits_update_false (x : Pair n → Bool) (e : Pair n) :
    ofBits (Function.update x e false) = ofBits x \ SimpleGraph.fromEdgeSet {e.1} := by
  apply SimpleGraph.edgeSet_injective
  ext f
  rw [SimpleGraph.edgeSet_sdiff, Set.mem_sdiff, SimpleGraph.edgeSet_fromEdgeSet]
  by_cases hf : f.IsDiag
  · exact iff_of_false (fun h' => SimpleGraph.not_isDiag_of_mem_edgeSet _ h' hf)
      (fun h' => SimpleGraph.not_isDiag_of_mem_edgeSet _ h'.1 hf)
  · rw [mem_edgeSet_ofBits _ ⟨f, hf⟩, mem_edgeSet_ofBits _ ⟨f, hf⟩]
    by_cases hfe : (⟨f, hf⟩ : Pair n) = e
    · subst hfe
      simp [hf]
    · have hfe' : f ≠ e.1 := fun h' => hfe (Subtype.ext h')
      simp [Function.update_of_ne hfe, hfe']

/-- Removing a pair of `K` from a graph that is not a subgraph of `K` leaves a graph that is
not a subgraph of `K`. -/
private theorem not_sdiff_le {K X : Graph n} {e : Sym2 (Fin n)} (he : e ∈ K.edgeSet)
    (hX : ¬ X ≤ K) : ¬ X \ SimpleGraph.fromEdgeSet {e} ≤ K := by
  intro h
  apply hX
  rw [← SimpleGraph.edgeSet_subset_edgeSet] at h ⊢
  intro f hf
  by_cases hfe : f = e
  · exact hfe ▸ he
  · apply h
    rw [SimpleGraph.edgeSet_sdiff, SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨hf, fun h' => hfe h'.1⟩

/-- The graph form is the form for trials on the pairs of the block: every tool for
`Trials.CondBdd` applies to a `CondBounded` weight through the bit vectors of graphs. -/
theorem condBounded_iff_condBdd (K : Graph n) (w : Graph n → ℝ) (lo hi : ℝ) :
    CondBounded K w lo hi ↔
      (∀ X, ¬ X ≤ K → w X = 0) ∧
        Trials.CondBdd (blockBits K) (fun x : Pair n → Bool => w (ofBits x)) lo hi := by
  constructor
  · rintro ⟨h0, hz, hc⟩
    refine ⟨hz, fun x => h0 _, fun i hie x => ?_⟩
    dsimp only
    rw [CondBounded.ofBits_update_true, CondBounded.ofBits_update_false]
    by_cases hX : ofBits x ≤ K
    · exact hc i.1 hie _ hX
    · rw [hz _ (not_sdiff_le hie hX), hz _ (fun h => hX (le_sup_left.trans h))]
      simp
  · rintro ⟨hz, h0, hc⟩
    refine ⟨fun X => ?_, hz, fun e he X _ => ?_⟩
    · have := h0 (toBits X)
      dsimp only at this
      rwa [ofBits_toBits] at this
    · have hd : ¬ e.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeSet _ he
      have := hc ⟨e, hd⟩ he (toBits X)
      dsimp only at this
      rwa [CondBounded.ofBits_update_true, CondBounded.ofBits_update_false,
        ofBits_toBits] at this

open Classical in
/-- The weights of the subgraphs of a block under `G(n, θ)`, restricted to the block, are
`CondBounded` with `lo = hi = θ` (the unconditioned reservoir). -/
theorem condBounded_weight_inf (K : Graph n) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    CondBounded K (fun X => if X ≤ K then θ ^ X.edgeSet.ncard *
      (1 - θ) ^ (K.edgeSet.ncard - X.edgeSet.ncard) else 0) θ θ := by
  have h1' : 0 ≤ 1 - θ := sub_nonneg.2 h1
  refine ⟨fun X => ?_, fun X hX => ?_, fun e he X hX => ?_⟩
  · dsimp only
    split_ifs
    · exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg h1' _)
    · exact le_rfl
  · dsimp only
    exact ite_eq_right hX
  · have hd : ¬ e.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeSet _ he
    have heK : SimpleGraph.fromEdgeSet {e} ≤ K := by
      rw [← SimpleGraph.edgeSet_subset_edgeSet, SimpleGraph.edgeSet_fromEdgeSet]
      rintro f ⟨hf, -⟩
      rw [Set.mem_singleton_iff.1 hf]
      exact he
    have hsupK : X ⊔ SimpleGraph.fromEdgeSet {e} ≤ K := sup_le hX heK
    have hsdK : X \ SimpleGraph.fromEdgeSet {e} ≤ K := sdiff_le.trans hX
    have hins : (X ⊔ SimpleGraph.fromEdgeSet {e}).edgeSet =
        insert e (X \ SimpleGraph.fromEdgeSet {e}).edgeSet := by
      rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sdiff, SimpleGraph.edgeSet_fromEdgeSet]
      ext f
      by_cases hfe : f = e
      · subst hfe
        simp [hd]
      · simp [hfe]
    have hnot : e ∉ (X \ SimpleGraph.fromEdgeSet {e}).edgeSet := by
      rw [SimpleGraph.edgeSet_sdiff, SimpleGraph.edgeSet_fromEdgeSet]
      simp
    have hcard : (X ⊔ SimpleGraph.fromEdgeSet {e}).edgeSet.ncard =
        (X \ SimpleGraph.fromEdgeSet {e}).edgeSet.ncard + 1 := by
      rw [hins]
      exact Set.ncard_insert_of_notMem hnot
    have hle : (X ⊔ SimpleGraph.fromEdgeSet {e}).edgeSet.ncard ≤ K.edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_subset_edgeSet.2 hsupK)
    dsimp only
    rw [ite_eq_left hsupK, ite_eq_left hsdK, hcard]
    rw [hcard] at hle
    generalize (X \ SimpleGraph.fromEdgeSet {e}).edgeSet.ncard = a at hle ⊢
    generalize K.edgeSet.ncard = k at hle ⊢
    obtain ⟨j, rfl⟩ : ∃ j, k = a + 1 + j := ⟨k - (a + 1), by omega⟩
    have e1 : a + 1 + j - a = j + 1 := by omega
    have e2 : a + 1 + j - (a + 1) = j := by omega
    rw [e1, e2]
    constructor <;> apply le_of_eq <;> ring

end Random

end GraphLinear
