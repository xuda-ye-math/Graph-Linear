import GraphLinear.Propagation.Ranges
import GraphLinear.Random.BlockCount

/-!
# No dense small sets

propagation lem::internal: in the dense range, outside a negligible event, for every integer
`L < a ≤ δ n` every set of at most `3a` vertices spans fewer than `k a / 24` edges, where
`k = ⌊n p / 4⌋`. A bad set is enlarged to exactly `3a` vertices; for a fixed set of `3a`
vertices the number of its edges reaches `t = ⌈k a / 24⌉` with probability at most
`(e C(3a, 2) p / t)^t` (a first moment over `t`-sets of pairs, model lem::tails); the sum over
the sets and the sizes is the field of `InternalSteps`.

The outline states the result on the intermediate range; the proof uses only `n p ≥ D ℓ`, so it
is stated on the dense range.
-/

namespace GraphLinear.Propagation

open Finset Real Scales GraphLinear.Random GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- The number of edges of `G` inside `X`. -/
noncomputable def spanCount (G : Graph n) (X : Finset (Fin n)) : ℕ :=
  (G ⊓ crossBlock X X).edgeSet.ncard

/-- lem::internal, the bad event: for some `L < a ≤ δ n` some set of at most `3a` vertices spans
at least `k a / 24` edges. -/
def InternalBad (j n : ℕ) (p : ℝ) : Set (Graph n) :=
  {G | ∃ a, L j n < a ∧ 10 ^ 10 * a ≤ n ∧ ∃ X : Finset (Fin n), #X ≤ 3 * a ∧
    kOf n p * a ≤ 24 * spanCount G X}

/-- The sizes `L < a ≤ δ n` of lem::internal. -/
def internalSizes (j n : ℕ) : Finset ℕ := (Ioc (L j n) n).filter fun a => 10 ^ 10 * a ≤ n

/-- The number of edges inside a set grows with the set. -/
theorem spanCount_mono (G : Graph n) {X Y : Finset (Fin n)} (h : X ⊆ Y) :
    spanCount G X ≤ spanCount G Y := by
  unfold spanCount
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  refine SimpleGraph.edgeSet_mono (inf_le_inf_left _ ?_)
  exact SimpleGraph.fromEdgeSet_mono fun e ⟨u, hu, w, hw, he⟩ => ⟨u, h hu, w, h hw, he⟩

/-- lem::internal, step 1 (enlarge, deterministic): a bad set can be enlarged to exactly `3a`
vertices (`3a ≤ n`), and the edge count only grows; `k a ≤ 24 e` is `⌈k a / 24⌉ ≤ e`. -/
theorem internal_enlarge {j : ℕ} {p : ℝ} {G : Graph n} (hG : G ∈ InternalBad j n p) :
    ∃ a ∈ internalSizes j n, ∃ X ∈ powersetCard (3 * a) (univ : Finset (Fin n)),
      (kOf n p * a + 23) / 24 ≤ spanCount G X := by
  obtain ⟨a, hLa, hδ, X, hX, hk⟩ := hG
  have h3 : 3 * a ≤ n := by omega
  obtain ⟨Y, hXY, -, hY⟩ := Finset.exists_subsuperset_card_eq (subset_univ X) hX
    (by rw [card_univ, Fintype.card_fin]; exact h3)
  refine ⟨a, mem_filter.2 ⟨mem_Ioc.2 ⟨hLa, by omega⟩, hδ⟩, Y,
    mem_powersetCard.2 ⟨subset_univ _, hY⟩, ?_⟩
  have := spanCount_mono G hXY
  omega

/-- The block of the pairs inside `X` has `C(|X|, 2)` pairs. -/
theorem ncard_crossBlock_self (X : Finset (Fin n)) :
    (crossBlock X X).edgeSet.ncard = (#X).choose 2 := by
  have h : (crossBlock X X).edgeSet = ↑(X.offDiag.image Sym2.mk.uncurry) := by
    ext e
    induction e using Sym2.ind with
    | h u w =>
      simp only [crossBlock, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
        Sym2.mem_diagSet, Sym2.mk_isDiag_iff, coe_image, Set.mem_image, mem_coe, mem_offDiag,
        Prod.exists, Function.uncurry_apply_pair]
      constructor
      · rintro ⟨⟨a, ha, c, hc, he⟩, hne⟩
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨u, w, ⟨ha, hc, hne⟩, rfl⟩
        · exact ⟨u, w, ⟨hc, ha, hne⟩, rfl⟩
      · rintro ⟨a, c, ⟨ha, hc, hac⟩, he⟩
        refine ⟨⟨a, ha, c, hc, he.symm⟩, fun huw => hac ?_⟩
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huw
        · exact huw.symm
  rw [h, Set.ncard_coe_finset, Sym2.card_image_offDiag]

/-- lem::internal, step 2 (a fixed set): the number of edges inside `X` reaches `t` with
probability at most `C(C(|X|,2), t) p^t ≤ (e C(|X|,2) p / t)^t` (model lem::tails by a first
moment over `t`-sets of pairs). -/
theorem internal_fixed {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : Finset (Fin n)) (t : ℕ) :
    prob n p {G : Graph n | t ≤ spanCount G X} ≤
      (exp 1 * (((#X).choose 2 : ℕ) : ℝ) * p / t) ^ t := by
  calc prob n p {G : Graph n | t ≤ spanCount G X}
      ≤ ((crossBlock X X).edgeSet.ncard.choose t : ℝ) * p ^ t := prob_le_ncard_inf hp0 hp1 _ t
    _ ≤ _ := by
        rw [ncard_crossBlock_self]
        exact cast_choose_mul_pow_le _ _ hp0

/-- The open step of lem::internal: the arithmetic of the union bound. -/
structure InternalSteps : Prop where
  /-- Step 3 (summation). With `t = ⌈k a / 24⌉`, `C(3a, 2) ≤ 9a²/2` and `k ≥ n p / 5`
  (`n p ≥ 20`), the base is at most `108 e a p / k ≤ 540 e a / n ≤ (a/n)^{1/2}` (as
  `a / n ≤ δ ≤ (540 e)^{-2}`), and `C(n, 3a) ≤ (e n / 3a)^{3a}`. Each term is at most
  `exp(-a ln(n/a) (k/48 - 3))` (using `e/3 < 1`), hence at most `exp(-a)` once `k ≥ 192`; the
  sum over `a > L` is at most `2 e^{-L}`. Only `n p ≥ D ℓ` is used. -/
  internal_sum : ∀ j : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p, DenseRange n p →
    ∑ a ∈ internalSizes j n, (n.choose (3 * a) : ℝ) *
      (exp 1 * (((3 * a).choose 2 : ℕ) : ℝ) * p / (((kOf n p * a + 23) / 24 : ℕ) : ℝ)) ^
        ((kOf n p * a + 23) / 24) ≤ exp (-c * (b n : ℝ) ^ (j + 2))

/-- lem::internal (assembled): in the dense range, outside a negligible event, for every integer
`L < a ≤ δ n` every set of at most `3a` vertices spans fewer than `k a / 24` edges. -/
theorem internal (hI : InternalSteps) (j : ℕ) :
    Negligible j DenseRange fun n p => prob n p (InternalBad j n p) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := hI.internal_sum j
  refine ⟨c, hc, N₀, fun n hn p hp => ?_⟩
  have hp0 : 0 ≤ p := hp.nonneg
  have hp1 : p ≤ 1 := hp.le_one
  calc prob n p (InternalBad j n p)
      ≤ prob n p (⋃ a ∈ internalSizes j n, ⋃ X ∈ powersetCard (3 * a) (univ : Finset (Fin n)),
          {G : Graph n | (kOf n p * a + 23) / 24 ≤ spanCount G X}) := by
        refine prob_mono hp0 hp1 fun G hG => ?_
        obtain ⟨a, ha, X, hX, h⟩ := internal_enlarge hG
        exact Set.mem_iUnion₂.2 ⟨a, ha, Set.mem_iUnion₂.2 ⟨X, hX, h⟩⟩
    _ ≤ ∑ a ∈ internalSizes j n,
          prob n p (⋃ X ∈ powersetCard (3 * a) (univ : Finset (Fin n)),
            {G : Graph n | (kOf n p * a + 23) / 24 ≤ spanCount G X}) :=
        prob_biUnion_le hp0 hp1 _ _
    _ ≤ ∑ a ∈ internalSizes j n, ∑ X ∈ powersetCard (3 * a) (univ : Finset (Fin n)),
          prob n p {G : Graph n | (kOf n p * a + 23) / 24 ≤ spanCount G X} :=
        sum_le_sum fun a _ => prob_biUnion_le hp0 hp1 _ _
    _ ≤ ∑ a ∈ internalSizes j n, ∑ X ∈ powersetCard (3 * a) (univ : Finset (Fin n)),
          (exp 1 * (((3 * a).choose 2 : ℕ) : ℝ) * p / (((kOf n p * a + 23) / 24 : ℕ) : ℝ)) ^
            ((kOf n p * a + 23) / 24) := by
        refine sum_le_sum fun a _ => sum_le_sum fun X hX => ?_
        have h := internal_fixed hp0 hp1 X ((kOf n p * a + 23) / 24)
        rwa [(mem_powersetCard.1 hX).2] at h
    _ = ∑ a ∈ internalSizes j n, (n.choose (3 * a) : ℝ) *
          (exp 1 * (((3 * a).choose 2 : ℕ) : ℝ) * p / (((kOf n p * a + 23) / 24 : ℕ) : ℝ)) ^
            ((kOf n p * a + 23) / 24) := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ exp (-c * (b n : ℝ) ^ (j + 2)) := hN₀ n hn p hp

end GraphLinear.Propagation
