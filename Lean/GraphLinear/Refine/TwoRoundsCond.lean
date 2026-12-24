import GraphLinear.Refine.PairTest
import GraphLinear.Refine.TwoRoundsUniform

/-!
# Two rounds: the classes conditionally on `G - {x, y}`

refinement prop::two_rounds, step 2. Fix distinct vertices `x` and `y`, and expose the pairs
outside the block of the pairs from `x` and `y` to the other vertices; they fix `G - {x, y}`,
hence its degree classes `B_k` with `a_k = |B_k|`. The signed sum of the class `B_k` is the
number of neighbours of `x` in `B_k` minus that of `y`, a pair test against `B_k`. The pair
blocks of the classes are disjoint, so given the exposed pairs the tests are independent, and
lem::atom bounds the vanishing of the test of a nonempty class by
`exp(-min(2 a_k p (1 - p), 1) / 8) ≤ exp(-min(a_k p (1 - p), 1) / 8)`. Multiplying the
factors bounds the probability that all signed sums vanish, on any event determined by
`G - {x, y}` (`tr_conditional`).
-/

namespace GraphLinear.Refine

open Finset Real GraphLinear.Random
open scoped symmDiff

variable {n : ℕ}

/-- Conditioning on the pairs outside `K`, with a bound that depends on the exposed part: if
`φ` is determined by the pairs outside `K`, each `ψ b` is determined by `K`, and
`E[ψ (φ G)] ≤ M (φ G)` for every graph `G`, then `E[ψ (φ G) G] ≤ E[M (φ G)]`. -/
theorem expect_comp_le_expect {β : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {K : Graph n}
    {φ : Graph n → β} (hφ : DeterminedBy Kᶜ φ) {ψ : β → Graph n → ℝ}
    (hψ : ∀ b, DeterminedBy K (ψ b)) {M : β → ℝ} (hM : ∀ G, expect n p (ψ (φ G)) ≤ M (φ G)) :
    expect n p (fun G => ψ (φ G) G) ≤ expect n p (fun G => M (φ G)) := by
  classical
  set S := univ.image φ
  set ind : β → Graph n → ℝ := fun b G => if φ G = b then 1 else 0
  have hsplit : ∀ {f : β → Graph n → ℝ} (G : Graph n), f (φ G) G = ∑ b ∈ S, ind b G * f b G := by
    intro f G
    rw [Finset.sum_eq_single (φ G)]
    · simp [ind]
    · intro b _ hb
      simp [ind, Ne.symm hb]
    · intro h
      exact absurd (mem_image_of_mem φ (mem_univ G)) h
  have hind : ∀ b, DeterminedBy Kᶜ (ind b) := fun b =>
    hφ.comp (fun x => if x = b then (1 : ℝ) else 0)
  rw [expect_congr (hsplit (f := ψ)), expect_sum,
    expect_congr (hsplit (f := fun b (_ : Graph n) => M b)), expect_sum]
  refine sum_le_sum fun b hb => ?_
  rw [expect_mul_of_disjoint disjoint_compl_left (hind b) (hψ b), expect_mul_const]
  obtain ⟨G, _, rfl⟩ := mem_image.mp hb
  exact mul_le_mul_of_nonneg_left (hM G) (expect_nonneg hp0 hp1 fun H => by
    simp only [ind]
    split_ifs <;> norm_num)

/-- The pairs avoiding `x` and `y` lie outside the block of the pairs at `x` and `y`. -/
theorem avoidBlock_le_compl_pairBlock (x y : Fin n) : avoidBlock x y ≤ (pairBlock x y)ᶜ := by
  intro u w h
  rw [avoidBlock, SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨hx, hy⟩, huw⟩ := h
  rw [SimpleGraph.compl_adj, pairBlock, SimpleGraph.fromEdgeSet_adj]
  refine ⟨huw, fun ⟨⟨v, _, he⟩, _⟩ => ?_⟩
  rcases he with he | he
  · exact hx (he ▸ Sym2.mem_mk_left x v)
  · exact hy (he ▸ Sym2.mem_mk_left y v)

/-- The pair block of a set of vertices other than `x`, `y` lies in the block of the pairs at
`x` and `y`. -/
theorem pairStarBlock_le_pairBlock {x y : Fin n} {C : Finset (Fin n)} (hC : C ⊆ others x y) :
    pairStarBlock x y C ≤ pairBlock x y :=
  sup_le (SimpleGraph.fromEdgeSet_mono fun _ ⟨w, hw, he⟩ => ⟨w, hC hw, Or.inl he⟩)
    (SimpleGraph.fromEdgeSet_mono fun _ ⟨w, hw, he⟩ => ⟨w, hC hw, Or.inr he⟩)

/-- The signed sum of a class is the number of neighbours of `x` in the class minus that of
`y`. -/
theorem classSum_eq_sub (G : Graph n) (x y : Fin n) (κ : Fin n → ℕ) (k : ℕ) :
    classSum G x y κ k = (nbrCount G ((others x y).filter (κ · = k)) x : ℤ) -
      nbrCount G ((others x y).filter (κ · = k)) y := by
  classical
  rw [classSum, sum_sub_distrib, nbrCount, nbrCount, card_filter, card_filter]
  push_cast
  simp [edgeInd]

theorem bucket_subset_others (G : Graph n) (x y : Fin n) (k : ℕ) : bucket G x y k ⊆ others x y :=
  filter_subset _ _

theorem disjoint_bucket (G : Graph n) (x y : Fin n) {k k' : ℕ} (hk : k ≠ k') :
    Disjoint (bucket G x y k) (bucket G x y k') :=
  disjoint_filter.2 fun _ _ h h' => hk (h.symm.trans h')

/-- The degree classes of `G - {x, y}` are determined by the pairs outside the block of the
pairs at `x` and `y`. -/
theorem bucket_inf_compl_pairBlock (G : Graph n) (x y : Fin n) (k : ℕ) :
    bucket (G ⊓ (pairBlock x y)ᶜ) x y k = bucket G x y k :=
  ((determinedBy_bucket x y k).mono (avoidBlock_le_compl_pairBlock x y)).apply_inf G

/-- prop::two_rounds, step 2 (independent classes): conditionally on `G - {x, y}`, the class
equalities concern the disjoint blocks `{xu, yu : u ∈ bucket k}`, and the atom bound with
parameter `p` bounds each by `exp(-min(a_k p (1 - p), 1) / 8)` with `a_k = |bucket k|`. -/
theorem tr_conditional : ∀ {n : ℕ} {x y : Fin n}, x ≠ y → ∀ {p : ℝ}, 0 < p → p < 1 →
    ∀ (E : Set (Graph n)), DeterminedBy (avoidBlock x y) (· ∈ E) →
      prob n p {G | G ∈ E ∧ ∀ k, classSum G x y (degOff G x y) k = 0} ≤
        expect n p (fun G => E.indicator 1 G *
          exp (-(1 / 8) * ∑ k ∈ range n, min (#(bucket G x y k) * p * (1 - p)) 1)) := by
  intro n x y hxy p hp0 hp1 E hE
  classical
  set K := pairBlock x y with hK
  have hEK : DeterminedBy Kᶜ (E.indicator (1 : Graph n → ℝ)) :=
    (hE.mono (avoidBlock_le_compl_pairBlock x y)).indicator
  have hxo : ∀ (A : Graph n) (k : ℕ), x ∉ bucket A x y k := fun A k h =>
    (mem_others.1 (bucket_subset_others A x y k h)).1 rfl
  have hyo : ∀ (A : Graph n) (k : ℕ), y ∉ bucket A x y k := fun A k h =>
    (mem_others.1 (bucket_subset_others A x y k h)).2 rfl
  -- the factor of the class `k` of the exposed graph `A`
  set f : Graph n → ℕ → Graph n → ℝ := fun A k G =>
    if (nbrCount (⊥ ∆ G) (bucket A x y k) x : ℤ) - nbrCount (⊥ ∆ G) (bucket A x y k) y = 0
      then 1 else 0 with hf
  have hfdet : ∀ A k, DeterminedBy (pairStarBlock x y (bucket A x y k)) (f A k) := fun A k =>
    determinedBy_pairTest ⊥ (hxo A k) (hyo A k) le_rfl (determinedBy_const _ 0)
  have hf0 : ∀ A k G, 0 ≤ f A k G := fun A k G => by
    simp only [hf]
    split_ifs <;> norm_num
  set ψ : Graph n → Graph n → ℝ := fun A G =>
    E.indicator 1 A * ∏ k ∈ (others x y).image (degOff A x y), f A k G with hψ
  set M : Graph n → ℝ := fun A => E.indicator 1 A *
    exp (-(1 / 8) * ∑ k ∈ range n, min (#(bucket A x y k) * p * (1 - p)) 1) with hMdef
  -- the event is bounded by the product of the factors of the exposed classes
  have hpt : ∀ G, ({G | G ∈ E ∧ ∀ k, classSum G x y (degOff G x y) k = 0} :
      Set (Graph n)).indicator 1 G ≤ ψ (G ⊓ Kᶜ) G := by
    intro G
    by_cases hG : G ∈ E ∧ ∀ k, classSum G x y (degOff G x y) k = 0
    · rw [Set.indicator_of_mem hG, Pi.one_apply, hψ]
      beta_reduce
      rw [hEK.apply_inf G, Set.indicator_of_mem hG.1, Pi.one_apply, one_mul]
      refine le_of_eq (prod_eq_one fun k _ => ?_).symm
      have hb : bucket (G ⊓ Kᶜ) x y k = bucket G x y k := bucket_inf_compl_pairBlock G x y k
      have hc := hG.2 k
      rw [classSum_eq_sub] at hc
      have hc' : (nbrCount G (bucket G x y k) x : ℤ) - nbrCount G (bucket G x y k) y = 0 := hc
      simp only [hf, hb, bot_symmDiff, hc', ↓reduceIte]
    · rw [Set.indicator_of_notMem hG]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        (prod_nonneg fun k _ => hf0 _ _ _)
  have hψdet : ∀ A, DeterminedBy K (ψ A) := fun A =>
    (determinedBy_const K _).mul (determinedBy_prod _ fun k hk =>
      (hfdet A k).mono (pairStarBlock_le_pairBlock (bucket_subset_others A x y k)))
  have hMb : ∀ A, expect n p (ψ A) ≤ M A := by
    intro A
    have hQ : ((((others x y).image (degOff A x y)) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun k => pairStarBlock x y (bucket A x y k)) := fun k _ k' _ hkk' =>
      disjoint_pairStarBlock (fun _ => disjoint_bucket A x y hkk') (hxo A k') (hyo A k')
    have hfac : ∀ k ∈ (others x y).image (degOff A x y),
        expect n p (f A k) ≤ exp (-(1 / 8) * min (#(bucket A x y k) * p * (1 - p)) 1) := by
      intro k hk
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hk
      have hne : (bucket A x y (degOff A x y u)).Nonempty := ⟨u, mem_filter.2 ⟨hu, rfl⟩⟩
      rw [← expectOn_of_determinedBy (hfdet A _) A]
      refine (expectOn_pairTest_le_exp ⊥ hxy (hxo A _) (hyo A _) hne hp0 hp1 (fun _ => 0)
        (determinedBy_const _ 0) A).trans (exp_le_exp.2 ?_)
      have hq : 0 ≤ (#(bucket A x y (degOff A x y u)) : ℝ) * p * (1 - p) := by
        have : 0 ≤ 1 - p := by linarith
        positivity
      have := min_le_min_right 1 (show (#(bucket A x y (degOff A x y u)) : ℝ) * p * (1 - p) ≤
        2 * #(bucket A x y (degOff A x y u)) * p * (1 - p) by linarith)
      linarith
    have himg : (others x y).image (degOff A x y) ⊆ range n := by
      intro k hk
      obtain ⟨u, -, rfl⟩ := mem_image.1 hk
      rw [mem_range]
      have h1 : degOff A x y u ≤ #(others x y) := card_filter_le _ _
      rw [card_others hxy] at h1
      have : 0 < n := Fin.pos x
      omega
    have hsum : ∑ k ∈ (others x y).image (degOff A x y),
        min (#(bucket A x y k) * p * (1 - p)) 1 =
          ∑ k ∈ range n, min ((#(bucket A x y k) : ℝ) * p * (1 - p)) 1 := by
      refine sum_subset himg fun k _ hk => ?_
      have h0 : bucket A x y k = ∅ := filter_eq_empty_iff.2 fun u hu h =>
        hk (mem_image.2 ⟨u, hu, h⟩)
      simp [h0]
    calc expect n p (ψ A)
        = E.indicator 1 A * ∏ k ∈ (others x y).image (degOff A x y), expect n p (f A k) := by
          rw [hψ]
          beta_reduce
          rw [expect_const_mul, expect_prod_of_disjoint _ _ hQ _ fun k _ => hfdet A k]
      _ ≤ E.indicator 1 A * ∏ k ∈ (others x y).image (degOff A x y),
            exp (-(1 / 8) * min (#(bucket A x y k) * p * (1 - p)) 1) :=
          mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun k _ => expect_nonneg hp0.le hp1.le
            (hf0 A k)) hfac) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      _ = M A := by
          rw [hMdef, ← Real.exp_sum, ← mul_sum, hsum]
  calc prob n p {G | G ∈ E ∧ ∀ k, classSum G x y (degOff G x y) k = 0}
      ≤ expect n p (fun G => ψ (G ⊓ Kᶜ) G) := expect_mono hp0.le hp1.le hpt
    _ ≤ expect n p (fun G => M (G ⊓ Kᶜ)) :=
        expect_comp_le_expect hp0.le hp1.le (φ := fun G => G ⊓ Kᶜ) (fun G H h => h) hψdet
          fun G => hMb _
    _ = expect n p (fun G => E.indicator 1 G *
          exp (-(1 / 8) * ∑ k ∈ range n, min (#(bucket G x y k) * p * (1 - p)) 1)) := by
        refine expect_congr fun G => ?_
        have hb : ∀ k, bucket (G ⊓ Kᶜ) x y k = bucket G x y k := fun k =>
          bucket_inf_compl_pairBlock G x y k
        simp only [hMdef, hEK.apply_inf G, hb]

end GraphLinear.Refine
