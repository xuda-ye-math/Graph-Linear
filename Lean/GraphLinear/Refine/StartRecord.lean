import GraphLinear.Refine.PairTest
import GraphLinear.Refine.Rectangles

/-!
# The bounds for one record of the initial size test

refinement lem::start, the probability of the equalities derived from one record, uniformly over
the templates of the flip law.

* Step 1: for `k` vertex-disjoint pairs with `4k ≤ n`, let `R` be the set of their endpoints.
  The degree of an endpoint is its number of neighbours in `R` plus its number of neighbours
  outside `R`. Expose every pair except those from `R` to `V \ R`. Given the exposed pairs, the
  degree equality of a pair is a pair test against `V \ R` with a target fixed by the exposed
  pairs; the pair blocks are disjoint and have `2(n - 2k) ≥ n` pairs each. All equalities hold
  with probability at most `(4 / √(nθ))^k`.
* Step 2: for vertex-disjoint pairs outside pairwise disjoint groups `g` with `2|g|θ ≥ 1`, the
  pair blocks `{xu, yu : u ∈ g}` are pairwise disjoint, and each count equality holds with
  probability at most `exp(-1/8)`.
-/

namespace GraphLinear.Refine

open Finset Real GraphLinear.Random
open scoped symmDiff

variable {n : ℕ}

/-- The degree splits into the numbers of neighbours outside and inside a set. -/
theorem deg_eq_nbrCount_add (G : Graph n) (R : Finset (Fin n)) (v : Fin n) :
    deg G v = nbrCount G Rᶜ v + nbrCount G R v := by
  classical
  simp only [deg, nbrs, nbrCount, card_filter]
  exact (sum_compl_add_sum R _).symm

/-- The pairs inside `R` and the pairs from a vertex to a set disjoint from `R` are disjoint
blocks. -/
theorem disjoint_crossBlock_starBlock {R V : Finset (Fin n)} (hRV : Disjoint R V) (a : Fin n) :
    Disjoint (crossBlock R R) (starBlock a V) := by
  rw [← SimpleGraph.disjoint_edgeSet, crossBlock, starBlock, SimpleGraph.edgeSet_fromEdgeSet,
    SimpleGraph.edgeSet_fromEdgeSet]
  refine Set.disjoint_left.mpr fun e he he' => ?_
  obtain ⟨⟨u, hu, w, hw, rfl⟩, -⟩ := he
  obtain ⟨⟨v, hv, h⟩, -⟩ := he'
  rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact Finset.disjoint_left.1 hRV hw (h2 ▸ hv)
  · exact Finset.disjoint_left.1 hRV hu (h1 ▸ hv)

theorem crossBlock_adj {R : Finset (Fin n)} {u w : Fin n} (hu : u ∈ R) (hw : w ∈ R)
    (huw : u ≠ w) : (crossBlock R R).Adj u w := by
  rw [crossBlock, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨u, hu, w, hw, rfl⟩, huw⟩

/-- The number of neighbours in `R` of a vertex of `R` after the flips is determined by the
pairs inside `R`. -/
theorem determinedBy_nbrCount_crossBlock (T : Graph n) {R : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ R) : DeterminedBy (crossBlock R R) (fun F => (nbrCount (T ∆ F) R v : ℤ)) :=
  determinedBy_symmDiff (determinedBy_nbrCount (fun _ hw hvw => crossBlock_adj hv hw hvw)
    (fun m : ℕ => (m : ℤ))) T

/-- lem::start, step 1, one record: `k` vertex-disjoint pairs with `4k ≤ n` all have equal
degrees with probability at most `(4 / √(nθ))^k` under every flip law. -/
theorem start_step1_record : ∀ {n : ℕ} (T : Graph n) (prs : List (Fin n × Fin n)),
    IsPairing prs → 4 * prs.length ≤ n → ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 / 2 →
      flipProb T θ {G | ∀ xy ∈ prs, deg G xy.1 = deg G xy.2} ≤
        (4 / √(n * θ)) ^ prs.length := by
  intro n T prs hprs hk θ h0 h1
  classical
  set R := endpoints prs with hR
  have hRk : #R = 2 * prs.length := card_endpoints hprs
  have hU : n ≤ 2 * #Rᶜ := by rw [card_compl, Fintype.card_fin, hRk]; omega
  have hxR : ∀ i : Fin prs.length, prs[i].1 ∈ R := fst_mem_endpoints
  have hyR : ∀ i : Fin prs.length, prs[i].2 ∈ R := snd_mem_endpoints
  have hxU : ∀ i : Fin prs.length, prs[i].1 ∉ Rᶜ := fun i h => mem_compl.1 h (hxR i)
  have hyU : ∀ i : Fin prs.length, prs[i].2 ∉ Rᶜ := fun i h => mem_compl.1 h (hyR i)
  have hind : ∀ F, ({F | T ∆ F ∈ {G : Graph n | ∀ xy ∈ prs, deg G xy.1 = deg G xy.2}} :
      Set (Graph n)).indicator (1 : Graph n → ℝ) F = ∏ i : Fin prs.length,
        (if (nbrCount (T ∆ F) Rᶜ prs[i].1 : ℤ) - nbrCount (T ∆ F) Rᶜ prs[i].2 =
          (nbrCount (T ∆ F) R prs[i].2 : ℤ) - nbrCount (T ∆ F) R prs[i].1 then 1 else 0) := by
    intro F
    rw [prod_boole, Set.indicator_apply]
    have hiff : T ∆ F ∈ {G : Graph n | ∀ xy ∈ prs, deg G xy.1 = deg G xy.2} ↔
        ∀ i ∈ (univ : Finset (Fin prs.length)),
          (nbrCount (T ∆ F) Rᶜ prs[i].1 : ℤ) - nbrCount (T ∆ F) Rᶜ prs[i].2 =
            (nbrCount (T ∆ F) R prs[i].2 : ℤ) - nbrCount (T ∆ F) R prs[i].1 := by
      rw [Set.mem_ofPred_eq, forall_mem_iff_fin]
      refine forall_congr' fun i => ?_
      rw [deg_eq_nbrCount_add _ R, deg_eq_nbrCount_add _ R]
      simp only [mem_univ, true_implies]
      omega
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.1 h₁) h₂
    · exact absurd (hiff.2 h₂) h₁
    · rfl
  rw [flipProb, prob_def, expect_congr hind]
  have hQ : ((univ : Finset (Fin prs.length)) : Set (Fin prs.length)).PairwiseDisjoint
      (fun i => pairStarBlock prs[i].1 prs[i].2 Rᶜ) := by
    intro i _ j _ hij
    exact disjoint_pairStarBlock (fun h => absurd h (hprs.no_common hij)) (hxU i) (hyU i)
  have h₀ : ∀ i ∈ (univ : Finset (Fin prs.length)),
      Disjoint (crossBlock R R) (pairStarBlock prs[i].1 prs[i].2 Rᶜ) := fun i _ =>
    disjoint_sup_right.2 ⟨disjoint_crossBlock_starBlock disjoint_compl_right _,
      disjoint_crossBlock_starBlock disjoint_compl_right _⟩
  have hc : ∀ i : Fin prs.length, DeterminedBy (crossBlock R R)
      (fun F => (nbrCount (T ∆ F) R prs[i].2 : ℤ) - nbrCount (T ∆ F) R prs[i].1) := by
    intro i F F' h
    simp only [determinedBy_nbrCount_crossBlock T (hxR i) F F' h,
      determinedBy_nbrCount_crossBlock T (hyR i) F F' h]
  have hn0 : ∀ i : Fin prs.length, (0 : ℝ) < n * θ := by
    intro i
    have : 1 ≤ prs.length := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    positivity
  calc expect n θ (fun F => ∏ i : Fin prs.length,
        (if (nbrCount (T ∆ F) Rᶜ prs[i].1 : ℤ) - nbrCount (T ∆ F) Rᶜ prs[i].2 =
          (nbrCount (T ∆ F) R prs[i].2 : ℤ) - nbrCount (T ∆ F) R prs[i].1 then (1 : ℝ) else 0))
      ≤ ∏ _i : Fin prs.length, 4 / √(n * θ) := by
        refine expect_prod_blocks_le (crossBlock R R) univ _ hQ h₀ _
          (fun i _ => determinedBy_pairTest T (hxU i) (hyU i) le_sup_right
            ((hc i).mono le_sup_left)) h0.le (by linarith)
          (fun i _ F => by split_ifs <;> norm_num) _ fun i _ A _ => ?_
        have hUne : (Rᶜ).Nonempty := by
          rw [← card_pos]
          have : 1 ≤ prs.length := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
          omega
        refine (expectOn_pairTest_le T (hprs.ne i) (hxU i) (hyU i) hUne h0 h1 _
          ((hc i).mono (le_compl_iff_disjoint_right.2 (h₀ i (mem_univ _)))) A).trans
          ((min_le_right _ _).trans ?_)
        have hU' : (n : ℝ) ≤ 2 * #Rᶜ := by exact_mod_cast hU
        refine div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.2 (hn0 i))
          (sqrt_le_sqrt ?_)
        nlinarith
    _ = (4 / √(n * θ)) ^ prs.length := by
        rw [prod_const, card_univ, Fintype.card_fin]

/-- lem::start, step 2, one record: for vertex-disjoint pairs outside pairwise disjoint groups
with `2|g|θ ≥ 1`, all the pair–group count equalities hold with probability at most
`exp(-(#pairs)(#groups)/8)` under every flip law. -/
theorem start_step2_record : ∀ {n : ℕ} (T : Graph n) (prs : List (Fin n × Fin n)),
    IsPairing prs → ∀ (gs : List (Finset (Fin n))), IsGrouping gs →
    Disjoint (endpoints prs) (groupUnion gs) → ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 / 2 →
    (∀ g ∈ gs, 1 ≤ 2 * #g * θ) →
      flipProb T θ {G | ∀ xy ∈ prs, ∀ g ∈ gs, nbrCount G g xy.1 = nbrCount G g xy.2} ≤
        exp (-(1 / 8) * (prs.length * gs.length)) := by
  intro n T prs hprs gs hgs hdisj θ h0 h1 hbig
  classical
  have hxg : ∀ (i : Fin prs.length) (j : Fin gs.length), prs[i].1 ∉ gs[j] := fun i j h =>
    Finset.disjoint_left.1 hdisj (fst_mem_endpoints i) (getElem_subset_groupUnion j h)
  have hyg : ∀ (i : Fin prs.length) (j : Fin gs.length), prs[i].2 ∉ gs[j] := fun i j h =>
    Finset.disjoint_left.1 hdisj (snd_mem_endpoints i) (getElem_subset_groupUnion j h)
  have hbig' : ∀ j : Fin gs.length, 1 ≤ 2 * (#gs[j] : ℝ) * θ := fun j =>
    hbig _ (List.getElem_mem j.2)
  have hne : ∀ j : Fin gs.length, gs[j].Nonempty := by
    intro j
    rw [← card_pos]
    by_contra h
    have h' : #gs[j] = 0 := by omega
    have := hbig' j
    rw [h'] at this
    norm_num at this
  have hind : ∀ F, ({F | T ∆ F ∈ {G : Graph n | ∀ xy ∈ prs, ∀ g ∈ gs,
      nbrCount G g xy.1 = nbrCount G g xy.2}} : Set (Graph n)).indicator (1 : Graph n → ℝ) F =
      ∏ ij : Fin prs.length × Fin gs.length,
        (if (nbrCount (T ∆ F) gs[ij.2] prs[ij.1].1 : ℤ) - nbrCount (T ∆ F) gs[ij.2] prs[ij.1].2 =
          (fun _ => (0 : ℤ)) F then 1 else 0) := by
    intro F
    rw [prod_boole, Set.indicator_apply]
    have hiff : T ∆ F ∈ {G : Graph n | ∀ xy ∈ prs, ∀ g ∈ gs,
        nbrCount G g xy.1 = nbrCount G g xy.2} ↔
        ∀ ij ∈ (univ : Finset (Fin prs.length × Fin gs.length)),
          (nbrCount (T ∆ F) gs[ij.2] prs[ij.1].1 : ℤ) - nbrCount (T ∆ F) gs[ij.2] prs[ij.1].2 =
            (fun _ => (0 : ℤ)) F := by
      rw [Set.mem_ofPred_eq, forall_mem_iff_fin]
      simp only [forall_mem_iff_fin, mem_univ, true_implies, Prod.forall, sub_eq_zero,
        Nat.cast_inj]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.1 h₁) h₂
    · exact absurd (hiff.2 h₂) h₁
    · rfl
  rw [flipProb, prob_def, expect_congr hind]
  have hQ : ((univ : Finset (Fin prs.length × Fin gs.length)) :
      Set (Fin prs.length × Fin gs.length)).PairwiseDisjoint
      (fun ij => pairStarBlock prs[ij.1].1 prs[ij.1].2 gs[ij.2]) := by
    rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ hij
    by_cases hi : i = i'
    · subst hi
      have hj : j ≠ j' := fun h => hij (by rw [h])
      exact disjoint_pairStarBlock (fun _ => hgs.disjoint_of_ne hj) (hxg i j') (hyg i j')
    · exact disjoint_pairStarBlock (fun h => absurd h (hprs.no_common hi)) (hxg i j')
        (hyg i j')
  calc expect n θ (fun F => ∏ ij : Fin prs.length × Fin gs.length,
        (if (nbrCount (T ∆ F) gs[ij.2] prs[ij.1].1 : ℤ) - nbrCount (T ∆ F) gs[ij.2] prs[ij.1].2 =
          (fun _ => (0 : ℤ)) F then (1 : ℝ) else 0))
      ≤ ∏ _ij : Fin prs.length × Fin gs.length, exp (-(1 / 8)) := by
        refine expect_prod_blocks_le ⊥ univ _ hQ (fun _ _ => disjoint_bot_left) _
          (fun ij _ => determinedBy_pairTest T (hxg ij.1 ij.2) (hyg ij.1 ij.2) le_sup_right
            (determinedBy_const _ 0)) h0.le (by linarith)
          (fun ij _ F => by split_ifs <;> norm_num) _ fun ij _ A _ => ?_
        refine (expectOn_pairTest_le T (hprs.ne ij.1) (hxg ij.1 ij.2) (hyg ij.1 ij.2)
          (hne ij.2) h0 h1 _ (determinedBy_const _ 0) A).trans ((min_le_left _ _).trans ?_)
        rw [min_eq_right (hbig' ij.2), mul_one]
    _ = exp (-(1 / 8) * (prs.length * gs.length)) := by
        rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring

end GraphLinear.Refine
