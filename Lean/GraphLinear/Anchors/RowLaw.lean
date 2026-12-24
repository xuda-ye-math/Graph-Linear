import GraphLinear.Anchors.Law
import GraphLinear.Anchors.RowParity
import GraphLinear.Trials.Patch
import GraphLinear.Trials.Product

/-!
# The law of the rows given the bits outside them (`anchors lem::success`, step S7)

The free rows of a configuration are the auxiliary positions `Z` on the pairs between `W` and
`L'`, with `W` disjoint from `L'`. The positions of `Z` at a vertex `x ∈ W` are exactly the row
of `x` towards `L'` (`mem_rowAt_of_mem`), the rows of distinct vertices of `W` are disjoint
(`pairwiseDisjoint_rowAt`), and no position of `Z` touches a vertex outside `W ∪ L'`. Given the
bits outside the rows, the parity constraints at the vertices of `S` outside `τ ∪ W` are
therefore fixed, and the constraint at `x ∈ W` is a parity requirement on the row of `x`; the
rows are independent, so the conditional probability of all constraints outside `τ` is the
product of the probabilities `rowProb` of the requirements (`condExpect_rows`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

namespace RowLaw

/-- The row of a vertex `x ∈ W` towards `L'` lies in the auxiliary positions of `W × L'`. -/
theorem rowAt_subset_layerPos {W L' : Finset (Fin n)} {x : Fin n} (hx : x ∈ W) :
    rowAt x L' ⊆ layerPos Layer.aux (crossBlock W L') := by
  intro z hz
  obtain ⟨hl, u, hu, hux, he⟩ := mem_rowAt.1 hz
  refine mem_layerPos.2 ⟨hl, ?_⟩
  rw [he, SimpleGraph.mem_edgeSet, crossBlock_adj_iff]
  exact ⟨Or.inl ⟨hx, hu⟩, Ne.symm hux⟩

/-- For `W` disjoint from `L'`, a position of `W × L'` at a vertex `x ∈ W` is in the row of
`x` towards `L'`. -/
theorem mem_rowAt_of_mem {W L' : Finset (Fin n)} (hWL : Disjoint W L') {x : Fin n} (hx : x ∈ W)
    {z : Layer × Pair n} (hz : z ∈ layerPos Layer.aux (crossBlock W L')) (hxz : x ∈ z.2.1) :
    z ∈ rowAt x L' := by
  obtain ⟨hl, he⟩ := mem_layerPos.1 hz
  refine mem_rowAt.2 ⟨hl, ?_⟩
  have hxL : x ∉ L' := Finset.disjoint_left.1 hWL hx
  generalize z.2.1 = e at he hxz ⊢
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, crossBlock_adj_iff] at he
    obtain ⟨hab, hne⟩ := he
    rcases Sym2.mem_iff.1 hxz with rfl | rfl
    · rcases hab with ⟨-, hb⟩ | ⟨-, hxL'⟩
      · exact ⟨b, hb, Ne.symm hne, rfl⟩
      · exact absurd hxL' hxL
    · rcases hab with ⟨-, hxL'⟩ | ⟨-, ha⟩
      · exact absurd hxL' hxL
      · exact ⟨a, ha, hne, Sym2.eq_swap⟩

/-- No position of `W × L'` touches a vertex outside `W ∪ L'`. -/
theorem not_mem_of_mem_layerPos_cross {W L' : Finset (Fin n)} {v : Fin n} (hvW : v ∉ W)
    (hvL : v ∉ L') {z : Layer × Pair n} (hz : z ∈ layerPos Layer.aux (crossBlock W L')) :
    v ∉ z.2.1 := by
  have he := (mem_layerPos.1 hz).2
  generalize z.2.1 = e at he ⊢
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, crossBlock_adj_iff] at he
    intro hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · rcases he.1 with ⟨h, -⟩ | ⟨-, h⟩
      · exact hvW h
      · exact hvL h
    · rcases he.1 with ⟨-, h⟩ | ⟨h, -⟩
      · exact hvL h
      · exact hvW h

/-- For `W` disjoint from `L'`, the rows of distinct vertices of `W` towards `L'` are
disjoint. -/
theorem pairwiseDisjoint_rowAt {W L' : Finset (Fin n)} (hWL : Disjoint W L') :
    (W : Set (Fin n)).PairwiseDisjoint fun x => (rowAt x L' : Set (Layer × Pair n)) := by
  intro x hx x' _ hxx'
  rw [Function.onFun, Set.disjoint_left]
  intro z hz hz'
  obtain ⟨-, u, hu, -, he⟩ := mem_rowAt.1 (Finset.mem_coe.1 hz)
  obtain ⟨-, u', hu', -, he'⟩ := mem_rowAt.1 (Finset.mem_coe.1 hz')
  have hmem : x ∈ s(x', u') := by
    rw [← he', he]
    exact Sym2.mem_mk_left x u
  rcases Sym2.mem_iff.1 hmem with h | h
  · exact hxx' h
  · exact Finset.disjoint_left.1 hWL (Finset.mem_coe.1 hx) (h ▸ hu')

/-- The probability that the number of ones of a row of `m` auxiliary bits has the parity
prescribed by `c` (even iff `c`). -/
theorem prob_row_iff (α β : ℝ) (pe : Sym2 (Fin n) → ℝ) {v : Fin n} {U : Finset (Fin n)}
    (hv : v ∉ U) (c : Prop) :
    Trials.prob (rates α β pe) {y | Even (count (rowAt v U) y) ↔ c} = rowProb α #U c := by
  unfold rowProb
  by_cases hc : c
  · rw [ite_eq_left hc, ← prob_even_row α β pe hv]
    congr 1
    ext y
    simp [hc]
  · rw [ite_eq_right hc]
    have e : {y : Bits n | Even (count (rowAt v U) y) ↔ c} =
        {y | ¬ Even (count (rowAt v U) y)} := by
      ext y
      simp [hc]
    rw [e, prob_odd_count, Finset.prod_congr rfl fun z hz => by
      rw [show rates α β pe z = α by
        obtain ⟨l, e⟩ := z
        have hl : l = Layer.aux := (mem_rowAt.1 hz).1
        subst hl
        rfl], Finset.prod_const, card_rowAt hv]

/-- Erasing the positions of `Z` after patching the trials of `Z` forgets the patch. -/
theorem erase_patch (Z : Finset (Layer × Pair n)) (y y' : Bits n) :
    Trials.erase Z (patch Z y y') = Trials.erase Z y := by
  funext i
  by_cases hi : i ∈ Z
  · simp [Trials.erase, hi]
  · simp [Trials.erase, patch, hi]

/-- The constraints outside `τ ∪ W` and the constraint at each vertex of `W`: for `W ⊆ S`
disjoint from `τ`, the constraints outside `τ` are the constraints outside `τ ∪ W` and those at
the vertices of `W`. -/
theorem indicator_extEv (S A W τ : Finset (Fin n)) (hW : W ⊆ S) (hWτ : Disjoint W τ)
    (y : Bits n) :
    (ExtEv S A τ).indicator (1 : Bits n → ℝ) y =
      (ExtEv S A (τ ∪ W)).indicator 1 y *
        ∏ x ∈ W, ({y' : Bits n | Even (nbrCount (graphOf y') S x) ↔ x ∈ A}).indicator 1 y := by
  by_cases h1 : y ∈ ExtEv S A (τ ∪ W)
  · by_cases h2 : ∀ x ∈ W, (Even (nbrCount (graphOf y) S x) ↔ x ∈ A)
    · have hm : y ∈ ExtEv S A τ := by
        intro v hv
        by_cases hvW : v ∈ W
        · exact h2 v hvW
        · refine h1 v (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hv).1, ?_⟩)
          rw [Finset.mem_union, not_or]
          exact ⟨(Finset.mem_sdiff.1 hv).2, hvW⟩
      rw [ind_one_of_mem hm, ind_one_of_mem h1, one_mul]
      exact (Finset.prod_eq_one fun x hx => ind_one_of_mem (h2 x hx)).symm
    · obtain ⟨x, hx, hxA⟩ : ∃ x ∈ W, ¬ (Even (nbrCount (graphOf y) S x) ↔ x ∈ A) := by
        simpa using h2
      have hm : y ∉ ExtEv S A τ := fun h => hxA (h x (Finset.mem_sdiff.2
        ⟨hW hx, Finset.disjoint_left.1 hWτ hx⟩))
      have hz : ∏ x ∈ W, ({y' : Bits n | Even (nbrCount (graphOf y') S x) ↔ x ∈ A}).indicator
          (1 : Bits n → ℝ) y = 0 := Finset.prod_eq_zero hx (ind_one_of_not_mem
            (show y ∉ {y' : Bits n | Even (nbrCount (graphOf y') S x) ↔ x ∈ A} from hxA))
      rw [ind_one_of_not_mem hm, hz, mul_zero]
  · have hm : y ∉ ExtEv S A τ := fun h => h1 fun v hv => h v (Finset.mem_sdiff.2
      ⟨(Finset.mem_sdiff.1 hv).1, fun hvτ => (Finset.mem_sdiff.1 hv).2
        (Finset.mem_union_left _ hvτ)⟩)
    rw [ind_one_of_not_mem hm, ind_one_of_not_mem h1, zero_mul]

/-- Two points with the same membership have the same indicator. -/
theorem indicator_one_congr {α : Type*} {s t : Set α} {a b : α} (h : a ∈ s ↔ b ∈ t) :
    s.indicator (1 : α → ℝ) a = t.indicator 1 b := by
  by_cases ha : a ∈ s
  · rw [ind_one_of_mem ha, ind_one_of_mem (h.1 ha)]
  · rw [ind_one_of_not_mem ha, ind_one_of_not_mem (mt h.2 ha)]

/-- Three propositions: `((E ↔ C) ↔ X) ↔ (C ↔ (E ↔ X))`. -/
theorem iff_iff_rot (E C X : Prop) : (((E ↔ C) ↔ X) ↔ (C ↔ (E ↔ X))) := by
  by_cases hE : E <;> by_cases hC : C <;> by_cases hX : X <;> simp [hE, hC, hX]

/-- The constraints at the vertices outside `τ ∪ W ⊇ L'` do not depend on the auxiliary bits of
`W × L'`. -/
theorem detBy_extEv (S A : Finset (Fin n)) {W L' τ : Finset (Fin n)} (hL : L' ⊆ τ) :
    DetBy (↑(layerPos Layer.aux (crossBlock W L')) : Set (Layer × Pair n))ᶜ
      ((ExtEv S A (τ ∪ W)).indicator (1 : Bits n → ℝ)) := by
  refine detBy_indicator fun x x' h => ?_
  show (∀ v ∈ S \ (τ ∪ W), (Even (nbrCount (graphOf x) S v) ↔ v ∈ A)) =
    (∀ v ∈ S \ (τ ∪ W), (Even (nbrCount (graphOf x') S v) ↔ v ∈ A))
  refine propext (forall₂_congr fun v hv => ?_)
  have hv' := (Finset.mem_sdiff.1 hv).2
  rw [Finset.mem_union, not_or] at hv'
  have hvL : v ∉ L' := fun h' => hv'.1 (hL h')
  have hcount : nbrCount (graphOf x) S v = nbrCount (graphOf x') S v := by
    refine nbrCount_congr_adj fun u _ => graphOf_adj_congr fun l e he => h (l, e) fun hz => ?_
    refine not_mem_of_mem_layerPos_cross hv'.2 hvL (Finset.mem_coe.1 hz) ?_
    show v ∈ e.1
    rw [he]
    exact Sym2.mem_mk_left v u
  rw [hcount]

/-- Given the bits outside the auxiliary positions `Z` of `W × L'`, the parity constraint at
`x ∈ W` is the requirement that the number of ones of the row of `x` has the parity fixed by the
other bits. -/
theorem indicator_row_patch {S A W L' : Finset (Fin n)} (hWL : Disjoint W L') (hLS : L' ⊆ S)
    {x : Fin n} (hx : x ∈ W) (y y' : Bits n) :
    ({y'' : Bits n | Even (nbrCount (graphOf y'') S x) ↔ x ∈ A}).indicator (1 : Bits n → ℝ)
        (patch (layerPos Layer.aux (crossBlock W L')) y y') =
      ({y'' : Bits n | Even (count (rowAt x L') y'') ↔
        (Even (nbrCount (graphOf (Trials.erase (layerPos Layer.aux (crossBlock W L')) y)) S x) ↔
          x ∈ A)}).indicator 1 y' := by
  have hc : count (rowAt x L') (patch (layerPos Layer.aux (crossBlock W L')) y y') =
      count (rowAt x L') y' := by
    unfold count
    congr 1
    exact Finset.filter_congr fun i hi => by
      rw [patch_of_mem y y' (rowAt_subset_layerPos hx hi)]
  have key := even_nbrCount_iff (Finset.disjoint_left.1 hWL hx) hLS
    (fun z hz hxz => mem_rowAt_of_mem hWL hx hz hxz) (rowAt_subset_layerPos hx)
    (patch (layerPos Layer.aux (crossBlock W L')) y y')
  rw [erase_patch, hc] at key
  have hiff : (Even (nbrCount (graphOf (patch (layerPos Layer.aux (crossBlock W L')) y y')) S x)
      ↔ x ∈ A) ↔ (Even (count (rowAt x L') y') ↔
        (Even (nbrCount (graphOf (Trials.erase (layerPos Layer.aux (crossBlock W L')) y)) S x)
          ↔ x ∈ A)) := by
    rw [key]
    exact iff_iff_rot _ _ _
  exact indicator_one_congr hiff

end RowLaw

open RowLaw in
/-- **`lem::success`, step S7, the rows**: given the bits outside the rows, the parity
constraints outside `τ` are the constraints at the vertices outside `τ ∪ W`, which the rows do
not touch, and one constraint for each row: the rows are independent, and the row of `x ∈ W`
meets its requirement with the probability `rowProb`. -/
theorem condExpect_rows (α β : ℝ) (pe : Sym2 (Fin n) → ℝ) {S W L' τ : Finset (Fin n)}
    {H : Graph n} (hanc : Anchor S W L' τ H) (A : Finset (Fin n)) (y : Bits n) :
    condExpect (rates α β pe) (layerPos Layer.aux (crossBlock W L'))
        ((ExtEv S A τ).indicator 1) y =
      (ExtEv S A (τ ∪ W)).indicator 1 y *
        ∏ x ∈ W, rowProb α #L'
          (Even (nbrCount (graphOf (Trials.erase (layerPos Layer.aux (crossBlock W L')) y)) S x) ↔
            x ∈ A) := by
  have hWL : Disjoint W L' := Finset.disjoint_of_subset_right hanc.subL hanc.disj
  have hLS : L' ⊆ S := hanc.subL.trans hanc.subτ
  rw [show (ExtEv S A τ).indicator (1 : Bits n → ℝ) = fun y' =>
      (ExtEv S A (τ ∪ W)).indicator 1 y' *
        ∏ x ∈ W, ({y' : Bits n | Even (nbrCount (graphOf y') S x) ↔ x ∈ A}).indicator 1 y' from
      funext (indicator_extEv S A W τ hanc.subW hanc.disj),
    condExpect_mul_of_detBy _ _ (detBy_extEv S A hanc.subL), condExpect_eq_expect_patch]
  congr 1
  -- each constraint at `x ∈ W` is a parity requirement on the row of `x`
  rw [show (fun y' : Bits n => ∏ x ∈ W, ({y'' : Bits n | Even (nbrCount (graphOf y'') S x) ↔
      x ∈ A}).indicator (1 : Bits n → ℝ) (patch (layerPos Layer.aux (crossBlock W L')) y y')) =
      fun y' => ∏ x ∈ W, ({y'' : Bits n | Even (count (rowAt x L') y'') ↔
        (Even (nbrCount (graphOf (Trials.erase (layerPos Layer.aux (crossBlock W L')) y)) S x)
          ↔ x ∈ A)}).indicator 1 y' from
      funext fun y' => Finset.prod_congr rfl fun x hx => indicator_row_patch hWL hLS hx y y']
  -- the rows are independent
  rw [expect_prod_of_disjoint _ W (fun x => (rowAt x L' : Set (Layer × Pair n)))
    (pairwiseDisjoint_rowAt hWL)]
  · refine Finset.prod_congr rfl fun x hx => ?_
    rw [← prob_eq_expect_indicator, prob_row_iff α β pe (Finset.disjoint_left.1 hWL hx)]
    unfold rowProb
    split_ifs <;> rfl
  · intro x _
    refine detBy_indicator fun y₁ y₂ h => ?_
    have hc : count (rowAt x L') y₁ = count (rowAt x L') y₂ := by
      unfold count
      congr 1
      exact Finset.filter_congr fun i hi => by rw [h i (Finset.mem_coe.2 hi)]
    show (Even (count (rowAt x L') y₁) ↔ _) = (Even (count (rowAt x L') y₂) ↔ _)
    rw [hc]

end Anchors

end GraphLinear
