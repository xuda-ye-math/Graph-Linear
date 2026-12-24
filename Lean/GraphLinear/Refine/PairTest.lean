import GraphLinear.Random.BlockSum
import GraphLinear.Refine.Records

/-!
# Equal neighbour counts of two vertices under the flips

refinement lem::start and lem::rectangles. Fix distinct vertices `x`, `y` and a set `U` that
avoids them. After flips `F` of a template `T`, the difference of the numbers of neighbours of
`x` and `y` in `U` is the template difference plus a signed count of the flips in the pair block
`{xu, yu : u ∈ U}`, which has `2|U|` pairs. Given the pairs outside the pair block, the
difference hits a target determined by them with probability at most
`min(exp(-min(2|U|θ, 1) / 8), 4 / √(2|U|θ))` for `0 < θ ≤ 1/2` (lem::atom).

This file also proves the disjointness of pair blocks and the facts about pairings and groupings
indexed by position that the block factorizations use.
-/

namespace GraphLinear.Refine

open Finset Real GraphLinear.Random
open scoped symmDiff

variable {n : ℕ}

/-- A function determined by `L` composed with the flips of a fixed template is determined by
`L`. -/
theorem determinedBy_symmDiff {β : Type*} {L : Graph n} {f : Graph n → β}
    (hf : DeterminedBy L f) (T : Graph n) : DeterminedBy L (fun F => f (T ∆ F)) := by
  intro F F' h
  refine hf _ _ (inf_eq_inf_iff.mpr fun u v hL => ?_)
  have := (inf_eq_inf_iff.mp h) u v hL
  rw [symmDiff_adj, symmDiff_adj]
  tauto

open Classical in
/-- The signs of the pair test of `x` and `y` against `U`: the effect of a flip of a pair on the
difference of the counts of `x` and `y`. -/
noncomputable def pairSign (T : Graph n) (x : Fin n) (U : Finset (Fin n)) (e : Sym2 (Fin n)) :
    ℤ :=
  if e ∈ (starBlock x U).edgeSet then flipSign T e else -flipSign T e

theorem pairSign_isSign (T : Graph n) (x : Fin n) (U : Finset (Fin n)) (e : Sym2 (Fin n)) :
    pairSign T x U e = 1 ∨ pairSign T x U e = -1 := by
  unfold pairSign flipSign
  split_ifs <;> simp

/-- After the flips `F`, the difference of the numbers of neighbours of `x` and `y` in `U` is the
template difference plus a signed count of the flips in the pair block. -/
theorem nbrCount_sub_symmDiff (T F : Graph n) {x y : Fin n} (hxy : x ≠ y) {U : Finset (Fin n)}
    (hx : x ∉ U) (hy : y ∉ U) :
    (nbrCount (T ∆ F) U x : ℤ) - nbrCount (T ∆ F) U y =
      (nbrCount T U x - nbrCount T U y) + blockSum (pairStarBlock x y U) (pairSign T x U) F := by
  have hd := disjoint_starBlock hxy hx
  have h1 : blockSum (starBlock x U) (pairSign T x U) F = blockSum (starBlock x U) (flipSign T) F :=
    blockSum_congr (fun e he => by simp [pairSign, he]) F
  have h2 : blockSum (starBlock y U) (pairSign T x U) F =
      blockSum (starBlock y U) (fun e => -flipSign T e) F := by
    refine blockSum_congr (fun e he => ?_) F
    have : e ∉ (starBlock x U).edgeSet := fun h =>
      Set.disjoint_left.1 (SimpleGraph.disjoint_edgeSet.2 hd) h he
    simp [pairSign, this]
  rw [nbrCount_symmDiff T F hx, nbrCount_symmDiff T F hy, pairStarBlock, blockSum_sup hd, h1, h2,
    blockSum_neg]
  ring

/-- The difference test of the counts of `x` and `y` in `U` after the flips is determined by
every block that contains the pair block and determines the target. -/
theorem determinedBy_pairTest (T : Graph n) {x y : Fin n} {U : Finset (Fin n)} (hx : x ∉ U)
    (hy : y ∉ U) {L : Graph n} (hL : pairStarBlock x y U ≤ L) {c : Graph n → ℤ}
    (hc : DeterminedBy L c) :
    DeterminedBy L (fun F =>
      if (nbrCount (T ∆ F) U x : ℤ) - nbrCount (T ∆ F) U y = c F then (1 : ℝ) else 0) := by
  have hX : DeterminedBy L (fun F => id (nbrCount (T ∆ F) U x)) :=
    determinedBy_symmDiff (determinedBy_nbrCount (fun w hw _ =>
      (le_sup_left.trans hL) (starBlock_adj_of_mem hx hw)) id) T
  have hY : DeterminedBy L (fun F => id (nbrCount (T ∆ F) U y)) :=
    determinedBy_symmDiff (determinedBy_nbrCount (fun w hw _ =>
      (le_sup_right.trans hL) (starBlock_adj_of_mem hy hw)) id) T
  intro F F' h
  have e₁ := hX F F' h
  have e₂ := hY F F' h
  simp only [id] at e₁ e₂
  simp only [e₁, e₂, hc F F' h]

/-- lem::atom for the pair test of `x` and `y` against `U` under the flips of a template,
conditionally on the pairs outside the pair block: for every target `c` determined by these
pairs, the difference of the counts hits the target with probability at most
`min(exp(-min(2|U|θ, 1) / 8), 4 / √(2|U|θ))`. -/
theorem expectOn_pairTest_le (T : Graph n) {x y : Fin n} (hxy : x ≠ y) {U : Finset (Fin n)}
    (hx : x ∉ U) (hy : y ∉ U) (hU : U.Nonempty) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2)
    (c : Graph n → ℤ) (hc : DeterminedBy (pairStarBlock x y U)ᶜ c) (G : Graph n) :
    expectOn θ (pairStarBlock x y U)
        (fun F => if (nbrCount (T ∆ F) U x : ℤ) - nbrCount (T ∆ F) U y = c F then 1 else 0) G ≤
      min (exp (-(1 / 8) * min (2 * #U * θ) 1)) (4 / √(2 * #U * θ)) := by
  have hK := ncard_edgeSet_pairBlock hxy hx hy
  have hfun : (fun F => if (nbrCount (T ∆ F) U x : ℤ) - nbrCount (T ∆ F) U y = c F
      then (1 : ℝ) else 0) = Set.indicator {F | blockSum (pairStarBlock x y U) (pairSign T x U) F =
        c F - (nbrCount T U x - nbrCount T U y)} 1 := by
    funext F
    rw [nbrCount_sub_symmDiff T F hxy hx hy]
    by_cases h : blockSum (pairStarBlock x y U) (pairSign T x U) F =
      c F - (nbrCount T U x - nbrCount T U y)
    · rw [Set.indicator_of_mem h, Pi.one_apply]
      have h' : ((nbrCount T U x : ℤ) - nbrCount T U y) +
          blockSum (pairStarBlock x y U) (pairSign T x U) F = c F := by omega
      simp [h']
    · rw [Set.indicator_of_notMem h]
      have h' : ¬ (((nbrCount T U x : ℤ) - nbrCount T U y) +
          blockSum (pairStarBlock x y U) (pairSign T x U) F = c F) := by omega
      simp [h']
  have hc' : DeterminedBy (pairStarBlock x y U)ᶜ
      (fun F => c F - (nbrCount T U x - nbrCount T U y)) := fun F F' h => by
    simp only [hc F F' h]
  have hK1 : 1 ≤ (pairStarBlock x y U).edgeSet.ncard := by
    rw [hK]
    have := hU.card_pos
    omega
  rw [hfun]
  have := expectOn_blockSum_eq_le Signed.signedSteps h0 h1 (pairStarBlock x y U) hK1
    (pairSign T x U) (fun e _ => pairSign_isSign T x U e) _ hc' G
  rw [hK] at this
  push_cast at this
  exact this

/-- The same for every parameter in `(0, 1)`, with the first bound only. -/
theorem expectOn_pairTest_le_exp (T : Graph n) {x y : Fin n} (hxy : x ≠ y)
    {U : Finset (Fin n)} (hx : x ∉ U) (hy : y ∉ U) (hU : U.Nonempty) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (c : Graph n → ℤ) (hc : DeterminedBy (pairStarBlock x y U)ᶜ c) (G : Graph n) :
    expectOn θ (pairStarBlock x y U)
        (fun F => if (nbrCount (T ∆ F) U x : ℤ) - nbrCount (T ∆ F) U y = c F then 1 else 0) G ≤
      exp (-(1 / 8) * min (2 * #U * θ * (1 - θ)) 1) := by
  have hK := ncard_edgeSet_pairBlock hxy hx hy
  have hfun : (fun F => if (nbrCount (T ∆ F) U x : ℤ) - nbrCount (T ∆ F) U y = c F
      then (1 : ℝ) else 0) = Set.indicator {F | blockSum (pairStarBlock x y U) (pairSign T x U) F =
        c F - (nbrCount T U x - nbrCount T U y)} 1 := by
    funext F
    rw [nbrCount_sub_symmDiff T F hxy hx hy]
    by_cases h : blockSum (pairStarBlock x y U) (pairSign T x U) F =
      c F - (nbrCount T U x - nbrCount T U y)
    · rw [Set.indicator_of_mem h, Pi.one_apply]
      have h' : ((nbrCount T U x : ℤ) - nbrCount T U y) +
          blockSum (pairStarBlock x y U) (pairSign T x U) F = c F := by omega
      simp [h']
    · rw [Set.indicator_of_notMem h]
      have h' : ¬ (((nbrCount T U x : ℤ) - nbrCount T U y) +
          blockSum (pairStarBlock x y U) (pairSign T x U) F = c F) := by omega
      simp [h']
  have hc' : DeterminedBy (pairStarBlock x y U)ᶜ
      (fun F => c F - (nbrCount T U x - nbrCount T U y)) := fun F F' h => by
    simp only [hc F F' h]
  have hK1 : 1 ≤ (pairStarBlock x y U).edgeSet.ncard := by
    rw [hK]
    have := hU.card_pos
    omega
  rw [hfun]
  have := expectOn_blockSum_eq_le_exp Signed.signedSteps h0 h1 (pairStarBlock x y U) hK1
    (pairSign T x U) (fun e _ => pairSign_isSign T x U e) _ hc' G
  rw [hK] at this
  push_cast at this
  exact this

/-! ### Disjoint pair blocks -/

/-- Star blocks of `a` and `U` and of `b` and `V` are disjoint when `a ∉ V` and, if `a = b`,
`U` and `V` are disjoint. -/
theorem disjoint_starBlock_of {a b : Fin n} {U V : Finset (Fin n)} (hab : a = b → Disjoint U V)
    (ha : a ∉ V) : Disjoint (starBlock a U) (starBlock b V) := by
  rw [← SimpleGraph.disjoint_edgeSet, starBlock, starBlock, SimpleGraph.edgeSet_fromEdgeSet,
    SimpleGraph.edgeSet_fromEdgeSet]
  refine Set.disjoint_left.mpr fun e he he' => ?_
  obtain ⟨⟨w, hw, rfl⟩, -⟩ := he
  obtain ⟨⟨w', hw', h⟩, -⟩ := he'
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact Finset.disjoint_left.1 (hab h1) hw (h2 ▸ hw')
  · exact ha (h1 ▸ hw')

/-- Pair blocks of `(x, y)` and `U` and of `(x', y')` and `V` are disjoint when `x, y ∉ V` and,
if the pairs share a vertex, `U` and `V` are disjoint. -/
theorem disjoint_pairStarBlock {x y x' y' : Fin n} {U V : Finset (Fin n)}
    (hUV : (x = x' ∨ x = y' ∨ y = x' ∨ y = y') → Disjoint U V) (hx : x ∉ V) (hy : y ∉ V) :
    Disjoint (pairStarBlock x y U) (pairStarBlock x' y' V) := by
  rw [pairStarBlock, pairStarBlock, disjoint_sup_left, disjoint_sup_right, disjoint_sup_right]
  exact ⟨⟨disjoint_starBlock_of (fun h => hUV (Or.inl h)) hx,
      disjoint_starBlock_of (fun h => hUV (Or.inr (Or.inl h))) hx⟩,
    ⟨disjoint_starBlock_of (fun h => hUV (Or.inr (Or.inr (Or.inl h)))) hy,
      disjoint_starBlock_of (fun h => hUV (Or.inr (Or.inr (Or.inr h)))) hy⟩⟩

/-! ### Pairings and groupings by position -/

/-- The two vertices of a pair of a pairing are distinct. -/
theorem IsPairing.ne {prs : List (Fin n × Fin n)} (h : IsPairing prs) (i : Fin prs.length) :
    prs[i].1 ≠ prs[i].2 := by
  have := (List.nodup_flatMap.1 h).1 _ (List.getElem_mem i.2)
  simpa using this

/-- Pairs at different positions of a pairing have no common vertex. -/
theorem IsPairing.disjoint_of_ne {prs : List (Fin n × Fin n)} (h : IsPairing prs)
    {i j : Fin prs.length} (hij : i ≠ j) :
    List.Disjoint [prs[i].1, prs[i].2] [prs[j].1, prs[j].2] := by
  have hp := (List.nodup_flatMap.1 h).2
  rw [List.pairwise_iff_get] at hp
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · simpa using hp i j hlt
  · exact (by simpa using hp j i hlt : List.Disjoint [prs[j].1, prs[j].2] _).symm

/-- Pairs at different positions of a pairing share no vertex. -/
theorem IsPairing.no_common {prs : List (Fin n × Fin n)} (h : IsPairing prs)
    {i j : Fin prs.length} (hij : i ≠ j) :
    ¬ (prs[i].1 = prs[j].1 ∨ prs[i].1 = prs[j].2 ∨ prs[i].2 = prs[j].1 ∨
      prs[i].2 = prs[j].2) := by
  have hd := h.disjoint_of_ne hij
  rintro (h' | h' | h' | h')
  · exact hd (show prs[i].1 ∈ [prs[i].1, prs[i].2] by simp) (by simpa using Or.inl h')
  · exact hd (show prs[i].1 ∈ [prs[i].1, prs[i].2] by simp) (by simpa using Or.inr h')
  · exact hd (show prs[i].2 ∈ [prs[i].1, prs[i].2] by simp) (by simpa using Or.inl h')
  · exact hd (show prs[i].2 ∈ [prs[i].1, prs[i].2] by simp) (by simpa using Or.inr h')

/-- Groups at different positions of a grouping are disjoint. -/
theorem IsGrouping.disjoint_of_ne {gs : List (Finset (Fin n))} (h : IsGrouping gs)
    {i j : Fin gs.length} (hij : i ≠ j) : Disjoint gs[i] gs[j] := by
  have hp := h
  rw [IsGrouping, List.pairwise_iff_get] at hp
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · simpa using hp i j hlt
  · exact (by simpa using hp j i hlt : Disjoint gs[j] gs[i]).symm

theorem fst_mem_endpoints {prs : List (Fin n × Fin n)} (i : Fin prs.length) :
    prs[i].1 ∈ endpoints prs := by
  rw [endpoints, List.mem_toFinset, List.mem_flatMap]
  exact ⟨prs[i], List.getElem_mem i.2, by simp⟩

theorem snd_mem_endpoints {prs : List (Fin n × Fin n)} (i : Fin prs.length) :
    prs[i].2 ∈ endpoints prs := by
  rw [endpoints, List.mem_toFinset, List.mem_flatMap]
  exact ⟨prs[i], List.getElem_mem i.2, by simp⟩

theorem getElem_subset_groupUnion {gs : List (Finset (Fin n))} (j : Fin gs.length) :
    gs[j] ⊆ groupUnion gs :=
  fun _ hv => mem_groupUnion.2 ⟨gs[j], List.getElem_mem j.2, hv⟩

/-- A property of all elements of a list is a property of the elements at all positions. -/
theorem forall_mem_iff_fin {α : Type*} {l : List α} {P : α → Prop} :
    (∀ a ∈ l, P a) ↔ ∀ i : Fin l.length, P l[i] := by
  rw [List.forall_mem_iff_getElem]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

end GraphLinear.Refine
