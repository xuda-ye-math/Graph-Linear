import GraphLinear.Random.Atom
import GraphLinear.Random.BlockCount
import GraphLinear.Random.Condition
import GraphLinear.Refine.Cancel

/-!
# The degree classes of `G(n, p) - {x, y}` are small

Fix distinct vertices `x`, `y`. For a set `T` of `t` vertices other than `x`, `y`, expose every
pair except those joining `T` to the remaining vertices `S = V - {x, y} - T`. Given the exposed
pairs, the degrees in `G - {x, y}` of the vertices `u ∈ T` are independent: each is a fixed
number plus the number of neighbours of `u` in `S`, which has the binomial law with parameters
`|S|` and `p`. By the binomial atom bound every vertex of `T` reaches a prescribed degree with
probability at most `β = 2 / √(|S| p (1 - p))`, so all of them do with probability at most
`β ^ t`. A union over the degrees and over the `t`-sets bounds the probability that some degree
class of `G - {x, y}` has at least `t` vertices by `n * choose (n - 2) t * β ^ t`
(refinement prop::two_rounds, step 1, without the split into two halves).
-/

namespace GraphLinear.Refine

open Finset GraphLinear.Random

variable {n : ℕ} {p : ℝ}

/-! ### The pairs from a vertex to a set -/

/-- The block of the pairs joining `u` to the vertices of `S`. -/
def starBlock (u : Fin n) (S : Finset (Fin n)) : Graph n :=
  SimpleGraph.fromEdgeSet {e | ∃ w ∈ S, e = s(u, w)}

theorem starBlock_adj_of_mem {u w : Fin n} {S : Finset (Fin n)} (hu : u ∉ S) (hw : w ∈ S) :
    (starBlock u S).Adj u w := by
  rw [starBlock, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨w, hw, rfl⟩, fun h => hu (h ▸ hw)⟩

open Classical in
/-- The number of neighbours of `u` in `S`. -/
noncomputable def nbrCount (G : Graph n) (S : Finset (Fin n)) (u : Fin n) : ℕ :=
  #(S.filter (G.Adj u))

/-- The degree in `G - {x, y}` is the number of neighbours among the other vertices. -/
theorem degOff_eq_nbrCount (G : Graph n) (x y u : Fin n) :
    degOff G x y u = nbrCount G (others x y) u := rfl

open Classical in
/-- The edges of `G` between `u` and `S` are the pairs `s(u, w)` with `w ∈ S` adjacent to `u`. -/
theorem edgeSet_inf_starBlock (G : Graph n) {u : Fin n} {S : Finset (Fin n)} :
    (G ⊓ starBlock u S).edgeSet = ↑((S.filter (G.Adj u)).image fun w => s(u, w)) := by
  ext e
  simp only [SimpleGraph.edgeSet_inf, starBlock, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_inter_iff,
    Set.mem_sdiff, Set.mem_ofPred_eq, coe_image, coe_filter, Set.mem_image]
  constructor
  · rintro ⟨hG, ⟨w, hw, rfl⟩, -⟩
    exact ⟨w, ⟨hw, hG⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hG⟩, rfl⟩
    exact ⟨hG, ⟨w, hw, rfl⟩, fun hd => G.edgeSet_subset_compl_diagSet hG hd⟩

/-- The number of edges of `G` between `u` and `S` is the number of neighbours of `u` in
`S`. -/
theorem ncard_edgeSet_inf_starBlock (G : Graph n) {u : Fin n} {S : Finset (Fin n)} :
    (G ⊓ starBlock u S).edgeSet.ncard = nbrCount G S u := by
  classical
  rw [edgeSet_inf_starBlock, Set.ncard_coe_finset, card_image_of_injective, nbrCount]
  intro w w' h
  exact Sym2.congr_right.mp h

/-- The block of the pairs from `u ∉ S` to `S` has `|S|` pairs. -/
theorem ncard_edgeSet_starBlock {u : Fin n} {S : Finset (Fin n)} (hu : u ∉ S) :
    (starBlock u S).edgeSet.ncard = #S := by
  classical
  rw [← top_inf_eq (starBlock u S), ncard_edgeSet_inf_starBlock, nbrCount]
  congr 1
  ext w
  simp only [mem_filter, and_iff_left_iff_imp]
  exact fun hw => (SimpleGraph.top_adj u w).mpr fun h => hu (h ▸ hw)

/-- A function of the number of neighbours of `u` in `S` is determined by every block that
contains the pairs from `u` to `S`. -/
theorem determinedBy_nbrCount {β : Type*} {L : Graph n} {u : Fin n}
    {S : Finset (Fin n)} (hL : ∀ w ∈ S, u ≠ w → L.Adj u w) (f : ℕ → β) :
    DeterminedBy L (fun G => f (nbrCount G S u)) := by
  classical
  refine determinedBy_of_adj fun G H h => ?_
  simp only [nbrCount]
  congr 2
  refine filter_congr fun w hw => ?_
  by_cases huw : u = w
  · subst huw
    simp
  · exact h u w (hL w hw huw)

/-- The number of neighbours of `u ∉ S` in `S` has the binomial law with parameters `|S|`
and `p`. -/
theorem prob_nbrCount_eq {u : Fin n} {S : Finset (Fin n)} (hu : u ∉ S) (j : ℕ) :
    prob n p {G | nbrCount G S u = j} = (#S).choose j * p ^ j * (1 - p) ^ (#S - j) := by
  have hi : ({G | nbrCount G S u = j} : Set (Graph n)).indicator (1 : Graph n → ℝ) =
      fun G => (fun i => if i = j then (1 : ℝ) else 0)
        (G ⊓ starBlock u S).edgeSet.ncard := by
    ext G
    rw [ncard_edgeSet_inf_starBlock]
    by_cases hG : nbrCount G S u = j <;> simp [hG]
  rw [prob_def, hi]
  refine (expect_comp_ncard_inf (starBlock u S) (fun i => if i = j then (1 : ℝ) else 0)).trans ?_
  rw [ncard_edgeSet_starBlock hu]
  by_cases hj : j ≤ #S
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (fun h => absurd
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h)]
    simp
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hj), Nat.cast_zero, zero_mul, zero_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have : i ≠ j := by
      intro h
      rw [Finset.mem_range] at hi
      omega
    simp [this]

/-- The number of neighbours of `u ∉ S` in `S` takes every value with probability at most
`2 / √(|S| p (1 - p))`. -/
theorem prob_nbrCount_eq_le (hp0 : 0 < p) (hp1 : p < 1) {u : Fin n}
    {S : Finset (Fin n)} (hu : u ∉ S) (hS : 1 ≤ #S) (j : ℕ) :
    prob n p {G | nbrCount G S u = j} ≤ 2 / √(#S * p * (1 - p)) := by
  rw [prob_nbrCount_eq hu]
  exact Atom.binomial_atom_le _ _ hp0 hp1 hS

/-! ### All vertices of a set in one degree class -/

/-- The block of the pairs joining `T` to `S`. -/
def crossBlock (T S : Finset (Fin n)) : Graph n :=
  SimpleGraph.fromEdgeSet {e | ∃ u ∈ T, ∃ w ∈ S, e = s(u, w)}

theorem starBlock_le_crossBlock {u : Fin n} {T S : Finset (Fin n)} (hu : u ∈ T) :
    starBlock u S ≤ crossBlock T S :=
  SimpleGraph.fromEdgeSet_mono fun _ ⟨w, hw, he⟩ => ⟨u, hu, w, hw, he⟩

/-- For disjoint `T` and `S`, the blocks of the pairs from the vertices of `T` to `S` are
pairwise disjoint. -/
theorem pairwiseDisjoint_starBlock {T S : Finset (Fin n)} (hTS : Disjoint T S) :
    (T : Set (Fin n)).PairwiseDisjoint (fun u => starBlock u S) := by
  intro u hu u' hu' huu'
  rw [Function.onFun, ← SimpleGraph.disjoint_edgeSet, starBlock, starBlock,
    SimpleGraph.edgeSet_fromEdgeSet, SimpleGraph.edgeSet_fromEdgeSet]
  refine Set.disjoint_left.mpr fun e he he' => ?_
  obtain ⟨⟨w, hw, rfl⟩, -⟩ := he
  obtain ⟨⟨w', hw', he'⟩, -⟩ := he'
  rcases Sym2.eq_iff.mp he' with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact huu' h1
  · exact disjoint_left.mp hTS (mem_coe.mp hu) (h1 ▸ hw')

/-- For disjoint `T` and `S`, the pairs inside `T` lie outside the block from `T` to `S`. -/
theorem compl_crossBlock_adj {T S : Finset (Fin n)} (hTS : Disjoint T S) {u w : Fin n}
    (hu : u ∈ T) (hw : w ∈ T) (huw : u ≠ w) : (crossBlock T S)ᶜ.Adj u w := by
  rw [SimpleGraph.compl_adj, crossBlock, SimpleGraph.fromEdgeSet_adj]
  refine ⟨huw, fun ⟨⟨u', _, w', hw', he⟩, _⟩ => ?_⟩
  rcases Sym2.eq_iff.mp he with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact disjoint_left.mp hTS hw (h2 ▸ hw')
  · exact disjoint_left.mp hTS hu (h1 ▸ hw')

/-- All vertices of a set `T` of vertices other than `x`, `y` have a prescribed degree `k` in
`G - {x, y}` with probability at most `β ^ |T|`, where `β = 2 / √(|S| p (1 - p))` and `S` is the
set of the other vertices. -/
theorem prob_forall_degOff_eq_le (hp0 : 0 < p) (hp1 : p < 1) {x y : Fin n}
    {T : Finset (Fin n)} (hT : T ⊆ others x y) (hS : 1 ≤ #(others x y \ T)) (k : ℕ) :
    prob n p {G | ∀ u ∈ T, degOff G x y u = k} ≤
      (2 / √(#(others x y \ T) * p * (1 - p))) ^ #T := by
  classical
  set S := others x y \ T
  set K := crossBlock T S
  have hTS : Disjoint T S := disjoint_sdiff
  have huS : ∀ u ∈ T, u ∉ S := fun u hu huS => disjoint_left.mp hTS hu huS
  have hsplit : ∀ G : Graph n, ∀ u ∈ T,
      degOff G x y u = nbrCount G S u + nbrCount G T u := by
    intro G u _
    rw [degOff_eq_nbrCount, nbrCount, nbrCount, nbrCount,
      ← card_union_of_disjoint (disjoint_filter_filter hTS.symm), ← filter_union,
      sdiff_union_of_subset hT]
  have hr : ∀ u ∈ T, ∀ G : Graph n, nbrCount (G ⊓ Kᶜ) T u = nbrCount G T u := fun u hu G =>
    (determinedBy_nbrCount (fun w hw huw => compl_crossBlock_adj hTS hu hw huw) id).apply_inf G
  have hdet : ∀ (A : Graph n), ∀ u ∈ T, DeterminedBy (starBlock u S)
      (fun G => if nbrCount G S u + nbrCount A T u = k then (1 : ℝ) else 0) := fun A u hu =>
    determinedBy_nbrCount (fun w hw _ => starBlock_adj_of_mem (huS u hu) hw)
      (fun i => if i + nbrCount A T u = k then (1 : ℝ) else 0)
  have hpt : ∀ G : Graph n, (if ∀ u ∈ T, degOff G x y u = k then (1 : ℝ) else 0) =
      (fun A G => ∏ u ∈ T, if nbrCount G S u + nbrCount A T u = k then (1 : ℝ) else 0)
        (G ⊓ Kᶜ) G := by
    intro G
    beta_reduce
    split_ifs with hG
    · refine (prod_eq_one fun u hu => ?_).symm
      simp [hr u hu, ← hsplit G u hu, hG u hu]
    · push Not at hG
      obtain ⟨u, hu, hne⟩ := hG
      refine (prod_eq_zero hu ?_).symm
      simp [hr u hu, ← hsplit G u hu, hne]
  rw [prob_setOf_eq_expect, expect_congr hpt]
  refine expect_comp_le (φ := fun G => G ⊓ Kᶜ) hp0.le hp1.le (fun G H h => h)
    (fun A => determinedBy_prod T fun u hu => (hdet A u hu).mono (starBlock_le_crossBlock hu))
    (fun G => ?_)
  rw [expect_prod_of_disjoint T _ (pairwiseDisjoint_starBlock hTS) _ (hdet (G ⊓ Kᶜ)),
    ← prod_const]
  refine prod_le_prod₀ (fun u _ => expect_nonneg hp0.le hp1.le fun H => ?_) (fun u hu => ?_)
  · split_ifs <;> norm_num
  · rw [← prob_setOf_eq_expect]
    refine (prob_mono hp0.le hp1.le fun H hH => ?_).trans
      (prob_nbrCount_eq_le hp0 hp1 (huS u hu) hS (k - nbrCount (G ⊓ Kᶜ) T u))
    simp only [Set.mem_ofPred_eq] at hH ⊢
    omega

open Classical in
/-- Some degree class of `G - {x, y}` has at least `t` vertices with probability at most
`n * choose (n - 2) t * β ^ t`, where `β = 2 / √((n - 2 - t) p (1 - p))`. -/
theorem prob_exists_large_class_le (hp0 : 0 < p) (hp1 : p < 1) {x y : Fin n} (hxy : x ≠ y)
    {t : ℕ} (ht : 1 ≤ t) (htn : t + 3 ≤ n) :
    prob n p {G | ∃ k, t ≤ #((others x y).filter (degOff G x y · = k))} ≤
      n * ((n - 2).choose t * (2 / √((n - 2 - t : ℕ) * p * (1 - p))) ^ t) := by
  have hsub : {G : Graph n | ∃ k, t ≤ #((others x y).filter (degOff G x y · = k))} ⊆
      ⋃ k ∈ range n, ⋃ T ∈ powersetCard t (others x y),
        {G | ∀ u ∈ T, degOff G x y u = k} := by
    intro G ⟨k, hk⟩
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hk
    obtain ⟨u, hu⟩ : T.Nonempty := card_pos.mp (hTcard ▸ ht)
    have hku : degOff G x y u = k := (mem_filter.mp (hTsub hu)).2
    have hkn : k < n := by
      rw [← hku, degOff]
      refine lt_of_le_of_lt (card_filter_le _ _) ?_
      rw [card_others hxy]
      omega
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_range, mem_powersetCard]
    exact ⟨k, hkn, T, ⟨hTsub.trans (filter_subset _ _), hTcard⟩,
      fun v hv => (mem_filter.mp (hTsub hv)).2⟩
  refine (prob_mono hp0.le hp1.le hsub).trans ?_
  refine (prob_biUnion_le hp0.le hp1.le _ _).trans ?_
  calc ∑ k ∈ range n, prob n p (⋃ T ∈ powersetCard t (others x y),
        {G | ∀ u ∈ T, degOff G x y u = k})
      ≤ ∑ _k ∈ range n, ∑ _T ∈ powersetCard t (others x y),
          (2 / √((n - 2 - t : ℕ) * p * (1 - p))) ^ t := by
        refine sum_le_sum fun k _ => (prob_biUnion_le hp0.le hp1.le _ _).trans ?_
        refine sum_le_sum fun T hT => ?_
        obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.mp hT
        have hcard : #(others x y \ T) = n - 2 - t := by
          rw [card_sdiff_of_subset hTsub, card_others hxy, hTcard]
        have := prob_forall_degOff_eq_le hp0 hp1 hTsub (by omega) k (n := n)
        rwa [hcard, hTcard] at this
    _ = n * ((n - 2).choose t * (2 / √((n - 2 - t : ℕ) * p * (1 - p))) ^ t) := by
        rw [sum_const, sum_const, card_range, card_powersetCard, card_others hxy, nsmul_eq_mul,
          nsmul_eq_mul]

end GraphLinear.Refine
