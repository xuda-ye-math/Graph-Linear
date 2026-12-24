import GraphLinear.Refine.RefineBy

/-!
# Refinement by a set as two rankings

The machine computes a round of refinement by `A` in two stages (records lem::lists, then the
pair ranking of the paper's comparison section): it ranks the sorted lists of neighbour colours
in `A` in the order of length first and then lexicographically, and then ranks the pairs
(old colour, list rank) lexicographically. The result is `refineBy`: the map
`(a, key) ↦ (a, rank of key)` is strictly monotone on the signatures that occur, and dense ranks
are unchanged by strictly monotone maps on the values that occur.
-/

namespace GraphLinear

open Finset

namespace Rank

variable {β ι : Type*} [LinearOrder β] [Fintype ι]

/-- The dense rank is unchanged by a change of the values that is strictly monotone on the
values that occur. -/
theorem denseRank_comp_strictMonoOn {γ : Type*} [LinearOrder γ] (x : ι → β) {f : β → γ}
    (hf : StrictMonoOn f (Set.range x)) (i : ι) :
    denseRank (fun j => f (x j)) i = denseRank x i := by
  have h : univ.image (fun j => f (x j)) = (univ.image x).image f := by
    rw [image_image]
    rfl
  have hrange : ((univ.image x : Finset β) : Set β) = Set.range x := by
    rw [coe_image, coe_univ, Set.image_univ]
  have hinj : Set.InjOn f ((univ.image x).filter (fun b => f b < f (x i)) : Finset β) := by
    intro a ha b hb hab
    rw [coe_filter] at ha hb
    exact hf.injOn (hrange ▸ ha.1) (hrange ▸ hb.1) hab
  rw [denseRank, denseRank, rankIn, rankIn, h, filter_image, card_image_of_injOn hinj]
  congr 1
  ext b
  simp only [mem_filter]
  refine and_congr_right fun hb => ?_
  have hb' : b ∈ Set.range x := hrange ▸ mem_coe.2 hb
  exact hf.lt_iff_lt hb' (Set.mem_range_self i)

end Rank

namespace Refine

variable {n : ℕ}

/-- The two-stage ranking of the machine: rank the sorted neighbour-colour lists in `A` by length
and then lexicographically (records lem::lists), then rank the pairs (old colour, list rank)
lexicographically. The inner dense rank is the list rank of records lem::lists. -/
theorem refineBy_eq_denseRank_listRank (G : Graph n) (c : Fin n → ℕ) (A : Finset (Fin n)) :
    refineBy G c A = Rank.denseRank (fun v => toLex (c v,
      Rank.denseRank (fun u => toLex (((nbrColoursIn G c A u).sort (· ≤ ·)).length,
        (nbrColoursIn G c A u).sort (· ≤ ·))) v)) := by
  set key : Fin n → ℕ ×ₗ List ℕ := fun u => toLex (((nbrColoursIn G c A u).sort (· ≤ ·)).length,
    (nbrColoursIn G c A u).sort (· ≤ ·)) with hkey
  set S := univ.image key
  let φ : ℕ ×ₗ (ℕ ×ₗ List ℕ) → ℕ ×ₗ ℕ := fun p => toLex ((ofLex p).1, Rank.rankIn S (ofLex p).2)
  have hsig : ∀ v, signatureIn G c A v = toLex (c v, key v) := by
    intro v
    rw [signatureIn, hkey]
    beta_reduce
    rw [Multiset.length_sort]
  have hmono : StrictMonoOn φ (Set.range (signatureIn G c A)) := by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ hvw
    rw [hsig, hsig, Prod.Lex.toLex_lt_toLex] at hvw
    rw [hsig, hsig]
    show toLex (c v, Rank.rankIn S (key v)) < toLex (c w, Rank.rankIn S (key w))
    rw [Prod.Lex.toLex_lt_toLex]
    rcases hvw with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Rank.rankIn_lt_rankIn_of_lt (mem_image_of_mem key (mem_univ v)) h2⟩
  have hS : ∀ v, Rank.denseRank key v = Rank.rankIn S (key v) := by
    intro v
    unfold Rank.denseRank
    congr!
  have hφ : (fun v => toLex (c v, Rank.denseRank key v)) = fun v => φ (signatureIn G c A v) := by
    funext v
    rw [hsig, hS]
    rfl
  funext v
  rw [hφ, Rank.denseRank_comp_strictMonoOn _ hmono]
  rfl

end Refine

end GraphLinear
