import GraphLinear.Canon.Basic
import GraphLinear.Refine.Rank
import Mathlib.Data.Finset.Card

/-!
# Dense ranks: images, presentation independence and invariance

The ranks in a finite set `s` fill `{0, …, #s - 1}`, and the dense ranks of a family fill an
initial segment of the naturals. The dense rank depends only on the value and on the multiset of
values (records lem::lists: temporary indices have no effect), and the dense rank of an
invariant colouring is an invariant colouring. Two keys that induce the same order on a set give
the same ranks there; with it, ranks computed in one order can be read as ranks in another.
-/

namespace GraphLinear.Rank

open Finset

variable {β γ ι κ : Type*} [LinearOrder β] [LinearOrder γ]

/-- The ranks in `s` are `0, …, #s - 1`. -/
theorem image_rankIn (s : Finset β) : s.image (rankIn s) = range #s := by
  refine eq_of_subset_of_card_le (fun r hr => ?_) ?_
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hr
    exact mem_range.2 (rankIn_lt_card ha)
  · rw [card_range, card_image_of_injOn fun a ha b hb h => (rankIn_inj ha hb).1 h]

/-- The ranks fill an initial segment of the naturals. -/
theorem image_denseRank [Fintype ι] (x : ι → β) :
    univ.image (denseRank x) = range #(univ.image x) := by
  rw [← image_rankIn, image_image]
  rfl

/-- The dense rank depends only on the value and on the multiset of values. -/
theorem denseRank_eq_of_multiset_eq [Fintype ι] [Fintype κ] (x : ι → β) (y : κ → β)
    (h : (univ.val.map x : Multiset β) = univ.val.map y) {i : ι} {j : κ} (hij : x i = y j) :
    denseRank x i = denseRank y j := by
  refine denseRank_eq_of_image_eq x y ?_ hij
  ext b
  simp only [mem_image, mem_univ, true_and]
  have := congrArg (b ∈ ·) h
  simpa using this

/-- The dense rank of an invariant colouring is an invariant colouring. -/
theorem isInvariantColouring_denseRank {N : ℕ} {α : Type*} [MulAction (Equiv.Perm (Fin N)) α]
    {χ : α → Fin N → β} (h : IsInvariantColouring χ) :
    IsInvariantColouring (fun x v => denseRank (χ x) v) := by
  intro σ x v
  have hχ : χ (σ • x) = fun w => χ x (σ⁻¹ w) := funext fun w => by
    simpa using h σ x (σ⁻¹ w)
  simp only [hχ]
  rw [denseRank_comp_equiv (χ x) (σ⁻¹ : Equiv.Perm (Fin N)) (σ v)]
  simp

/-- Two keys that induce the same strict order on `S` give the same ranks on `S`. -/
theorem rankIn_image_eq_of_lt_iff [DecidableEq ι] {S : Finset ι} {f : ι → β} {g : ι → γ}
    (h : ∀ v ∈ S, ∀ w ∈ S, f v < f w ↔ g v < g w) {v : ι} (hv : v ∈ S) :
    rankIn (S.image f) (f v) = rankIn (S.image g) (g v) := by
  have heq : ∀ a ∈ S, ∀ b ∈ S, f a = f b ↔ g a = g b := fun a ha b hb => by
    rw [← not_iff_not]
    change f a ≠ f b ↔ g a ≠ g b
    rw [ne_iff_lt_or_gt, ne_iff_lt_or_gt, h a ha b hb, h b hb a ha]
  let T := S.filter fun w => f w < f v
  have hf : (S.image f).filter (· < f v) = T.image f := by
    ext b
    simp only [mem_filter, mem_image, T]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hb⟩
      exact ⟨w, ⟨hw, hb⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hb⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, hb⟩
  have hg : (S.image g).filter (· < g v) = T.image g := by
    ext b
    simp only [mem_filter, mem_image, T]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hb⟩
      exact ⟨w, ⟨hw, (h w hw v hv).2 hb⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hb⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, (h w hw v hv).1 hb⟩
  have hTS : ∀ w ∈ T, w ∈ S := fun w hw => (mem_filter.1 hw).1
  have hfg : T.image f = (T.image fun w => (f w, g w)).image Prod.fst := by
    rw [image_image]
    rfl
  have hgf : T.image g = (T.image fun w => (f w, g w)).image Prod.snd := by
    rw [image_image]
    rfl
  have hP : ∀ p ∈ T.image (fun w => (f w, g w)), ∃ w ∈ S, p = (f w, g w) := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hp
    exact ⟨w, hTS w hw, rfl⟩
  have h1 : #((T.image fun w => (f w, g w)).image Prod.fst) = #(T.image fun w => (f w, g w)) := by
    refine card_image_of_injOn fun p hp q hq hpq => ?_
    obtain ⟨a, ha, rfl⟩ := hP p hp
    obtain ⟨b, hb, rfl⟩ := hP q hq
    simp only at hpq
    rw [hpq, (heq a ha b hb).1 hpq]
  have h2 : #((T.image fun w => (f w, g w)).image Prod.snd) = #(T.image fun w => (f w, g w)) := by
    refine card_image_of_injOn fun p hp q hq hpq => ?_
    obtain ⟨a, ha, rfl⟩ := hP p hp
    obtain ⟨b, hb, rfl⟩ := hP q hq
    simp only at hpq
    rw [hpq, (heq a ha b hb).2 hpq]
  rw [rankIn, rankIn, hf, hg, hfg, hgf, h1, h2]

end GraphLinear.Rank
