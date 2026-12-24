import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image

/-!
# Dense ranks

The rank of a value `b` in a finite set `s` of a linear order is the number of elements of `s`
below `b`. On `s` it is the order isomorphism onto `{0, …, #s - 1}`. The dense rank of the value
at `i` of a finite family `x` is its rank among the values of the family: equal values receive
equal ranks, smaller values smaller ranks, and the ranks fill an initial segment of the naturals.
All the ranks of the comparison are dense ranks in a prescribed order.
-/

namespace GraphLinear.Rank

open Finset

variable {β ι κ : Type*} [LinearOrder β]

/-- The rank of `b` in the finite set `s`: the number of elements of `s` below `b`. -/
def rankIn (s : Finset β) (b : β) : ℕ := #(s.filter (· < b))

/-- The rank is monotone. -/
theorem rankIn_mono (s : Finset β) : Monotone (rankIn s) := by
  intro a b hab
  exact card_le_card fun z hz => by
    rw [mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans_le hab⟩

/-- An element of `s` has a smaller rank than every larger value. -/
theorem rankIn_lt_rankIn_of_lt {s : Finset β} {a b : β} (ha : a ∈ s) (hab : a < b) :
    rankIn s a < rankIn s b := by
  refine card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
  · rw [mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hab⟩
  · have := h (mem_filter.mpr ⟨ha, hab⟩)
    rw [mem_filter] at this
    exact lt_irrefl a this.2

/-- On `s` the rank is strictly monotone. -/
theorem rankIn_lt_rankIn_iff {s : Finset β} {a b : β} (ha : a ∈ s) :
    rankIn s a < rankIn s b ↔ a < b := by
  refine ⟨fun h => ?_, rankIn_lt_rankIn_of_lt ha⟩
  by_contra hab
  exact absurd (rankIn_mono s (not_lt.mp hab)) (not_le.mpr h)

/-- On `s` the rank is injective. -/
theorem rankIn_inj {s : Finset β} {a b : β} (ha : a ∈ s) (hb : b ∈ s) :
    rankIn s a = rankIn s b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (rankIn_lt_rankIn_of_lt ha hab).ne
  · exact hab
  · exact absurd h (rankIn_lt_rankIn_of_lt hb hab).ne'

/-- The rank of an element of `s` is smaller than the size of `s`. -/
theorem rankIn_lt_card {s : Finset β} {a : β} (ha : a ∈ s) : rankIn s a < #s := by
  refine card_lt_card ⟨filter_subset _ s, fun h => ?_⟩
  have := h ha
  rw [mem_filter] at this
  exact lt_irrefl a this.2

/-- The dense rank of the value at `i` among the values of a finite family. -/
def denseRank [Fintype ι] (x : ι → β) (i : ι) : ℕ := rankIn (univ.image x) (x i)

section DenseRank

variable [Fintype ι] [Fintype κ]

theorem mem_image_univ (x : ι → β) (i : ι) : x i ∈ univ.image x :=
  mem_image_of_mem x (mem_univ i)

/-- Dense ranks compare as the values. -/
theorem denseRank_lt_iff (x : ι → β) (i j : ι) :
    denseRank x i < denseRank x j ↔ x i < x j :=
  rankIn_lt_rankIn_iff (mem_image_univ x i)

/-- Equal dense ranks are equal values. -/
theorem denseRank_eq_iff (x : ι → β) (i j : ι) :
    denseRank x i = denseRank x j ↔ x i = x j :=
  rankIn_inj (mem_image_univ x i) (mem_image_univ x j)

/-- Dense ranks are smaller than the number of distinct values. -/
theorem denseRank_lt_card_image (x : ι → β) (i : ι) : denseRank x i < #(univ.image x) :=
  rankIn_lt_card (mem_image_univ x i)

/-- Dense ranks are smaller than the size of the index set. -/
theorem denseRank_lt_card (x : ι → β) (i : ι) : denseRank x i < Fintype.card ι :=
  (denseRank_lt_card_image x i).trans_le (card_image_le.trans_eq card_univ)

/-- The dense rank depends only on the value and on the set of values that occur. -/
theorem denseRank_eq_of_image_eq (x : ι → β) (y : κ → β) (h : univ.image x = univ.image y)
    {i : ι} {j : κ} (hij : x i = y j) : denseRank x i = denseRank y j := by
  simp only [denseRank, h, hij]

/-- Reindexing the family does not change the ranks. -/
theorem denseRank_comp_equiv (x : ι → β) (e : κ ≃ ι) (k : κ) :
    denseRank (fun k => x (e k)) k = denseRank x (e k) := by
  refine denseRank_eq_of_image_eq _ _ ?_ rfl
  ext b
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ => ⟨e k, hk⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩

/-- The dense rank of an injective family counts the indices with a smaller value. -/
theorem denseRank_of_injective {x : ι → β} (hx : Function.Injective x) (i : ι) :
    denseRank x i = #(univ.filter fun j => x j < x i) := by
  rw [denseRank, rankIn, filter_image, card_image_of_injective _ hx]

/-- The dense rank is unchanged by a strictly monotone change of the values. -/
theorem denseRank_comp_strictMono {γ : Type*} [LinearOrder γ] (x : ι → β) {f : β → γ}
    (hf : StrictMono f) (i : ι) : denseRank (fun j => f (x j)) i = denseRank x i := by
  have h : univ.image (fun j => f (x j)) = (univ.image x).image f := by
    rw [image_image]
    rfl
  rw [denseRank, denseRank, rankIn, rankIn, h, filter_image,
    card_image_of_injective _ hf.injective]
  congr 1
  ext b
  simp only [mem_filter, hf.lt_iff_lt]

end DenseRank

end GraphLinear.Rank
