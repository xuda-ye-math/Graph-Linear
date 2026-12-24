import GraphLinear.Canon.Rank
import Mathlib.Data.List.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Ranking lists of integers

The order of records lem::lists on lists: length first, then lexicographic (`shortlexKey`). The
list ranks of a collection are the dense ranks of its lists in this order: equal lists receive
equal ranks, the ranks fill `{0, …, d - 1}` with `d` the number of distinct lists, they depend
only on the list and on the set of lists of the collection, and the rank of a list is the number
of distinct shorter lists plus its rank among the lists of the same length. Alphabets are
`0`-based (`EntriesIn M`: all entries below `M`), as are all ranks.
-/

namespace GraphLinear

open Finset

namespace Rank

variable {β γ ι κ : Type*} [LinearOrder β] [Fintype ι] [Fintype κ] [DecidableEq γ]

/-- An injective change of the values does not change the number of distinct values. -/
theorem card_image_comp_injective (x : ι → γ) {f : γ → β} (hf : Function.Injective f) :
    #(univ.image fun j => f (x j)) = #(univ.image x) := by
  rw [← card_image_of_injective _ hf, image_image]
  rfl

/-- The rank among the values of an injective change of a family, counted on the old values. -/
theorem rankIn_image_comp_injective (x : ι → γ) {f : γ → β} (hf : Function.Injective f)
    (b : β) :
    rankIn (univ.image fun j => f (x j)) b = #((univ.image x).filter fun l => f l < b) := by
  show rankIn (univ.image (f ∘ x)) b = _
  rw [rankIn, ← image_image, filter_image, card_image_of_injective _ hf]

/-- Families with the same set of values keep the same set of values after a change. -/
theorem image_comp_eq_of_image_eq {x : ι → γ} {y : κ → γ} (f : γ → β)
    (h : univ.image x = univ.image y) :
    univ.image (fun j => f (x j)) = univ.image (fun j => f (y j)) := by
  show univ.image (f ∘ x) = univ.image (f ∘ y)
  rw [← image_image, h, image_image]

end Rank

namespace Lists

variable {β : Type*} [LinearOrder β]

/-- The order of records lem::lists: length first, then lexicographic. -/
def shortlexKey (l : List β) : ℕ ×ₗ List β := toLex (l.length, l)

theorem shortlexKey_lt_iff (l l' : List β) :
    shortlexKey l < shortlexKey l' ↔ l.length < l'.length ∨ l.length = l'.length ∧ l < l' :=
  Prod.Lex.toLex_lt_toLex

theorem shortlexKey_le_iff (l l' : List β) :
    shortlexKey l ≤ shortlexKey l' ↔ l.length < l'.length ∨ l.length = l'.length ∧ l ≤ l' :=
  Prod.Lex.toLex_le_toLex

omit [LinearOrder β] in
theorem shortlexKey_injective : Function.Injective (shortlexKey (β := β)) := by
  intro l l' h
  simpa [shortlexKey] using congrArg (fun p => (ofLex p).2) h

/-- On lists of one length the order of the keys is the lexicographic order. -/
theorem shortlexKey_lt_iff_of_length_eq {l l' : List β} (h : l.length = l'.length) :
    shortlexKey l < shortlexKey l' ↔ l < l' := by
  rw [shortlexKey_lt_iff, h]
  simp

/-- The rank of each list among the distinct lists of the collection, in the order
`shortlexKey`. -/
def listRank {a : ℕ} (L : Fin a → List ℕ) (i : Fin a) : ℕ :=
  Rank.denseRank (fun j => shortlexKey (L j)) i

/-- The entries lie in `{0, …, M - 1}` (the alphabet bound of the cost statement). -/
def EntriesIn (M : ℕ) {a : ℕ} (L : Fin a → List ℕ) : Prop := ∀ i, ∀ x ∈ L i, x < M

/-- The total length `P` of the collection. -/
def totalLength {a : ℕ} (L : Fin a → List ℕ) : ℕ := ∑ i, (L i).length

variable {a : ℕ}

theorem listRank_lt_iff (L : Fin a → List ℕ) (i j : Fin a) :
    listRank L i < listRank L j ↔
      (L i).length < (L j).length ∨ (L i).length = (L j).length ∧ L i < L j := by
  rw [listRank, listRank, Rank.denseRank_lt_iff, shortlexKey_lt_iff]

theorem listRank_eq_iff (L : Fin a → List ℕ) (i j : Fin a) :
    listRank L i = listRank L j ↔ L i = L j := by
  rw [listRank, listRank, Rank.denseRank_eq_iff, shortlexKey_injective.eq_iff]

/-- The ranks are `0, …, d - 1` with `d` the number of distinct lists. -/
theorem image_listRank (L : Fin a → List ℕ) : univ.image (listRank L) = range #(univ.image L) := by
  show univ.image (Rank.denseRank fun j => shortlexKey (L j)) = _
  rw [Rank.image_denseRank, Rank.card_image_comp_injective L shortlexKey_injective]

/-- Presentation independence: the rank of a list depends only on the list and on the set of
lists of the collection. -/
theorem listRank_eq_of_image_eq {a' : ℕ} (L : Fin a → List ℕ) (L' : Fin a' → List ℕ)
    (h : univ.image L = univ.image L') {i : Fin a} {j : Fin a'} (hij : L i = L' j) :
    listRank L i = listRank L' j :=
  Rank.denseRank_eq_of_image_eq _ _ (Rank.image_comp_eq_of_image_eq shortlexKey h)
    (by simp only [hij])

/-- The decomposition used by the proof: the number of distinct shorter lists plus the rank among
the lists of the same length. -/
theorem listRank_eq_shorter_add (L : Fin a → List ℕ) (i : Fin a) :
    listRank L i = #((univ.image L).filter (fun l => l.length < (L i).length)) +
      #((univ.image L).filter (fun l => l.length = (L i).length ∧ l < L i)) := by
  rw [listRank, Rank.denseRank, Rank.rankIn_image_comp_injective L shortlexKey_injective,
    ← card_union_of_disjoint, ← filter_or]
  · congr 1
    ext l
    simp only [mem_filter, shortlexKey_lt_iff]
  · exact disjoint_filter.2 fun l _ h1 h2 => absurd h2.1 h1.ne

/-- Per-position compression of the values by strictly monotone maps preserves the
lexicographic order of lists of the same length. -/
theorem mapIdx_lt_mapIdx_iff (f : ℕ → ℕ → ℕ) (hf : ∀ k, StrictMono (f k)) {l l' : List ℕ}
    (hl : l.length = l'.length) : l.mapIdx f < l'.mapIdx f ↔ l < l' := by
  induction l generalizing l' f with
  | nil =>
    cases l' with
    | nil => simp
    | cons b l' => simp at hl
  | cons x l ih =>
    cases l' with
    | nil => simp at hl
    | cons y l' =>
      simp only [List.mapIdx_cons, List.cons_lt_cons_iff, (hf 0).lt_iff_lt,
        (hf 0).injective.eq_iff]
      rw [ih (fun i => f (i + 1)) (fun k => hf (k + 1)) (by simpa using hl)]

end Lists

end GraphLinear
