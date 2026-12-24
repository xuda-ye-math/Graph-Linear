import GraphLinear.Anchors.Layers
import GraphLinear.Trials.Counts
import GraphLinear.Trials.Stages
import GraphLinear.Trials.ParityCount

/-!
# The parity at a vertex and the auxiliary bits of its row

The row of a vertex `v` towards a set `U ∌ v` is the set of the auxiliary positions on the pairs
from `v` to `U` (`rowAt`). On a pair the auxiliary bit is added modulo two to the other three
bits, so clearing the auxiliary bits of the row of `v` changes the parity of the number of
neighbours of `v` in any `T ⊇ U` by the parity of the number of ones of the row
(`even_nbrCount_iff`): given everything else, the parity requirement at `v` is a parity
requirement on its row (`anchors lem::tree`, part 2; `lem::success`; `prop::transfer`). The row
has `|U|` positions (`card_rowAt`), and with auxiliary bits of rate `α` it has an even number of
ones with probability `(1 + (1 - 2 α)^|U|) / 2` (`prob_even_row`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- The row of `v` towards `U`: the auxiliary positions on the pairs from `v` to `U`. -/
noncomputable def rowAt (v : Fin n) (U : Finset (Fin n)) : Finset (Layer × Pair n) :=
  layerPos Layer.aux (crossBlock {v} U)

theorem mem_rowAt {v : Fin n} {U : Finset (Fin n)} {z : Layer × Pair n} :
    z ∈ rowAt v U ↔ z.1 = Layer.aux ∧ ∃ u ∈ U, u ≠ v ∧ z.2.1 = s(v, u) := by
  rw [rowAt, mem_layerPos]
  refine and_congr_right fun _ => ?_
  generalize z.2.1 = e
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, crossBlock_adj_iff, Finset.mem_singleton, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨rfl, hb⟩ | ⟨rfl, ha⟩, hab⟩
      · exact ⟨b, hb, Ne.symm hab, rfl⟩
      · exact ⟨a, ha, hab, Sym2.eq_swap⟩
    · rintro ⟨u, hu, huv, he⟩
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl ⟨rfl, hu⟩, Ne.symm huv⟩
      · exact ⟨Or.inr ⟨rfl, hu⟩, huv⟩

/-- The pair `{v, u}` with `u ≠ v`. -/
def pairOf {v u : Fin n} (h : u ≠ v) : Pair n := ⟨s(v, u), by simpa using h.symm⟩

/-- Counting by the agreement of two predicates. -/
theorem card_filter_add_card_filter {α : Type*} (s : Finset α) (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] :
    #(s.filter p) + #(s.filter q) =
      #(s.filter fun x => ¬ (p x ↔ q x)) + 2 * #(s.filter fun x => p x ∧ q x) := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]

/-- **The parity at `v` and its row**: if the positions `Z` at `v` are exactly the auxiliary
positions of the row of `v` towards `U` (`v ∉ U ⊆ T`), then the number of neighbours of `v` in
`T` is even iff its parity after clearing `Z` agrees with the parity of the number of ones of
the row. -/
theorem even_nbrCount_iff {v : Fin n} {U T : Finset (Fin n)} (hv : v ∉ U) (hUT : U ⊆ T)
    {Z : Finset (Layer × Pair n)} (hZ : ∀ z ∈ Z, v ∈ z.2.1 → z ∈ rowAt v U)
    (hrow : rowAt v U ⊆ Z) (y : Bits n) :
    Even (nbrCount (graphOf y) T v) ↔
      (Even (nbrCount (graphOf (Trials.erase Z y)) T v) ↔ Even (count (rowAt v U) y)) := by
  have hne : ∀ u ∈ U, u ≠ v := fun u hu h => hv (h ▸ hu)
  -- off the row the two outcomes agree at the pairs of `v`
  have hoff : ∀ u (l : Layer) (e : Pair n), e.1 = s(v, u) → (l, e) ∉ rowAt v U →
      Trials.erase Z y (l, e) = y (l, e) := by
    intro u l e he hz
    have hZ' : (l, e) ∉ Z := fun h => hz (hZ _ h (by rw [he]; exact Sym2.mem_mk_left v u))
    simp [Trials.erase, hZ']
  -- outside `U` the adjacency of `v` does not change
  have hout : ∀ u ∉ U, ((graphOf y).Adj v u ↔ (graphOf (Trials.erase Z y)).Adj v u) := by
    intro u hu
    refine graphOf_adj_congr fun l e he => (hoff u l e he fun hz => hu ?_).symm
    obtain ⟨-, u', hu', -, he'⟩ := mem_rowAt.1 hz
    rw [he] at he'
    rcases Sym2.eq_iff.1 he' with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
    · exact hu'
    · exact hu'
  -- on `U` the adjacency changes exactly where the auxiliary bit is one
  have hin : ∀ u (h : u ∈ U), (¬ ((graphOf y).Adj v u ↔ (graphOf (Trials.erase Z y)).Adj v u) ↔
      y (Layer.aux, pairOf (hne u h)) = true) := by
    intro u h
    have hz : (Layer.aux, pairOf (hne u h)) ∈ rowAt v U :=
      mem_rowAt.2 ⟨rfl, u, h, hne u h, rfl⟩
    have h1 := mem_edgeSet_ofBits (combine y) (pairOf (hne u h))
    have h2 := mem_edgeSet_ofBits (combine (Trials.erase Z y)) (pairOf (hne u h))
    have hl : ∀ l : Layer, l ≠ Layer.aux →
        Trials.erase Z y (l, pairOf (hne u h)) = y (l, pairOf (hne u h)) := by
      intro l hl
      refine hoff u l _ rfl fun hz' => hl (mem_rowAt.1 hz').1
    have ha : Trials.erase Z y (Layer.aux, pairOf (hne u h)) = false := by
      simp [Trials.erase, hrow hz]
    show ¬ (s(v, u) ∈ (graphOf y).edgeSet ↔ s(v, u) ∈ (graphOf (Trials.erase Z y)).edgeSet) ↔ _
    have e1 : s(v, u) = (pairOf (hne u h)).1 := rfl
    rw [e1, graphOf, graphOf, h1, h2]
    simp only [combine, ha, hl Layer.mask (by decide), hl Layer.fair (by decide),
      hl Layer.rest (by decide)]
    cases y (Layer.aux, pairOf (hne u h)) <;>
      cases y (Layer.mask, pairOf (hne u h)) && y (Layer.fair, pairOf (hne u h)) <;>
      cases y (Layer.rest, pairOf (hne u h)) <;> simp
  -- the row is counted by the vertices of `U`
  have hcount : count (rowAt v U) y =
      #(U.filter fun u => ¬ ((graphOf y).Adj v u ↔ (graphOf (Trials.erase Z y)).Adj v u)) := by
    unfold count
    symm
    refine Finset.card_bij (fun u hu => (Layer.aux, pairOf (hne u (Finset.mem_filter.1 hu).1)))
      ?_ ?_ ?_
    · intro u hu
      obtain ⟨h, hd⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨mem_rowAt.2 ⟨rfl, u, h, hne u h, rfl⟩, (hin u h).1 hd⟩
    · intro u₁ _ u₂ _ h12
      have h3 : s(v, u₁) = s(v, u₂) := congrArg (fun z : Layer × Pair n => z.2.1) h12
      exact Sym2.congr_right.1 h3
    · intro z hz
      obtain ⟨hzr, hzy⟩ := Finset.mem_filter.1 hz
      obtain ⟨hl, u, hu, -, he⟩ := mem_rowAt.1 hzr
      have hz' : z = (Layer.aux, pairOf (hne u hu)) := by
        obtain ⟨l, e⟩ := z
        simp only at hl he
        subst hl
        exact Prod.ext rfl (Subtype.ext he)
      refine ⟨u, Finset.mem_filter.2 ⟨hu, (hin u hu).2 (hz' ▸ hzy)⟩, hz'.symm⟩
  -- the parities
  have hsplit : ∀ G : Graph n, nbrCount G T v =
      #((T \ U).filter (G.Adj v)) + #(U.filter (G.Adj v)) := by
    intro G
    unfold nbrCount
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.sdiff_disjoint),
      ← Finset.filter_union, Finset.sdiff_union_of_subset hUT]
  have hT : #((T \ U).filter ((graphOf y).Adj v)) =
      #((T \ U).filter ((graphOf (Trials.erase Z y)).Adj v)) := by
    congr 1
    exact Finset.filter_congr fun u hu => hout u (Finset.mem_sdiff.1 hu).2
  have hU := card_filter_add_card_filter U ((graphOf y).Adj v)
    ((graphOf (Trials.erase Z y)).Adj v)
  rw [hsplit, hsplit, hcount, hT]
  simp only [Nat.even_iff]
  omega

/-- The row of `v` towards `U ∌ v` has one position for every vertex of `U`. -/
theorem card_rowAt {v : Fin n} {U : Finset (Fin n)} (hv : v ∉ U) : #(rowAt v U) = #U := by
  have hne : ∀ u ∈ U, u ≠ v := fun u hu h => hv (h ▸ hu)
  symm
  refine Finset.card_bij (fun u hu => (Layer.aux, pairOf (hne u hu))) ?_ ?_ ?_
  · intro u hu
    exact mem_rowAt.2 ⟨rfl, u, hu, hne u hu, rfl⟩
  · intro u₁ _ u₂ _ h12
    have h3 : s(v, u₁) = s(v, u₂) := congrArg (fun z : Layer × Pair n => z.2.1) h12
    exact Sym2.congr_right.1 h3
  · intro z hz
    obtain ⟨hl, u, hu, -, he⟩ := mem_rowAt.1 hz
    refine ⟨u, hu, ?_⟩
    obtain ⟨l, e⟩ := z
    simp only at hl he
    subst hl
    exact Prod.ext rfl (Subtype.ext he.symm)

/-- **The parity of a row of auxiliary bits**: the row of `v` towards `U ∌ v` has an even number
of ones with probability `(1 + (1 - 2 α)^|U|) / 2`. -/
theorem prob_even_row (α β : ℝ) (pe : Sym2 (Fin n) → ℝ) {v : Fin n} {U : Finset (Fin n)}
    (hv : v ∉ U) :
    Trials.prob (rates α β pe) {y | Even (count (rowAt v U) y)} = (1 + (1 - 2 * α) ^ #U) / 2 := by
  rw [prob_even_count, Finset.prod_congr rfl fun z hz => by
    rw [show rates α β pe z = α by
      obtain ⟨l, e⟩ := z
      have hl : l = Layer.aux := (mem_rowAt.1 hz).1
      subst hl
      rfl], Finset.prod_const, card_rowAt hv]

end Anchors

end GraphLinear
