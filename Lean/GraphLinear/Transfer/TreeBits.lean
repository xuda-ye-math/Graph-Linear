import GraphLinear.Transfer.Choice

/-!
# The bound of the failure does not read the fair bits of the tree (`anchors prop::transfer`)

A pair of the tree of a choice has both ends on the tree, hence both ends named
(`Choice.mem_names_of_mem_comp`). The good rows read only auxiliary bits, and a collision of two
unnamed vertices reads the adjacency of these vertices to tree names, whose pairs have an
unnamed end and so are not pairs of the tree. Hence the sample of the good rows and the event
of the paired collisions do not depend on the fair bits of the tree (`detBy_bound`).
-/

namespace GraphLinear

open Finset

namespace Transfer

open Random Samples Trials
open Anchors (Bits graphOf layerPos graphOf_adj_congr mem_layerPos)
open scoped Classical

variable {n : ℕ}

namespace TreeBits

/-- The ends of a pair of the tree lie on the tree. -/
theorem mem_of_treeGraph_adj {M : Graph n} {C : Finset (Fin n)} {a b : Fin n}
    (h : (treeGraph M C).Adj a b) : a ∈ C ∧ b ∈ C := by
  rw [treeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h1 | h1
  · exact ⟨h1.2.1, h1.2.2⟩
  · exact ⟨h1.2.2, h1.2.1⟩

/-- Two outcomes that agree off the fair bits of the tree have the same good rows. -/
theorem goodSet_iff {k : ℕ} {c : Choice n} {x x' : Bits n}
    (h : ∀ z, z ∉ c.treeBits k → x z = x' z) (v : Fin n) :
    x ∈ c.goodSet k v ↔ x' ∈ c.goodSet k v := by
  have hc : count (c.rowBits k v) x = count (c.rowBits k v) x' := by
    unfold count
    congr 1
    refine filter_congr fun z hz => ?_
    have hz1 : z.1 = Layer.aux := (mem_filter.1 hz).2.1
    have hz2 : z ∉ c.treeBits k := by
      intro hm
      have h2 : z.1 = Layer.fair := (mem_layerPos.1 hm).1
      rw [hz1] at h2
      exact absurd h2 (by decide)
    rw [h z hz2]
  show 12 ≤ count (c.rowBits k v) x ↔ 12 ≤ count (c.rowBits k v) x'
  rw [hc]

/-- Two outcomes that agree off the fair bits of the tree have the same adjacency between an
unnamed vertex and any vertex. -/
theorem adj_iff_of_unnamed {k : ℕ} {c : Choice n} {x x' : Bits n}
    (h : ∀ z, z ∉ c.treeBits k → x z = x' z) {v : Fin n} (hv : v ∈ Residual.rest c.inp)
    (u : Fin n) : (graphOf x).Adj v u ↔ (graphOf x').Adj v u := by
  refine graphOf_adj_congr fun l e he => h (l, e) fun hm => ?_
  have h1 := (mem_layerPos.1 hm).2
  have h2 : e.1 ∈ (treeGraph c.mask (c.comp k)).edgeSet := h1
  rw [he, SimpleGraph.mem_edgeSet] at h2
  have hvn := c.mem_names_of_mem_comp k (mem_of_treeGraph_adj h2).1
  exact (mem_filter.1 hv).2 hvn

/-- Two outcomes that agree off the fair bits of the tree have the same collisions of unnamed
vertices. -/
theorem collEv_iff {k : ℕ} {c : Choice n} {x x' : Bits n}
    (h : ∀ z, z ∉ c.treeBits k → x z = x' z) {v w : Fin n} (hv : v ∈ Residual.rest c.inp)
    (hw : w ∈ Residual.rest c.inp) : x ∈ c.collEv k v w ↔ x' ∈ c.collEv k v w := by
  show (c.par v = c.par w ∧ ∀ u ∈ c.lset k (1 - c.par v),
      ((graphOf x).Adj v u ↔ (graphOf x).Adj w u)) ↔
    (c.par v = c.par w ∧ ∀ u ∈ c.lset k (1 - c.par v),
      ((graphOf x').Adj v u ↔ (graphOf x').Adj w u))
  refine and_congr_right fun _ => forall₂_congr fun u _ => ?_
  rw [adj_iff_of_unnamed h hv u, adj_iff_of_unnamed h hw u]

/-- Two outcomes that agree off the fair bits of the tree have the same paired collisions. -/
theorem pairedSet_iff {k : ℕ} {c : Choice n} {x x' : Bits n}
    (h : ∀ z, z ∉ c.treeBits k → x z = x' z) (a : ℕ) :
    x ∈ c.pairedSet k a ↔ x' ∈ c.pairedSet k a := by
  have key : ∀ y y' : Bits n, (∀ z, z ∉ c.treeBits k → y z = y' z) →
      y ∈ c.pairedSet k a → y' ∈ c.pairedSet k a := by
    rintro y y' hyy ⟨prs, h1, h2, h3⟩
    refine ⟨prs, h1, h2, fun p hp => ?_⟩
    obtain ⟨hp1, hp2, hg, hcol⟩ := h3 p hp
    exact ⟨hp1, hp2, (goodSet_iff hyy p.1).1 hg, (collEv_iff hyy hp1 hp2).1 hcol⟩
  exact ⟨key x x' h, key x' x fun z hz => (h z hz).symm⟩

end TreeBits

open TreeBits in
/-- Good rows and collisions do not depend on the fair bits of the tree (for every choice; the
hypothesis that the choice is good is not needed). -/
theorem detBy_bound {k : ℕ} {c : Choice n} (_hc : c ∈ Good k) (V : (Fin n → ℕ) → Prop)
    (l a : ℕ) :
    DetBy (↑(c.treeBits k))ᶜ (fun y : Bits n =>
      (erasedViol (Residual.rest c.inp) V l).indicator (1 : Sample n → ℝ) (c.goodS k y) +
        (c.pairedSet k a).indicator (1 : Bits n → ℝ) y) := by
  intro x x' hxx
  have h : ∀ z, z ∉ c.treeBits k → x z = x' z := fun z hz => hxx z hz
  have hS : c.goodS k x = c.goodS k x' := by
    funext v
    simp only [Choice.goodS, goodSet_iff h v]
  have hP : (c.pairedSet k a).indicator (1 : Bits n → ℝ) x =
      (c.pairedSet k a).indicator 1 x' := by
    by_cases hx : x ∈ c.pairedSet k a
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((pairedSet_iff h a).1 hx)]
      rfl
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem fun hx' => hx ((pairedSet_iff h a).2 hx')]
  dsimp only
  rw [hS, hP]

end Transfer

end GraphLinear
