import GraphLinear.KernelMachine.FreeData

/-!
# The free vertices span a forest, in the form of the rows

The rows `R` of a graph `G` and the table of the kinds of its vertices satisfy `FreeRows`
(`freeRows_of`): the rows are symmetric, the neighbours of a free vertex are free
(`kernel lem::decomposition`), and every nonempty finite set `S` of free vertices has a vertex
with at most one neighbour in `S`. For the last point, a set of free vertices in which every
vertex has two neighbours would have induced minimum degree two, hence lie in the `2`-core,
while free vertices lie outside the core.
-/

namespace GraphLinear.KernelMachine

open Finset Decomp Kernel Routines

namespace FreeCanon

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- On the rows of `G`, the number of entries of the row of `v` in a set `S` of numbers is the
number of neighbours of `v` in the vertices with a number in `S`. -/
theorem degIn_eq_length_filter (hR : Peel.IsRowsOf G R) (S : Finset ℕ) (v : Fin n) :
    degIn G (univ.filter fun x : Fin n => x.val ∈ S) v = ((R v).filter (· ∈ S)).length := by
  have hnd := (hR v).1.filter fun u => decide (u ∈ S)
  rw [← List.toFinset_card_of_nodup hnd, degIn, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext u
  simp only [Finset.mem_map, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
    Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter, (hR v).2, decide_eq_true_eq,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨y, ⟨hadj, hy⟩, rfl⟩
    exact ⟨⟨y.2, hadj⟩, hy⟩
  · rintro ⟨⟨hu, hadj⟩, hS⟩
    exact ⟨⟨u, hu⟩, ⟨hadj, hS⟩, rfl⟩

end FreeCanon

open FreeCanon

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- **The free vertices of a graph span a forest**, in the form of the rows. -/
theorem freeRows_of (hR : Peel.IsRowsOf G R) : FreeRows n R (ext0 (kind G)) where
  sym := hR.symRows
  closed v hv hk u hu := by
    obtain ⟨hu', hadj⟩ := ((hR ⟨v, hv⟩).2 u).1 hu
    exact (ext0_kind_eq_one_iff hu').2
      (isFreeVertex_of_adj ((ext0_kind_eq_one_iff hv).1 hk) hadj)
  leaf S hS hfree := by
    by_contra hc
    push Not at hc
    set S' : Finset (Fin n) := univ.filter fun x : Fin n => x.val ∈ S
    have hD : IsDense G 2 S' := fun v hv => by
      rw [degIn_eq_length_filter hR S v]
      exact hc v (mem_filter.1 hv).2
    obtain ⟨x, hx⟩ := hS
    have hxn := (hfree x hx).1
    have hxS : (⟨x, hxn⟩ : Fin n) ∈ S' := mem_filter.2 ⟨mem_univ _, hx⟩
    have hfx : IsFreeVertex G ⟨x, hxn⟩ := (ext0_kind_eq_one_iff hxn).1 (hfree x hx).2
    exact hfx.1 (subset_kCore G hD hxS)

end GraphLinear.KernelMachine
