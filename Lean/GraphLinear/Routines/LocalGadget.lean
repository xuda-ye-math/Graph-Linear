import GraphLinear.Relations.GadgetPoints
import GraphLinear.Routines.LocalPairs
import GraphLinear.Structured.IncidenceGraph

/-!
# The edge list of the gadget

`gadgetPairs K X` lists the edges of the gadget `Relations.gadget K X` of a coloured structure
with colours below `K` (`model lem::relations`) as pairs of slot numbers: the pairs of the blocks
of all constructed points (`corePairs`), the point with index `q` having `coreCode X q + 2`
leaves. Two slots are adjacent in the gadget exactly when the list holds them in some order
(`gadget_adj_iff_mem`), so the list is the list of values of an edge list of the gadget in the
sense of `Input.IsEdgeList`, with at most `gadgetSize u K` entries
(`exists_isEdgeList_gadget`). This is the form in which `Incidence.build` takes a graph.
-/

namespace GraphLinear.Routines.Local

open Relations Structured Incidence Input

variable {u : ℕ}

/-- The edge list of the gadget of `X` for colours below `K`, as pairs of slot numbers. -/
def gadgetPairs (K : ℕ) (X : Coloured u) : List (ℕ × ℕ) :=
  corePairs u (blockSize K) fun q => coreCode X q + 2

/-- Pairs of numbers below `N` as pairs of elements of `Fin N`. -/
def finPairs {N : ℕ} (l : List (ℕ × ℕ)) (h : ∀ e ∈ l, e.1 < N ∧ e.2 < N) :
    List (Fin N × Fin N) :=
  l.pmap (fun e he => (⟨e.1, he.1⟩, ⟨e.2, he.2⟩)) h

theorem vals_finPairs {N : ℕ} (l : List (ℕ × ℕ)) (h : ∀ e ∈ l, e.1 < N ∧ e.2 < N) :
    vals (finPairs l h) = l := by
  rw [vals, finPairs, List.map_pmap]
  simp

/-- A list of distinct pairs with the smaller entry first that contains, for all `a` and `b`,
the pair of `a` and `b` in some order exactly when they are adjacent, is an edge list. -/
theorem isEdgeList_of_vals {N : ℕ} {G : Graph N} {es : List (Fin N × Fin N)}
    (hnd : (vals es).Nodup) (hlt : ∀ e ∈ vals es, e.1 < e.2)
    (hadj : ∀ a b : Fin N, G.Adj a b ↔
      ((a : ℕ), (b : ℕ)) ∈ vals es ∨ ((b : ℕ), (a : ℕ)) ∈ vals es) : IsEdgeList G es := by
  have hmem : ∀ a b : Fin N, ((a : ℕ), (b : ℕ)) ∈ vals es ↔ (a, b) ∈ es := fun a b => by
    simp only [vals, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨c, d⟩, h, h1, h2⟩
      rwa [← Fin.ext h1, ← Fin.ext h2]
    · exact fun h => ⟨(a, b), h, rfl, rfl⟩
  have hlt' : ∀ e ∈ es, e.1 < e.2 := fun e he =>
    hlt ((e.1 : ℕ), (e.2 : ℕ)) (List.mem_map.2 ⟨e, he, rfl⟩)
  refine ⟨List.Nodup.map_on ?_ (List.Nodup.of_map _ hnd), fun e => ?_⟩
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    have h1 := hlt' _ hab
    have h2 := hlt' _ hcd
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (h1.trans h2) (lt_irrefl _)
  · induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, hadj, hmem, hmem]
      simp only [List.mem_map, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨c, d⟩, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨(a, b), h, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(b, a), h, Or.inr ⟨rfl, rfl⟩⟩

/-- Every constructed point has at most `blockSize K - 3` leaves. -/
theorem coreCode_add_le {K : ℕ} {X : Coloured u} (hX : X.Bounded K) {q : ℕ}
    (hq : q < coreCount u) : coreCode X q + 2 + 3 ≤ blockSize K := by
  obtain ⟨c, rfl⟩ := CorePt.exists_idx hq
  rw [CorePt.coreCode_idx]
  unfold blockSize
  cases c with
  | orig x => have := hX.1 x; simp only [CorePt.code]; omega
  | pair x y => have := hX.2 x y; simp only [CorePt.code]; omega
  | int1 x y => have := hX.1 x; simp only [CorePt.code]; omega
  | int2 x y => have := hX.1 x; simp only [CorePt.code]; omega

/-- Two slots of the gadget are adjacent exactly when the list holds them in some order. -/
theorem gadget_adj_iff_mem {K : ℕ} {X : Coloured u} (hX : X.Bounded K)
    (a b : Fin (gadgetSize u K)) :
    (gadget K X).Adj a b ↔
      ((a : ℕ), (b : ℕ)) ∈ gadgetPairs K X ∨ ((b : ℕ), (a : ℕ)) ∈ gadgetPairs K X := by
  have hc : ∀ q < coreCount u, coreCode X q + 2 < blockSize K := fun q hq => by
    have := coreCode_add_le hX hq
    omega
  have ha : (a : ℕ) < coreCount u * blockSize K := a.isLt
  have hb : (b : ℕ) < coreCount u * blockSize K := b.isLt
  rw [gadget_adj, gadgetPairs, mem_corePairs hc hb, mem_corePairs hc ha, Ne, Fin.ext_iff]
  unfold gadgetArc coreArc
  have h1 : ((a : ℕ) / blockSize K - u) / 3 / u ≤ ((a : ℕ) / blockSize K - u) / 3 :=
    Nat.div_le_self _ _
  have h2 : ((a : ℕ) / blockSize K - u) / 3 % u ≤ ((a : ℕ) / blockSize K - u) / 3 :=
    Nat.mod_le _ _
  constructor
  · rintro ⟨-, (h | ⟨hr, hs, hu, h⟩) | (h | ⟨hs, hr, hu, h⟩)⟩
    · exact Or.inl (Or.inl h)
    · rcases h with ⟨h0, h | h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩
      · exact Or.inl (Or.inr ⟨hr, hs, by omega, Or.inl ⟨by omega, Or.inl (by omega)⟩⟩)
      · exact Or.inl (Or.inr ⟨hr, hs, by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩)
      · exact Or.inr (Or.inr ⟨hs, hr, hu, Or.inl ⟨h0, Or.inr h⟩⟩)
      · exact Or.inr (Or.inr ⟨hs, hr, hu, Or.inr ⟨h0, Or.inr h⟩⟩)
    · exact Or.inr (Or.inl h)
    · rcases h with ⟨h0, h | h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩
      · exact Or.inr (Or.inr ⟨hs, hr, by omega, Or.inl ⟨by omega, Or.inl (by omega)⟩⟩)
      · exact Or.inr (Or.inr ⟨hs, hr, by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩)
      · exact Or.inl (Or.inr ⟨hr, hs, hu, Or.inl ⟨h0, Or.inr h⟩⟩)
      · exact Or.inl (Or.inr ⟨hr, hs, hu, Or.inr ⟨h0, Or.inr h⟩⟩)
  · intro h
    refine ⟨fun hab => ?_, ?_⟩
    · rw [← hab] at h
      omega
    · rcases h with (h | ⟨hr, hs, hu, h⟩) | (h | ⟨hs, hr, hu, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases h with ⟨h0, h | h⟩ | ⟨h0, h | h⟩
        · exact Or.inl (Or.inr ⟨hr, hs, by omega, Or.inl ⟨by omega, Or.inl (by omega)⟩⟩)
        · exact Or.inr (Or.inr ⟨hs, hr, hu, Or.inr (Or.inl ⟨h0, h⟩)⟩)
        · exact Or.inl (Or.inr ⟨hr, hs, by omega, Or.inl ⟨by omega, Or.inr (by omega)⟩⟩)
        · exact Or.inr (Or.inr ⟨hs, hr, hu, Or.inr (Or.inr ⟨h0, h⟩)⟩)
      · exact Or.inr (Or.inl h)
      · rcases h with ⟨h0, h | h⟩ | ⟨h0, h | h⟩
        · exact Or.inr (Or.inr ⟨hs, hr, by omega, Or.inl ⟨by omega, Or.inl (by omega)⟩⟩)
        · exact Or.inl (Or.inr ⟨hr, hs, hu, Or.inr (Or.inl ⟨h0, h⟩)⟩)
        · exact Or.inr (Or.inr ⟨hs, hr, by omega, Or.inl ⟨by omega, Or.inr (by omega)⟩⟩)
        · exact Or.inl (Or.inr ⟨hr, hs, hu, Or.inr (Or.inr ⟨h0, h⟩)⟩)

/-- **The edge list of the gadget.** For colours below `K` the pairs `gadgetPairs K X` are the
values of an edge list of the gadget, with at most `gadgetSize u K` entries. -/
theorem exists_isEdgeList_gadget {K : ℕ} {X : Coloured u} (hX : X.Bounded K) :
    ∃ es : List (Fin (gadgetSize u K) × Fin (gadgetSize u K)),
      IsEdgeList (gadget K X) es ∧ vals es = gadgetPairs K X ∧
        es.length ≤ gadgetSize u K := by
  have hc : ∀ q < coreCount u, coreCode X q + 2 < blockSize K := fun q hq => by
    have := coreCode_add_le hX hq
    omega
  have hlt : ∀ e ∈ gadgetPairs K X, e.1 < e.2 ∧ e.2 < gadgetSize u K := fun e he =>
    lt_of_mem_corePairs hc he
  refine ⟨finPairs (gadgetPairs K X) fun e he => ⟨(hlt e he).1.trans (hlt e he).2,
    (hlt e he).2⟩, ?_, vals_finPairs _ _, ?_⟩
  · refine isEdgeList_of_vals ?_ ?_ ?_
    · rw [vals_finPairs]
      exact nodup_corePairs hc
    · rw [vals_finPairs]
      exact fun e he => (hlt e he).1
    · rw [vals_finPairs]
      exact gadget_adj_iff_mem hX
  · rw [finPairs, List.length_pmap]
    exact length_corePairs_le fun q hq => by
      have := coreCode_add_le hX hq
      omega

end GraphLinear.Routines.Local
