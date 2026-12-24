import GraphLinear.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card

/-!
# The input grammars

The raw input of a run is a stream of words: a presentation of `G` followed by a presentation
of `H` (`model def::input`). A presentation starts with the order `n` as a header, so isolated
vertices are represented, and lists each edge or neighbour entry in a constant number of words.
The four grammars of `def::input` are covered (`Format`):

* `edges`: the header `n`, the edges in any order, each as two words in either orientation,
  then the marker `n`;
* `edgesCounted`: the header `n`, the number `m` of edges, then the edges as above;
* `rows`: the header `n`, then for each vertex in order its degree and its neighbours in any
  order;
* `rowsDelimited`: the header `n`, then for each vertex in order its neighbours in any order
  followed by the delimiter `n`.

`Presents fmt n G x` says that the word list `x` presents `G` in the grammar `fmt`. Every graph
has a presentation in every grammar (`exists_presents`), so no maximum over presentations is
taken over an empty set. A valid edge list has exactly `edgeCount G` entries
(`IsEdgeList.length_eq`).
-/

namespace GraphLinear.Input

variable {n : ℕ}

/-- `es` lists every edge of `G` exactly once, in any order and in either orientation. -/
def IsEdgeList (G : Graph n) (es : List (Fin n × Fin n)) : Prop :=
  (es.map fun e => s(e.1, e.2)).Nodup ∧ ∀ e, e ∈ es.map (fun e => s(e.1, e.2)) ↔ e ∈ G.edgeSet

/-- `l` lists, for every vertex, each of its neighbours exactly once, in any order. -/
def IsNeighbourRows (G : Graph n) (l : Fin n → List (Fin n)) : Prop :=
  ∀ i, (l i).Nodup ∧ ∀ v, v ∈ l i ↔ G.Adj i v

/-- The words of a list of vertex pairs, two words per pair. -/
def pairWords (es : List (Fin n × Fin n)) : List ℕ := es.flatMap fun e => [(e.1 : ℕ), e.2]

/-- The input grammars of `def::input`. -/
inductive Format
  /-- Header `n`, the edges in any order and orientation, then the marker `n`. -/
  | edges
  /-- Header `n`, the number of edges, then the edges in any order and orientation. -/
  | edgesCounted
  /-- Header `n`, then for each vertex in order its degree and its neighbours in any order. -/
  | rows
  /-- Header `n`, then for each vertex in order its neighbours in any order and the
  delimiter `n`. -/
  | rowsDelimited
  deriving DecidableEq

/-- `Presents fmt n G x`: the word list `x` presents the graph `G` on `[n]` in the grammar
`fmt`. -/
def Presents : Format → (n : ℕ) → Graph n → List ℕ → Prop
  | .edges, n, G, x => ∃ es, IsEdgeList G es ∧ x = n :: pairWords es ++ [n]
  | .edgesCounted, n, G, x => ∃ es, IsEdgeList G es ∧ x = n :: es.length :: pairWords es
  | .rows, n, G, x => ∃ l, IsNeighbourRows G l ∧
      x = n :: (List.ofFn fun i => (l i).length :: (l i).map Fin.val).flatten
  | .rowsDelimited, n, G, x => ∃ l, IsNeighbourRows G l ∧
      x = n :: (List.ofFn fun i => (l i).map Fin.val ++ [n]).flatten

/-- The number of edges of a graph. -/
noncomputable def edgeCount (G : Graph n) : ℕ := G.edgeSet.ncard

/-! ### Edge counts -/

/-- A valid edge list has one entry per edge. -/
theorem IsEdgeList.length_eq {G : Graph n} {es : List (Fin n × Fin n)} (h : IsEdgeList G es) :
    es.length = edgeCount G := by
  classical
  have hset : G.edgeSet = ↑(es.map fun e => s(e.1, e.2)).toFinset := by
    ext e
    rw [Finset.mem_coe, List.mem_toFinset, h.2 e]
  rw [edgeCount, hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup h.1, List.length_map]

/-- Isomorphic graphs have the same number of edges. -/
theorem edgeCount_iso {G G' : Graph n} (e : G ≃g G') : edgeCount G = edgeCount G' := by
  rw [edgeCount, edgeCount, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

/-! ### Every graph has a presentation -/

theorem exists_isEdgeList (G : Graph n) : ∃ es, IsEdgeList G es := by
  classical
  let L : List (Fin n × Fin n) :=
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).toList
  have hL : ∀ p, p ∈ L ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := fun p => by simp [L]
  refine ⟨L, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ (Finset.nodup_toList _)
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    rw [hL] at hab hcd
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (hab.1.trans hcd.1) (lt_irrefl _)
  · intro e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [List.mem_map, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨⟨c, d⟩, hcd, h⟩
        rw [hL] at hcd
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcd.2
        · exact hcd.2.symm
      · intro hab
        rcases lt_trichotomy a b with h | h | h
        · exact ⟨(a, b), (hL _).2 ⟨h, hab⟩, rfl⟩
        · subst h; exact absurd hab G.irrefl
        · exact ⟨(b, a), (hL _).2 ⟨h, hab.symm⟩, Sym2.eq_swap⟩

theorem exists_isNeighbourRows (G : Graph n) : ∃ l, IsNeighbourRows G l := by
  classical
  exact ⟨fun i => (Finset.univ.filter (G.Adj i)).toList,
    fun i => ⟨Finset.nodup_toList _, fun v => by simp⟩⟩

/-- Every graph has a presentation in every grammar. -/
theorem exists_presents (fmt : Format) (G : Graph n) : ∃ x, Presents fmt n G x := by
  obtain ⟨es, hes⟩ := exists_isEdgeList G
  obtain ⟨l, hl⟩ := exists_isNeighbourRows G
  cases fmt
  · exact ⟨_, es, hes, rfl⟩
  · exact ⟨_, es, hes, rfl⟩
  · exact ⟨_, l, hl, rfl⟩
  · exact ⟨_, l, hl, rfl⟩

end GraphLinear.Input
