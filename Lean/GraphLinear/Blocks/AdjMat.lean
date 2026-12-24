import GraphLinear.Blocks.Round
import GraphLinear.Refine.RoundsBy
import GraphLinear.Pilot.Rounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The counting round on the matrix of a graph

On the adjacency matrix of a simple graph the counting round is the library's refinement:
on all vertices it is `Refine.refineBy G c univ`, from one cell it gives `Refine.rounds` and
`Pilot.mrounds`, and on an active set it has the cells and the order of `Refine.refineBy G c S`.
-/

namespace GraphLinear.Blocks

open Finset Refine

variable {n : ℕ}

/-- The degree of a vertex in the matrix of a graph is its degree in the graph. -/
theorem mdegOn_adjMat_univ (G : Graph n) (x : Fin n) : mdegOn (adjMat G) univ x = deg G x := by
  classical
  rw [mdegOn, deg]
  congr 1

/-- On all vertices, the round on the matrix of a simple graph is the library's refinement by
the whole vertex set (the round of the pilot machine, `Pilot.refineRound_wp`). -/
theorem round_adjMat_univ (G : Graph n) (c : Fin n → ℕ) :
    round (adjMat G) univ c = refineBy G c univ := by
  classical
  have hrow : ∀ x, rowOn (adjMat G) univ x = (nbrs G x).filter (· ∈ univ) := by
    intro x
    ext y
    simp [rowOn, adjMat, nbrs]
  have hsig : sigOn (adjMat G) univ c = signatureIn G c univ := by
    funext x
    rw [sigOn, signatureIn, nbrColoursIn, mdegOn, hrow x, Multiset.card_map, card_val]
  funext x
  rw [round, hsig]
  show _ = Rank.denseRank (signatureIn G c univ) x
  unfold Rank.denseRank
  congr!

/-- The rounds from one cell are the library's rounds (`Refine.rounds`, `Pilot.mrounds`): the
two-round shortcut of linear def::algorithm is `roundsOn (adjMat G) univ (fun _ => 0) 2`. -/
theorem roundsOn_adjMat_univ (G : Graph n) (k : ℕ) :
    roundsOn (adjMat G) univ (fun _ => 0) k = Refine.rounds G k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [roundsOn_succ, ih, round_adjMat_univ, rounds_succ_eq_refineBy]

/-- The signature on the matrix of a graph is the library's signature of the refinement by the
set `S` (`Refine.signatureIn`). -/
theorem sigOn_adjMat (G : Graph n) (S : Finset (Fin n)) (c : Fin n → ℕ) :
    sigOn (adjMat G) S c = signatureIn G c S := by
  classical
  funext x
  have hrow : rowOn (adjMat G) S x = (nbrs G x).filter (· ∈ S) := by
    ext y
    simp [rowOn, adjMat, nbrs, and_comm]
  rw [sigOn, signatureIn, nbrColoursIn, mdegOn, hrow, Multiset.card_map, card_val]

/-- On an active set `S`, the round on the matrix of a graph orders the points of `S` as the
library's refinement by `S` does (`Refine.refineBy G c S`; the library ranks the signatures among
all vertices, the round among the points of `S`, so the values can differ but not their order). -/
theorem round_adjMat_lt_iff (G : Graph n) {S : Finset (Fin n)} (c : Fin n → ℕ) {x : Fin n}
    (hx : x ∈ S) (y : Fin n) :
    round (adjMat G) S c x < round (adjMat G) S c y ↔ refineBy G c S x < refineBy G c S y := by
  rw [round_lt_iff _ c hx, refineBy_lt_iff, sigOn_adjMat]

/-- On an active set `S`, the round on the matrix of a graph has the cells of the library's
refinement by `S`. -/
theorem round_adjMat_eq_iff (G : Graph n) {S : Finset (Fin n)} (c : Fin n → ℕ) {x y : Fin n}
    (hx : x ∈ S) (hy : y ∈ S) :
    round (adjMat G) S c x = round (adjMat G) S c y ↔ refineBy G c S x = refineBy G c S y := by
  have h1 : round (adjMat G) S c x = round (adjMat G) S c y ↔
      sigOn (adjMat G) S c x = sigOn (adjMat G) S c y :=
    Rank.rankIn_inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  rw [h1, sigOn_adjMat]
  exact (Rank.denseRank_eq_iff _ x y).symm

/-- On all vertices the round is the library's dense rank of the signatures. -/
theorem round_univ (M : Mat n) (c : Fin n → ℕ) :
    round M univ c = Rank.denseRank (sigOn M univ c) := by
  funext x
  unfold round Rank.denseRank
  congr!

/-- The rounds from one cell on the matrix of a graph are the rounds of the pilot machine
(`Pilot.mrounds`; the two-round shortcut of linear def::algorithm is `Pilot.mrounds G 2`). -/
theorem roundsOn_adjMat_univ_eq_mrounds (G : Graph n) (k : ℕ) :
    roundsOn (adjMat G) univ (fun _ => 0) k = Pilot.mrounds G k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [roundsOn_succ, ih, round_adjMat_univ, Pilot.mrounds_succ]

/-- The ones of the matrix of a graph: twice the number of edges (`h = 2m`). -/
theorem onesOn_adjMat_univ (G : Graph n) : onesOn (adjMat G) univ = 2 * Input.edgeCount G := by
  unfold onesOn
  classical
  simp only [mdegOn_adjMat_univ]
  rw [sum_congr rfl fun v _ => deg_eq_degree G v, SimpleGraph.sum_degrees_eq_twice_card_edges,
    Input.edgeCount, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']

end GraphLinear.Blocks
