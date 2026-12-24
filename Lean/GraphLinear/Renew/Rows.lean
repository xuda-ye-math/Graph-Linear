import GraphLinear.Trials.RowCount
import GraphLinear.Naming.Cells
import GraphLinear.Trials.Bits

/-!
# The rows of the receivers

propagation def::reservoir: every edge indicator on `W` is the sum modulo two of a fixed entry
and an auxiliary bit, so the graph that the naming procedure sees is the symmetric difference
`seen F x` of a fixed graph `F` with the graph of the auxiliary bits `x`. The row of a receiver
`y` into a batch `S` is the set of the pairs `{y, a}`, `a` a sender (`rowOf`); its cells are the
cells of `S` (`cellOf`), and its count vector is the vector of the multiplicities of the word of
`y` in the graph seen (`cnt_row_eq_count`). The rows of distinct receivers are disjoint, and the
word and the goodness of a row depend only on that row.
-/

namespace GraphLinear

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

namespace Naming

open Trials Trials.Row Real

variable {n : ℕ}

/-- def::reservoir: the graph that the procedure sees, the symmetric difference of the fixed
graph `F` with the graph of the auxiliary bits. -/
def seen (F : Graph n) (x : Pair n → Bool) : Graph n := symmDiff F (ofBits x)

/-- The end other than `y` of a pair at `y` (the vertex `y` itself for the other pairs). -/
noncomputable def farEnd (y : Fin n) (e : Pair n) : Fin n :=
  if h : ∃ a, e.1 = s(y, a) then h.choose else y

/-- The row of the receiver `y` into the set `A` of senders: the pairs `{y, a}`, `a ∈ A`. -/
noncomputable def rowOf (A : Finset (Fin n)) (y : Fin n) : Finset (Pair n) :=
  univ.filter fun e => ∃ a ∈ A, e.1 = s(y, a)

/-- The cell of a position of the row of `y`: the index of the cell of `S` that contains the
sender. -/
noncomputable def cellOf (S : Cells n) (y : Fin n) (e : Pair n) : ℕ :=
  S.findIdx fun C => decide (farEnd y e ∈ C)

/-- lem::renew, "good row" of the receiver `y` for the batch `S`: exactly `k` ones among the
auxiliary bits into `S`, in `k` distinct cells. -/
noncomputable def rowGood (S : Cells n) (y : Fin n) (k : ℕ) : Set (Pair n → Bool) :=
  Row.Good (rowOf (verts S) y) (cellOf S y) k

theorem farEnd_eq {y a : Fin n} {e : Pair n} (h : e.1 = s(y, a)) : farEnd y e = a := by
  have hex : ∃ a, e.1 = s(y, a) := ⟨a, h⟩
  unfold farEnd
  rw [dite_eq_left hex]
  have h2 := hex.choose_spec
  exact (Sym2.congr_right.1 (h.symm.trans h2)).symm

theorem mem_rowOf {A : Finset (Fin n)} {y : Fin n} {e : Pair n} :
    e ∈ rowOf A y ↔ ∃ a ∈ A, e.1 = s(y, a) := by
  unfold rowOf
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Adjacency in the graph seen, in terms of the fixed bit and the auxiliary bit of the
pair. -/
theorem adj_seen (F : Graph n) (x : Pair n → Bool) {y a : Fin n} {e : Pair n}
    (h : e.1 = s(y, a)) : (seen F x).Adj y a ↔ (toBits F e != x e) = true := by
  have h1 : F.Adj y a ↔ toBits F e = true := by
    unfold toBits
    rw [decide_eq_true_iff, h, SimpleGraph.mem_edgeSet]
  have h2 : (ofBits x).Adj y a ↔ x e = true := by
    rw [← mem_edgeSet_ofBits x e, h, SimpleGraph.mem_edgeSet]
  unfold seen
  rw [symmDiff_adj, h1, h2]
  cases toBits F e <;> cases x e <;> simp

/-- The pair `{y, a}` of two distinct vertices. -/
private def mkPair (y a : Fin n) (h : y ≠ a) : Pair n :=
  ⟨s(y, a), fun hd => h (Sym2.mk_isDiag_iff.1 hd)⟩

private theorem farEnd_mkPair (y a : Fin n) (h : y ≠ a) : farEnd y (mkPair y a h) = a :=
  farEnd_eq (e := mkPair y a h) rfl

/-- A position of the row of `y` is the pair of `y` and its far end, a sender. -/
private theorem row_eq {A : Finset (Fin n)} {y : Fin n} {e : Pair n} (he : e ∈ rowOf A y) :
    farEnd y e ∈ A ∧ e.1 = s(y, farEnd y e) := by
  obtain ⟨a, ha, h⟩ := mem_rowOf.1 he
  rw [farEnd_eq h]
  exact ⟨ha, h⟩

/-- The far end determines the position of the row. -/
theorem farEnd_injOn (A : Finset (Fin n)) (y : Fin n) :
    Set.InjOn (farEnd y) (↑(rowOf A y) : Set (Pair n)) := by
  intro e he e' he' h
  have h1 := (row_eq (Finset.mem_coe.1 he)).2
  have h2 := (row_eq (Finset.mem_coe.1 he')).2
  exact Subtype.ext (by rw [h1, h2, h])

private theorem mkPair_mem_rowOf {A : Finset (Fin n)} {y a : Fin n} (ha : a ∈ A) (h : y ≠ a) :
    mkPair y a h ∈ rowOf A y :=
  mem_rowOf.2 ⟨a, ha, rfl⟩

/-- The row of a receiver outside `A` has one position for each sender. -/
theorem card_rowOf {A : Finset (Fin n)} {y : Fin n} (hy : y ∉ A) : #(rowOf A y) = #A := by
  refine Finset.card_bij (fun e _ => farEnd y e) (fun e he => (row_eq he).1)
    (fun e he e' he' h => farEnd_injOn A y (Finset.mem_coe.2 he) (Finset.mem_coe.2 he') h) ?_
  intro a ha
  have hne : y ≠ a := fun h => hy (h ▸ ha)
  exact ⟨mkPair y a hne, mkPair_mem_rowOf ha hne, farEnd_mkPair y a hne⟩

/-- The rows of two receivers are disjoint (when one of them is not a sender). -/
theorem disjoint_rowOf {A : Finset (Fin n)} {y y' : Fin n} (hy : y ∉ A) (hne : y ≠ y') :
    Disjoint (rowOf A y) (rowOf A y') := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨a, ha, h⟩ := mem_rowOf.1 he
  obtain ⟨a', ha', h'⟩ := mem_rowOf.1 he'
  rw [h, Sym2.eq_iff] at h'
  rcases h' with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hne h1
  · exact hy (h1 ▸ ha')

/-- The row of a receiver of `U` into `A` lies in the block of the pairs between `U` and
`A`. -/
theorem rowOf_subset_block {A U : Finset (Fin n)} {y : Fin n} (hy : y ∈ U) :
    (↑(rowOf A y) : Set (Pair n)) ⊆ blockBits (crossBlock U A) := by
  intro e he
  obtain ⟨a, ha, h⟩ := mem_rowOf.1 (Finset.mem_coe.1 he)
  show e.1 ∈ (crossBlock U A).edgeSet
  rw [crossBlock, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨⟨y, hy, a, ha, h⟩, e.2⟩

theorem Renew.getD_cells_lt (S : Cells n) {i : ℕ} (h : i < S.length) : S.getD i ∅ = S[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem Renew.getD_cells_ge (S : Cells n) {i : ℕ} (h : S.length ≤ i) : S.getD i ∅ = ∅ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

/-- The cell of a position whose sender lies in the cell `S[i]` of a list of disjoint cells
is `i`. -/
theorem cellOf_eq {S : Cells n} (hS : S.Pairwise Disjoint) {y : Fin n} {e : Pair n} {i : ℕ}
    (hi : i < S.length) (ha : farEnd y e ∈ S[i]) : cellOf S y e = i := by
  unfold cellOf
  rw [List.findIdx_eq hi]
  refine ⟨by simpa using ha, fun j hji => ?_⟩
  have hd : Disjoint S[j] S[i] := (List.pairwise_iff_getElem.1 hS) j i (hji.trans hi) hi hji
  have : farEnd y e ∉ S[j] := fun hm => Finset.disjoint_left.1 hd hm ha
  simpa using this

/-- A position whose sender lies in the batch lies in the cell with its index. -/
theorem farEnd_mem_cell {S : Cells n} {y : Fin n} {e : Pair n} (ha : farEnd y e ∈ verts S) :
    farEnd y e ∈ S.getD (cellOf S y e) ∅ := by
  obtain ⟨C, hC, hmem⟩ := mem_verts.1 ha
  have hlt : cellOf S y e < S.length := by
    unfold cellOf
    exact List.findIdx_lt_length_of_exists ⟨C, hC, by simpa using hmem⟩
  rw [Renew.getD_cells_lt S hlt]
  have hlt' : S.findIdx (fun C => decide (farEnd y e ∈ C)) < S.length := hlt
  have h := List.findIdx_getElem (xs := S) (p := fun C => decide (farEnd y e ∈ C)) (w := hlt')
  exact of_decide_eq_true h

/-- A cell of the row of `y` has at most as many positions as the sender cell. -/
theorem card_row_cell_le (S : Cells n) (y : Fin n) (i : ℕ) :
    #((rowOf (verts S) y).filter fun e => cellOf S y e = i) ≤ #(S.getD i ∅) := by
  refine Finset.card_le_card_of_injOn (farEnd y) ?_ ?_
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter] at he
    rw [Finset.mem_coe, ← he.2]
    exact farEnd_mem_cell (row_eq he.1).1
  · intro e he e' he' h
    rw [Finset.mem_coe, Finset.mem_filter] at he he'
    exact farEnd_injOn _ y (Finset.mem_coe.2 he.1) (Finset.mem_coe.2 he'.1) h

/-- The count vector of the row of `y` is the vector of the numbers of neighbours of `y` in
the cells of the batch, in the graph seen. -/
theorem cnt_row {S : Cells n} (hS : S.Pairwise Disjoint) {y : Fin n} (hy : y ∉ verts S)
    (F : Graph n) (x : Pair n → Bool) (i : ℕ) :
    cnt (rowOf (verts S) y) (cellOf S y) (toBits F) x i =
      nbrCount (seen F x) (S.getD i ∅) y := by
  unfold cnt nbrCount
  refine Finset.card_bij (fun e _ => farEnd y e) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    obtain ⟨hrow, hcell, hbit⟩ := he
    refine ⟨?_, (adj_seen F x (row_eq hrow).2).2 hbit⟩
    rw [← hcell]
    exact farEnd_mem_cell (row_eq hrow).1
  · intro e he e' he' h
    rw [Finset.mem_filter] at he he'
    exact farEnd_injOn _ y (Finset.mem_coe.2 he.1) (Finset.mem_coe.2 he'.1) h
  · intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨haC, hadj⟩ := ha
    have hi : i < S.length := by
      by_contra hc
      rw [Renew.getD_cells_ge S (not_lt.1 hc)] at haC
      simp at haC
    rw [Renew.getD_cells_lt S hi] at haC
    have haS : a ∈ verts S := mem_verts.2 ⟨S[i], List.getElem_mem hi, haC⟩
    have hne : y ≠ a := fun h => hy (h ▸ haS)
    refine ⟨mkPair y a hne, ?_, farEnd_mkPair y a hne⟩
    rw [Finset.mem_filter]
    refine ⟨mkPair_mem_rowOf haS hne, cellOf_eq hS hi ?_, (adj_seen F x rfl).1 hadj⟩
    rw [farEnd_mkPair]
    exact haC

/-- def::batch: the count vector of the row of `y` is the vector of the multiplicities of its
word. -/
theorem cnt_row_eq_count {S : Cells n} (hS : S.Pairwise Disjoint) {y : Fin n}
    (hy : y ∉ verts S) (F : Graph n) (x : Pair n → Bool) :
    cnt (rowOf (verts S) y) (cellOf S y) (toBits F) x =
      fun i => (word (seen F x) S y).count i := by
  funext i
  rw [cnt_row hS hy, count_word]

/-- The word of `y` depends only on the row of `y`. -/
theorem word_detBy (F : Graph n) (S : Cells n) (y : Fin n) :
    DetBy (↑(rowOf (verts S) y) : Set (Pair n)) (fun x => word (seen F x) S y) := by
  intro x x' hxx
  refine word_congr fun a ha => ?_
  by_cases hne : y = a
  · subst hne
    exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
  · have hmem := mkPair_mem_rowOf (y := y) ha hne
    rw [adj_seen F x (e := mkPair y a hne) rfl, adj_seen F x' (e := mkPair y a hne) rfl,
      hxx _ (Finset.mem_coe.2 hmem)]

/-- The word of another receiver does not depend on the row of `y`. -/
theorem word_detBy_compl (F : Graph n) {S : Cells n} {y z : Fin n} (hz : z ∉ verts S)
    (hne : z ≠ y) :
    DetBy (↑(rowOf (verts S) y) : Set (Pair n))ᶜ (fun x => word (seen F x) S z) := by
  refine (word_detBy F S z).mono ?_
  intro e he
  have hd := Finset.disjoint_left.1 (disjoint_rowOf hz hne) (Finset.mem_coe.1 he)
  simpa using hd

/-- Being a good row of `y` depends only on the row of `y`. -/
theorem rowGood_detBy (S : Cells n) (y : Fin n) (k : ℕ) :
    DetBy (↑(rowOf (verts S) y) : Set (Pair n)) (· ∈ rowGood S y k) :=
  Row.good_detBy _ _ _

/-- Being a good row of another receiver does not depend on the row of `y`. -/
theorem rowGood_detBy_compl {S : Cells n} {y z : Fin n} (hz : z ∉ verts S) (hne : z ≠ y)
    (k : ℕ) :
    DetBy (↑(rowOf (verts S) y) : Set (Pair n))ᶜ (· ∈ rowGood S z k) := by
  refine (rowGood_detBy S z k).mono ?_
  intro e he
  have hd := Finset.disjoint_left.1 (disjoint_rowOf hz hne) (Finset.mem_coe.1 he)
  simpa using hd

end Naming

end GraphLinear
