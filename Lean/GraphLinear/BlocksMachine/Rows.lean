import GraphLinear.Blocks.Matrix
import GraphLinear.Structured.Arrays

/-!
# The rows of a compact matrix

The operations on blocks (refinement def::blocks, def::thin, def::cut) run on the word RAM on a
**compact instance**: a zero-one matrix `M : Mat u` whose active set is all of `Fin u` (loops
allowed, not necessarily symmetric), with `h = onesOn M univ` ones and colourings below `u`.
The machine stores it by its rows `rowsOf M`: the ones of every row in increasing order, `h`
entries in all (`length_flatten_rowsOf`). The intermediate directed matrices of `Thin` and `Cut`
are order-free lists of pairs (`PairsOf`); transposition exchanges the two components
(`PairsOf.swap`).
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured

section Functional

variable {u : ℕ}

/-- A colouring of `Fin u` as a function on `ℕ` (zero outside `[u]`), the table read by the
machine. -/
def natCol (c : Fin u → ℕ) (x : ℕ) : ℕ := if h : x < u then c ⟨x, h⟩ else 0

theorem natCol_val (c : Fin u → ℕ) (x : Fin u) : natCol c x = c x := by
  simp [natCol, x.2]

theorem ofFn_eq_tab_natCol (c : Fin u → ℕ) : List.ofFn c = tab u (natCol c) :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by
    simp only [List.getElem_ofFn, tab, List.getElem_map, List.getElem_range]
    simp [natCol, show i < u by simpa using h₁]

/-! ### 1.1 Rows -/

/-- The row `x` of a compact matrix: the columns of its ones, in increasing order (a loop is
the entry `x` itself). -/
def rowL (M : Mat u) (x : Fin u) : List ℕ :=
  ((List.finRange u).filter fun y => M x y).map Fin.val

/-- The rows of a compact matrix, the family stored by the machine (offsets and entries). -/
def rowsOf (M : Mat u) : List (List ℕ) := List.ofFn (rowL M)

@[simp] theorem length_rowsOf (M : Mat u) : (rowsOf M).length = u := List.length_ofFn

theorem mem_rowL {M : Mat u} {x : Fin u} {y : ℕ} :
    y ∈ rowL M x ↔ ∃ hy : y < u, M x ⟨y, hy⟩ = true := by
  simp only [rowL, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, hz⟩
  · rintro ⟨hy, h⟩
    exact ⟨⟨y, hy⟩, h, rfl⟩

theorem lt_of_mem_rowL {M : Mat u} {x : Fin u} {y : ℕ} (h : y ∈ rowL M x) : y < u :=
  (mem_rowL.1 h).1

/-- The rows are strictly increasing (sorted, without repetition). -/
theorem rowL_sorted (M : Mat u) (x : Fin u) : (rowL M x).Pairwise (· < ·) := by
  unfold rowL
  rw [List.pairwise_map]
  exact (List.pairwise_lt_finRange u).filter _

theorem length_rowL (M : Mat u) (x : Fin u) : (rowL M x).length = mdegOn M univ x := by
  rw [rowL, List.length_map, mdegOn, rowOn,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange u).filter _), List.toFinset_filter,
    List.toFinset_finRange]

/-- The rows have `h = onesOn M univ` entries in all. -/
theorem length_flatten_rowsOf (M : Mat u) : (rowsOf M).flatten.length = onesOn M univ := by
  rw [List.length_flatten, rowsOf, List.map_ofFn, List.sum_ofFn, onesOn]
  exact Finset.sum_congr rfl fun x _ => length_rowL M x

theorem lt_of_mem_rowsOf {M : Mat u} : ∀ l ∈ rowsOf M, ∀ y ∈ l, y < u := by
  intro l hl y hy
  obtain ⟨x, rfl⟩ := List.mem_ofFn.1 hl
  exact lt_of_mem_rowL hy

/-! ### 1.2 Pair lists of directed matrices -/

/-- `P` lists the ones of the directed matrix `M`, each once, in some order (the machine form
of the intermediate matrices of `Thin` and `Cut`: the order of the pairs is never used). -/
def PairsOf (M : Mat u) (P : List (ℕ × ℕ)) : Prop :=
  P.Nodup ∧ ∀ p, p ∈ P ↔ ∃ x y : Fin u, M x y = true ∧ p = (x.val, y.val)

/-- The pairs of the rows, row by row: `(x, y)` for the entries `y` of the row `x`. -/
def rowPairs (M : Mat u) : List (ℕ × ℕ) :=
  (List.finRange u).flatMap fun x => (rowL M x).map fun y => (x.val, y)

theorem map_snd_rowPairs (M : Mat u) : (rowPairs M).map Prod.snd = (rowsOf M).flatten := by
  simp only [rowPairs, rowsOf, List.map_flatMap, List.map_map]
  rw [List.ofFn_eq_map, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp [Function.comp_def]

theorem pairsOf_rowPairs (M : Mat u) : PairsOf M (rowPairs M) := by
  refine ⟨?_, fun p => ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun x _ => ?_, ?_⟩
    · exact ((rowL_sorted M x).imp ne_of_lt).nodup.map fun a b h => by simpa using h
    · refine (List.nodup_finRange u).pairwise_of_forall_ne fun a _ b _ hab => ?_
      simp only [Function.onFun, List.disjoint_left, List.mem_map]
      rintro _ ⟨y, -, rfl⟩ ⟨y', -, h⟩
      exact hab (Fin.ext (Prod.mk.inj h).1.symm)
  · simp only [rowPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    constructor
    · rintro ⟨x, y, hy, rfl⟩
      obtain ⟨hy', h⟩ := mem_rowL.1 hy
      exact ⟨x, ⟨y, hy'⟩, h, rfl⟩
    · rintro ⟨x, y, h, rfl⟩
      exact ⟨x, y.val, mem_rowL.2 ⟨y.2, h⟩, rfl⟩

/-- The number of pairs is the number of ones. -/
theorem PairsOf.length_eq {M : Mat u} {P : List (ℕ × ℕ)} (h : PairsOf M P) :
    P.length = onesOn M univ := by
  classical
  obtain ⟨hnd, hmem⟩ := h
  rw [← List.toFinset_card_of_nodup hnd, onesOn_eq_card]
  have e : P.toFinset = ((univ ×ˢ univ).filter fun e : Fin u × Fin u => M e.1 e.2 = true).map
      ⟨fun e => (e.1.val, e.2.val), fun a b hab => by
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext (Fin.ext hab.1) (Fin.ext hab.2)⟩ := by
    ext p
    simp only [List.mem_toFinset, hmem, Finset.mem_map, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      exact ⟨(x, y), hxy, rfl⟩
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      exact ⟨x, y, hxy, rfl⟩
  rw [e, Finset.card_map]

theorem PairsOf.lt {M : Mat u} {P : List (ℕ × ℕ)} (h : PairsOf M P) {p : ℕ × ℕ} (hp : p ∈ P) :
    p.1 < u ∧ p.2 < u := by
  obtain ⟨x, y, -, rfl⟩ := (h.2 p).1 hp
  exact ⟨x.2, y.2⟩

/-- The transpose of a directed matrix. -/
def transp (M : Mat u) : Mat u := fun x y => M y x

/-- Exchanging the two components of the pairs lists the transpose: on the machine,
transposition exchanges the roles of the two arrays and costs nothing. -/
theorem PairsOf.swap {M : Mat u} {P : List (ℕ × ℕ)} (h : PairsOf M P) :
    PairsOf (transp M) (P.map Prod.swap) := by
  refine ⟨h.1.map Prod.swap_injective, fun p => ?_⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, y, hxy, rfl⟩ := (h.2 q).1 hq
    exact ⟨y, x, hxy, rfl⟩
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨(y.val, x.val), (h.2 _).2 ⟨y, x, hxy, rfl⟩, rfl⟩

end Functional

end GraphLinear.BlocksMachine
