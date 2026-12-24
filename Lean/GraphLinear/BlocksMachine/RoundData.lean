import GraphLinear.BlocksMachine.Code
import GraphLinear.BlocksMachine.Ranks

/-!
# The families of a counting round on rows

The data that `roundStage` stores: the colours of the rows `colRows M c` (the row of `x` with
every entry `y` replaced by its colour `natCol c y`), whose sorted lists are `colLists M c`. Both
families have the shape of the rows (`map_length_colRows`, `map_length_colLists`), hence the
offsets of the rows (`offs_congr`) and `h = onesOn M univ` entries, all below `u`. The new
colours of the round are the dense ranks of the pairs (old colour, shortlex rank) on `0, …, u - 1`
for any table that agrees with the colours there (`ofFn_round_eq`). Also: the reading of a
colouring stored as a prefix (`colAt_get`), dead arrays one at a time (`dead_at`) and frames as
`Keeps` relations (`fr_toKeeps`).
-/

namespace GraphLinear.BlocksMachine.RoundRun

open Finset Blocks Structured Routines

variable {u : ℕ}

/-- The colours of the rows: the row of `x` with every entry `y` replaced by `natCol c y`. -/
def colRows (M : Mat u) (c : Fin u → ℕ) : List (List ℕ) := (rowsOf M).map (List.map (natCol c))

/-- Families of lists with the same lengths have the same offsets. -/
theorem offs_congr {ls ls' : List (List ℕ)} (h : ls.map List.length = ls'.map List.length) :
    offs ls = offs ls' := by
  funext i
  rw [offs, offs, h]

theorem length_flatten_congr {ls ls' : List (List ℕ)}
    (h : ls.map List.length = ls'.map List.length) : ls.flatten.length = ls'.flatten.length := by
  rw [List.length_flatten, List.length_flatten, h]

theorem map_length_colRows (M : Mat u) (c : Fin u → ℕ) :
    (colRows M c).map List.length = (rowsOf M).map List.length := by
  rw [colRows, List.map_map]
  exact List.map_congr_left fun l _ => by simp

theorem colLists_eq (M : Mat u) (c : Fin u → ℕ) :
    colLists M c = (colRows M c).map Lists.msetSort := by
  rw [colLists, colRows, List.map_map]
  rfl

theorem map_length_colLists (M : Mat u) (c : Fin u → ℕ) :
    (colLists M c).map List.length = (rowsOf M).map List.length := by
  rw [colLists_eq, List.map_map, ← map_length_colRows]
  exact List.map_congr_left fun l _ => (Lists.msetSort_perm l).length_eq

@[simp] theorem length_colRows (M : Mat u) (c : Fin u → ℕ) : (colRows M c).length = u := by
  simp [colRows]

@[simp] theorem length_colLists (M : Mat u) (c : Fin u → ℕ) : (colLists M c).length = u := by
  simp [colLists]

theorem length_flatten_colRows (M : Mat u) (c : Fin u → ℕ) :
    (colRows M c).flatten.length = onesOn M univ := by
  rw [length_flatten_congr (map_length_colRows M c), length_flatten_rowsOf]

theorem length_flatten_colLists (M : Mat u) (c : Fin u → ℕ) :
    (colLists M c).flatten.length = onesOn M univ := by
  rw [length_flatten_congr (map_length_colLists M c), length_flatten_rowsOf]

/-- The colours of the rows are colours, below `u`. -/
theorem lt_colRows {M : Mat u} {c : Fin u → ℕ} (hc : ∀ x, c x < u) :
    ∀ l ∈ colRows M c, ∀ x ∈ l, x < u := by
  intro l hl x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have h := lt_of_mem_rowsOf r hr y hy
  simpa [natCol, h] using hc ⟨y, h⟩

theorem lt_colLists {M : Mat u} {c : Fin u → ℕ} (hc : ∀ x, c x < u) :
    ∀ l ∈ colLists M c, ∀ x ∈ l, x < u := by
  intro l hl x hx
  rw [colLists_eq] at hl
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
  exact lt_colRows hc r hr x ((Lists.msetSort_perm r).mem_iff.1 hx)

/-- The concatenated colours of the rows are the colours of the concatenated rows. -/
theorem flatten_colRows (M : Mat u) (c : Fin u → ℕ) :
    (colRows M c).flatten = (rowsOf M).flatten.map (natCol c) := by
  rw [colRows, List.map_flatten]

/-- The shortlex rank of a list of a family is below the number of lists. -/
theorem lsRank_lt_length {ls : List (List ℕ)} {i : ℕ} (hi : i < ls.length) :
    lsRank ls i < ls.length := by
  have h := rankBy_lt_length (key := fun j => Lists.shortlexKey (ls.getD j []))
    (List.mem_range.2 hi)
  simpa [lsRank] using h

/-- **The new colours as dense ranks** (refinement lem::monotone on the machine), for any table
`k₁` of the old colours on `0, …, u - 1`. -/
theorem ofFn_round_eq (M : Mat u) (c : Fin u → ℕ) {k₁ : ℕ → ℕ}
    (hk : ∀ x, x < u → k₁ x = natCol c x) :
    List.ofFn (round M univ c) = tab u (fun i =>
      rankBy (fun x => toLex (k₁ x, lsRank (colLists M c) x)) (List.range u) i) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < u := by simpa using h₁
  rw [List.getElem_ofFn]
  simp only [tab, List.getElem_map, List.getElem_range]
  rw [round_eq_rankBy M c hi]
  exact rankBy_congr_on (fun j hj => by rw [hk j (List.mem_range.1 hj)]) (List.mem_range.2 hi)

/-- A colouring stored as a prefix is read at every point. -/
theorem colAt_get {c : Fin u → ℕ} {C : ℕ} {σ : HState} (h : ColAt c C σ) {y : ℕ} (hy : y < u) :
    y < (σ.arr C).length ∧ (σ.arr C)[y]?.getD 0 = natCol c y := by
  obtain ⟨r, hr⟩ := h
  rw [ofFn_eq_tab_natCol] at hr
  rw [← hr, List.length_append, length_tab]
  refine ⟨by omega, ?_⟩
  rw [List.getElem?_append_left (by rw [length_tab]; exact hy), getD_tab _ hy]

/-- One array of a block of dead arrays. -/
theorem dead_at {e E : ℕ} {σ : HState} (h : Dead e E σ) {B : ℕ} (h₁ : e ≤ B) (h₂ : B < e + E) :
    B ∉ σ.live ∧ σ.arr B = [] := by
  have := h (B - e) (by omega)
  rwa [show e + (B - e) = B by omega] at this

/-- A frame is a `Keeps` relation. -/
theorem fr_toKeeps {W B : ℕ → Prop} {σ τ : HState} (h : Fr W B σ τ) : Keeps W B σ τ :=
  ⟨h.var, h.arr, h.inp, h.out, h.tape, h.head⟩

end GraphLinear.BlocksMachine.RoundRun
