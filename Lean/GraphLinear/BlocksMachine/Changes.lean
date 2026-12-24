import GraphLinear.BlocksMachine.Rows
import GraphLinear.Blocks.Thin
import GraphLinear.Blocks.Cut

/-!
# The block changes on rows and the symmetrization

The two block changes of `Thin` and `Cut` on the rows of a compact matrix: the change of majority
`rowMaj M q` on the row segments of the cells of `q` (ties to one) and the clearing `rowClear M q`
of the completely filled segments. Steps 1 and 2 of refinement def::cut and the second change of
def::thin are instances (`cutR_eq_rowMaj`, `cutC_eq_rowClear`, `thinU_eq_rowMaj`); the first
change of def::thin, on columns, is the transpose of a change of majority on the rows of a
symmetric matrix (`thinR_eq_transp`). Neither change increases the number of ones, and the
positions listed by a change of majority are at most twice the ones of the row
(`card_complemented_le`, the counted work of refinement lem::thin). The symmetrization by the
order of a colouring acts on pair lists by `symPairs` (`PairsOf.symPairs`).
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured

section Functional

variable {u : ℕ}

/-! ### Block changes on rows -/

/-- The change of majority on the row segments of the cells of `q`:
`M_xy ⊕ maj_{z ∈ q(y)} M_xz` (def::cut step 1, def::thin second change). -/
def rowMaj (M : Mat u) (q : Fin u → ℕ) : Mat u := fun x y =>
  xor (M x y) (maj (cellOn univ q y) fun z => M x z)

/-- The clearing of the completely filled row segments of the cells of `q` (def::cut step 2). -/
def rowClear (M : Mat u) (q : Fin u → ℕ) : Mat u := fun x y =>
  M x y && !decide (∀ z ∈ cellOn univ q y, M x z = true)

/-- The two block changes of `blockStage`: `true` the majority, `false` the clearing. -/
def blockMat : Bool → Mat u → (Fin u → ℕ) → Mat u
  | true => rowMaj
  | false => rowClear

/-- def::cut, step 1, is a change of majority on rows. -/
theorem cutR_eq_rowMaj (A : Mat u) (c : Fin u → ℕ) (t : ℕ) :
    cutR A univ c t = rowMaj A (roundsOn A univ c t) := rfl

/-- def::cut, step 2, is a clearing on rows. -/
theorem cutC_eq_rowClear (A : Mat u) (c : Fin u → ℕ) (t : ℕ) :
    cutC A univ c t = rowClear (cutR A univ c t) (roundsOn A univ c (5 * t)) := rfl

/-- def::thin, the second change, is a change of majority on rows. -/
theorem thinU_eq_rowMaj (J : Mat u) (c : Fin u → ℕ) :
    thinU J univ c = rowMaj (thinR J univ c) (round J univ c) := rfl

/-- def::thin, the first change (on columns), is the transpose of a change of majority on the
rows of a symmetric matrix: the segment of the column `y` on the cell of `x` has the entries of
the segment of the row `y`. -/
theorem thinR_eq_transp {J : Mat u} (hJ : IsSymmOn J univ) (c : Fin u → ℕ) :
    thinR J univ c = transp (rowMaj J c) := by
  funext x y
  simp only [thinR, transp, rowMaj]
  rw [hJ y (mem_univ _) x (mem_univ _)]
  congr 1
  exact maj_congr fun z _ => hJ z (mem_univ _) y (mem_univ _)

/-- A change of majority does not increase the ones (refinement lem::cut, lem::thin). -/
theorem onesOn_rowMaj_le (M : Mat u) (q : Fin u → ℕ) :
    onesOn (rowMaj M q) univ ≤ onesOn M univ :=
  sum_le_sum fun x _ => card_filter_xor_maj_cells_le (isUnionOn_self univ q) fun y => M x y

/-- A clearing does not increase the ones. -/
theorem onesOn_rowClear_le (M : Mat u) (q : Fin u → ℕ) :
    onesOn (rowClear M q) univ ≤ onesOn M univ := by
  refine sum_le_sum fun x _ => card_le_card fun y hy => ?_
  rw [mem_rowOn] at hy ⊢
  refine ⟨hy.1, ?_⟩
  have h := hy.2
  simp only [rowClear, Bool.and_eq_true] at h
  exact h.1

theorem onesOn_blockMat_le (b : Bool) (M : Mat u) (q : Fin u → ℕ) :
    onesOn (blockMat b M q) univ ≤ onesOn M univ := by
  cases b
  · exact onesOn_rowClear_le M q
  · exact onesOn_rowMaj_le M q

/-- The counted work of a change of majority (lem::thin: "when changing a block enumerate its
positions, at most twice its current weight"): the positions of the complemented segments of a
row are at most twice the ones of the row. Summed over the rows, at most `2 h`. -/
theorem card_complemented_le (M : Mat u) (q : Fin u → ℕ) (x : Fin u) :
    #(univ.filter fun y => maj (cellOn univ q y) (fun z => M x z) = true) ≤
      2 * mdegOn M univ x :=
  card_filter_maj_cells_le (isUnionOn_self univ q) fun y => M x y

theorem onesOn_transp (M : Mat u) : onesOn (transp M) univ = onesOn M univ := by
  rw [onesOn_eq_between, onesOn_eq_between, between_eq_sum, between_eq_sum, sum_comm]
  rfl

/-! ### Symmetrization of a pair list -/

/-- The symmetrization by the order of `c` on a pair list (def::thin: "use the direction from
the smaller to the larger colour, copying that entry to both positions"): a pair `(x, y)` with
`c x < c y` gives `(x, y)` and `(y, x)`, a tie gives `(x, y)`, a pair with `c x > c y` gives
nothing. -/
def symPairs (c : Fin u → ℕ) (P : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  P.flatMap fun p =>
    if natCol c p.1 < natCol c p.2 then [p, p.swap]
    else if natCol c p.1 = natCol c p.2 then [p] else []

/-- The images of one pair in `symPairs`. -/
theorem mem_symImg {c : Fin u → ℕ} {p r : ℕ × ℕ} :
    r ∈ (if natCol c p.1 < natCol c p.2 then [p, p.swap]
      else if natCol c p.1 = natCol c p.2 then [p] else []) ↔
      (r = p ∧ natCol c p.1 ≤ natCol c p.2) ∨ (r = p.swap ∧ natCol c p.1 < natCol c p.2) := by
  split_ifs with h1 h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨h, h1.le⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr h
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      exact Or.inl ⟨h, h2.le⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact h
      · exact absurd h h1
  · simp only [List.not_mem_nil, false_iff, not_or, not_and]
    exact ⟨fun _ h => by omega, fun _ h => h1 h⟩

/-- The symmetrized pair list lists the ones of `symBy c U`. -/
theorem PairsOf.symPairs {U : Mat u} {P : List (ℕ × ℕ)} (h : PairsOf U P) (c : Fin u → ℕ) :
    PairsOf (symBy c U) (BlocksMachine.symPairs c P) := by
  obtain ⟨hnd, hmem⟩ := h
  refine ⟨List.nodup_flatMap.2 ⟨fun p _ => ?_, ?_⟩, fun r => ?_⟩
  · split_ifs with h1 h2
    · refine List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩
      simp only [List.mem_singleton]
      intro e
      have : p.1 = p.2 := (Prod.ext_iff.1 e).1
      rw [this] at h1
      exact lt_irrefl _ h1
    · exact List.nodup_singleton _
    · exact List.nodup_nil
  · refine hnd.imp fun {p q} hpq => ?_
    simp only [Function.onFun, List.disjoint_left]
    intro r hp hq
    rw [mem_symImg] at hp hq
    rcases hp with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hq with ⟨e, h2⟩ | ⟨e, h2⟩
    · exact hpq e
    · rw [e] at h1; simp at h1; omega
    · rw [← e] at h2; simp at h2; omega
    · exact hpq (Prod.swap_injective e)
  · simp only [BlocksMachine.symPairs, List.mem_flatMap, mem_symImg]
    constructor
    · rintro ⟨p, hp, (⟨e, h1⟩ | ⟨e, h1⟩)⟩
      · obtain ⟨x, y, hxy, rfl⟩ := (hmem p).1 hp
        subst e
        refine ⟨x, y, ?_, rfl⟩
        rw [natCol_val, natCol_val] at h1
        unfold symBy
        rcases h1.lt_or_eq with h | h
        · rw [ite_eq_left h]; exact hxy
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hxy
      · obtain ⟨x, y, hxy, rfl⟩ := (hmem p).1 hp
        subst e
        refine ⟨y, x, ?_, rfl⟩
        rw [natCol_val, natCol_val] at h1
        unfold symBy
        rw [ite_eq_right (by omega), ite_eq_left h1]; exact hxy
    · rintro ⟨x, y, hxy, rfl⟩
      unfold symBy at hxy
      by_cases h1 : c x < c y
      · rw [ite_eq_left h1] at hxy
        exact ⟨(x.val, y.val), (hmem _).2 ⟨x, y, hxy, rfl⟩,
          Or.inl ⟨rfl, by rw [natCol_val, natCol_val]; exact h1.le⟩⟩
      · rw [ite_eq_right h1] at hxy
        by_cases h2 : c y < c x
        · rw [ite_eq_left h2] at hxy
          exact ⟨(y.val, x.val), (hmem _).2 ⟨y, x, hxy, rfl⟩,
            Or.inr ⟨rfl, by rw [natCol_val, natCol_val]; exact h2⟩⟩
        · rw [ite_eq_right h2] at hxy
          exact ⟨(x.val, y.val), (hmem _).2 ⟨x, y, hxy, rfl⟩,
            Or.inl ⟨rfl, by rw [natCol_val, natCol_val]; omega⟩⟩

end Functional

end GraphLinear.BlocksMachine
