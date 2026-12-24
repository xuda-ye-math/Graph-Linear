import GraphLinear.Blocks.Thin
import GraphLinear.Blocks.Cut

/-!
# Counted quantities of the operations on blocks

The running times of refinement lem::monotone, lem::thin and lem::cut as counts on `u` active
points with `h` ones: the rounds are charged `size = u + h + 1` each; a change of blocks is
charged the ones it reads and the positions of the segments it complements or clears; the
symmetrization is charged the ones it reads and writes. The counts of `Thin` and `Cut` are at
most `11 (u + h + 1)` and `(5t + 9) (u + h + 1)`.
-/

namespace GraphLinear.Blocks

open Finset

variable {n : ℕ}

/-- The size `u + h + 1` of an instance: `u` active points, `h` ones. -/
def size (M : Mat n) (S : Finset (Fin n)) : ℕ := #S + onesOn M S + 1

/-- refinement lem::monotone, the counted quantity: `k` rounds on the same matrix are charged `k`
times its size. -/
def roundsCount (M : Mat n) (S : Finset (Fin n)) (k : ℕ) : ℕ := k * size M S


/-- The bit of the first change of `Thin`: `thinR = J ⊕ thinBitR`. Its ones are the positions
of the complemented column segments. -/
def thinBitR (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) : Mat n := fun x y =>
  maj (cellOn S c x) fun z => J z y

/-- The bit of the second change of `Thin`: `thinU = thinR ⊕ thinBitU`. Its ones are the
positions of the complemented row segments. -/
def thinBitU (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) : Mat n := fun x y =>
  maj (cellOn S (round J S c) y) fun z => thinR J S c x z

/-- The bit of the first step of `Cut`: `cutR = A ⊕ cutBitR`. -/
def cutBitR (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) : Mat n := fun x y =>
  maj (cellOn S (roundsOn A S c t) y) fun z => A x z

theorem onesOn_thinBitR_le (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) :
    onesOn (thinBitR J S c) S ≤ 2 * onesOn J S := by
  rw [onesOn_eq_sum_col, onesOn_eq_sum_col, mul_sum]
  exact sum_le_sum fun y _ => card_filter_maj_cells_le (isUnionOn_self S c) fun x => J x y

theorem onesOn_thinBitU_le (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) :
    onesOn (thinBitU J S c) S ≤ 2 * onesOn J S := by
  have h1 : onesOn (thinBitU J S c) S ≤ 2 * onesOn (thinR J S c) S := by
    unfold onesOn
    rw [mul_sum]
    exact sum_le_sum fun x _ =>
      card_filter_maj_cells_le (isUnionOn_self S (round J S c)) fun y => thinR J S c x y
  have h2 := onesOn_thinR_le J S c
  omega

theorem onesOn_cutBitR_le (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) :
    onesOn (cutBitR A S c t) S ≤ 2 * onesOn A S := by
  unfold onesOn
  rw [mul_sum]
  exact sum_le_sum fun x _ =>
    card_filter_maj_cells_le (isUnionOn_self S (roundsOn A S c t)) fun y => A x y

/-- refinement lem::cut, first step: `h(R) ≤ h(A)`. -/
theorem onesOn_cutR_le (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) :
    onesOn (cutR A S c t) S ≤ onesOn A S :=
  sum_le_sum fun x _ => card_filter_cutR_le A (isUnionOn_self S c) t x

/-- The cleared positions are ones of `R`. -/
theorem onesOn_cutFull_le (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) :
    onesOn (cutFull A S c t) S ≤ onesOn A S := by
  refine le_trans (sum_le_sum fun x _ => card_le_card fun y hy => ?_) (onesOn_cutR_le A S c t)
  rw [mem_rowOn] at hy ⊢
  exact ⟨hy.1, of_decide_eq_true hy.2 y (self_mem_cellOn _ hy.1)⟩

/-- **refinement lem::thin, the counted quantity**: two rounds on `J`; the first change reads the
ones of `J` and enumerates the complemented column segments; the second change reads the ones of
`R` and enumerates the complemented row segments; the symmetrization reads the ones of `U` and
writes the ones of the output. -/
def thinCount (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) : ℕ :=
  roundsCount J S 2 + (onesOn J S + onesOn (thinBitR J S c) S) +
    (onesOn (thinR J S c) S + onesOn (thinBitU J S c) S) +
    (onesOn (thinU J S c) S + onesOn (thin J S c) S)

/-- **refinement lem::thin, the cost**: "the operation takes `O(u + h)` time", as a count: at most
`11 (u + h + 1)`. No symmetry is needed. -/
theorem thinCount_le (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) :
    thinCount J S c ≤ 11 * size J S := by
  have h1 := onesOn_thinBitR_le J S c
  have h2 := onesOn_thinBitU_le J S c
  have h3 := onesOn_thinR_le J S c
  have h4 := onesOn_thinU_le J S c
  have h5 := onesOn_thin_le J S c
  unfold thinCount roundsCount size
  omega

/-- **refinement lem::cut, the counted quantity**: `5t + 1` rounds on `A`; the first step reads the
ones of `A` and enumerates the complemented row segments; the second reads the ones of `R` and
clears the full segments; the symmetrization reads the ones of `R'` and writes the output. -/
def cutCount (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) : ℕ :=
  roundsCount A S (5 * t + 1) + (onesOn A S + onesOn (cutBitR A S c t) S) +
    (onesOn (cutR A S c t) S + onesOn (cutFull A S c t) S) +
    (onesOn (cutC A S c t) S + onesOn (cut A S c t) S)

/-- **refinement lem::cut, the cost**: "the operation costs `O(t (u + h))`", as a count: at most
`(5t + 9) (u + h + 1)`. No symmetry is needed. -/
theorem cutCount_le (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) :
    cutCount A S c t ≤ (5 * t + 9) * size A S := by
  have h1 := onesOn_cutBitR_le A S c t
  have h2 := onesOn_cutR_le A S c t
  have h3 := onesOn_cutFull_le A S c t
  have h4 := onesOn_cutC_le A S c t
  have h5 := onesOn_cut_le A S c t
  have h6 : (5 * t + 9) * size A S = (5 * t + 1) * size A S + 8 * size A S := by ring
  rw [h6]
  unfold cutCount roundsCount
  have h7 : size A S = #S + onesOn A S + 1 := rfl
  omega

/-- refinement lem::cut, the cost for `t ≥ 1`: at most `14 t (u + h + 1)`. -/
theorem cutCount_le_mul (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) {t : ℕ} (ht : 1 ≤ t) :
    cutCount A S c t ≤ 14 * t * size A S :=
  (cutCount_le A S c t).trans (Nat.mul_le_mul_right _ (by omega))

/-- The size of the output of `Thin` (refinement lem::thin). -/
theorem size_thin_le (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) :
    size (thin J S c) S ≤ 2 * size J S := by
  have := onesOn_thin_le J S c
  unfold size
  omega

/-- The size of the output of `Cut` (refinement lem::cut). -/
theorem size_cut_le (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) :
    size (cut A S c t) S ≤ 2 * size A S := by
  have := onesOn_cut_le A S c t
  unfold size
  omega

end GraphLinear.Blocks
