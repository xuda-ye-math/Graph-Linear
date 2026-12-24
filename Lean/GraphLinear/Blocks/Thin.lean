import GraphLinear.Blocks.Majority

/-!
# The operation Thin

refinement def::thin and lem::thin: two changes of majority, the first on the column segments of
the cells of `Q`, the second on the row segments of the cells of `Q⁺`, symmetrized by the order
of `Q⁺⁺`. The output differs from `J` by block changes on `Q⁺⁺`, has at most twice the ones of
`J`, and its degree at `x` is at most `4 max_{y ∈ Q(x)} |N_J(x) △ N_J(y)|`.
-/

namespace GraphLinear.Blocks

open Finset

variable {n : ℕ}

/-- def::thin: the first change, `R_xy = J_xy ⊕ maj_{z ∈ Q(x)} J_zy` (each column is complemented
on every cell where at least half of its entries are ones). -/
def thinR (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) : Mat n := fun x y =>
  xor (J x y) (maj (cellOn S c x) fun z => J z y)

/-- def::thin: the second change, `U_xy = R_xy ⊕ maj_{z ∈ Q⁺(y)} R_xz` (each row of `R` is
complemented on every cell of `Q⁺`, the round on `J`, where at least half of its entries are
ones). -/
def thinU (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) : Mat n := fun x y =>
  xor (thinR J S c x y) (maj (cellOn S (round J S c) y) fun z => thinR J S c x z)

/-- def::thin: `Thin(J, Q)` on the active set: the second change, symmetrized by the order of
`Q⁺⁺`. The kept colours are `roundsOn J S c 2`. -/
def thin (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) : Mat n :=
  symBy (roundsOn J S c 2) (thinU J S c)

/-- The quantity of lem::thin: `z_x = max_{y ∈ Q(x)} |N_J(x) △ N_J(y)|`. -/
def rowDiffOn (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (x : Fin n) : ℕ :=
  (cellOn S c x).sup fun y => #(symmDiff (rowOn J S x) (rowOn J S y))

/-- The distance of two rows: the positions where they differ. -/
theorem card_symmDiff_rowOn (M : Mat n) (S : Finset (Fin n)) (x x' : Fin n) :
    #(symmDiff (rowOn M S x) (rowOn M S x')) = #(S.filter fun y => M x y ≠ M x' y) := by
  congr 1
  ext y
  simp only [mem_symmDiff, mem_rowOn, mem_filter]
  cases M x y <;> cases M x' y <;> simp

theorem rowDiffOn_eq (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (x : Fin n) :
    rowDiffOn J S c x = (cellOn S c x).sup fun x' => #(S.filter fun y => J x y ≠ J x' y) := by
  unfold rowDiffOn
  exact sup_congr rfl fun y _ => card_symmDiff_rowOn J S x y

/-- The maximum over a finer cell is smaller: for `P` finer than `Q`, `z_x(P) ≤ z_x(Q)` (the
form in which disparity lem::up and components lem::active use lem::thin: "for every colouring
`P` finer than `Q₁`"). -/
theorem rowDiffOn_mono (J : Mat n) {S : Finset (Fin n)} {p q : Fin n → ℕ} (h : RefinesOn S p q)
    {x : Fin n} (hx : x ∈ S) : rowDiffOn J S p x ≤ rowDiffOn J S q x :=
  sup_mono (cellOn_subset_cellOn h hx)

/-- **refinement lem::thin, the first bit**: "the bit used to obtain `R` is determined by `Q(x),
Q⁺(y)`": the first majority is `[2 |N_J(y) ∩ Q(x)| ≥ |Q(x)|]` by the symmetry of `J`, and the count
is read from `Q⁺(y)` by `round_eq_iff`. -/
theorem thinR_blockChange₂ {J : Mat n} {S : Finset (Fin n)} (hJ : IsSymmOn J S)
    (c : Fin n → ℕ) : BlockChange₂ S c (round J S c) J (thinR J S c) := by
  intro x hx x' hx' y hy y' hy' h1 h2
  have key : ∀ a b a' b' : Bool, b = b' → xor a (xor a b) = xor a' (xor a' b') := by decide
  show xor (J x y) (xor (J x y) (maj (cellOn S c x) fun z => J z y)) =
    xor (J x' y') (xor (J x' y') (maj (cellOn S c x') fun z => J z y'))
  refine key _ _ _ _ ?_
  rw [cellOn_congr h1]
  have hcount : ∀ w ∈ S, ((cellOn S c x').filter fun z => J z w = true) =
      (rowOn J S w).filter (c · = c x') := by
    intro w hw
    rw [rowOn_filter_eq]
    exact filter_congr fun z hz => by rw [hJ z (mem_cellOn.1 hz).1 w hw]
  rw [maj, maj, hcount y hy, hcount y' hy', card_rowOn_cell_eq J c hy hy' h2]

/-- **refinement lem::thin, the second bit**: "the bit used to obtain `U` is determined by `Q⁺⁺(x),
Q⁺(y)`, since the first change is constant along that part of the row": on the segment `Q⁺(y)` of
row `x` the count of `R` is `|N_J(x) ∩ Q⁺(y)|` or its complement (`thinR_blockChange₂`), and that
count is read from `Q⁺⁺(x)`. -/
theorem thinU_blockChange₂ {J : Mat n} {S : Finset (Fin n)} (hJ : IsSymmOn J S)
    (c : Fin n → ℕ) : BlockChange₂ S (roundsOn J S c 2) (round J S c) J (thinU J S c) := by
  intro x hx x' hx' y hy y' hy' h1 h2
  have hT1 := thinR_blockChange₂ hJ c
  have h1' : round J S (round J S c) x = round J S (round J S c) x' := h1
  have hx1 : round J S c x = round J S c x' := round_refinesOn J S (round J S c) x hx x' hx' h1'
  have hx0 : c x = c x' := round_refinesOn J S c x hx x' hx' hx1
  have hb : xor (J x y) (thinR J S c x y) = xor (J x' y') (thinR J S c x' y') :=
    hT1 x hx x' hx' y hy y' hy' hx0 h2
  have hm : maj (cellOn S (round J S c) y) (fun z => thinR J S c x z) =
      maj (cellOn S (round J S c) y') (fun z => thinR J S c x' z) := by
    rw [← cellOn_congr h2]
    have hR : ∀ w ∈ S, c w = c x → ∀ z ∈ cellOn S (round J S c) y,
        thinR J S c w z = xor (J w z) (xor (J x y) (thinR J S c x y)) := by
      intro w hw hwx z hz
      have h3 := hT1 w hw x hx z (mem_cellOn.1 hz).1 y hy hwx (mem_cellOn.1 hz).2
      have key : ∀ a b d : Bool, xor a b = d → b = xor a d := by decide
      exact key _ _ _ h3
    have hcard : ∀ w ∈ S, c w = c x →
        #((cellOn S (round J S c) y).filter fun z => thinR J S c w z = true) =
          if xor (J x y) (thinR J S c x y) = true then
            #(cellOn S (round J S c) y) -
              #((rowOn J S w).filter (round J S c · = round J S c y))
          else #((rowOn J S w).filter (round J S c · = round J S c y)) := by
      intro w hw hwx
      have he : ((cellOn S (round J S c) y).filter fun z => thinR J S c w z = true) =
          (cellOn S (round J S c) y).filter fun z =>
            xor (J w z) (xor (J x y) (thinR J S c x y)) = true :=
        filter_congr fun z hz => by rw [hR w hw hwx z hz]
      rw [he, card_filter_xor_const, rowOn_filter_eq]
    rw [maj, maj, hcard x hx rfl, hcard x' hx' hx0.symm,
      card_rowOn_cell_eq J (round J S c) hx hx' h1']
  have key : ∀ a r m a' r' m' : Bool, xor a r = xor a' r' → m = m' →
      xor a (xor r m) = xor a' (xor r' m') := by decide
  exact key _ _ _ _ _ _ hb hm

/-- The second change is a block change on `Q⁺⁺`. -/
theorem thinU_blockChange {J : Mat n} {S : Finset (Fin n)} (hJ : IsSymmOn J S) (c : Fin n → ℕ) :
    BlockChange S (roundsOn J S c 2) J (thinU J S c) :=
  (thinU_blockChange₂ hJ c).mono (RefinesOn.refl S _) (round_refinesOn J S (round J S c))

/-- **refinement lem::thin, symmetry**: `Thin(J, Q)` is symmetric. -/
theorem thin_isSymmOn {J : Mat n} {S : Finset (Fin n)} (hJ : IsSymmOn J S) (c : Fin n → ℕ) :
    IsSymmOn (thin J S c) S :=
  symBy_isSymmOn (tie_of_blockChange hJ (thinU_blockChange hJ c))

/-- **refinement lem::thin, block changes**: "the output differs from `J` only by block changes on
`Q⁺⁺`". -/
theorem thin_blockChange {J : Mat n} {S : Finset (Fin n)} (hJ : IsSymmOn J S) (c : Fin n → ℕ) :
    BlockChange S (roundsOn J S c 2) J (thin J S c) :=
  symBy_blockChange hJ (thinU_blockChange hJ c)

/-! ### refinement lem::thin: the number of ones -/

/-- The first change, column by column: the weight of a column does not increase. -/
theorem card_colOn_thinR_le (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (y : Fin n) :
    #(colOn (thinR J S c) S y) ≤ #(colOn J S y) :=
  card_filter_xor_maj_cells_le (isUnionOn_self S c) fun x => J x y

/-- The first change does not increase the ones: `h(R) ≤ h(J)`. -/
theorem onesOn_thinR_le (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) :
    onesOn (thinR J S c) S ≤ onesOn J S := by
  rw [onesOn_eq_sum_col, onesOn_eq_sum_col]
  exact sum_le_sum fun y _ => card_colOn_thinR_le J S c y

/-- The second change, row by row: "the second change cannot increase" the row weight. -/
theorem mdegOn_thinU_le (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (x : Fin n) :
    mdegOn (thinU J S c) S x ≤ mdegOn (thinR J S c) S x :=
  card_filter_xor_maj_cells_le (isUnionOn_self S (round J S c)) fun y => thinR J S c x y

/-- The second change does not increase the ones: `h(U) ≤ h(R)`. -/
theorem onesOn_thinU_le (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) :
    onesOn (thinU J S c) S ≤ onesOn (thinR J S c) S :=
  sum_le_sum fun x _ => mdegOn_thinU_le J S c x

/-- **refinement lem::thin, the number of ones**: "it has at most `2h` nonzero entries if `J` has
`h`". No symmetry is needed. -/
theorem onesOn_thin_le (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) :
    onesOn (thin J S c) S ≤ 2 * onesOn J S :=
  (onesOn_symBy_le _ _ S).trans
    (Nat.mul_le_mul_left 2 ((onesOn_thinU_le J S c).trans (onesOn_thinR_le J S c)))

/-! ### refinement lem::thin: the degree -/

/-- **refinement lem::thin, the row weight**: the row weight of `R` at `x` is at most `2 z_x` (the
averaging argument on the rows of `J` and the cells of `Q`). No symmetry is needed. -/
theorem mdegOn_thinR_le (J : Mat n) {S : Finset (Fin n)} (c : Fin n → ℕ) {x : Fin n}
    (hx : x ∈ S) : mdegOn (thinR J S c) S x ≤ 2 * rowDiffOn J S c x := by
  rw [rowDiffOn_eq]
  exact card_filter_xor_maj_le_two_sup J c hx

/-- **refinement lem::thin, two columns of one cell**: "two columns in the same `Q⁺` cell have the
same distance in `R` as in `J`", entry by entry: the first change applies the same vector to both.
-/
theorem thinR_col_xor {J : Mat n} {S : Finset (Fin n)} (hJ : IsSymmOn J S) (c : Fin n → ℕ)
    {y y' : Fin n} (hy : y ∈ S) (hy' : y' ∈ S) (h : round J S c y = round J S c y') {z : Fin n}
    (hz : z ∈ S) :
    xor (thinR J S c z y) (thinR J S c z y') = xor (J z y) (J z y') := by
  have key : ∀ a b a' b' : Bool, xor a b = xor a' b' → xor b b' = xor a a' := by decide
  exact key _ _ _ _ (thinR_blockChange₂ hJ c z hz z hz y hy y' hy' rfl h)

/-- **refinement lem::thin, the column weight**: "applying the averaging argument to columns bounds
the column weight of `U` by twice the same maximum": the column weight of `U` at `y` is at most `2
z_y` (the averaging argument on the columns of `R` and the cells of `Q⁺`, then `thinR_col_xor`, the
symmetry of `J`, and `Q⁺(y) ⊆ Q(y)`). -/
theorem card_colOn_thinU_le {J : Mat n} {S : Finset (Fin n)} (hJ : IsSymmOn J S) (c : Fin n → ℕ)
    {y : Fin n} (hy : y ∈ S) : #(colOn (thinU J S c) S y) ≤ 2 * rowDiffOn J S c y := by
  have h1 := card_filter_xor_maj_le_two_sup (fun a b => thinR J S c b a) (round J S c) hy
  refine h1.trans (Nat.mul_le_mul_left 2 (Finset.sup_le fun y' hy' => ?_))
  rw [mem_cellOn] at hy'
  show #(S.filter fun x => thinR J S c x y ≠ thinR J S c x y') ≤ rowDiffOn J S c y
  have he : (S.filter fun x => thinR J S c x y ≠ thinR J S c x y') =
      S.filter fun x => J y x ≠ J y' x := by
    refine filter_congr fun x hx => ?_
    have h2 := thinR_col_xor hJ c hy hy'.1 hy'.2.symm hx
    rw [← hJ x hx y hy, ← hJ x hx y' hy'.1]
    have key : ∀ a b a' b' : Bool, xor a b = xor a' b' → (a ≠ b ↔ a' ≠ b') := by decide
    exact key _ _ _ _ h2
  rw [he, rowDiffOn_eq]
  exact le_sup (f := fun x' => #(S.filter fun x => J y x ≠ J x' x))
    (mem_cellOn.2 ⟨hy'.1, round_refinesOn J S c y' hy'.1 y hy hy'.2⟩)

/-- **refinement lem::thin, the degree** (the statement of the lemma): the degree of `Thin(J, Q)` at
`x` is at most `4 max_{y ∈ Q(x)} |N_J(x) △ N_J(y)|`. -/
theorem mdegOn_thin_le {J : Mat n} {S : Finset (Fin n)} (hJ : IsSymmOn J S) (c : Fin n → ℕ)
    {x : Fin n} (hx : x ∈ S) : mdegOn (thin J S c) S x ≤ 4 * rowDiffOn J S c x := by
  have h1 := mdegOn_symBy_le (roundsOn J S c 2) (thinU J S c) S x
  have h2 := mdegOn_thinU_le J S c x
  have h3 := mdegOn_thinR_le J c hx
  have h4 := card_colOn_thinU_le hJ c hx
  unfold thin
  omega

/-- lem::thin for every finer colouring (disparity lem::up, components lem::active): if `P`
is finer than `Q`, the degree of `Thin(J, P)` at `x` is at most `4 z_x(Q)`. -/
theorem mdegOn_thin_le_of_refinesOn {J : Mat n} {S : Finset (Fin n)} (hJ : IsSymmOn J S)
    {p q : Fin n → ℕ} (h : RefinesOn S p q) {x : Fin n} (hx : x ∈ S) :
    mdegOn (thin J S p) S x ≤ 4 * rowDiffOn J S q x :=
  (mdegOn_thin_le hJ p hx).trans (Nat.mul_le_mul_left 4 (rowDiffOn_mono J h hx))

end GraphLinear.Blocks
