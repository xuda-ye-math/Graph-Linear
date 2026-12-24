import GraphLinear.Blocks.Majority

/-!
# The operation Cut

refinement def::cut and lem::cut: on the snapshots `Q_t` and `Q_{5t}` of the rounds on `A`, the
row segments of the `Q_t` cells are complemented by their majority, the full segments of the
`Q_{5t}` cells are cleared, and the result is symmetrized by the order of `Q_{5t+1}`. The output
differs from `A` by block changes on `Q_{5t+1}`, has at most twice the ones of `A`, vanishes on
constant blocks of `Q_t` cells, and at most doubles the edges across a union of starting
cells.
-/

namespace GraphLinear.Blocks

open Finset

variable {n : ℕ}

/-- def::cut, step 1: "in each row complement the entries in each `Q_t` cell where at least half
the entries are ones": `R_xy = A_xy ⊕ maj_{z ∈ Q_t(y)} A_xz`. -/
def cutR (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) : Mat n := fun x y =>
  xor (A x y) (maj (cellOn S (roundsOn A S c t) y) fun z => A x z)

/-- def::cut, step 2, the test: the `Q_{5t}` cell of `y` is completely filled in row `x` of
`R`. -/
def cutFull (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) (x y : Fin n) : Bool :=
  decide (∀ z ∈ cellOn S (roundsOn A S c (5 * t)) y, cutR A S c t x z = true)

/-- def::cut, step 2: "in each row of `R` replace the entries of each completely filled `Q_{5t}`
cell by zeros" (`R'`). -/
def cutC (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) : Mat n := fun x y =>
  cutR A S c t x y && !cutFull A S c t x y

/-- def::cut: `Cut(A, Q_0, t)` on the active set: the cleared matrix, symmetrized by the order of
`Q_{5t+1}`. The kept colours are `roundsOn A S c (5 * t + 1)`. "Both snapshots come from `A`
before either change." -/
def cut (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) : Mat n :=
  symBy (roundsOn A S c (5 * t + 1)) (cutC A S c t)

/-- **refinement lem::cut, the early change**: "the early change is determined by the source color
at `t + 1` and the target cell at `t`". No symmetry is needed. -/
theorem cutR_blockChange₂ (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) :
    BlockChange₂ S (roundsOn A S c (t + 1)) (roundsOn A S c t) A (cutR A S c t) := by
  intro x hx x' hx' y hy y' hy' h1 h2
  have h1' : round A S (roundsOn A S c t) x = round A S (roundsOn A S c t) x' := h1
  have key : ∀ a b a' b' : Bool, b = b' → xor a (xor a b) = xor a' (xor a' b') := by decide
  show xor (A x y) (xor (A x y) (maj (cellOn S (roundsOn A S c t) y) fun z => A x z)) =
    xor (A x' y') (xor (A x' y') (maj (cellOn S (roundsOn A S c t) y') fun z => A x' z))
  refine key _ _ _ _ ?_
  rw [← cellOn_congr h2, maj, maj, ← rowOn_filter_eq, ← rowOn_filter_eq,
    card_rowOn_cell_eq A (roundsOn A S c t) hx hx' h1']

/-- **refinement lem::cut, clearing is complementing**: "a cleared segment consists of ones only, so
clearing is complementing": `R'_xy = R_xy ⊕ full(x, Q_{5t}(y))`. -/
theorem cutC_eq_xor (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) (x : Fin n)
    {y : Fin n} (hy : y ∈ S) :
    cutC A S c t x y = xor (cutR A S c t x y) (cutFull A S c t x y) := by
  unfold cutC
  by_cases hf : cutFull A S c t x y = true
  · have hR : cutR A S c t x y = true := of_decide_eq_true hf y (self_mem_cellOn _ hy)
    rw [hf, hR]
    rfl
  · have hf' : cutFull A S c t x y = false := by simpa using hf
    rw [hf']
    cases cutR A S c t x y <;> rfl

/-- **refinement lem::cut, the late change**: "the late count in `R` is determined by the count in
`A` and that change": the bit `full(x, Q_{5t}(y))` is a function of `(Q_{5t+1}(x), Q_{5t}(y))`. -/
theorem cutFull_congr (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) {x x' y y' : Fin n}
    (hx : x ∈ S) (hx' : x' ∈ S) (hy : y ∈ S)
    (h1 : roundsOn A S c (5 * t + 1) x = roundsOn A S c (5 * t + 1) x')
    (h2 : roundsOn A S c (5 * t) y = roundsOn A S c (5 * t) y') :
    cutFull A S c t x y = cutFull A S c t x' y' := by
  have hC1 := cutR_blockChange₂ A S c t
  have h1' : round A S (roundsOn A S c (5 * t)) x = round A S (roundsOn A S c (5 * t)) x' := h1
  have hxt : roundsOn A S c (t + 1) x = roundsOn A S c (t + 1) x' :=
    roundsOn_refinesOn A S c (by omega : t + 1 ≤ 5 * t + 1) x hx x' hx' h1
  have hfull : ∀ w, cutFull A S c t w y =
      decide (#((cellOn S (roundsOn A S c (5 * t)) y).filter fun z => cutR A S c t w z = true) =
        #(cellOn S (roundsOn A S c (5 * t)) y)) := by
    intro w
    unfold cutFull
    exact decide_eq_decide.2 card_filter_eq_iff.symm
  have hR : ∀ w ∈ S, roundsOn A S c (t + 1) w = roundsOn A S c (t + 1) x →
      ∀ z ∈ cellOn S (roundsOn A S c (5 * t)) y,
        cutR A S c t w z = xor (A w z) (xor (A x y) (cutR A S c t x y)) := by
    intro w hw hwx z hz
    have hzt : roundsOn A S c t z = roundsOn A S c t y :=
      roundsOn_refinesOn A S c (by omega : t ≤ 5 * t) z (mem_cellOn.1 hz).1 y hy
        (mem_cellOn.1 hz).2
    have h3 := hC1 w hw x hx z (mem_cellOn.1 hz).1 y hy hwx hzt
    have key : ∀ a b d : Bool, xor a b = d → b = xor a d := by decide
    exact key _ _ _ h3
  have hcard : ∀ w ∈ S, roundsOn A S c (t + 1) w = roundsOn A S c (t + 1) x →
      #((cellOn S (roundsOn A S c (5 * t)) y).filter fun z => cutR A S c t w z = true) =
        if xor (A x y) (cutR A S c t x y) = true then
          #(cellOn S (roundsOn A S c (5 * t)) y) -
            #((rowOn A S w).filter (roundsOn A S c (5 * t) · = roundsOn A S c (5 * t) y))
        else #((rowOn A S w).filter (roundsOn A S c (5 * t) · = roundsOn A S c (5 * t) y)) := by
    intro w hw hwx
    have he : ((cellOn S (roundsOn A S c (5 * t)) y).filter fun z => cutR A S c t w z = true) =
        (cellOn S (roundsOn A S c (5 * t)) y).filter fun z =>
          xor (A w z) (xor (A x y) (cutR A S c t x y)) = true :=
      filter_congr fun z hz => by rw [hR w hw hwx z hz]
    rw [he, card_filter_xor_const, rowOn_filter_eq]
  have hy'eq : cutFull A S c t x' y' = cutFull A S c t x' y := by
    unfold cutFull
    rw [cellOn_congr h2]
  rw [hy'eq, hfull x, hfull x', hcard x hx rfl, hcard x' hx' hxt.symm,
    card_rowOn_cell_eq A (roundsOn A S c (5 * t)) hx hx' h1']

/-- **refinement lem::cut, both changes**: "the last colors determine both bits": the cleared matrix
differs from `A` by a bit that is a function of `(Q_{5t+1}(x), Q_{5t}(y))`. No symmetry is needed.
-/
theorem cutC_blockChange₂ (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) :
    BlockChange₂ S (roundsOn A S c (5 * t + 1)) (roundsOn A S c (5 * t)) A (cutC A S c t) := by
  intro x hx x' hx' y hy y' hy' h1 h2
  rw [cutC_eq_xor A S c t x hy, cutC_eq_xor A S c t x' hy']
  have hb := cutR_blockChange₂ A S c t x hx x' hx' y hy y' hy'
    (roundsOn_refinesOn A S c (by omega : t + 1 ≤ 5 * t + 1) x hx x' hx' h1)
    (roundsOn_refinesOn A S c (by omega : t ≤ 5 * t) y hy y' hy' h2)
  have hf := cutFull_congr A S c t hx hx' hy h1 h2
  have key : ∀ a r m a' r' m' : Bool, xor a r = xor a' r' → m = m' →
      xor a (xor r m) = xor a' (xor r' m') := by decide
  exact key _ _ _ _ _ _ hb hf

theorem cutC_blockChange (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) :
    BlockChange S (roundsOn A S c (5 * t + 1)) A (cutC A S c t) :=
  (cutC_blockChange₂ A S c t).mono (RefinesOn.refl S _)
    (round_refinesOn A S (roundsOn A S c (5 * t)))

/-- **refinement lem::cut, symmetry**: the output of `Cut` is symmetric. -/
theorem cut_isSymmOn {A : Mat n} {S : Finset (Fin n)} (hA : IsSymmOn A S) (c : Fin n → ℕ)
    (t : ℕ) : IsSymmOn (cut A S c t) S :=
  symBy_isSymmOn (tie_of_blockChange hA (cutC_blockChange A S c t))

/-- **refinement lem::cut, block changes**: "it changes only blocks of the last colours": `A
~_{Q_{5t+1}} E`. -/
theorem cut_blockChange {A : Mat n} {S : Finset (Fin n)} (hA : IsSymmOn A S) (c : Fin n → ℕ)
    (t : ℕ) : BlockChange S (roundsOn A S c (5 * t + 1)) A (cut A S c t) :=
  symBy_blockChange hA (cutC_blockChange A S c t)

/-! ### refinement lem::cut: the number of ones -/

/-- The first step on a union of starting cells: "the first step does not increase the number of
ones" in the part of a row inside a union of cells of `Q_0` (hence of `Q_t`). -/
theorem card_filter_cutR_le (A : Mat n) {S Y : Finset (Fin n)} {c : Fin n → ℕ}
    (hY : IsUnionOn S c Y) (t : ℕ) (x : Fin n) :
    #(rowOn (cutR A S c t) Y x) ≤ #(rowOn A Y x) :=
  card_filter_xor_maj_cells_le (hY.roundsOn A t) fun y => A x y

/-- The second step: "the second only removes entries". -/
theorem cutR_of_cutC {A : Mat n} {S : Finset (Fin n)} {c : Fin n → ℕ} {t : ℕ} {x y : Fin n}
    (h : cutC A S c t x y = true) : cutR A S c t x y = true := by
  unfold cutC at h
  revert h
  cases cutR A S c t x y <;> simp

theorem card_filter_cutC_le (A : Mat n) {S Y : Finset (Fin n)} {c : Fin n → ℕ}
    (hY : IsUnionOn S c Y) (t : ℕ) (x : Fin n) :
    #(rowOn (cutC A S c t) Y x) ≤ #(rowOn A Y x) :=
  (card_le_card fun y hy => by
    rw [mem_rowOn] at hy ⊢
    exact ⟨hy.1, cutR_of_cutC hy.2⟩).trans (card_filter_cutR_le A hY t x)

/-- Directed form: for every set `X` of rows and every union `Y` of starting cells, the
cleared matrix has at most as many ones in `X × Y` as `A`. -/
theorem between_cutC_le (A : Mat n) {S Y : Finset (Fin n)} {c : Fin n → ℕ}
    (hY : IsUnionOn S c Y) (t : ℕ) (X : Finset (Fin n)) :
    between (cutC A S c t) X Y ≤ between A X Y := by
  rw [between_eq_sum_row, between_eq_sum_row]
  exact sum_le_sum fun x _ => card_filter_cutC_le A hY t x

/-- The cleared matrix has at most the ones of `A`: `h(R') ≤ h(A)`. -/
theorem onesOn_cutC_le (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) :
    onesOn (cutC A S c t) S ≤ onesOn A S := by
  rw [onesOn_eq_between, onesOn_eq_between]
  exact between_cutC_le A (isUnionOn_self S c) t S

/-- **refinement lem::cut, the number of ones**: the operation "gives at most `2h` ones". No
symmetry is needed. -/
theorem onesOn_cut_le (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) :
    onesOn (cut A S c t) S ≤ 2 * onesOn A S :=
  (onesOn_symBy_le _ _ S).trans (Nat.mul_le_mul_left 2 (onesOn_cutC_le A S c t))

/-! ### refinement lem::cut: constant blocks vanish -/

/-- Directed form: if row `x` of `A` is constant on the `Q_t` cell of `y`, the entry `(x, y)`
"vanishes already at the first step". -/
theorem cutC_eq_false_of_const (A : Mat n) {S : Finset (Fin n)} (c : Fin n → ℕ) (t : ℕ)
    (x : Fin n) {y : Fin n} (hy : y ∈ S) {β : Bool}
    (h : ∀ y' ∈ cellOn S (roundsOn A S c t) y, A x y' = β) : cutC A S c t x y = false := by
  have hm : maj (cellOn S (roundsOn A S c t) y) (fun z => A x z) = β :=
    maj_of_const ⟨y, self_mem_cellOn _ hy⟩ h
  have hR : cutR A S c t x y = false := by
    show xor (A x y) (maj (cellOn S (roundsOn A S c t) y) fun z => A x z) = false
    rw [hm, h y (self_mem_cellOn _ hy)]
    cases β <;> rfl
  unfold cutC
  rw [hR]
  rfl

/-- **refinement lem::cut, constant blocks**: "between any pair of cells at round `t` with constant
adjacency in `A`, the output is zero" (`C = C'` allowed; both directions vanish). -/
theorem cut_eq_false_of_const {A : Mat n} {S : Finset (Fin n)} (hA : IsSymmOn A S)
    (c : Fin n → ℕ) (t : ℕ) {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) {β : Bool}
    (h : ∀ x' ∈ cellOn S (roundsOn A S c t) x, ∀ y' ∈ cellOn S (roundsOn A S c t) y,
      A x' y' = β) : cut A S c t x y = false :=
  symBy_eq_false (cutC_eq_false_of_const A c t x hy (h x (self_mem_cellOn _ hx)))
    (cutC_eq_false_of_const A c t y hx fun x' hx' => by
      rw [hA y hy x' (mem_cellOn.1 hx').1]
      exact h x' hx' y (self_mem_cellOn _ hy))

/-! ### refinement lem::cut: the boundary of a union of starting cells -/

/-- **refinement lem::cut, the boundary**: "for every union `Y` of starting cells, the number of
output edges across `Y` is at most twice the input number" (ordered pairs `(x, y)` with `x ∈ Y`, `y
∈ S \ Y`; each `Q_t` cell lies inside or outside `Y`, the bound on the ones applies to both
directions, and the symmetrization "uses at most both directed crossing lists"). -/
theorem crossing_cut_le {A : Mat n} {S : Finset (Fin n)} (hA : IsSymmOn A S) {c : Fin n → ℕ}
    {Y : Finset (Fin n)} (hY : IsUnionOn S c Y) (t : ℕ) :
    crossing (cut A S c t) S Y ≤ 2 * crossing A S Y := by
  have h1 := between_symBy_le (roundsOn A S c (5 * t + 1)) (cutC A S c t) Y (S \ Y)
  have h2 := between_cutC_le A hY.sdiff t Y
  have h3 := between_cutC_le A hY t (S \ Y)
  have h4 : between A (S \ Y) Y = between A Y (S \ Y) := between_swap hA sdiff_subset hY.1
  unfold crossing cut
  omega


/-- The first change of `Cut` on the segment of a `Q_t` cell. -/
theorem cutR_of_mem_cellOn (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (t : ℕ) (u : Fin n)
    {v z : Fin n} (hz : z ∈ cellOn S (roundsOn A S c t) v) :
    cutR A S c t u z = xor (A u z) (maj (cellOn S (roundsOn A S c t) v) fun y => A u y) := by
  show xor (A u z) (maj (cellOn S (roundsOn A S c t) z) fun y => A u y) = _
  rw [cellOn_congr (mem_cellOn.1 hz).2]


/-- An edge of the output of `Cut` is an entry one of the cleared directed matrix in one of the
two directions (the "chosen direction" of the proof of lem::small). -/
theorem cutC_of_offDiag_cut {A : Mat n} {S : Finset (Fin n)} {c : Fin n → ℕ} {t : ℕ}
    {x y : Fin n} (h : (offDiag (cut A S c t)).Adj x y) :
    cutC A S c t x y = true ∨ cutC A S c t y x = true := by
  rcases ((offDiag_adj _ x y).1 h).2 with h1 | h1
  · rcases symBy_eq_or (roundsOn A S c (5 * t + 1)) (cutC A S c t) x y with h2 | h2
    · exact Or.inl (by rw [← h2]; exact h1)
    · exact Or.inr (by rw [← h2]; exact h1)
  · rcases symBy_eq_or (roundsOn A S c (5 * t + 1)) (cutC A S c t) y x with h2 | h2
    · exact Or.inr (by rw [← h2]; exact h1)
    · exact Or.inl (by rw [← h2]; exact h1)

end GraphLinear.Blocks
