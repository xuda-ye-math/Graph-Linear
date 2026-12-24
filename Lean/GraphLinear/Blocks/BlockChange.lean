import GraphLinear.Blocks.Round

/-!
# Block changes

refinement def::blocks: two matrices differ by block changes on a colouring if their entries
differ by a bit that depends only on the cells of the row and of the column, the diagonal
included. Rounds from a colouring finer than the cells of a block change have the same cells on
the two matrices (refinement lem::monotone, second part).
-/

namespace GraphLinear.Blocks

open Finset

variable {n : ℕ}

/-- Directed block changes: the entries of `M` and `M'` inside `S × S` differ by a bit that
depends only on the `cr`-cell of the row and the `cc`-cell of the column. (The two changes of
`Thin` and of `Cut` are of this kind for two different colourings.) -/
def BlockChange₂ (S : Finset (Fin n)) (cr cc : Fin n → ℕ) (M M' : Mat n) : Prop :=
  ∀ x ∈ S, ∀ x' ∈ S, ∀ y ∈ S, ∀ y' ∈ S, cr x = cr x' → cc y = cc y' →
    xor (M x y) (M' x y) = xor (M x' y') (M' x' y')

/-- def::blocks: `M` and `M'` differ by block changes on the cells of `c` inside `S`: "their
entries differ by a fixed bit on each pair of cells, including each diagonal block" (`x = y` is
allowed, so a diagonal block includes the diagonal). No symmetry is assumed: the same definition
serves for directed matrices, on ordered pairs of cells. -/
def BlockChange (S : Finset (Fin n)) (c : Fin n → ℕ) (M M' : Mat n) : Prop :=
  BlockChange₂ S c c M M'

theorem BlockChange₂.refl (S : Finset (Fin n)) (cr cc : Fin n → ℕ) (M : Mat n) :
    BlockChange₂ S cr cc M M := fun x _ x' _ y _ y' _ _ _ => by
  have key : ∀ a b : Bool, xor a a = xor b b := by decide
  exact key _ _

theorem BlockChange₂.symm {S : Finset (Fin n)} {cr cc : Fin n → ℕ} {M M' : Mat n}
    (h : BlockChange₂ S cr cc M M') : BlockChange₂ S cr cc M' M :=
  fun x hx x' hx' y hy y' hy' h1 h2 => by
    have key : ∀ a b a' b' : Bool, xor a b = xor a' b' → xor b a = xor b' a' := by decide
    exact key _ _ _ _ (h x hx x' hx' y hy y' hy' h1 h2)

theorem BlockChange₂.trans {S : Finset (Fin n)} {cr cc : Fin n → ℕ} {M M' M'' : Mat n}
    (h : BlockChange₂ S cr cc M M') (h' : BlockChange₂ S cr cc M' M'') :
    BlockChange₂ S cr cc M M'' :=
  fun x hx x' hx' y hy y' hy' h1 h2 => by
    have key : ∀ a b c a' b' c' : Bool, xor a b = xor a' b' → xor b c = xor b' c' →
        xor a c = xor a' c' := by decide
    exact key _ _ _ _ _ _ (h x hx x' hx' y hy y' hy' h1 h2) (h' x hx x' hx' y hy y' hy' h1 h2)

/-- A block change on coarser colourings is a block change on finer ones. -/
theorem BlockChange₂.mono {S : Finset (Fin n)} {pr pc qr qc : Fin n → ℕ} {M M' : Mat n}
    (h : BlockChange₂ S qr qc M M') (hr : RefinesOn S pr qr) (hc : RefinesOn S pc qc) :
    BlockChange₂ S pr pc M M' :=
  fun x hx x' hx' y hy y' hy' h1 h2 =>
    h x hx x' hx' y hy y' hy' (hr x hx x' hx' h1) (hc y hy y' hy' h2)

theorem BlockChange₂.subset {S T : Finset (Fin n)} {cr cc : Fin n → ℕ} {M M' : Mat n}
    (h : BlockChange₂ S cr cc M M') (hT : T ⊆ S) : BlockChange₂ T cr cc M M' :=
  fun x hx x' hx' y hy y' hy' => h x (hT hx) x' (hT hx') y (hT hy) y' (hT hy')

/-- A change by a bit that is a function of the two colours is a block change. -/
theorem BlockChange₂.of_xor {S : Finset (Fin n)} {cr cc : Fin n → ℕ} {M M' : Mat n}
    (δ : ℕ → ℕ → Bool) (h : ∀ x ∈ S, ∀ y ∈ S, M' x y = xor (M x y) (δ (cr x) (cc y))) :
    BlockChange₂ S cr cc M M' :=
  fun x hx x' hx' y hy y' hy' h1 h2 => by
    have key : ∀ a b d : Bool, xor a (xor a d) = xor b (xor b d) := by decide
    rw [h x hx y hy, h x' hx' y' hy', h1, h2]
    exact key _ _ _

/-- The form with an explicit bit for every pair of cells. -/
theorem blockChange₂_iff_exists {S : Finset (Fin n)} {cr cc : Fin n → ℕ} {M M' : Mat n} :
    BlockChange₂ S cr cc M M' ↔
      ∃ δ : ℕ → ℕ → Bool, ∀ x ∈ S, ∀ y ∈ S, M' x y = xor (M x y) (δ (cr x) (cc y)) := by
  classical
  refine ⟨fun h => ?_, fun ⟨δ, hδ⟩ => BlockChange₂.of_xor δ hδ⟩
  refine ⟨fun a b => if hab : ∃ x ∈ S, ∃ y ∈ S, cr x = a ∧ cc y = b then
    xor (M hab.choose hab.choose_spec.2.choose) (M' hab.choose hab.choose_spec.2.choose)
    else false, fun x hx y hy => ?_⟩
  have hab : ∃ x' ∈ S, ∃ y' ∈ S, cr x' = cr x ∧ cc y' = cc y := ⟨x, hx, y, hy, rfl, rfl⟩
  beta_reduce
  rw [dite_eq_left_of_eq_true (eq_true hab)]
  have h1 := hab.choose_spec.1
  have h2 := hab.choose_spec.2.choose_spec
  have key : ∀ a b a' b' : Bool, xor a b = xor a' b' → b = xor a (xor a' b') := by decide
  exact key _ _ _ _ (h x hx _ h1 y hy _ h2.1 h2.2.1.symm h2.2.2.symm)

/-- Transport of a block change along any map into the active set (permutations, restriction,
the compressed numbering). -/
theorem BlockChange₂.comap {m : ℕ} {S : Finset (Fin n)} {cr cc : Fin n → ℕ} {M M' : Mat n}
    (h : BlockChange₂ S cr cc M M') (e : Fin m → Fin n) {S' : Finset (Fin m)}
    (he : ∀ x ∈ S', e x ∈ S) :
    BlockChange₂ S' (fun x => cr (e x)) (fun x => cc (e x)) (fun x y => M (e x) (e y))
      (fun x y => M' (e x) (e y)) :=
  fun x hx x' hx' y hy y' hy' =>
    h (e x) (he x hx) (e x') (he x' hx') (e y) (he y hy) (e y') (he y' hy')

/-- A block change is a statement about the entries inside `S × S` and the colours of `S`. -/
theorem BlockChange₂.congr {S : Finset (Fin n)} {cr cc cr' cc' : Fin n → ℕ} {M M' N N' : Mat n}
    (h : BlockChange₂ S cr cc M M') (hr : ∀ x ∈ S, cr' x = cr x) (hc : ∀ x ∈ S, cc' x = cc x)
    (hM : ∀ x ∈ S, ∀ y ∈ S, N x y = M x y) (hM' : ∀ x ∈ S, ∀ y ∈ S, N' x y = M' x y) :
    BlockChange₂ S cr' cc' N N' :=
  fun x hx x' hx' y hy y' hy' h1 h2 => by
    rw [hM x hx y hy, hM' x hx y hy, hM x' hx' y' hy', hM' x' hx' y' hy']
    exact h x hx x' hx' y hy y' hy' (by rw [← hr x hx, ← hr x' hx', h1])
      (by rw [← hc y hy, ← hc y' hy', h2])

theorem BlockChange.refl (S : Finset (Fin n)) (c : Fin n → ℕ) (M : Mat n) : BlockChange S c M M :=
  BlockChange₂.refl S c c M

theorem BlockChange.symm {S : Finset (Fin n)} {c : Fin n → ℕ} {M M' : Mat n}
    (h : BlockChange S c M M') : BlockChange S c M' M :=
  BlockChange₂.symm h

theorem BlockChange.trans {S : Finset (Fin n)} {c : Fin n → ℕ} {M M' M'' : Mat n}
    (h : BlockChange S c M M') (h' : BlockChange S c M' M'') : BlockChange S c M M'' :=
  BlockChange₂.trans h h'

/-- refinement def::blocks: if `P` is finer than `Q`, then `J ~_Q J'` implies `J ~_P J'`. -/
theorem BlockChange.mono {S : Finset (Fin n)} {p q : Fin n → ℕ} {M M' : Mat n}
    (h : BlockChange S q M M') (hpq : RefinesOn S p q) : BlockChange S p M M' :=
  BlockChange₂.mono h hpq hpq

theorem BlockChange.subset {S T : Finset (Fin n)} {c : Fin n → ℕ} {M M' : Mat n}
    (h : BlockChange S c M M') (hT : T ⊆ S) : BlockChange T c M M' :=
  BlockChange₂.subset h hT

theorem blockChange_iff_exists {S : Finset (Fin n)} {c : Fin n → ℕ} {M M' : Mat n} :
    BlockChange S c M M' ↔
      ∃ δ : ℕ → ℕ → Bool, ∀ x ∈ S, ∀ y ∈ S, M' x y = xor (M x y) (δ (c x) (c y)) :=
  blockChange₂_iff_exists

/-- The count of a row into a cell is the number of ones of the row on the cell. -/
theorem rowOn_filter_eq (M : Mat n) (S : Finset (Fin n)) (p : Fin n → ℕ) (x z₀ : Fin n) :
    (rowOn M S x).filter (p · = p z₀) = (cellOn S p z₀).filter fun z => M x z = true := by
  ext z
  simp only [mem_filter, mem_rowOn, mem_cellOn]
  tauto

theorem card_rowOn_filter_le (M : Mat n) (S : Finset (Fin n)) (p : Fin n → ℕ) (x z₀ : Fin n) :
    #((rowOn M S x).filter (p · = p z₀)) ≤ #(cellOn S p z₀) := by
  rw [rowOn_filter_eq]
  exact card_le_card (filter_subset _ _)

/-- lem::monotone, proof claim (ii): "within a fixed old cell, changing a block replaces the
count `d` into a target cell `C` by `|C| - d` throughout". For `p` finer than `q` and a block
change on `q`, the count of the row of `x` into the `p`-cell of `z₀` is unchanged if the bit of
the block is zero and is complemented if it is one. -/
theorem card_row_cell_blockChange {S : Finset (Fin n)} {q p : Fin n → ℕ} {M M' : Mat n}
    (hB : BlockChange S q M M') (h : RefinesOn S p q) {x : Fin n} (hx : x ∈ S) {z₀ : Fin n}
    (hz₀ : z₀ ∈ S) :
    #((rowOn M' S x).filter (p · = p z₀)) =
      if xor (M x z₀) (M' x z₀) = true then
        #(cellOn S p z₀) - #((rowOn M S x).filter (p · = p z₀))
      else #((rowOn M S x).filter (p · = p z₀)) := by
  rw [rowOn_filter_eq, rowOn_filter_eq]
  have hβ : ∀ z ∈ cellOn S p z₀, xor (M x z) (M' x z) = xor (M x z₀) (M' x z₀) := fun z hz =>
    hB x hx x hx z (mem_cellOn.1 hz).1 z₀ hz₀ rfl
      (h z (mem_cellOn.1 hz).1 z₀ hz₀ (mem_cellOn.1 hz).2)
  split_ifs with hb
  · have he : ((cellOn S p z₀).filter fun z => M' x z = true) =
        (cellOn S p z₀).filter fun z => ¬ M x z = true := by
      refine filter_congr fun z hz => ?_
      have h1 := hβ z hz
      rw [hb] at h1
      revert h1
      cases M x z <;> cases M' x z <;> simp
    rw [he, filter_not, card_sdiff_of_subset (filter_subset _ _)]
  · have hb' : xor (M x z₀) (M' x z₀) = false := by simpa using hb
    have he : ((cellOn S p z₀).filter fun z => M' x z = true) =
        (cellOn S p z₀).filter fun z => M x z = true := by
      refine filter_congr fun z hz => ?_
      have h1 := hβ z hz
      rw [hb'] at h1
      revert h1
      cases M x z <;> cases M' x z <;> simp
    rw [he]

/-! ### lem::monotone, second part: rounds do not see block changes -/

theorem round_eq_of_blockChange {S : Finset (Fin n)} {q p : Fin n → ℕ} {M M' : Mat n}
    (hB : BlockChange S q M M') (h : RefinesOn S p q) {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : round M S p x = round M S p y) : round M' S p x = round M' S p y := by
  obtain ⟨hp, hcnt⟩ := (round_eq_iff M p hx hy).1 hxy
  refine (round_eq_iff M' p hx hy).2 ⟨hp, fun a => ?_⟩
  by_cases ha : ∃ z₀ ∈ S, p z₀ = a
  · obtain ⟨z₀, hz₀, rfl⟩ := ha
    rw [card_row_cell_blockChange hB h hx hz₀, card_row_cell_blockChange hB h hy hz₀,
      hcnt (p z₀), hB x hx y hy z₀ hz₀ z₀ hz₀ (h x hx y hy hp) rfl]
  · have he : ∀ w, (rowOn M' S w).filter (p · = a) = ∅ := fun w =>
      filter_eq_empty_iff.2 fun z hz hza => ha ⟨z, rowOn_subset M' S w hz, hza⟩
    rw [he, he]

/-- **refinement lem::monotone, second part**: "when two matrices differ by block changes on `Q`, a
refinement round from any partition finer than `Q` gives identical equivalence relations in the two
matrices". (The cells agree; the order of the cells can differ.) Symmetry is not needed. -/
theorem round_sameCells_of_blockChange {S : Finset (Fin n)} {q p : Fin n → ℕ} {M M' : Mat n}
    (hB : BlockChange S q M M') (h : RefinesOn S p q) :
    SameCellsOn S (round M S p) (round M' S p) :=
  fun _ hx _ hy => ⟨round_eq_of_blockChange hB h hx hy, round_eq_of_blockChange hB.symm h hx hy⟩

/-- **refinement lem::monotone, second part, for `k` rounds**: `k` rounds from a colouring finer
than `Q` have the same cells in two matrices that differ by block changes on `Q`. -/
theorem roundsOn_sameCells_of_blockChange {S : Finset (Fin n)} {q p : Fin n → ℕ} {M M' : Mat n}
    (hB : BlockChange S q M M') (h : RefinesOn S p q) (k : ℕ) :
    SameCellsOn S (roundsOn M S p k) (roundsOn M' S p k) := by
  induction k with
  | zero => exact SameCellsOn.refl S p
  | succ k ih =>
    have h' : RefinesOn S (roundsOn M' S p k) q :=
      (roundsOn_refinesOn M' S p (Nat.zero_le k)).trans h
    exact (round_sameCells M ih).trans (round_sameCells_of_blockChange hB h')

/-- lem::monotone, both parts together (the form used by components lem::active and
by isolation lem::boundary): rounds on `M` from `p` refine rounds on `M'` from `q`, if `p` is
finer than `q` and than the colouring `r` of the block change. -/
theorem roundsOn_refinesOn_of_blockChange {S : Finset (Fin n)} {r p q : Fin n → ℕ} {M M' : Mat n}
    (hB : BlockChange S r M M') (hpr : RefinesOn S p r) (hpq : RefinesOn S p q) (k : ℕ) :
    RefinesOn S (roundsOn M S p k) (roundsOn M' S q k) :=
  (roundsOn_sameCells_of_blockChange hB hpr k).refinesOn.trans (roundsOn_mono M' hpq k)

/-- A block change on the starting colours is a block change on all later colours. -/
theorem BlockChange.roundsOn {S : Finset (Fin n)} {c : Fin n → ℕ} {M M' : Mat n}
    (h : BlockChange S c M M') (N : Mat n) (k : ℕ) : BlockChange S (roundsOn N S c k) M M' :=
  h.mono (roundsOn_refinesOn N S c (Nat.zero_le k))


/-- **refinement lem::small, first step** ("equal colours at step `i + 1` imply equal `B` counts
into each `Q_i` cell, by lem::monotone"): if `A` and `B` differ by block changes on `q`, `p` is
finer than `q`, and `x`, `x'` get equal colours in a round on `A` from `p`, then the rows of `x` and
`x'` in `B` have equally many ones in every cell of `p`. -/
theorem card_rowOn_cell_eq_of_blockChange {A B : Mat n} {S : Finset (Fin n)} {q p : Fin n → ℕ}
    (hAB : BlockChange S q A B) (hp : RefinesOn S p q) {x x' : Fin n} (hx : x ∈ S) (hx' : x' ∈ S)
    (h : round A S p x = round A S p x') (a : ℕ) :
    #((rowOn B S x).filter (p · = a)) = #((rowOn B S x').filter (p · = a)) :=
  card_rowOn_cell_eq B p hx hx' (round_eq_of_blockChange hAB hp hx hx' h) a

end GraphLinear.Blocks
