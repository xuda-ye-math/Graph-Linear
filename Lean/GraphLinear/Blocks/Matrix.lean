import GraphLinear.Refine.RefineBy

/-!
# Matrices and colourings on an active set

Zero-one matrices on `Fin n` (refinement def::blocks), read only inside an active set
`S : Finset (Fin n)`: the support of a row, the degree, the number of ones, the ones in a
rectangle and across a set. Cells, refinement and unions of cells of a colouring inside `S`.
A loop counts once in a row and has no effect on connectivity (`offDiag`).
-/

namespace GraphLinear.Blocks

open Finset Refine

variable {n : ℕ}

/-- A zero-one matrix on `[n]`; the diagonal may be nonzero (def::blocks: "auxiliary matrices may
have diagonal entries"). -/
abbrev Mat (n : ℕ) := Fin n → Fin n → Bool

/-- `M` is symmetric. -/
def Mat.IsSymm (M : Mat n) : Prop := ∀ x y, M x y = M y x

/-- `M` is symmetric inside the active set `S`. -/
def IsSymmOn (M : Mat n) (S : Finset (Fin n)) : Prop := ∀ x ∈ S, ∀ y ∈ S, M x y = M y x

theorem Mat.IsSymm.isSymmOn {M : Mat n} (h : M.IsSymm) (S : Finset (Fin n)) : IsSymmOn M S :=
  fun x _ y _ => h x y

theorem IsSymmOn.mono {M : Mat n} {S T : Finset (Fin n)} (h : IsSymmOn M S) (hT : T ⊆ S) :
    IsSymmOn M T :=
  fun x hx y hy => h x (hT hx) y (hT hy)

open Classical in
/-- The adjacency matrix of a simple graph (no loops). -/
noncomputable def adjMat (G : Graph n) : Mat n := fun x y => decide (G.Adj x y)

theorem adjMat_isSymm (G : Graph n) : (adjMat G).IsSymm := fun x y => by
  unfold adjMat
  exact decide_eq_decide.2 (G.adj_comm x y)

theorem adjMat_isSymmOn (G : Graph n) (S : Finset (Fin n)) : IsSymmOn (adjMat G) S :=
  (adjMat_isSymm G).isSymmOn S

/-- The simple graph of the off-diagonal ones: a loop "has no effect on connectivity"
(def::blocks). The components of `M` inside `U` are `Components.comps (offDiag M) U`, the
component of a point is `Components.compAt (offDiag M) U v`. -/
def offDiag (M : Mat n) : Graph n := SimpleGraph.fromRel fun x y => M x y = true

theorem offDiag_adj (M : Mat n) (x y : Fin n) :
    (offDiag M).Adj x y ↔ x ≠ y ∧ (M x y = true ∨ M y x = true) :=
  SimpleGraph.fromRel_adj _ _ _

theorem offDiag_adjMat (G : Graph n) : offDiag (adjMat G) = G := by
  ext x y
  rw [offDiag_adj]
  simp only [adjMat, decide_eq_true_eq]
  exact ⟨fun h => h.2.elim id fun h' => h'.symm, fun h => ⟨h.ne, Or.inl h⟩⟩

/-- The support of row `x` inside `S` (`N_M(x)`; a loop counts once). -/
def rowOn (M : Mat n) (S : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  S.filter fun y => M x y = true

/-- The support of column `y` inside `S`. -/
def colOn (M : Mat n) (S : Finset (Fin n)) (y : Fin n) : Finset (Fin n) :=
  S.filter fun x => M x y = true

/-- The degree `d_M(x)` inside `S`. -/
def mdegOn (M : Mat n) (S : Finset (Fin n)) (x : Fin n) : ℕ := #(rowOn M S x)

/-- The number `h` of ones inside `S × S` (ordered pairs; a loop counts once). -/
def onesOn (M : Mat n) (S : Finset (Fin n)) : ℕ := ∑ x ∈ S, mdegOn M S x

/-- The number of ones in the rectangle `X × Y`. -/
def between (M : Mat n) (X Y : Finset (Fin n)) : ℕ :=
  #((X ×ˢ Y).filter fun e => M e.1 e.2 = true)

/-- The number of ones `(x, y)` with `x ∈ Y` and `y ∈ S \ Y` (lem::cut: "edges across `Y`"). -/
def crossing (M : Mat n) (S Y : Finset (Fin n)) : ℕ := between M Y (S \ Y)

theorem mem_rowOn {M : Mat n} {S : Finset (Fin n)} {x y : Fin n} :
    y ∈ rowOn M S x ↔ y ∈ S ∧ M x y = true := mem_filter

theorem mem_colOn {M : Mat n} {S : Finset (Fin n)} {x y : Fin n} :
    x ∈ colOn M S y ↔ x ∈ S ∧ M x y = true := mem_filter

theorem rowOn_subset (M : Mat n) (S : Finset (Fin n)) (x : Fin n) : rowOn M S x ⊆ S :=
  filter_subset _ _

theorem rowOn_mono (M : Mat n) {S T : Finset (Fin n)} (h : T ⊆ S) (x : Fin n) :
    rowOn M T x ⊆ rowOn M S x :=
  filter_subset_filter _ h

theorem colOn_eq_rowOn {M : Mat n} {S : Finset (Fin n)} (hM : IsSymmOn M S) {x : Fin n}
    (hx : x ∈ S) : colOn M S x = rowOn M S x := by
  ext z
  rw [mem_colOn, mem_rowOn]
  exact and_congr_right fun hz => by rw [hM z hz x hx]

theorem between_eq_sum (M : Mat n) (X Y : Finset (Fin n)) :
    between M X Y = ∑ x ∈ X, ∑ y ∈ Y, if M x y = true then 1 else 0 := by
  simp only [between, card_filter, sum_product]

theorem between_eq_sum_row (M : Mat n) (X Y : Finset (Fin n)) :
    between M X Y = ∑ x ∈ X, #(rowOn M Y x) := by
  simp only [between_eq_sum, rowOn, card_filter]

theorem between_eq_sum_col (M : Mat n) (X Y : Finset (Fin n)) :
    between M X Y = ∑ y ∈ Y, #(colOn M X y) := by
  rw [between_eq_sum, sum_comm]
  simp only [colOn, card_filter]

theorem onesOn_eq_between (M : Mat n) (S : Finset (Fin n)) : onesOn M S = between M S S :=
  (between_eq_sum_row M S S).symm

/-- The ones as a set of pairs: the pairs of `S × S` with entry one. -/
theorem onesOn_eq_card (M : Mat n) (S : Finset (Fin n)) :
    onesOn M S = #((S ×ˢ S).filter fun e => M e.1 e.2 = true) :=
  onesOn_eq_between M S

theorem onesOn_eq_sum_col (M : Mat n) (S : Finset (Fin n)) :
    onesOn M S = ∑ y ∈ S, #(colOn M S y) := by
  rw [onesOn_eq_between, between_eq_sum_col]

/-- For a symmetric matrix the two directions of a rectangle have equally many ones. -/
theorem between_swap {M : Mat n} {S : Finset (Fin n)} (hM : IsSymmOn M S) {X Y : Finset (Fin n)}
    (hX : X ⊆ S) (hY : Y ⊆ S) : between M X Y = between M Y X := by
  rw [between_eq_sum, between_eq_sum, sum_comm]
  refine sum_congr rfl fun y hy => sum_congr rfl fun x hx => ?_
  rw [hM x (hX hx) y (hY hy)]

theorem between_mono_right (M : Mat n) (X : Finset (Fin n)) {Y Y' : Finset (Fin n)}
    (h : Y ⊆ Y') : between M X Y ≤ between M X Y' := by
  rw [between_eq_sum_row, between_eq_sum_row]
  exact sum_le_sum fun x _ => card_le_card (rowOn_mono M h x)

/-- The ones across `Y` are at most the degrees of the points of `Y` (used by components
lem::active). -/
theorem crossing_le_sum_mdegOn (M : Mat n) (S Y : Finset (Fin n)) :
    crossing M S Y ≤ ∑ x ∈ Y, mdegOn M S x := by
  rw [crossing, between_eq_sum_row]
  exact sum_le_sum fun x _ => card_le_card (rowOn_mono M sdiff_subset x)

/-- A matrix has at most `|S|²` ones inside `S`. -/
theorem onesOn_le_sq (M : Mat n) (S : Finset (Fin n)) : onesOn M S ≤ #S * #S := by
  unfold onesOn mdegOn rowOn
  calc ∑ x ∈ S, #(S.filter fun y => M x y = true) ≤ ∑ _x ∈ S, #S :=
        sum_le_sum fun x _ => card_filter_le _ _
    _ = #S * #S := by rw [sum_const, smul_eq_mul]

/-- The number of ones is invariant under a permutation of the points: if `M'` is the copy of
`M` along `σ` inside `S`, it has the ones of `M` inside the image of `S`. -/
theorem onesOn_copy {σ : Equiv.Perm (Fin n)} {M M' : Mat n} {S : Finset (Fin n)}
    (h : ∀ x ∈ S, ∀ y ∈ S, M' (σ x) (σ y) = M x y) :
    onesOn M' (S.map σ.toEmbedding) = onesOn M S := by
  unfold onesOn mdegOn rowOn
  rw [sum_map]
  refine sum_congr rfl fun x hx => ?_
  rw [filter_map, card_map]
  congr 1
  refine filter_congr fun y hy => ?_
  show M' (σ x) (σ y) = true ↔ M x y = true
  rw [h x hx y hy]

/-- The cell of `x` inside `S` (`Q(x)`). -/
def cellOn (S : Finset (Fin n)) (c : Fin n → ℕ) (x : Fin n) : Finset (Fin n) :=
  S.filter fun z => c z = c x

theorem mem_cellOn {S : Finset (Fin n)} {c : Fin n → ℕ} {x z : Fin n} :
    z ∈ cellOn S c x ↔ z ∈ S ∧ c z = c x := mem_filter

theorem self_mem_cellOn {S : Finset (Fin n)} (c : Fin n → ℕ) {x : Fin n} (hx : x ∈ S) :
    x ∈ cellOn S c x := mem_cellOn.2 ⟨hx, rfl⟩

theorem cellOn_subset (S : Finset (Fin n)) (c : Fin n → ℕ) (x : Fin n) : cellOn S c x ⊆ S :=
  filter_subset _ _

theorem card_cellOn_pos {S : Finset (Fin n)} (c : Fin n → ℕ) {x : Fin n} (hx : x ∈ S) :
    0 < #(cellOn S c x) := card_pos.2 ⟨x, self_mem_cellOn c hx⟩

theorem cellOn_congr {S : Finset (Fin n)} {c : Fin n → ℕ} {x y : Fin n} (h : c x = c y) :
    cellOn S c x = cellOn S c y := by
  rw [cellOn, cellOn, h]

theorem cellOn_univ (c : Fin n → ℕ) (x : Fin n) : cellOn univ c x = cellAt c x := rfl

/-- `p` is finer than `q` on `S` (equality allowed). -/
def RefinesOn (S : Finset (Fin n)) (p q : Fin n → ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, p x = p y → q x = q y

/-- `p` and `q` have the same cells inside `S` (the order of the cells may differ). -/
def SameCellsOn (S : Finset (Fin n)) (p q : Fin n → ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (p x = p y ↔ q x = q y)

/-- `U ⊆ S` is a union of cells of `c` inside `S`. -/
def IsUnionOn (S : Finset (Fin n)) (c : Fin n → ℕ) (U : Finset (Fin n)) : Prop :=
  U ⊆ S ∧ ∀ x ∈ S, ∀ y ∈ S, c x = c y → x ∈ U → y ∈ U

theorem RefinesOn.refl (S : Finset (Fin n)) (c : Fin n → ℕ) : RefinesOn S c c :=
  fun _ _ _ _ h => h

theorem RefinesOn.trans {S : Finset (Fin n)} {p q r : Fin n → ℕ} (h₁ : RefinesOn S p q)
    (h₂ : RefinesOn S q r) : RefinesOn S p r :=
  fun x hx y hy h => h₂ x hx y hy (h₁ x hx y hy h)

theorem RefinesOn.mono {S T : Finset (Fin n)} {p q : Fin n → ℕ} (h : RefinesOn S p q)
    (hT : T ⊆ S) : RefinesOn T p q :=
  fun x hx y hy => h x (hT hx) y (hT hy)

theorem refinesOn_univ_iff {p q : Fin n → ℕ} : RefinesOn univ p q ↔ Refines p q :=
  ⟨fun h x y => h x (mem_univ x) y (mem_univ y), fun h x _ y _ => h x y⟩

theorem sameCellsOn_iff {S : Finset (Fin n)} {p q : Fin n → ℕ} :
    SameCellsOn S p q ↔ RefinesOn S p q ∧ RefinesOn S q p :=
  ⟨fun h => ⟨fun x hx y hy => (h x hx y hy).1, fun x hx y hy => (h x hx y hy).2⟩,
    fun h x hx y hy => ⟨h.1 x hx y hy, h.2 x hx y hy⟩⟩

theorem SameCellsOn.refl (S : Finset (Fin n)) (c : Fin n → ℕ) : SameCellsOn S c c :=
  fun _ _ _ _ => Iff.rfl

theorem SameCellsOn.symm {S : Finset (Fin n)} {p q : Fin n → ℕ} (h : SameCellsOn S p q) :
    SameCellsOn S q p :=
  fun x hx y hy => (h x hx y hy).symm

theorem SameCellsOn.trans {S : Finset (Fin n)} {p q r : Fin n → ℕ} (h₁ : SameCellsOn S p q)
    (h₂ : SameCellsOn S q r) : SameCellsOn S p r :=
  fun x hx y hy => (h₁ x hx y hy).trans (h₂ x hx y hy)

theorem SameCellsOn.refinesOn {S : Finset (Fin n)} {p q : Fin n → ℕ} (h : SameCellsOn S p q) :
    RefinesOn S p q :=
  (sameCellsOn_iff.1 h).1

theorem cellOn_subset_cellOn {S : Finset (Fin n)} {p q : Fin n → ℕ} (h : RefinesOn S p q)
    {x : Fin n} (hx : x ∈ S) : cellOn S p x ⊆ cellOn S q x := fun z hz => by
  rw [mem_cellOn] at hz ⊢
  exact ⟨hz.1, h z hz.1 x hx hz.2⟩

theorem isUnionOn_self (S : Finset (Fin n)) (c : Fin n → ℕ) : IsUnionOn S c S :=
  ⟨Subset.refl S, fun _ _ _ hy _ _ => hy⟩

theorem IsUnionOn.of_refinesOn {S U : Finset (Fin n)} {p q : Fin n → ℕ} (h : RefinesOn S p q)
    (hU : IsUnionOn S q U) : IsUnionOn S p U :=
  ⟨hU.1, fun x hx y hy hxy => hU.2 x hx y hy (h x hx y hy hxy)⟩

theorem IsUnionOn.sdiff {S U : Finset (Fin n)} {c : Fin n → ℕ} (hU : IsUnionOn S c U) :
    IsUnionOn S c (S \ U) :=
  ⟨sdiff_subset, fun x hx y hy hxy hxU =>
    mem_sdiff.2 ⟨hy, fun hyU => (mem_sdiff.1 hxU).2 (hU.2 y hy x hx hxy.symm hyU)⟩⟩

theorem IsUnionOn.cellOn_subset {S U : Finset (Fin n)} {c : Fin n → ℕ} (hU : IsUnionOn S c U)
    {x : Fin n} (hx : x ∈ U) : cellOn S c x ⊆ U := fun z hz =>
  hU.2 x (hU.1 hx) z (mem_cellOn.1 hz).1 (mem_cellOn.1 hz).2.symm hx

/-- A union of cells inside `S` is cut out of its own cells: for `x ∈ U` the cell of `x` inside
`U` is the cell inside `S`. -/
theorem IsUnionOn.cellOn_eq {S U : Finset (Fin n)} {c : Fin n → ℕ} (hU : IsUnionOn S c U)
    {x : Fin n} (hx : x ∈ U) : cellOn U c x = cellOn S c x := by
  ext z
  rw [mem_cellOn, mem_cellOn]
  exact ⟨fun h => ⟨hU.1 h.1, h.2⟩, fun h => ⟨hU.2 x (hU.1 hx) z h.1 h.2.symm hx, h.2⟩⟩

theorem isUnionOn_univ_iff {c : Fin n → ℕ} {U : Finset (Fin n)} :
    IsUnionOn univ c U ↔ IsUnionOfCells c U :=
  ⟨fun h v w hvw => ⟨h.2 v (mem_univ v) w (mem_univ w) hvw,
      h.2 w (mem_univ w) v (mem_univ v) hvw.symm⟩,
    fun h => ⟨subset_univ U, fun x _ y _ hxy hx => (h x y hxy).1 hx⟩⟩

end GraphLinear.Blocks
