import GraphLinear.Blocks.BlockChange

/-!
# Majority and symmetrization

The majority of the bits of a segment, one at a tie (refinement def::thin), the averaging
argument of refinement lem::thin, and the symmetrization of a directed matrix by the direction
from the smaller to the larger colour.
-/

namespace GraphLinear.Blocks

open Finset

variable {n : ℕ}

/-- def::thin: the majority of the bits `p z`, `z ∈ D`, "takes the value one at a tie": it is one
iff at least half of the bits are ones. (Every majority below is over a nonempty cell.) -/
def maj (D : Finset (Fin n)) (p : Fin n → Bool) : Bool :=
  decide (#D ≤ 2 * #(D.filter fun z => p z = true))

theorem maj_eq_true_iff {D : Finset (Fin n)} {p : Fin n → Bool} :
    maj D p = true ↔ #D ≤ 2 * #(D.filter fun z => p z = true) := by
  rw [maj, decide_eq_true_eq]

theorem maj_congr {D : Finset (Fin n)} {p p' : Fin n → Bool} (h : ∀ z ∈ D, p z = p' z) :
    maj D p = maj D p' := by
  rw [maj, maj, filter_congr fun z hz => by rw [h z hz]]

/-- The majority of a constant family over a nonempty set is the constant. -/
theorem maj_of_const {D : Finset (Fin n)} (hD : D.Nonempty) {p : Fin n → Bool} {β : Bool}
    (h : ∀ z ∈ D, p z = β) : maj D p = β := by
  have hpos := card_pos.2 hD
  cases β with
  | false =>
    have he : (D.filter fun z => p z = true) = ∅ :=
      filter_eq_empty_iff.2 fun z hz hp => by rw [h z hz] at hp; simp at hp
    rw [maj, he, card_empty]
    exact decide_eq_false (by omega)
  | true =>
    have he : (D.filter fun z => p z = true) = D := filter_true_of_mem fun z hz => h z hz
    rw [maj, he]
    exact decide_eq_true (by omega)

/-- The number of ones after adding a constant bit. -/
theorem card_filter_xor_const (D : Finset (Fin n)) (p : Fin n → Bool) (β : Bool) :
    #(D.filter fun z => xor (p z) β = true) =
      if β = true then #D - #(D.filter fun z => p z = true)
      else #(D.filter fun z => p z = true) := by
  cases β with
  | false => simp
  | true =>
    have he : (D.filter fun z => xor (p z) true = true) = D.filter fun z => ¬ p z = true :=
      filter_congr fun z _ => by cases p z <;> simp
    rw [he, filter_not, card_sdiff_of_subset (filter_subset _ _)]
    simp

/-- Complementing a segment in which at least half of the entries are ones does not increase
the number of ones (lem::thin: "each change decreases or preserves total weight"; lem::cut: "the
first step does not increase the number of ones in any such bucket"). -/
theorem card_filter_xor_maj_le (D : Finset (Fin n)) (p : Fin n → Bool) :
    #(D.filter fun z => xor (p z) (maj D p) = true) ≤ #(D.filter fun z => p z = true) := by
  rw [card_filter_xor_const]
  split_ifs with h
  · have := maj_eq_true_iff.1 h
    omega
  · exact le_rfl

/-- The same for a whole union of cells: complementing every cell by its own majority does not
increase the number of ones inside a union `Y` of cells. -/
theorem card_filter_xor_maj_cells_le {S Y : Finset (Fin n)} {q : Fin n → ℕ}
    (hY : IsUnionOn S q Y) (p : Fin n → Bool) :
    #(Y.filter fun y => xor (p y) (maj (cellOn S q y) p) = true) ≤
      #(Y.filter fun y => p y = true) := by
  have hmaps : ∀ (f : Fin n → Prop) [DecidablePred f],
      ((Y.filter f : Finset (Fin n)) : Set (Fin n)).MapsTo q (Y.image q) := fun f _ z hz =>
    mem_coe.2 (mem_image_of_mem q (mem_filter.1 (mem_coe.1 hz)).1)
  rw [card_eq_sum_card_fiberwise (hmaps _), card_eq_sum_card_fiberwise (hmaps _)]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨y₀, hy₀, rfl⟩ := mem_image.1 ha
  have hcell : ∀ (f : Fin n → Prop) [DecidablePred f],
      (Y.filter f).filter (fun z => q z = q y₀) = (cellOn S q y₀).filter f := by
    intro f _
    ext z
    simp only [mem_filter, mem_cellOn]
    constructor
    · rintro ⟨⟨hz, hf⟩, hq⟩
      exact ⟨⟨hY.1 hz, hq⟩, hf⟩
    · rintro ⟨⟨hz, hq⟩, hf⟩
      exact ⟨⟨hY.2 y₀ (hY.1 hy₀) z hz hq.symm hy₀, hf⟩, hq⟩
  rw [hcell, hcell]
  have he : ((cellOn S q y₀).filter fun y => xor (p y) (maj (cellOn S q y) p) = true) =
      (cellOn S q y₀).filter fun y => xor (p y) (maj (cellOn S q y₀) p) = true :=
    filter_congr fun z hz => by rw [cellOn_congr (mem_cellOn.1 hz).2]
  rw [he]
  exact card_filter_xor_maj_le _ _

/-- **The averaging argument** of refinement lem::thin: "when `R_xy = 1`, at least half of `Q(x)`
disagree with `x` in column `y`; averaging over the cell shows that the row weight is at most
twice the maximum". For any matrix `M` (no symmetry), the number of `y ∈ S` whose entry `M x y`
differs from the majority of column `y` on the cell of `x` is at most twice the largest distance
between row `x` and a row of its cell. -/
theorem card_filter_xor_maj_le_two_sup (M : Mat n) {S : Finset (Fin n)} (c : Fin n → ℕ)
    {x : Fin n} (hx : x ∈ S) :
    #(S.filter fun y => xor (M x y) (maj (cellOn S c x) fun z => M z y) = true) ≤
      2 * (cellOn S c x).sup fun x' => #(S.filter fun y => M x y ≠ M x' y) := by
  set C := cellOn S c x with hC
  set T := S.filter fun y => xor (M x y) (maj C fun z => M z y) = true with hT
  set Z := C.sup fun x' => #(S.filter fun y => M x y ≠ M x' y) with hZ
  have h1 : ∀ y ∈ T, #C ≤ 2 * #(C.filter fun x' => M x y ≠ M x' y) := by
    intro y hy
    have hy' := (mem_filter.1 hy).2
    have hsplit := card_filter_add_card_filter_not (s := C) (fun z => M z y = true)
    by_cases hxy : M x y = true
    · have hm : maj C (fun z => M z y) = false := by
        rw [hxy] at hy'
        revert hy'
        cases maj C (fun z => M z y) <;> simp
      have hlt : ¬ #C ≤ 2 * #(C.filter fun z => M z y = true) := fun hle => by
        rw [maj_eq_true_iff.2 hle] at hm
        simp at hm
      have he : (C.filter fun x' => M x y ≠ M x' y) = C.filter fun z => ¬ M z y = true := by
        refine filter_congr fun z _ => ?_
        rw [hxy]
        cases M z y <;> simp
      rw [he]
      omega
    · have hxy' : M x y = false := by simpa using hxy
      have hm : maj C (fun z => M z y) = true := by
        rw [hxy'] at hy'
        simpa using hy'
      have hle := maj_eq_true_iff.1 hm
      have he : (C.filter fun x' => M x y ≠ M x' y) = C.filter fun z => M z y = true := by
        refine filter_congr fun z _ => ?_
        rw [hxy']
        cases M z y <;> simp
      rw [he]
      exact hle
  have h2 : #T * #C ≤ 2 * (#C * Z) := by
    calc #T * #C = ∑ _y ∈ T, #C := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ T, 2 * #(C.filter fun x' => M x y ≠ M x' y) := sum_le_sum h1
      _ = 2 * ∑ y ∈ T, ∑ x' ∈ C, (if M x y ≠ M x' y then 1 else 0) := by
          rw [mul_sum]
          simp only [card_filter]
      _ = 2 * ∑ x' ∈ C, ∑ y ∈ T, (if M x y ≠ M x' y then 1 else 0) := by rw [sum_comm]
      _ = 2 * ∑ x' ∈ C, #(T.filter fun y => M x y ≠ M x' y) := by simp only [card_filter]
      _ ≤ 2 * ∑ _x' ∈ C, Z := by
          refine Nat.mul_le_mul_left 2 (sum_le_sum fun x' hx' => ?_)
          exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
            (le_sup (f := fun x' => #(S.filter fun y => M x y ≠ M x' y)) hx')
      _ = 2 * (#C * Z) := by rw [sum_const, smul_eq_mul]
  have hpos : 0 < #C := card_cellOn_pos c hx
  have h3 : #T * #C ≤ 2 * Z * #C := by
    calc #T * #C ≤ 2 * (#C * Z) := h2
      _ = 2 * Z * #C := by ring
  exact Nat.le_of_mul_le_mul_right h3 hpos

/-- def::thin: the symmetrization. "Use the direction from the smaller to the larger colour,
copying that entry to both positions." (At a tie the entry itself is kept; the two directions
then agree, `tie_of_blockChange`.) -/
def symBy (c : Fin n → ℕ) (U : Mat n) : Mat n := fun x y =>
  if c x < c y then U x y else if c y < c x then U y x else U x y

theorem symBy_eq_or (c : Fin n → ℕ) (U : Mat n) (x y : Fin n) :
    symBy c U x y = U x y ∨ symBy c U x y = U y x := by
  unfold symBy
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem symBy_eq_false {c : Fin n → ℕ} {U : Mat n} {x y : Fin n} (h1 : U x y = false)
    (h2 : U y x = false) : symBy c U x y = false := by
  rcases symBy_eq_or c U x y with h | h
  · rw [h, h1]
  · rw [h, h2]

/-- The symmetrized matrix is symmetric as soon as the two directions agree at ties. -/
theorem symBy_isSymmOn {S : Finset (Fin n)} {c : Fin n → ℕ} {U : Mat n}
    (h : ∀ x ∈ S, ∀ y ∈ S, c x = c y → U x y = U y x) : IsSymmOn (symBy c U) S := by
  intro x hx y hy
  unfold symBy
  rcases lt_trichotomy (c x) (c y) with hlt | heq | hgt
  · rw [ite_eq_left hlt, ite_eq_right (lt_asymm hlt), ite_eq_left hlt]
  · rw [ite_eq_right (heq ▸ lt_irrefl _), ite_eq_right (heq ▸ lt_irrefl _),
      ite_eq_right (heq ▸ lt_irrefl _), ite_eq_right (heq ▸ lt_irrefl _)]
    exact h x hx y hy heq
  · rw [ite_eq_right (lt_asymm hgt), ite_eq_left hgt, ite_eq_left hgt]

/-- refinement lem::thin: "ties have the same entry in either direction". If a
directed matrix `U` differs from a symmetric matrix by block changes on `c`, then `U x y = U y x`
whenever `x` and `y` have the same colour. -/
theorem tie_of_blockChange {S : Finset (Fin n)} {c : Fin n → ℕ} {J U : Mat n}
    (hJ : IsSymmOn J S) (hB : BlockChange S c J U) :
    ∀ x ∈ S, ∀ y ∈ S, c x = c y → U x y = U y x := by
  intro x hx y hy hxy
  have key : ∀ a b a' b' : Bool, a = a' → xor a b = xor a' b' → b = b' := by decide
  exact key _ _ _ _ (hJ x hx y hy) (hB x hx y hy y hy x hx hxy hxy.symm)

/-- refinement lem::thin: "the resulting change is again constant on each block". If the
directed matrix `U` differs from a symmetric `J` by block changes on `c`, so does its
symmetrization by the order of `c`. -/
theorem symBy_blockChange {S : Finset (Fin n)} {c : Fin n → ℕ} {J U : Mat n}
    (hJ : IsSymmOn J S) (hB : BlockChange S c J U) : BlockChange S c J (symBy c U) := by
  intro x hx x' hx' y hy y' hy' hxx hyy
  simp only [symBy, ← hxx, ← hyy]
  split_ifs with h1 h2
  · exact hB x hx x' hx' y hy y' hy' hxx hyy
  · rw [hJ x hx y hy, hJ x' hx' y' hy']
    exact hB y hy y' hy' x hx x' hx' hyy hxx
  · exact hB x hx x' hx' y hy y' hy' hxx hyy

theorem rowOn_symBy_subset (c : Fin n → ℕ) (U : Mat n) (S : Finset (Fin n)) (x : Fin n) :
    rowOn (symBy c U) S x ⊆ rowOn U S x ∪ colOn U S x := by
  intro y hy
  rw [mem_rowOn] at hy
  rw [mem_union, mem_rowOn, mem_colOn]
  rcases symBy_eq_or c U x y with h | h
  · exact Or.inl ⟨hy.1, h ▸ hy.2⟩
  · exact Or.inr ⟨hy.1, h ▸ hy.2⟩

/-- refinement lem::thin: "symmetrizing costs at most the sum of the row and column weights". -/
theorem mdegOn_symBy_le (c : Fin n → ℕ) (U : Mat n) (S : Finset (Fin n)) (x : Fin n) :
    mdegOn (symBy c U) S x ≤ mdegOn U S x + #(colOn U S x) :=
  (card_le_card (rowOn_symBy_subset c U S x)).trans (card_union_le _ _)

/-- The ones of the symmetrized matrix in a rectangle come from the two directions. -/
theorem between_symBy_le (c : Fin n → ℕ) (U : Mat n) (X Y : Finset (Fin n)) :
    between (symBy c U) X Y ≤ between U X Y + between U Y X := by
  have h3 : between U Y X = ∑ x ∈ X, ∑ y ∈ Y, if U y x = true then 1 else 0 := by
    rw [between_eq_sum]
    exact sum_comm
  rw [h3, between_eq_sum, between_eq_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rcases symBy_eq_or c U x y with h | h
  · rw [h]
    exact Nat.le_add_right _ _
  · rw [h]
    exact Nat.le_add_left _ _

/-- refinement lem::thin and lem::cut: "choosing directions at most doubles the weight". -/
theorem onesOn_symBy_le (c : Fin n → ℕ) (U : Mat n) (S : Finset (Fin n)) :
    onesOn (symBy c U) S ≤ 2 * onesOn U S := by
  rw [onesOn_eq_between, onesOn_eq_between, two_mul]
  exact between_symBy_le c U S S


/-- Complementing a segment by its majority leaves at most half of it. -/
theorem two_mul_card_filter_xor_maj_le (D : Finset (Fin n)) (p : Fin n → Bool) :
    2 * #(D.filter fun z => xor (p z) (maj D p) = true) ≤ #D := by
  rw [card_filter_xor_const]
  have hle : #(D.filter fun z => p z = true) ≤ #D := card_le_card (filter_subset _ _)
  split_ifs with h
  · have := maj_eq_true_iff.1 h
    omega
  · have : ¬ #D ≤ 2 * #(D.filter fun z => p z = true) := fun hh => h (maj_eq_true_iff.2 hh)
    omega


/-- The segments complemented by a change of majority have at most twice as many positions as
they have ones (lem::thin: "when changing a block enumerate its positions, at most twice its
current weight"): inside a union `Y` of cells, the positions whose cell has majority one are at
most twice the ones. -/
theorem card_filter_maj_cells_le {S Y : Finset (Fin n)} {q : Fin n → ℕ}
    (hY : IsUnionOn S q Y) (p : Fin n → Bool) :
    #(Y.filter fun y => maj (cellOn S q y) p = true) ≤ 2 * #(Y.filter fun y => p y = true) := by
  have hmaps : ∀ (f : Fin n → Prop) [DecidablePred f],
      ((Y.filter f : Finset (Fin n)) : Set (Fin n)).MapsTo q (Y.image q) := fun f _ z hz =>
    mem_coe.2 (mem_image_of_mem q (mem_filter.1 (mem_coe.1 hz)).1)
  rw [card_eq_sum_card_fiberwise (hmaps _), card_eq_sum_card_fiberwise (hmaps _), mul_sum]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨y₀, hy₀, rfl⟩ := mem_image.1 ha
  have hcell : ∀ (f : Fin n → Prop) [DecidablePred f],
      (Y.filter f).filter (fun z => q z = q y₀) = (cellOn S q y₀).filter f := by
    intro f _
    ext z
    simp only [mem_filter, mem_cellOn]
    constructor
    · rintro ⟨⟨hz, hf⟩, hq⟩
      exact ⟨⟨hY.1 hz, hq⟩, hf⟩
    · rintro ⟨⟨hz, hq⟩, hf⟩
      exact ⟨⟨hY.2 y₀ (hY.1 hy₀) z hz hq.symm hy₀, hf⟩, hq⟩
  rw [hcell, hcell]
  have he : ((cellOn S q y₀).filter fun y => maj (cellOn S q y) p = true) =
      (cellOn S q y₀).filter fun _ => maj (cellOn S q y₀) p = true :=
    filter_congr fun z hz => by rw [cellOn_congr (mem_cellOn.1 hz).2]
  rw [he]
  by_cases hm : maj (cellOn S q y₀) p = true
  · rw [filter_true_of_mem fun _ _ => hm]
    exact maj_eq_true_iff.1 hm
  · rw [filter_false_of_mem fun _ _ => hm, card_empty]
    exact Nat.zero_le _

end GraphLinear.Blocks
