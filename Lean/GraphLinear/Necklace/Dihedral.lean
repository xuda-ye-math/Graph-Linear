import Mathlib.Data.List.Lex
import Mathlib.Data.List.Rotate
import Mathlib.Order.Lattice

/-!
# Canonical dihedral words

The word part of records lem::necklaces. Two words are dihedrally equivalent when one is a
rotation of the other or of its reversal. The canonical dihedral word `dihedralMin w` is the
lexicographically least rotation of `w` or of its reversal; it is what the procedure computes
from one least rotation in each orientation (`dihedralMin_eq_min`), where a least rotation is
the specification `IsLeastRotation` of the external least-rotation routine. Words compare in the
lexicographic order of lists (core's `List.lt` for `<`, Mathlib's linear order on lists for `≤`
and `min`; they agree, but rewriting with general order lemmas may need a conversion).
-/

namespace GraphLinear.Necklace

/-- `w'` is a rotation of `w` or of its reversal. -/
def DihedralEquiv {β : Type*} (w w' : List β) : Prop :=
  ∃ i, w' = w.rotate i ∨ w' = w.reverse.rotate i

theorem dihedralEquiv_iff_isRotated {β : Type*} (w w' : List β) :
    DihedralEquiv w w' ↔ w.IsRotated w' ∨ w.reverse.IsRotated w' := by
  constructor
  · rintro ⟨i, h | h⟩
    · exact Or.inl ⟨i, h.symm⟩
    · exact Or.inr ⟨i, h.symm⟩
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    · exact ⟨i, Or.inl h.symm⟩
    · exact ⟨i, Or.inr h.symm⟩

theorem DihedralEquiv.refl {β : Type*} (w : List β) : DihedralEquiv w w :=
  ⟨0, Or.inl (List.rotate_zero w).symm⟩

theorem DihedralEquiv.symm {β : Type*} {w w' : List β} (h : DihedralEquiv w w') :
    DihedralEquiv w' w := by
  rw [dihedralEquiv_iff_isRotated] at h ⊢
  rcases h with h | h
  · exact Or.inl h.symm
  · have h' := h.reverse
    rw [List.reverse_reverse] at h'
    exact Or.inr h'.symm

theorem DihedralEquiv.trans {β : Type*} {w w' w'' : List β} (h : DihedralEquiv w w')
    (h' : DihedralEquiv w' w'') : DihedralEquiv w w'' := by
  rw [dihedralEquiv_iff_isRotated] at h h' ⊢
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.trans h')
  · exact Or.inr (h.reverse.trans h')
  · exact Or.inr (h.trans h')
  · have h2 := h.reverse
    rw [List.reverse_reverse] at h2
    exact Or.inl (h2.trans h')

/-- The rotations of a word and of its reversal, by the shifts `0, …, |w|`. -/
def dihedralWords {β : Type*} (w : List β) : List (List β) :=
  (List.range (w.length + 1)).flatMap fun i => [w.rotate i, w.reverse.rotate i]

theorem mem_dihedralWords {β : Type*} {w u : List β} :
    u ∈ dihedralWords w ↔ ∃ i < w.length + 1, u = w.rotate i ∨ u = w.reverse.rotate i := by
  simp [dihedralWords, List.mem_flatMap]

theorem rotate_mem_dihedralWords {β : Type*} (w : List β) (i : ℕ) :
    w.rotate i ∈ dihedralWords w ∧ w.reverse.rotate i ∈ dihedralWords w := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.1 h]
    simp [mem_dihedralWords]
  · have hi : i % w.length < w.length + 1 := (Nat.mod_lt _ h).trans (Nat.lt_succ_self _)
    refine ⟨mem_dihedralWords.2 ⟨_, hi, Or.inl (List.rotate_mod w i).symm⟩,
      mem_dihedralWords.2 ⟨_, hi, Or.inr ?_⟩⟩
    rw [← List.rotate_mod w.reverse i, List.length_reverse]

/-- The dihedral words of `w` are the words dihedrally equivalent to `w`. -/
theorem mem_dihedralWords_iff {β : Type*} (w u : List β) :
    u ∈ dihedralWords w ↔ DihedralEquiv w u := by
  constructor
  · intro h
    obtain ⟨i, _, hu⟩ := mem_dihedralWords.1 h
    exact ⟨i, hu⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact (rotate_mem_dihedralWords w i).1
    · exact (rotate_mem_dihedralWords w i).2

variable {β : Type*} [LinearOrder β]

/-- `i` is the start of a least rotation of `w`: the specification of the external least
rotation routine. -/
def IsLeastRotation (w : List β) (i : ℕ) : Prop :=
  (i < w.length ∨ i = 0) ∧ ∀ j, w.rotate i ≤ w.rotate j

/-- The canonical dihedral word: the least rotation of the word or of its reversal. -/
def dihedralMin (w : List β) : List β := (dihedralWords w).min?.getD w

theorem dihedralMin_spec (w : List β) :
    dihedralMin w ∈ dihedralWords w ∧ ∀ u ∈ dihedralWords w, dihedralMin w ≤ u := by
  obtain ⟨m, hm⟩ : ∃ m, (dihedralWords w).min? = some m := by
    refine Option.ne_none_iff_exists'.1 fun h => ?_
    rw [List.min?_eq_none_iff] at h
    have := (rotate_mem_dihedralWords w 0).1
    rw [h] at this
    simp at this
  rw [dihedralMin, hm, Option.getD_some]
  exact List.min?_eq_some_iff.1 hm

theorem exists_isLeastRotation (w : List β) : ∃ i, IsLeastRotation w i := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · refine ⟨0, Or.inr rfl, fun j => ?_⟩
    rw [List.length_eq_zero_iff.1 h]
    simp
  · obtain ⟨m, hm⟩ : ∃ m, ((List.range w.length).map w.rotate).min? = some m := by
      refine Option.ne_none_iff_exists'.1 fun h' => ?_
      rw [List.min?_eq_none_iff] at h'
      have h0 : w.rotate 0 ∈ (List.range w.length).map w.rotate :=
        List.mem_map.2 ⟨0, List.mem_range.2 h, rfl⟩
      rw [h'] at h0
      simp at h0
    obtain ⟨hmem, hmin⟩ := List.min?_eq_some_iff.1 hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hmem
    refine ⟨i, Or.inl (List.mem_range.1 hi), fun j => ?_⟩
    rw [← List.rotate_mod w j]
    exact hmin _ (List.mem_map.2 ⟨_, List.mem_range.2 (Nat.mod_lt _ h), rfl⟩)

theorem dihedralEquiv_dihedralMin (w : List β) : DihedralEquiv w (dihedralMin w) :=
  (mem_dihedralWords_iff w _).1 (dihedralMin_spec w).1

theorem dihedralMin_le (w : List β) (i : ℕ) :
    dihedralMin w ≤ w.rotate i ∧ dihedralMin w ≤ w.reverse.rotate i :=
  ⟨(dihedralMin_spec w).2 _ (rotate_mem_dihedralWords w i).1,
    (dihedralMin_spec w).2 _ (rotate_mem_dihedralWords w i).2⟩

/-- Equal canonical words exactly for dihedrally equivalent words. -/
theorem dihedralMin_eq_iff (w w' : List β) :
    dihedralMin w = dihedralMin w' ↔ DihedralEquiv w w' := by
  constructor
  · intro h
    have h' := dihedralEquiv_dihedralMin w'
    rw [← h] at h'
    exact (dihedralEquiv_dihedralMin w).trans h'.symm
  · intro h
    have hle : ∀ {a b : List β}, DihedralEquiv a b → dihedralMin b ≤ dihedralMin a := by
      intro a b hab
      exact (dihedralMin_spec b).2 _
        ((mem_dihedralWords_iff b _).2 (hab.symm.trans (dihedralEquiv_dihedralMin a)))
    exact le_antisymm (hle h.symm) (hle h)

/-- The algorithm: a least rotation in each orientation, then the smaller word. -/
theorem dihedralMin_eq_min {w : List β} {i j : ℕ} (hi : IsLeastRotation w i)
    (hj : IsLeastRotation w.reverse j) :
    dihedralMin w = min (w.rotate i) (w.reverse.rotate j) := by
  apply le_antisymm
  · exact le_min (dihedralMin_le w i).1 (dihedralMin_le w j).2
  · obtain ⟨k, _, hk | hk⟩ := mem_dihedralWords.1 (dihedralMin_spec w).1
    · rw [hk]
      exact (min_le_left _ _).trans (hi.2 k)
    · rw [hk]
      exact (min_le_right _ _).trans (hj.2 k)

end GraphLinear.Necklace
