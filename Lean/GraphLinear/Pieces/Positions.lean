import GraphLinear.Pieces.Basic

/-!
# Canonical records for selected components: positions

records lem::pieces. The positions given by an admissible order: every vertex of `R` is
enumerated by a piece, the offsets of the pieces increase, and an admissible order is a bijection
from `R` onto `{0, …, |R| - 1}`.
-/

namespace GraphLinear.Pieces

open Finset Blocks Components
open scoped Classical

variable {n : ℕ} {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}

/-- Every selected vertex is enumerated by a piece. -/
theorem exists_enum_eq {E : Mat n} {q : Fin n → ℕ} {R : Finset (Fin n)}
    {ps : List (Residual.Piece n)} (hps : Residual.IsPieces lc (graph E R) (input E q R) ps)
    {v : Fin n} (hv : v ∈ R) :
    ∃ t, ∃ ht : t < ps.length, ∃ a : Fin ps[t].size, ps[t].enum a = v := by
  have hc : compAt (offDiag E) R v ∈ Residual.components (graph E R) (input E q R) := by
    rw [components_input]
    exact compAt_mem_comps _ hv
  obtain ⟨p, hp, hsupp⟩ := List.mem_map.1 ((hps.2.2.1 _).1 hc)
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hp
  have hvs : v ∈ ps[t].support := by
    rw [hsupp]
    exact mem_compAt_self _ _ _
  obtain ⟨a, -, ha⟩ := mem_image.1 hvs
  exact ⟨t, ht, a, ha⟩

/-- The offsets of the pieces: one more piece. -/
theorem offset_succ (ps : List (Residual.Piece n)) {t : ℕ} (ht : t < ps.length) :
    ((ps.take (t + 1)).map Residual.Piece.size).sum =
      ((ps.take t).map Residual.Piece.size).sum + ps[t].size := by
  rw [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append]
  simp

/-- An offset is at most the sum of all sizes. -/
theorem offset_le (ps : List (Residual.Piece n)) (u : ℕ) :
    ((ps.take u).map Residual.Piece.size).sum ≤ (ps.map Residual.Piece.size).sum := by
  conv_rhs => rw [← List.take_append_drop u ps, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- The offsets increase. -/
theorem offset_mono (ps : List (Residual.Piece n)) {t s : ℕ} (h : t ≤ s) :
    ((ps.take t).map Residual.Piece.size).sum ≤ ((ps.take s).map Residual.Piece.size).sum := by
  have h1 := offset_le (ps.take s) t
  rwa [List.take_take, Nat.min_eq_left h] at h1

/-- The sizes of the pieces add up to the number of selected vertices. -/
theorem sum_size_eq {E : Mat n} {q : Fin n → ℕ} {R : Finset (Fin n)}
    {ps : List (Residual.Piece n)} (hps : Residual.IsPieces lc (graph E R) (input E q R) ps) :
    (ps.map Residual.Piece.size).sum = #R := by
  have h1 : ps.map Residual.Piece.size = (ps.map Residual.Piece.support).map card := by
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    show p.size = #(univ.image p.enum)
    rw [card_image_of_injective _ (hps.1 p hp), card_univ, Fintype.card_fin]
  have h2 : (ps.map Residual.Piece.support).toFinset = comps (offDiag E) R := by
    ext T
    rw [List.mem_toFinset, ← components_input E q R]
    exact (hps.2.2.1 T).symm
  rw [h1, ← List.sum_toFinset _ hps.2.1, h2, ← card_eq_sum_card_comps]

/-- records lem::pieces, the positions: an admissible order is injective on `R` (the supports
of the pieces are the components of `E[R]`; inside a piece the label is injective; the blocks
`[offset, offset + size)` are disjoint). -/
theorem IsOrder.injOn {E : Mat n} {q : Fin n → ℕ} {R : Finset (Fin n)} {ρ : Fin n → ℕ}
    (h : IsOrder lc E q R ρ) : Set.InjOn ρ (R : Set (Fin n)) := by
  obtain ⟨ps, ⟨hps, -⟩, hρ⟩ := h
  intro v hv w hw hvw
  obtain ⟨t, ht, a, rfl⟩ := exists_enum_eq hps (mem_coe.1 hv)
  obtain ⟨s, hs, b, rfl⟩ := exists_enum_eq hps (mem_coe.1 hw)
  rw [hρ t ht a, hρ s hs b] at hvw
  have ha : (ps[t].label a : ℕ) < ps[t].size := (ps[t].label a).isLt
  have hb : (ps[s].label b : ℕ) < ps[s].size := (ps[s].label b).isLt
  have hts : t = s := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := offset_succ ps ht
      have h2 := offset_mono ps (show t + 1 ≤ s by omega)
      omega
    · have h1 := offset_succ ps hs
      have h2 := offset_mono ps (show s + 1 ≤ t by omega)
      omega
  subst hts
  have hab : ps[t].label a = ps[t].label b := Fin.ext (by omega)
  have hab' : a = b := ps[t].label.injective hab
  rw [hab']

/-- records lem::pieces, the positions: an admissible order takes exactly the values
`0, …, |R| - 1` on `R` (the supports cover `R` and the sizes add up to `|R|`). -/
theorem IsOrder.image_eq {E : Mat n} {q : Fin n → ℕ} {R : Finset (Fin n)} {ρ : Fin n → ℕ}
    (h : IsOrder lc E q R ρ) : R.image ρ = range #R := by
  have hinj := h.injOn
  obtain ⟨ps, ⟨hps, -⟩, hρ⟩ := h
  refine eq_of_subset_of_card_le (fun r hr => ?_) (le_of_eq ?_)
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hr
    obtain ⟨t, ht, a, rfl⟩ := exists_enum_eq hps hv
    rw [hρ t ht a, mem_range, ← sum_size_eq hps]
    have ha : (ps[t].label a : ℕ) < ps[t].size := (ps[t].label a).isLt
    have h1 := offset_succ ps ht
    have h2 := offset_le ps (t + 1)
    omega
  · rw [card_range, card_image_of_injOn hinj]

end GraphLinear.Pieces
