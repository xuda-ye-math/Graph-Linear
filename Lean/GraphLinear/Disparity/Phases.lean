import GraphLinear.Disparity.Respects
import GraphLinear.Phases.Basic

/-!
# Disparity in the terms of the phases

The matrix of the phases is `Phases.startMat J act c₀ = Thin(J, P)` with `P` three rounds on
`J` from the initial colours `c₀`, and the first colours of the phases are
`(Phases.start J act c₀).col = P⁺⁺`. For every colouring `c₀` that respects the marks:
`P` refines `Q₁` and `P⁺⁺` refines `Q₁⁺⁺` (`refinesOn_prepCol_of_respects`,
`refinesOn_start_col_of_respects`); the matrix of the phases is a block change on `P⁺⁺` away
from the reference matrix `B = Thin(J, Q₁)` (`blockChange_startMat_refMat`); and on the event
of `disparity lem::up` its degrees are at most `8L` with `∑_x f_a(d(x)) ≤ K (n + |E(J)|)` and
`∑_x (1 + d(x))² ≤ 16 K (n + |E(J)|)` (`UpDegrees.startMat_deg_le`,
`UpDegrees.startMat_sum_le`, `UpEvent.sum_sq_startMat_le`). `up_startMat` is `lem::up` for the
matrix of the phases, simultaneously for all colourings respecting the marks.
-/

namespace GraphLinear.Disparity

open Finset Blocks Samples Scales

variable {n : ℕ}

/-- The matrix of the phases is `Thin(J, P)`, `P` three rounds on `J` from `c₀`. -/
theorem startMat_eq (J : Graph n) (act : Finset (Fin n)) (c₀ : Fin n → ℕ) :
    Phases.startMat J act c₀ = thin (adjMat J) act (roundsOn (adjMat J) act c₀ 3) := rfl

/-- The first colours of the phases are five rounds on `J` from `c₀`. -/
theorem start_col_eq (J : Graph n) (act : Finset (Fin n)) (c₀ : Fin n → ℕ) :
    (Phases.start J act c₀).col = roundsOn (adjMat J) act c₀ 5 := rfl

/-- `StartBound` in the terms of the phases: the degrees of the matrix of the phases are at most
`8L` and `∑_x f_a(d(x)) ≤ K (n + |E(J)|)`. -/
theorem startBound_iff {a j : ℕ} {K : ℝ} {J : Graph n} {act : Finset (Fin n)}
    {c₀ : Fin n → ℕ} :
    StartBound a j K n J act c₀ ↔
      (∀ x ∈ act, mdegOn (Phases.startMat J act c₀) act x ≤ 8 * L j n) ∧
        (∑ x ∈ act, (f a j (mdegOn (Phases.startMat J act c₀) act x) : ℝ)) ≤
          K * ((n : ℝ) + Input.edgeCount J) :=
  Iff.rfl

/-- For a colouring `c₀` that respects the marks, the colouring `P` of the preparation refines
`Q₁`. -/
theorem refinesOn_prepCol_of_respects (J : Graph n) {act : Finset (Fin n)} {M : Marks n}
    {c₀ : Fin n → ℕ} (h : Respects act M c₀) :
    RefinesOn act (Phases.prepCol J act c₀ 3) (Q₁ J act (M 0) (M 1)) :=
  refinesOn_Q₁_of_respects J h

/-- For a colouring `c₀` that respects the marks, the first colours of the phases refine the
colours `Q₁⁺⁺` kept with the reference matrix. -/
theorem refinesOn_start_col_of_respects (J : Graph n) {act : Finset (Fin n)} {M : Marks n}
    {c₀ : Fin n → ℕ} (h : Respects act M c₀) :
    RefinesOn act (Phases.start J act c₀).col (refCol J act (M 0) (M 1)) :=
  refinesOn_refCol_of_respects J h

/-- **The matrix of the phases is a block change away from the reference matrix**: for a
colouring `c₀` that respects the marks, `Phases.startMat J act c₀` and `B = Thin(J, Q₁)` differ
by block changes on the first colours of the phases. -/
theorem blockChange_startMat_refMat (J : Graph n) {act : Finset (Fin n)} {M : Marks n}
    {c₀ : Fin n → ℕ} (h : Respects act M c₀) :
    BlockChange act (Phases.start J act c₀).col (Phases.startMat J act c₀)
      (refMat J act (M 0) (M 1)) :=
  blockChange_thin_refMat J h

/-- On the event of `lem::up` with the degrees, the matrix of the phases has maximum degree at
most `8L` for every colouring `c₀` that respects the marks. -/
theorem UpDegrees.startMat_deg_le {a j : ℕ} {K : ℝ} {J : Graph n} {act : Finset (Fin n)}
    {M : Marks n} (h : UpDegrees a j K J act (M 0) (M 1)) {c₀ : Fin n → ℕ}
    (hc : Respects act M c₀) {x : Fin n} (hx : x ∈ act) :
    mdegOn (Phases.startMat J act c₀) act x ≤ 8 * L j n :=
  h.deg_le _ (refinesOn_Q₁_of_respects J hc) x hx

/-- On the event of `lem::up` with the degrees, `∑_x f_a(d(x)) ≤ K (n + |E(J)|)` for the degrees
of the matrix of the phases, for every colouring `c₀` that respects the marks. -/
theorem UpDegrees.startMat_sum_le {a j : ℕ} {K : ℝ} {J : Graph n} {act : Finset (Fin n)}
    {M : Marks n} (h : UpDegrees a j K J act (M 0) (M 1)) {c₀ : Fin n → ℕ}
    (hc : Respects act M c₀) :
    (∑ x ∈ act, (f a j (mdegOn (Phases.startMat J act c₀) act x) : ℝ)) ≤
      K * ((n : ℝ) + Input.edgeCount J) :=
  h.sum_deg_le _ (refinesOn_Q₁_of_respects J hc)

/-- On the event of `lem::up` with the degrees, the matrix of the phases satisfies `StartBound`
for every colouring `c₀` that respects the marks. -/
theorem UpDegrees.startBound {a j : ℕ} {K : ℝ} {J : Graph n} {act : Finset (Fin n)}
    {M : Marks n} (h : UpDegrees a j K J act (M 0) (M 1)) {c₀ : Fin n → ℕ}
    (hc : Respects act M c₀) : StartBound a j K n J act c₀ :=
  ⟨fun _ hx => h.startMat_deg_le hc hx, h.startMat_sum_le hc⟩

/-- On the event of `lem::up` for the coefficient two, `∑_x (1 + d(x))² ≤ 16 K (n + |E(J)|)` for
the degrees of the matrix of the phases, for every colouring `c₀` that respects the marks
(`components lem::active`). -/
theorem UpEvent.sum_sq_startMat_le {j : ℕ} (hj : 1 ≤ j) {K : ℝ} {J : Graph n}
    {act : Finset (Fin n)} {M : Marks n} (h : UpEvent 2 j K J act (M 0) (M 1))
    {c₀ : Fin n → ℕ} (hc : Respects act M c₀) :
    (∑ x ∈ act, ((1 + mdegOn (Phases.startMat J act c₀) act x : ℕ) : ℝ) ^ 2) ≤
      16 * (K * ((n : ℝ) + Input.edgeCount J)) :=
  h.sum_sq_mdegOn_thin_le hj (refinesOn_Q₁_of_respects J hc)

/-- **`disparity lem::up` for the matrix of the phases**: for every coefficient `a` there are
`c > 0`, `K`, `N₀` such that for `n ≥ N₀`, every graph and every active set, except with
probability `exp (-c L)` over the marks, for every colouring `c₀` that respects the marks the
matrix `Phases.startMat J act c₀` has maximum degree at most `8L` and
`∑_x f_a(d(x)) ≤ K (n + |E(J)|)`. -/
theorem up_startMat (a j : ℕ) (hj : 1 ≤ j) : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∀ (J : Graph n) (act : Finset (Fin n)),
      markProb {M : Marks n | ∃ c₀ : Fin n → ℕ, Respects act M c₀ ∧
        ¬ ((∀ x ∈ act, mdegOn (Phases.startMat J act c₀) act x ≤ 8 * L j n) ∧
          (∑ x ∈ act, (f a j (mdegOn (Phases.startMat J act c₀) act x) : ℝ)) ≤
            K * ((n : ℝ) + Input.edgeCount J))} ≤ Real.exp (-c * (L j n : ℝ)) :=
  up_respects a j hj

end GraphLinear.Disparity
