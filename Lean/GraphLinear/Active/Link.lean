import GraphLinear.Active.Core
import GraphLinear.Disparity.Phases
import GraphLinear.Isolation.Boundary
import GraphLinear.Isolation.Tail

/-!
# The link of the active vertices to disparity and isolation

For a graph `J` on `[n]` with the active set `V` and the four marks `M`: the reference matrix
`B = Thin(J, Q₁)` of `disparity def::rows` (`refB`), the colouring `Q_*`, the uncovered set `U`
and the cells `𝒞` of `isolation def::parts` (`starCol`, `unc`, `cells`) and the numbers `λ_C` of
`isolation def::explore` (`lamOf`). For every colouring that respects the marks these data form
a `Frame` for the matrix `A = Thin(J, P)` and the first state `(V, P⁺⁺)` of the phases (steps AC1
to AC4 of `components lem::active`, `frame_of_respects`), so that the three sums of
`disparity lem::up`, `isolation lem::third` and `isolation lem::fourth` bound the weight of every
phase (`active_core`).
-/

namespace GraphLinear

open Finset

namespace Active

open Blocks Components Samples Scales Phases
open scoped Classical

variable {n : ℕ}

section Link

/-- The reference matrix `B = Thin(J, Q₁)` as a function of the marks. -/
noncomputable def refB (J : Graph n) (V : Finset (Fin n)) (M : Marks n) : Mat n :=
  Disparity.refMat J V (M 0) (M 1)

/-- The colouring `Q_*` of `isolation def::parts` for `q = Q₁⁺⁺` and the third sample, as a
function of the marks. -/
noncomputable def starCol (J : Graph n) (V : Finset (Fin n)) (M : Marks n) : Fin n → ℕ :=
  Isolation.star (refB J V M) V (M 2) (Disparity.refCol J V (M 0) (M 1))

/-- The set `U` of the points not covered by the third sample, as a function of the marks. -/
noncomputable def unc (J : Graph n) (V : Finset (Fin n)) (M : Marks n) : Finset (Fin n) :=
  Isolation.uncovered (refB J V M) V (M 2)

/-- The family `𝒞` of the cells of `Q_*` inside the covered set, as a function of the marks. -/
noncomputable def cells (J : Graph n) (V : Finset (Fin n)) (M : Marks n) :
    Finset (Finset (Fin n)) :=
  Isolation.coveredCells (refB J V M) V (M 2) (starCol J V M)

/-- `λ_C` for the exploration of `C` with the fourth sample, as a function of the marks. -/
noncomputable def lamOf (J : Graph n) (V : Finset (Fin n)) (M : Marks n) (C : Finset (Fin n)) :
    ℕ :=
  Isolation.lam (refB J V M) V (starCol J V M) C (M 3)

variable (J : Graph n) (V : Finset (Fin n))

/-- `B` does not depend on the third sample. -/
theorem refB_update_two (M : Marks n) (N : Sample n) :
    refB J V (Function.update M 2 N) = refB J V M := by
  unfold refB
  rw [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]

/-- `B` does not depend on the fourth sample. -/
theorem refB_update_three (M : Marks n) (N : Sample n) :
    refB J V (Function.update M 3 N) = refB J V M := by
  unfold refB
  rw [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3)]

/-- `Q_*` does not depend on the fourth sample. -/
theorem starCol_update_three (M : Marks n) (N : Sample n) :
    starCol J V (Function.update M 3 N) = starCol J V M := by
  unfold starCol
  rw [refB_update_three, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]

/-- `𝒞` does not depend on the fourth sample. -/
theorem cells_update_three (M : Marks n) (N : Sample n) :
    cells J V (Function.update M 3 N) = cells J V M := by
  unfold cells
  rw [refB_update_three, starCol_update_three,
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]

variable {J V} {M : Marks n} {c₀ : Fin n → ℕ}

/-- The colouring `starCol` is a `Q_*`. -/
theorem isStar_starCol (J : Graph n) (V : Finset (Fin n)) (M : Marks n) :
    Isolation.IsStar (refB J V M) V (M 2) (Disparity.refCol J V (M 0) (M 1)) (starCol J V M) :=
  Isolation.isStar_star _ _ _ _

/-- The first colours `P⁺⁺` of the phases refine the initial colours. -/
theorem start_col_refinesOn (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) :
    RefinesOn V (start J V c₀).col c₀ :=
  roundsOn_refinesOn (adjMat J) V c₀ (Nat.zero_le 5)

/-- **Step AC1, the last part** ("adjacency in `J` to each point of `M₃` is already recorded by
the first round. The block changes between `J` and `B` on `Q₁⁺⁺` now determine the same
adjacency in `B`. Thus `P⁺⁺` refines `Q_*`"): for a colouring that respects the marks the first
colours of the phases refine `Q_*`. -/
theorem refinesOn_starCol_of_respects (hres : Respects V M c₀) :
    RefinesOn V (start J V c₀).col (starCol J V M) := by
  intro x hx y hy hxy
  have hq := Disparity.refinesOn_start_col_of_respects J hres x hx y hy hxy
  have hc0 : c₀ x = c₀ y := start_col_refinesOn J V c₀ x hx y hy hxy
  refine ((isStar_starCol J V M) x hx y hy).2 ⟨hq, ?_, fun v hv hMv => ?_⟩
  · rintro (h | h)
    · exact (hres x hx ⟨2, h⟩ y hy hc0.symm).symm
    · exact hres y hy ⟨2, h⟩ x hx hc0
  · have h1 : round (adjMat J) V c₀ x = round (adjMat J) V c₀ y :=
      roundsOn_refinesOn (adjMat J) V c₀ (show 1 ≤ 5 by norm_num) x hx y hy hxy
    have hadj := Disparity.adj_eq_of_round_eq J c₀ hx hy hv (hres v hv ⟨2, hMv⟩) h1
    have hb := Disparity.refMat_blockChange J V (M 0) (M 1) x hx y hy v hv v hv hq rfl
    rw [hadj] at hb
    show Disparity.refMat J V (M 0) (M 1) x v = Disparity.refMat J V (M 0) (M 1) y v
    revert hb
    cases adjMat J y v <;> cases Disparity.refMat J V (M 0) (M 1) x v <;>
      cases Disparity.refMat J V (M 0) (M 1) y v <;> simp

/-- Step AC1 ("and individualizes `M₄`"): the first colours of the phases isolate the fourth
sample. -/
theorem isolates_start_col (hres : Respects V M c₀) (i : Fin 4) :
    Isolates V (M i) (start J V c₀).col :=
  fun x hx hM y hy hc =>
    hres.isolates i x hx hM y hy (start_col_refinesOn J V c₀ y hy x hx hc)

/-- **Steps AC1 to AC4: the data of disparity and isolation form a frame.** For every colouring
`c₀` that respects the marks: `A = Thin(J, P)` and `B = Thin(J, Q₁)` are symmetric and differ by
block changes on `P⁺⁺` (step AC2); `P⁺⁺` refines `Q_*`, so `U` and the cells of `𝒞` are unions
of cells of `P⁺⁺` (step AC1); and for `C ∈ 𝒞` and `k ≥ λ_C` the explored set `W_C` contains
`C`, has at most `λ_C` points and is closed after `k` rounds on the whole `A` from `P⁺⁺`:
`k` rounds on `A` and on `B` from `P⁺⁺` have the same cells (step AC4, refinement
lem::monotone), and `isolation lem::boundary` applies with `c₀ := P⁺⁺`. -/
theorem frame_of_respects (hres : Respects V M c₀) :
    Frame (startMat J V c₀) (refB J V M) (start J V c₀) (unc J V M) (cells J V M)
      (lamOf J V M) := by
  have hs := isStar_starCol J V M
  have href := refinesOn_starCol_of_respects (J := J) hres
  have hAB : BlockChange V (start J V c₀).col (startMat J V c₀) (refB J V M) :=
    Disparity.blockChange_startMat_refMat J hres
  have hB : IsSymmOn (refB J V M) V := Disparity.refMat_isSymmOn J V (M 0) (M 1)
  refine ⟨startMat_isSymmOn J V c₀, hB, hAB,
    IsUnionOn.of_refinesOn href (Isolation.uncovered_isUnionOn hs), fun x hx hxU => ?_,
    fun C hC => ?_, fun C hC => ?_, fun C hC k hk => ?_⟩
  · have hxT : x ∈ Isolation.covered (refB J V M) V (M 2) := by
      by_contra h
      exact hxU (mem_sdiff.2 ⟨hx, h⟩)
    exact ⟨cellOn V (starCol J V M) x, Isolation.mem_coveredCells.2 ⟨x, hxT, rfl⟩,
      self_mem_cellOn _ hx⟩
  · obtain ⟨x, -, rfl⟩ := Isolation.coveredCells_cell hC
    exact IsUnionOn.of_refinesOn href (Isolation.isUnionOn_cellOn V _ x)
  · exact disjoint_of_subset_left (Isolation.coveredCells_subset hs hC) disjoint_sdiff
  · have hCu : IsUnionOn V (starCol J V M) C := by
      obtain ⟨x, -, rfl⟩ := Isolation.coveredCells_cell hC
      exact Isolation.isUnionOn_cellOn V _ x
    obtain ⟨h1, -, h3, h4, h5⟩ := Isolation.boundary (refB J V M) V hB (starCol J V M) C hCu
      (M 3) (start J V c₀).col href (isolates_start_col hres 3) k hk
      (roundsOn (startMat J V c₀) V (start J V c₀).col k)
      (roundsOn_refinesOn_of_blockChange hAB (RefinesOn.refl _ _) (RefinesOn.refl _ _) k)
    exact ⟨_, h1, h3, h4, h5⟩

/-- **`components lem::active`, the deterministic core**: for a graph
`J` on `[n]` with the active set `V`, marks `M` and ANY colouring `c₀` that respects them, let
`A = Thin(J, P)` be the matrix of the phases, `B` the reference matrix, `g = f_{8(a+1)}` and
`w = n + |E(J)|`. If
`∑_x (1 + d_A(x))² ≤ K₁ w` (`disparity lem::up` with refinement lem::thin, step AC2),
`∑_x g(b_x) ≤ K₂ w` (`isolation lem::third`) and
`∑_{C ∈ 𝒞} λ_C g(λ_C) ≤ K₃ w` (`isolation lem::fourth`),
then for every phase `i` the weight of the set remaining after the parameter `t = 2 ^ i` is at
most `(K₁ + K₂ + K₃) w / f_a(t)`. -/
theorem active_core {j : ℕ} (hj : 1 ≤ j) (a : ℕ) (hres : Respects V M c₀) {K₁ K₂ K₃ : ℕ}
    (hup : ∑ x ∈ V, (1 + mdegOn (startMat J V c₀) V x) ^ 2 ≤ K₁ * (n + Input.edgeCount J))
    (hthird : ∑ x ∈ V, f (8 * (a + 1)) j (Isolation.bOf (refB J V M) V (M 2) x) ≤
      K₂ * (n + Input.edgeCount J))
    (hfourth : ∑ C ∈ cells J V M, lamOf J V M C * f (8 * (a + 1)) j (lamOf J V M C) ≤
      K₃ * (n + Input.edgeCount J)) :
    ActiveBound a j (K₁ + K₂ + K₃) n J V c₀ := by
  intro i
  refine (frame_of_respects (J := J) hres).weight_mul_f_le hj a hup ?_ hfourth i
  refine le_trans ?_ hthird
  calc ∑ x ∈ unc J V M, f (8 * (a + 1)) j #(compAt (offDiag (refB J V M)) (unc J V M) x)
      = ∑ x ∈ unc J V M, f (8 * (a + 1)) j (Isolation.bOf (refB J V M) V (M 2) x) :=
        sum_congr rfl fun x hx => by
          have hx' : x ∈ Isolation.uncovered (refB J V M) V (M 2) := hx
          unfold Isolation.bOf
          rw [ite_eq_left hx']
          rfl
    _ ≤ ∑ x ∈ V, f (8 * (a + 1)) j (Isolation.bOf (refB J V M) V (M 2) x) :=
        sum_le_sum_of_subset (Isolation.uncovered_subset _ _ _)

end Link

end Active

end GraphLinear
