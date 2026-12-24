import GraphLinear.Phases.Basic
import GraphLinear.Blocks.OrderType

/-!
# Compression of the colours between the phases

components def::phases, step 3: "restrict `A` and the colors to the survivors, compressing
colors in their previous order". The phases of `Phases.stateAt` keep the last colours `q_i` as
the colours of the survivors; the run with compressed colours (`stateAtC`) has the same active
sets, the same cut matrices inside the active sets, the same last colours and the same removed
sets, and its colours differ by an order isomorphism (`stateAtC_spec`). So the output relation,
the counted cost and the compared data are those of the compressed run.
-/

namespace GraphLinear.Phases

open Finset Blocks Components Scales
open scoped Classical

variable {n : ℕ}


/-- components def::phases, step 3, with compression: the survivors with the ranks of their last
colours among the survivors. -/
noncomputable def nextC (A : Mat n) (s : State n) (t : ℕ) : State n :=
  ⟨s.act \ removed A s t, fun v =>
    Rank.rankIn ((s.act \ removed A s t).image (lastCol A s t)) (lastCol A s t v)⟩

/-- The states of the phases with compressed colours. -/
noncomputable def stateAtC (A : Mat n) (s₀ : State n) : ℕ → State n
  | 0 => s₀
  | i + 1 => nextC A (stateAtC A s₀ i) (2 ^ i)




/-- **The phases with compressed colours and the phases of `stateAt`**: the same active sets,
colours of the same order type, the same cut matrices inside the active sets, the same last
colours and the same removed sets. -/
theorem stateAtC_spec (A : Mat n) (s₀ : State n) (i : ℕ) :
    (stateAtC A s₀ i).act = actAt A s₀ i ∧
      OrdEqOn (actAt A s₀ i) (colAt A s₀ i) (stateAtC A s₀ i).col ∧
      (∀ x ∈ actAt A s₀ i, ∀ y ∈ actAt A s₀ i,
        cutMat A (stateAtC A s₀ i) (2 ^ i) x y = cutAt A s₀ i x y) ∧
      (∀ x ∈ actAt A s₀ i, lastCol A (stateAtC A s₀ i) (2 ^ i) x = lastAt A s₀ i x) ∧
      removed A (stateAtC A s₀ i) (2 ^ i) = removedAt A s₀ i := by
  have step : ∀ i, (stateAtC A s₀ i).act = actAt A s₀ i →
      OrdEqOn (actAt A s₀ i) (colAt A s₀ i) (stateAtC A s₀ i).col →
      (∀ x ∈ actAt A s₀ i, ∀ y ∈ actAt A s₀ i,
        cutMat A (stateAtC A s₀ i) (2 ^ i) x y = cutAt A s₀ i x y) ∧
      (∀ x ∈ actAt A s₀ i, lastCol A (stateAtC A s₀ i) (2 ^ i) x = lastAt A s₀ i x) ∧
      removed A (stateAtC A s₀ i) (2 ^ i) = removedAt A s₀ i := by
    intro i hact hord
    have hcut : ∀ x ∈ actAt A s₀ i, ∀ y ∈ actAt A s₀ i,
        cutMat A (stateAtC A s₀ i) (2 ^ i) x y = cutAt A s₀ i x y := by
      intro x hx y hy
      show cut A (stateAtC A s₀ i).act (stateAtC A s₀ i).col (2 ^ i) x y =
        cut A (actAt A s₀ i) (colAt A s₀ i) (2 ^ i) x y
      rw [hact]
      exact cut_congr_ord A hord (2 ^ i) hx hy
    refine ⟨hcut, fun x hx => ?_, ?_⟩
    · show roundsOn A (stateAtC A s₀ i).act (stateAtC A s₀ i).col (5 * 2 ^ i + 1) x =
        roundsOn A (actAt A s₀ i) (colAt A s₀ i) (5 * 2 ^ i + 1) x
      rw [hact]
      exact roundsOn_congr_ord A hord (Nat.le_add_left 1 _) hx
    · show Pieces.small (cutMat A (stateAtC A s₀ i) (2 ^ i)) (stateAtC A s₀ i).act (2 * 2 ^ i) =
        Pieces.small (cutAt A s₀ i) (actAt A s₀ i) (2 * 2 ^ i)
      rw [hact]
      exact Pieces.small_congr hcut _
  have main : ∀ i, (stateAtC A s₀ i).act = actAt A s₀ i ∧
      OrdEqOn (actAt A s₀ i) (colAt A s₀ i) (stateAtC A s₀ i).col := by
    intro i
    induction i with
    | zero => exact ⟨rfl, fun _ _ _ _ => Iff.rfl⟩
    | succ i ih =>
      obtain ⟨hact, hord⟩ := ih
      obtain ⟨-, hlast, hrem⟩ := step i hact hord
      have hact' : (stateAtC A s₀ (i + 1)).act = actAt A s₀ (i + 1) := by
        show (stateAtC A s₀ i).act \ removed A (stateAtC A s₀ i) (2 ^ i) =
          actAt A s₀ i \ removedAt A s₀ i
        rw [hact, hrem]
      refine ⟨hact', fun x hx y hy => ?_⟩
      have hx0 := actAt_succ_subset A s₀ i hx
      have hy0 := actAt_succ_subset A s₀ i hy
      have hx1 : x ∈ (stateAtC A s₀ i).act \ removed A (stateAtC A s₀ i) (2 ^ i) := by
        rw [hact, hrem]
        exact hx
      show lastAt A s₀ i x < lastAt A s₀ i y ↔
        Rank.rankIn (((stateAtC A s₀ i).act \ removed A (stateAtC A s₀ i) (2 ^ i)).image
          (lastCol A (stateAtC A s₀ i) (2 ^ i))) (lastCol A (stateAtC A s₀ i) (2 ^ i) x) <
        Rank.rankIn (((stateAtC A s₀ i).act \ removed A (stateAtC A s₀ i) (2 ^ i)).image
          (lastCol A (stateAtC A s₀ i) (2 ^ i))) (lastCol A (stateAtC A s₀ i) (2 ^ i) y)
      rw [Rank.rankIn_lt_rankIn_iff (mem_image_of_mem _ hx1), hlast x hx0, hlast y hy0]
  exact ⟨(main i).1, (main i).2, step i (main i).1 (main i).2⟩

end GraphLinear.Phases
