import GraphLinear.Structured.Arrays
import GraphLinear.Structured.ForLoop

/-!
# Copying an array

`copyArr s lim one src dst` copies the array `src` of `N` words, `N` in the variable `lim`, into
the array `dst` of the same length, with the loop variables `s`, `s + 1`, `s + 2` and the
constant `1` in the variable `one`; it costs at most `5 N + 3` operations (`copyArr_wp`).
-/

namespace GraphLinear.Driver

open Machine Structured

variable {w : ℕ}

/-- `dst[i] := src[i]` for `i` below the value of `lim`. -/
def copyArr (s lim one src dst : ℕ) : Stmt :=
  forLoop s lim (s + 1) one (.seq (.load (s + 2) src s) (.store dst s (s + 2)))

/-- Copying an array of `N` words costs at most `5 N + 3` operations. -/
theorem copyArr_wp {s lim one src dst N : ℕ} {σ : HState} (hl : lim < s ∨ s + 2 < lim)
    (ho : one < s ∨ s + 2 < one) (hN : σ.var lim = N) (h1 : σ.var one = 1)
    (hs : (σ.arr src).length = N) (hd : (σ.arr dst).length = N) (hne : src ≠ dst)
    (hw : N + 1 < 2 ^ w) :
    WP w (copyArr s lim one src dst) (fun c τ => c ≤ 5 * N + 3 ∧ τ.arr dst = σ.arr src) σ := by
  refine forLoop_wp_const N (fun k ρ => ρ.arr src = σ.arr src ∧
      ρ.arr dst = tab N (fun i => if i < k then (σ.arr src)[i]?.getD 0
        else (σ.arr dst)[i]?.getD 0)) 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega) (by simp [Stmt.Assigns]; omega)
    hN h1 hw (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h) ⟨rfl, ?_⟩
    (fun k ρ hk ⟨hL, hP⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨hL, hP⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab hd
  · wp_simp [hi, hL, hP, hne]
    refine ⟨by omega, by simpa using hk, by omega, ?_⟩
    rw [set_tab]
    refine tab_congr fun i hi' => ?_
    rw [Function.update_apply]
    by_cases h₁ : i = k
    · subst h₁; simp
    · simp only [h₁, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · rw [hP]
    refine (tab_congr fun i hi => ?_).trans (eq_tab hs).symm
    simp [hi]

/-- The copy assigns only its three loop variables. -/
theorem copyArr_assigns {s lim one src dst x : ℕ} (h : (copyArr s lim one src dst).Assigns x) :
    s ≤ x ∧ x ≤ s + 2 := by
  simp [copyArr, forLoop, Stmt.Assigns] at h
  omega

/-- The copy writes only its destination. -/
theorem copyArr_writes {s lim one src dst B : ℕ} (h : (copyArr s lim one src dst).Writes B) :
    B = dst := by
  simpa [copyArr, forLoop, Stmt.Writes] using h

/-- The copy does not push, read, print or move the tape head. -/
theorem copyArr_quiet {s lim one src dst : ℕ} :
    (∀ B, ¬ (copyArr s lim one src dst).Pushes B) ∧ ¬ (copyArr s lim one src dst).Reads ∧
      ¬ (copyArr s lim one src dst).Prints ∧ ¬ (copyArr s lim one src dst).Moves := by
  simp [copyArr, forLoop, Stmt.Pushes, Stmt.Reads, Stmt.Prints, Stmt.Moves]

end GraphLinear.Driver
