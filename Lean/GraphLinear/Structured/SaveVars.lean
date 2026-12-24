import GraphLinear.Structured.Arrays

/-!
# Saving and restoring variables

A routine that writes variables outside the window of its caller can be wrapped: the variables
are stored in an array before the routine and loaded back after it. Variables are named in the
program text, so the two passes are straight-line programs with one pair of statements per
variable.

* `saveVars x A v N` stores the variables `v, …, v + N - 1` into the cells `0, …, N - 1` of
  the array `A`, with the index variable `x`, in exactly `2 N` operations (`saveVars_wp`, with
  the description `Saved` of the state after it);
* `restoreVars x A v N` loads them back, in exactly `2 N` operations (`restoreVars_wp`, with
  the description `Restored`).
-/

namespace GraphLinear.Structured.SaveVars

open Machine

variable {w : ℕ}

/-- Store the variables `v, …, v + N - 1` into the cells `0, …, N - 1` of the array `A`; the
variable `x` holds the index. -/
def saveVars (x A v : ℕ) : ℕ → Stmt
  | 0 => .skip
  | N + 1 => .seq (saveVars x A v N) (.seq (.const x N) (.store A x (v + N)))

/-- Load the variables `v, …, v + N - 1` from the cells `0, …, N - 1` of the array `A`; the
variable `x` holds the index. -/
def restoreVars (x A v : ℕ) : ℕ → Stmt
  | 0 => .skip
  | N + 1 => .seq (restoreVars x A v N) (.seq (.const x N) (.load (v + N) A x))

/-- The state `τ` after the variables `v, …, v + N - 1` of `σ` were stored in the array `A`:
only the index variable `x` and the first `N` cells of `A` have changed. -/
structure Saved (x A v N : ℕ) (σ τ : HState) : Prop where
  len : (τ.arr A).length = (σ.arr A).length
  cells : ∀ i, i < N → (τ.arr A)[i]?.getD 0 = σ.var (v + i)
  var : ∀ y, y ≠ x → τ.var y = σ.var y
  arr : ∀ B, B ≠ A → τ.arr B = σ.arr B
  live : τ.live = σ.live
  inp : τ.inp = σ.inp
  out : τ.out = σ.out
  tape : τ.tape = σ.tape
  head : τ.head = σ.head

/-- Saving variables does not change the number of used cells. -/
theorem Saved.used {x A v N : ℕ} {σ τ : HState} (h : Saved x A v N σ τ) : τ.used = σ.used := by
  rw [HState.used, HState.used, h.live]
  refine usedOf_congr fun B _ => ?_
  by_cases hB : B = A
  · rw [hB, h.len]
  · rw [h.arr B hB]

/-- **Saving variables**: `saveVars x A v N` stores the variables `v, …, v + N - 1` into the
first `N` cells of the array `A`, in exactly `2 N` operations. -/
theorem saveVars_wp {x A v : ℕ} (hx : x < v) :
    ∀ (N : ℕ) (σ : HState), N ≤ (σ.arr A).length → N ≤ 2 ^ w →
      WP w (saveVars x A v N) (fun c τ => c = 2 * N ∧ Saved x A v N σ τ) σ
  | 0, σ, _, _ => by
    rw [saveVars, wp_skip]
    exact ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl, fun _ _ => rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  | N + 1, σ, hN, hw => by
    rw [saveVars, wp_seq]
    refine (saveVars_wp hx N σ (by omega) (by omega)).mono ?_
    rintro c τ ⟨rfl, h⟩
    have hlen := h.len
    wp_simp [show v + N ≠ x by omega]
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen]
    · intro i hi
      simp only [HState.setArr_arr, ↓reduceIte]
      by_cases hiN : i = N
      · subst hiN
        rw [List.getElem?_set_self (by omega), Option.getD_some, h.var _ (by omega)]
      · rw [List.getElem?_set_ne (fun e => hiN e.symm)]
        exact h.cells i (by omega)
    · intro y hy
      simp [hy, h.var y hy]
    · intro B hB
      simp [hB, h.arr B hB]
    · simpa using h.live
    · simpa using h.inp
    · simpa using h.out
    · simpa using h.tape
    · simpa using h.head

/-- The state `τ` after the variables `v, …, v + N - 1` were loaded from the array `A` of the
state `σ`: only these variables and the index variable `x` have changed. -/
structure Restored (x A v N : ℕ) (σ τ : HState) : Prop where
  vals : ∀ i, i < N → τ.var (v + i) = (σ.arr A)[i]?.getD 0
  var : ∀ y, y ≠ x → ¬ (v ≤ y ∧ y < v + N) → τ.var y = σ.var y
  arr : τ.arr = σ.arr
  live : τ.live = σ.live
  inp : τ.inp = σ.inp
  out : τ.out = σ.out
  tape : τ.tape = σ.tape
  head : τ.head = σ.head

/-- Restoring variables does not change the number of used cells. -/
theorem Restored.used {x A v N : ℕ} {σ τ : HState} (h : Restored x A v N σ τ) :
    τ.used = σ.used := by
  rw [HState.used, HState.used, h.live, h.arr]

/-- **Restoring variables**: `restoreVars x A v N` loads the variables `v, …, v + N - 1` from
the first `N` cells of the array `A`, in exactly `2 N` operations. -/
theorem restoreVars_wp {x A v : ℕ} (hx : x < v) :
    ∀ (N : ℕ) (σ : HState), N ≤ (σ.arr A).length → N ≤ 2 ^ w →
      WP w (restoreVars x A v N) (fun c τ => c = 2 * N ∧ Restored x A v N σ τ) σ
  | 0, σ, _, _ => by
    rw [restoreVars, wp_skip]
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ _ => rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
  | N + 1, σ, hN, hw => by
    rw [restoreVars, wp_seq]
    refine (restoreVars_wp hx N σ (by omega) (by omega)).mono ?_
    rintro c τ ⟨rfl, h⟩
    have harr := h.arr
    wp_simp [harr]
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hiN : i = N
      · subst hiN
        simp
      · simp only [HState.setVar_apply, show v + i ≠ v + N by omega,
          show v + i ≠ x by omega, ↓reduceIte]
        exact h.vals i (by omega)
    · intro y hy hv
      simp only [HState.setVar_apply, show y ≠ v + N by omega, hy, ↓reduceIte]
      exact h.var y hy (by omega)
    · simpa using h.arr
    · simpa using h.live
    · simpa using h.inp
    · simpa using h.out
    · simpa using h.tape
    · simpa using h.head

end GraphLinear.Structured.SaveVars
