import GraphLinear.Naming.Batches

/-!
# The threshold of the naming procedure as a bound on the words

Algorithm batches declines unless `r₀ < ⌊⌊log₂ N⌋ / 16⌋`, that is below
`Nmin = 2^262160`. Above the threshold the constant `etaInv` of the final test is smaller than
`N` (`etaInv_lt`, `large_N`), so a machine whose words hold `N` holds `etaInv`; and `Batches` is
the run of all rounds of the schedule followed by the final test (`batches_eq_of_large`).
-/

namespace GraphLinear.Naming

open Finset
open scoped Classical

variable {n : ℕ}

set_option exponentiation.threshold 4096 in
/-- The bound `etaInv < 2^4000`. -/
theorem etaInv_lt : etaInv < 2 ^ 4000 := by
  unfold etaInv
  have e : (128 : ℕ) ^ 128 = 2 ^ 896 :=
    calc (128 : ℕ) ^ 128 = (2 ^ 7) ^ 128 := rfl
      _ = 2 ^ 896 := by rw [← pow_mul]
  have h1 : Nat.factorial 128 ≤ 2 ^ 896 := (Nat.factorial_le_pow 128).trans_eq e
  calc 2000 * Nat.factorial 128 * 2 ^ (23 * 128) ≤ 2 ^ 11 * 2 ^ 896 * 2 ^ (23 * 128) := by
        gcongr; norm_num
    _ = 2 ^ (11 + 896 + 23 * 128) := by rw [pow_add, pow_add]
    _ < 2 ^ 4000 := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- Above the threshold, `N ≥ 2^262160`. -/
theorem large_N {N : ℕ} (h : r₀ < Nat.log 2 N / 16) : 2 ^ 262160 ≤ N := by
  have := (large_iff N).1 h
  rwa [Nmin_eq] at this

set_option exponentiation.threshold 4096 in
/-- Above the threshold, `etaInv < N`. -/
theorem etaInv_lt_of_large {N : ℕ} (h : r₀ < Nat.log 2 N / 16) : etaInv < N := by
  have h1 : 2 ^ 4000 ≤ Nmin := by
    rw [Nmin]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [r₀_eq]; omega)
  exact etaInv_lt.trans_le (h1.trans ((large_iff N).1 h))

/-- Above the threshold, `Batches` runs all rounds of the schedule and makes the final test. -/
theorem batches_eq_of_large {X : Graph n} {W : Finset (Fin n)} {P₀ : Cells n} {N : ℕ}
    (h : r₀ < Nat.log 2 N / 16) :
    batches X W P₀ N = (runTo X N W P₀ (schedule N).length).bind fun st =>
      if N ≤ etaInv * (names st.Q).length then some (names st.Q) else none := by
  unfold batches
  simp [show ¬ Nat.log 2 N / 16 ≤ r₀ by omega]

end GraphLinear.Naming
