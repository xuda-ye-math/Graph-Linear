import GraphLinear.Components.Dense
import GraphLinear.Dense.Layout
import GraphLinear.Dense.RefData

/-!
# The cost of the dense branch in the counted cost, and its word conditions

* `refCost_le_denseCount`: when the cost of a residual component is at most `f A j`, the cost
  bound of the branch on `G`, which is also the bound of the comparison of every second graph
  with `G`, is at most `32000 (denseCount A j G + 1)`, the counted cost of
  components thm::dense.
* `compCost_le_f`: the cost `Fl k + 50 (k² + 1)` of a component is at most `f (A + 8) j k` when
  the local canonization costs at most `f A j k`.
* `words_wordSize`: the word conditions of the branch hold on words of `wordSize κ n` bits for
  `κ ≥ 34`.
-/

namespace GraphLinear.Dense

open Finset Scales Input Refine Propagation
open scoped Classical

variable {n : ℕ}

/-- The cost bound of the branch on `X` against the counted cost `denseCount` of
components thm::dense, when the cost of a component is at most `f A j`. -/
theorem refCost_refOf_le_denseCount {Fc : ℕ → ℕ} {A j : ℕ} (hF : ∀ k, Fc k ≤ f A j k)
    (X : Graph n) :
    refCost Fc (refOf X) n (edgeCount X) ≤ 16000 * (Components.denseCount A j X + b n + 1) := by
  refine (refCost_refOf_le Fc X _).trans ?_
  rw [Components.denseCount]
  cases hsel : selection X with
  | none =>
    simp only [Option.elim_none]
    omega
  | some c =>
    have h : componentCostOf Fc X c ≤ componentCostOf (f A j) X c := by
      unfold componentCostOf Residual.componentCost
      exact sum_le_sum fun T _ => hF _
    simp only [Option.elim_some]
    omega

/-- The cost of the branch on `G`, and of the comparison of every second graph with `G`, in
the counted cost of components thm::dense, when the cost of a component is at most `f A j`. -/
theorem refCost_le_denseCount {Fc : ℕ → ℕ} {A j : ℕ} (hF : ∀ k, Fc k ≤ f A j k)
    (G : Graph n) :
    refCost Fc (refOf G) n (edgeCount G) ≤ 32000 * (Components.denseCount A j G + 1) := by
  have h1 := refCost_refOf_le_denseCount hF G
  have h2 : b n ≤ n + 1 := Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  have h3 : n ≤ n * ℓ n := Nat.le_mul_of_pos_right n (by have := two_le_ℓ n; omega)
  have h4 : n * ℓ n ≤ Components.denseCount A j G := by
    rw [Components.denseCount, Nat.add_assoc]
    exact Nat.le_add_right _ _
  omega

/-- The cost of a residual component, the local canonization and the work on its dense
instance, is at most `f (A + 8) j` when the local canonization costs at most `f A j`. -/
theorem compCost_le_f {Fl : ℕ → ℕ} {A j : ℕ} (hj : 1 ≤ j) (hF : ∀ k, Fl k ≤ f A j k) (k : ℕ) :
    compCost Fl k ≤ f (A + 8) j k := by
  have h8 : 50 * (k * k + 1) + 1 ≤ (k + 2) ^ 8 := by
    have h6 : 2 ^ 6 ≤ (k + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    calc 50 * (k * k + 1) + 1 ≤ 2 ^ 6 * (k + 2) ^ 2 := by nlinarith
      _ ≤ (k + 2) ^ 6 * (k + 2) ^ 2 := Nat.mul_le_mul_right _ h6
      _ = (k + 2) ^ 8 := by ring
  have hf := add_two_pow_le_f 8 k hj
  have h1 := Nat.mul_le_mul_right (50 * (k * k + 1)) (one_le_f A j k)
  calc compCost Fl k ≤ f A j k + 50 * (k * k + 1) := Nat.add_le_add_right (hF k) _
    _ ≤ f A j k * (50 * (k * k + 1)) + f A j k := by omega
    _ = f A j k * (50 * (k * k + 1) + 1) := by ring
    _ ≤ f A j k * f 8 j k := Nat.mul_le_mul_left _ (h8.trans hf)
    _ = f (A + 8) j k := f_mul_f A 8 j k

/-- The word conditions of the branch hold on words of `wordSize κ n` bits for `κ ≥ 34`. -/
theorem words_wordSize {κ : ℕ} (hκ : 34 ≤ κ) (n : ℕ) : Words (Machine.wordSize κ n) n := by
  have hb := one_le_b n
  have hn := add_two_le_two_pow_b n
  have hmono : ∀ {e : ℕ}, e < κ * b n → 2 ^ e < 2 ^ (κ * b n) := fun h =>
    Nat.pow_lt_pow_right (by norm_num) h
  have hκb : 34 * b n ≤ κ * b n := Nat.mul_le_mul_right _ hκ
  refine ⟨?_, ?_, ?_⟩
  · calc 10 ^ 10 < 2 ^ 34 := by norm_num
      _ ≤ 2 ^ (κ * b n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · calc 4 * ((n + 2) * (n + 2)) ≤ 2 ^ 2 * (2 ^ b n * 2 ^ b n) :=
          Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul hn hn)
      _ = 2 ^ (2 + (b n + b n)) := by rw [← pow_add, ← pow_add]
      _ < 2 ^ (κ * b n) := hmono (by omega)
  · have hℓ : ℓ n ≤ 2 ^ b n := by
      have h1 : Nat.clog 2 (b n) ≤ b n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
      have h2 : b n + 1 ≤ 2 ^ b n := Nat.lt_two_pow_self
      have h3 : ℓ n ≤ b n + 1 := by
        rw [ℓ]
        exact max_le (by omega) (by omega)
      omega
    calc ℓ n ^ 6 ≤ (2 ^ b n) ^ 6 := Nat.pow_le_pow_left hℓ 6
      _ = 2 ^ (b n * 6) := by rw [← pow_mul]
      _ < 2 ^ (κ * b n) := hmono (by omega)

end GraphLinear.Dense
