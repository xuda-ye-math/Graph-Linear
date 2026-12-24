import GraphLinear.NamingMachine.SideRows
import GraphLinear.Structured.Loops

/-!
# The cutoff of the cell tests on the word RAM

anchors def::sides, the cell tests `2^r₀ |C| ≤ N` of a side. They compare `|C|` with the cutoff
`⌊N / 2^r₀⌋`, computed without executing a constant that is not a word: `L = ⌊log₂ N⌋` by
halving, then `0` if `L < r₀` (then `N < 2^r₀`), and otherwise `N / 2^r₀` with the constant
`2^r₀ ≤ N` (`cutPass_wp`, at most `4 N + 12` operations).
-/

namespace GraphLinear.NamingMachine.SideCut

open Structured Routines SideRows
open Naming (r₀)

variable {w : ℕ}

/-- The halving loop: `x := x / 2; L := L + 1` while `1 < x` (`x` in `v + 110`, `L` in
`v + 111`, `2` in `v + 112`, the flag in `v + 113`). -/
def cutLoop (t v : ℕ) : Stmt :=
  .loop (v + 113) <| .seq (.alu .div (v + 110) (v + 110) (v + 112)) <|
    .seq (.alu .add (v + 111) (v + 111) (t + 4)) (.alu .lt (v + 113) (t + 4) (v + 110))

/-- The cutoff `⌊N / 2^r₀⌋` (`N` in `v + 20`) into `v + 40`. -/
def cutPass (t v : ℕ) : Stmt :=
  .seq (.alu .mul (v + 110) (v + 20) (t + 4)) <| .seq (.const (v + 111) 0) <|
  .seq (.const (v + 112) 2) <| .seq (.alu .lt (v + 113) (t + 4) (v + 110)) <|
  .seq (cutLoop t v) <|
  .seq (.const (v + 114) r₀) <| .seq (.alu .lt (v + 115) (v + 111) (v + 114)) <|
  .ite (v + 115) (.const (v + 40) 0)
    (.seq (.const (v + 116) (2 ^ r₀)) (.alu .div (v + 40) (v + 20) (v + 116)))

/-- Below the threshold the cutoff is `0`. -/
theorem div_eq_zero_of_log {N L : ℕ} (hx : N / 2 ^ L ≤ 1) (hL : L < r₀) : N / 2 ^ r₀ = 0 := by
  have h1 : N < 2 ^ (L + 1) := by
    rw [pow_succ]
    have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L)).1 (show N / 2 ^ L < 2 by omega)
    linarith
  have h2 : 2 ^ (L + 1) ≤ 2 ^ r₀ := Nat.pow_le_pow_right (by norm_num) hL
  exact Nat.div_eq_of_lt (by omega)

theorem cutPass_core {t v N : ℕ} {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (h1 : σ.var (t + 4) = 1) (hN : σ.var (v + 20) = N) (hw : N + 2 < 2 ^ w)
    (hr : r₀ < 2 ^ w) :
    WP w (cutPass t v) (fun c τ => c ≤ 4 * N + 12 ∧ τ.var (v + 40) = N / 2 ^ r₀) σ := by
  have htv0 : ∀ i, i < 200 → (t = v + i ↔ False) := fun i hi => iff_false_intro (by omega)
  wp_simp [cutPass, hN, h1, htv0, Nat.reduceLT, mul_one]
  refine ⟨by omega, by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop (fun k ρ => ∃ L, k = 4 * L ∧ ρ.var (v + 110) = N / 2 ^ L ∧
      ρ.var (v + 111) = L ∧ (L = 0 ∨ 2 ^ L ≤ N) ∧
      ρ.var (v + 113) = (if 1 < N / 2 ^ L then 1 else 0) ∧ ρ.var (v + 20) = N ∧
      ρ.var (v + 112) = 2 ∧ ρ.var (t + 4) = 1) (fun ρ => ρ.var (v + 110))
    (fun k ρ ⟨L, hk, hx, hL, hpow, hf, h20, h2, h4⟩ hc => ?_)
    (fun k ρ ⟨L, hk, hx, hL, hpow, hf, h20, h2, h4⟩ hc => ?_)
    ⟨0, rfl, by simp, by simp, by simp, by simp, by simp [hN], by simp, by simp [htv0, h1]⟩
  · have h1x : 1 < N / 2 ^ L := by
      rw [hf] at hc
      split_ifs at hc with h <;> first | exact h | simp at hc
    have hxN : N / 2 ^ L ≤ N := Nat.div_le_self _ _
    have hdiv : N / 2 ^ L / 2 = N / 2 ^ (L + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    have hpow' : 2 ^ (L + 1) ≤ N := by
      have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos L)).1 (show 2 ≤ N / 2 ^ L by omega)
      rw [pow_succ]; linarith
    have hLN : L + 1 ≤ N := by
      have := Nat.lt_two_pow_self (n := L + 1); omega
    wp_simp [cutLoop, hx, h2, hL, h4, htv0, Nat.reduceLT, hdiv]
    refine ⟨by omega, by omega, by split_ifs <;> omega,
      ⟨L + 1, by omega, rfl, rfl, Or.inr hpow', rfl, h20⟩, ?_⟩
    rw [← hdiv]
    omega
  · have hx1 : N / 2 ^ L ≤ 1 := by
      rw [hf] at hc
      split_ifs at hc with h
      omega
    have hLN : L ≤ N := by
      rcases hpow with h | h
      · omega
      · exact (Nat.lt_two_pow_self (n := L)).le.trans h
    wp_simp [hL, h20]
    by_cases hLr : L < r₀
    · simp only [hLr, ↓reduceIte, one_ne_zero]
      refine ⟨hr, by omega, by omega, (div_eq_zero_of_log hx1 hLr).symm⟩
    · simp only [hLr, ↓reduceIte]
      have hr0 : 0 < r₀ := Nat.two_pow_pos 14
      have hL1 : L ≠ 0 := by omega
      have hp : 2 ^ r₀ ≤ N := (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hLr)).trans
        (hpow.resolve_left hL1)
      obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ r₀ := ⟨_, rfl⟩
      rw [← hP] at hp ⊢
      refine ⟨hr, by omega, by omega, lt_of_le_of_lt (Nat.div_le_self N P) (by omega), by omega⟩

/-- `cutPass` with its frame: it changes only `v + 40` and `v + 110, …, v + 119`. -/
theorem cutPass_wp {t v N : ℕ} {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (h1 : σ.var (t + 4) = 1) (hN : σ.var (v + 20) = N) (hw : N + 2 < 2 ^ w)
    (hr : r₀ < 2 ^ w) :
    WP w (cutPass t v) (fun c τ => c ≤ 4 * N + 12 ∧ τ.var (v + 40) = N / 2 ^ r₀ ∧
      Frm (fun z => z = v + 40 ∨ v + 110 ≤ z ∧ z < v + 120) (fun _ => False) σ τ) σ :=
  (wp_frm (cutPass_core ht h1 hN hw hr)
    (fun z h => by simp only [cutPass, cutLoop, Stmt.Assigns] at h; omega)
    (fun B h => by simp [cutPass, cutLoop, Stmt.Writes] at h)
    (fun B h => by simp [cutPass, cutLoop, scopesArr] at h)
    (fun B => by simp [cutPass, cutLoop, Stmt.Pushes])
    (by simp [cutPass, cutLoop, Stmt.Reads])
    (by simp [cutPass, cutLoop, Stmt.Prints])
    (by simp [cutPass, cutLoop, Stmt.Moves])).mono
    fun _ _ ⟨⟨hc, h40⟩, hf⟩ => ⟨hc, h40, hf⟩

end GraphLinear.NamingMachine.SideCut
