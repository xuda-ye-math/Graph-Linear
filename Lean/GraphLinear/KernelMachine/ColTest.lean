import GraphLinear.Structured.Loops
import GraphLinear.Structured.Arrays

/-!
# The kernel procedure on the machine: the second test

With `u` in `1800` and `ℓ` in `999`, `testP` computes `ℓ ^ 10` in `1861` and then doubles a power
`p` of two (in `1862`, from `1`) while `p < u`, at most `ℓ ^ 10` times; the bit of `u ≤ p` is the
bit of the second test `u ≤ 2 ^ ℓ ^ 10` (`test_wp`). The number of rounds is below `u`, and `p`
stays below `2 u`.
-/

namespace GraphLinear.KernelMachine.ColTest

open Structured Machine

variable {w : ℕ}

/-- One doubling. -/
def dblP (t : ℕ) : Stmt :=
  .seq (.alu .add (t + 1862) (t + 1862) (t + 1862)) <|
  .seq (.alu .add (t + 1863) (t + 1863) (t + 4)) <|
  .seq (.alu .lt (t + 1864) (t + 1862) (t + 1800)) <|
  .seq (.alu .lt (t + 1865) (t + 1863) (t + 1861)) (.alu .mul (t + 1866) (t + 1864) (t + 1865))

/-- **The second test.** -/
def testP (t : ℕ) : Stmt :=
  .seq (.alu .mul (t + 1860) (t + 999) (t + 999)) <|
  .seq (.alu .mul (t + 1861) (t + 1860) (t + 1860)) <|
  .seq (.alu .mul (t + 1861) (t + 1861) (t + 1861)) <|
  .seq (.alu .mul (t + 1861) (t + 1861) (t + 1860)) <|
  .seq (.const (t + 1862) 1) <| .seq (.const (t + 1863) 0) <|
  .seq (.alu .lt (t + 1864) (t + 1862) (t + 1800)) <|
  .seq (.alu .lt (t + 1865) (t + 1863) (t + 1861)) <|
  .seq (.alu .mul (t + 1866) (t + 1864) (t + 1865)) <|
  .seq (.loop (t + 1866) (dblP t)) <|
  .seq (.alu .lt (t + 1864) (t + 1862) (t + 1800)) (.alu .sub (t + 1801) (t + 4) (t + 1864))

theorem testP_assigns {t x : ℕ} (h : (testP t).Assigns x) :
    x = t + 1801 ∨ t + 1860 ≤ x ∧ x ≤ t + 1866 := by
  simp only [testP, dblP, Stmt.Assigns] at h
  omega

theorem testP_writes {t B : ℕ} : ¬ (testP t).Writes B := by
  simp [testP, dblP, Stmt.Writes]

theorem pow_ten_le (ℓ : ℕ) : ℓ * ℓ ≤ ℓ ^ 10 ∧ ℓ * ℓ * (ℓ * ℓ) ≤ ℓ ^ 10 ∧
    ℓ * ℓ * (ℓ * ℓ) * (ℓ * ℓ * (ℓ * ℓ)) ≤ ℓ ^ 10 ∧
    ℓ * ℓ * (ℓ * ℓ) * (ℓ * ℓ * (ℓ * ℓ)) * (ℓ * ℓ) = ℓ ^ 10 := by
  refine ⟨?_, ?_, ?_, by ring⟩
  all_goals rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  all_goals try simp
  · rw [← pow_two]; exact Nat.pow_le_pow_right hℓ (by omega)
  · rw [show ℓ * ℓ * (ℓ * ℓ) = ℓ ^ 4 by ring]; exact Nat.pow_le_pow_right hℓ (by omega)
  · rw [show ℓ * ℓ * (ℓ * ℓ) * (ℓ * ℓ * (ℓ * ℓ)) = ℓ ^ 8 by ring]
    exact Nat.pow_le_pow_right hℓ (by omega)

/-- The state of the doubling loop. -/
def DblAt (t u L : ℕ) (ρ : HState) : Prop :=
  ∃ i, ρ.var (t + 1862) = 2 ^ i ∧ ρ.var (t + 1863) = i ∧ i ≤ L ∧ (0 < i → 2 ^ (i - 1) < u) ∧
    ρ.var (t + 1866) = (if 2 ^ i < u then 1 else 0) * (if i < L then 1 else 0) ∧
    ρ.var (t + 1800) = u ∧ ρ.var (t + 1861) = L ∧ ρ.var (t + 4) = 1

/-- **The second test.** -/
theorem test_wp {t u ℓ : ℕ} {ρ : HState} (hu : ρ.var (t + 1800) = u) (hl : ρ.var (t + 999) = ℓ)
    (hone : ρ.var (t + 4) = 1) (hw : 2 * u + 1 < 2 ^ w) (hℓ : ℓ ^ 10 < 2 ^ w) :
    WP w (testP t) (fun c ρ' => c ≤ 6 * u + 20 ∧
      ρ'.var (t + 1801) = if u ≤ 2 ^ ℓ ^ 10 then 1 else 0) ρ := by
  obtain ⟨h2, h4, h8, h10⟩ := pow_ten_le ℓ
  have hL : ℓ ^ 10 + 1 < 2 ^ w ∨ ℓ ^ 10 + 1 = 2 ^ w := by omega
  wp_simp [testP, hl, hu]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [h10]
  refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
  refine ((wp_loop_potential (w := w) (DblAt t u (ℓ ^ 10))
    (fun ρ => 6 * (u + 1 - ρ.var (t + 1862))) (fun ρ hI hf => ?_) ⟨0, ?_⟩).mono
    fun c ρ' hpost => ?_)
  · obtain ⟨i, hp, hi, hiL, hpos, hfl, hu', hL', hone'⟩ := hI
    have hlt : 2 ^ i < u ∧ i < ℓ ^ 10 := by
      rw [hfl] at hf
      split_ifs at hf with a b <;> simp_all
    have hpi : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    wp_simp [dblP, hp, hi, hone', hu', hL']
    refine ⟨by omega, by omega, by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega, ?_, ?_⟩
    · refine ⟨i + 1, by simp; ring, by simp, by omega, fun _ => by simpa using hlt.1, ?_,
        by simp [hu'], by simp [hL'], by simp [hone']⟩
      simp [pow_succ, mul_two]
    · omega
  · simp [hu, hone]
  · obtain ⟨hI, hf, hc⟩ := hpost
    obtain ⟨i, hp, hi, hiL, hpos, hfl, hu', hL', hone'⟩ := hI
    have hpi : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    wp_simp [hp, hu', hone']
    simp at hc
    and_intros
    all_goals try omega
    all_goals try (split_ifs <;> omega)
    rw [hfl] at hf
    have hmono : 2 ^ i ≤ 2 ^ ℓ ^ 10 := Nat.pow_le_pow_right (by norm_num) hiL
    by_cases hpu : 2 ^ i < u
    · have hiL' : i = ℓ ^ 10 := by
        by_contra hne
        simp [hpu, show i < ℓ ^ 10 by omega] at hf
      subst hiL'
      simp [hpu, show ¬ u ≤ 2 ^ ℓ ^ 10 by omega]
    · simp [hpu, show u ≤ 2 ^ ℓ ^ 10 by omega]

end GraphLinear.KernelMachine.ColTest
