import GraphLinear.Structured.Loops

/-!
# Counting loops

`forLoop i lim f one body` is the loop `for i := 0; i < lim; i := i + 1 do body`, with the loop
flag in the variable `f` and the constant one in the variable `one`. `forLoop_wp` is its rule:
with `N` in `lim`, an invariant `P k` after `k` rounds that the updates of the counter and the
flag do not affect, and a body that leaves `i`, `lim` and `one` unassigned and costs at most
`b k` in round `k`, the loop costs at most `∑_{k < N} (b k + 3) + 3` operations
(`forLoop_wp_const`: `N (b + 3) + 3` for a constant `b`).
-/

namespace GraphLinear.Structured

open Machine

variable {w : ℕ}

/-- `for i := 0; i < lim; i := i + 1 do body`, with the flag `f` and the constant `1` in `one`. -/
def forLoop (i lim f one : ℕ) (body : Stmt) : Stmt :=
  .seq (.const i 0) <| .seq (.alu .lt f i lim) <|
    .loop f (.seq body <| .seq (.alu .add i i one) (.alu .lt f i lim))

/-- **The rule of counting loops.** -/
theorem forLoop_wp {i lim f one : ℕ} {body : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (N : ℕ) (P : ℕ → HState → Prop) (b : ℕ → ℕ)
    (hil : i ≠ lim) (hif : i ≠ f) (hio : i ≠ one) (hfl : f ≠ lim) (hfo : f ≠ one)
    (hbi : ¬ body.Assigns i) (hbl : ¬ body.Assigns lim) (hbo : ¬ body.Assigns one)
    (hN : σ.var lim = N) (h1 : σ.var one = 1) (hw : N + 1 < 2 ^ w)
    (hPi : ∀ k ρ v, P k ρ → P k (ρ.setVar i v)) (hPf : ∀ k ρ v, P k ρ → P k (ρ.setVar f v))
    (h0 : P 0 σ)
    (hstep : ∀ k ρ, k < N → P k ρ → ρ.var i = k → ρ.var lim = N → ρ.var one = 1 →
      WP w body (fun c ρ' => c ≤ b k ∧ P (k + 1) ρ') ρ)
    (hexit : ∀ c ρ, c ≤ ∑ k ∈ Finset.range N, (b k + 3) + 3 → P N ρ → ρ.var i = N →
      ρ.var f = 0 → ρ.var lim = N → ρ.var one = 1 → Q c ρ) :
    WP w (forLoop i lim f one body) Q σ := by
  have hw1 : 1 < 2 ^ w := by omega
  have hli := hil.symm
  have hfi := hif.symm
  have hoi := hio.symm
  have hlf := hfl.symm
  have hof := hfo.symm
  rw [forLoop, wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.setVar_apply, Ne.symm hil, ↓reduceIte]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_le (c := f) N (fun k ρ => P k ρ ∧ ρ.var i = k ∧
      ρ.var f = (if k < N then 1 else 0) ∧ ρ.var lim = N ∧ ρ.var one = 1)
    (fun k => b k + 2) ?_ ?_ ?_ ?_
  · rintro k ρ hk ⟨-, -, hf, -, -⟩
    rw [hf]
    by_cases h : k < N <;> simp [h] <;> omega
  · rintro k ρ hk ⟨hP, hi, -, hlim, hone⟩
    rw [wp_seq]
    refine ((hstep k ρ hk hP hi hlim hone).frame).mono fun c ρ' ⟨⟨hc, hP'⟩, hfr, _⟩ => ?_
    have ei := hfr i hbi
    have el := hfr lim hbl
    have eo := hfr one hbo
    rw [wp_seq, wp_alu]
    simp only [AluOp.eval, ei, eo, hi, hone]
    refine ⟨by omega, ?_⟩
    rw [wp_alu]
    simp only [AluOp.eval, HState.setVar_apply, Ne.symm hil, ↓reduceIte, el, hlim]
    refine ⟨by split_ifs <;> omega, by omega, hPf _ _ _ (hPi _ _ _ hP'), ?_, ?_, ?_, ?_⟩
    · simp [hif]
    · simp
    · simp [hlf]
    · simp [hof, hoi, eo, hone]
  · rintro c ρ hc ⟨hP, hi, hf, hlim, hone⟩
    refine hexit _ ρ ?_ hP hi (by simpa using hf) hlim hone
    have : ∑ k ∈ Finset.range N, (b k + 2 + 1) = ∑ k ∈ Finset.range N, (b k + 3) :=
      Finset.sum_congr rfl fun _ _ => rfl
    omega
  · refine ⟨hPf _ _ _ (hPi _ _ _ h0), by simp [hif], by simp [hN], ?_, ?_⟩
    · simp [hlf, hli, hN]
    · simp [hof, hoi, h1]

/-- The rule of counting loops with a constant bound `b` per round. -/
theorem forLoop_wp_const {i lim f one : ℕ} {body : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (N : ℕ) (P : ℕ → HState → Prop) (b : ℕ)
    (hil : i ≠ lim) (hif : i ≠ f) (hio : i ≠ one) (hfl : f ≠ lim) (hfo : f ≠ one)
    (hbi : ¬ body.Assigns i) (hbl : ¬ body.Assigns lim) (hbo : ¬ body.Assigns one)
    (hN : σ.var lim = N) (h1 : σ.var one = 1) (hw : N + 1 < 2 ^ w)
    (hPi : ∀ k ρ v, P k ρ → P k (ρ.setVar i v)) (hPf : ∀ k ρ v, P k ρ → P k (ρ.setVar f v))
    (h0 : P 0 σ)
    (hstep : ∀ k ρ, k < N → P k ρ → ρ.var i = k → ρ.var lim = N → ρ.var one = 1 →
      WP w body (fun c ρ' => c ≤ b ∧ P (k + 1) ρ') ρ)
    (hexit : ∀ c ρ, c ≤ N * (b + 3) + 3 → P N ρ → ρ.var i = N →
      ρ.var f = 0 → ρ.var lim = N → ρ.var one = 1 → Q c ρ) :
    WP w (forLoop i lim f one body) Q σ :=
  forLoop_wp N P (fun _ => b) hil hif hio hfl hfo hbi hbl hbo hN h1 hw hPi hPf h0 hstep
    fun c ρ hc => hexit c ρ (by simpa [Finset.sum_const, Finset.card_range] using hc)

end GraphLinear.Structured
