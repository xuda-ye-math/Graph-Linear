import GraphLinear.Scales
import GraphLinear.Structured.Loops
import GraphLinear.Structured.Runs

/-!
# The scales on the word RAM

The algorithm works at the scales `b n = ⌈log₂ (n + 2)⌉` and `ℓ n = max 2 ⌈log₂ (b n)⌉` of
`model def::scales`. This module computes them from `n` by loops of doublings:

* `clogProg x one p c f` puts `⌈log₂ X⌉` into the variable `c`, for the value `X` of the
  variable `x`, in exactly `4 ⌈log₂ X⌉ + 4` operations (`clogProg_wp`);
* `scales t v` reads `n` in the variable `t` and the constant one in the variable `t + 4` and
  puts `b n`, `ℓ n`, `b n + 1` and `n + 1` into the variables `v, …, v + 3`, in at most
  `20 (b n + 1)` operations, changing only the variables `v, …, v + 19` (`scales_wp`).
-/

namespace GraphLinear.Routines.ScaleInit

open Machine Structured Scales

variable {w : ℕ}

/-- `c := ⌈log₂ x⌉`: the power of two `p` is doubled while it is less than `x`, and `c` counts
the doublings; `f` is the flag of the loop and `one` holds the constant one. -/
def clogProg (x one p c f : ℕ) : Stmt :=
  .seq (.const p 1) <| .seq (.const c 0) <| .seq (.alu .lt f p x) <|
    .loop f (.seq (.alu .add p p p) <| .seq (.alu .add c c one) (.alu .lt f p x))

/-- **The ceiling of the binary logarithm**: `clogProg` puts `⌈log₂ X⌉` into `c` in exactly
`4 ⌈log₂ X⌉ + 4` operations, when `2 X + 2` is at most the number of words. -/
theorem clogProg_wp {x one p c f X : ℕ} {σ : HState} (hpx : p ≠ x) (hcx : c ≠ x) (hfx : f ≠ x)
    (hpo : p ≠ one) (hco : c ≠ one) (hfo : f ≠ one) (hpc : p ≠ c) (hpf : p ≠ f) (hcf : c ≠ f)
    (hX : σ.var x = X) (h1 : σ.var one = 1) (hw : 2 * X + 2 ≤ 2 ^ w) :
    WP w (clogProg x one p c f)
      (fun k τ => k = 4 * Nat.clog 2 X + 4 ∧ τ.var c = Nat.clog 2 X) σ := by
  have hlt : ∀ i, i < Nat.clog 2 X ↔ 2 ^ i < X := fun i => Nat.lt_clog_iff_pow_lt one_lt_two
  rw [clogProg, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.setVar_apply, hpc, Ne.symm hpx, Ne.symm hcx, ↓reduceIte, hX]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const (c := f) (Nat.clog 2 X) (fun i ρ => ρ.var p = 2 ^ i ∧
      ρ.var c = i ∧ ρ.var f = (if 2 ^ i < X then 1 else 0) ∧ ρ.var x = X ∧ ρ.var one = 1) 3
    ?_ ?_ ?_ ?_
  · rintro i ρ hi ⟨-, -, hf, -, -⟩
    rw [hf]
    split_ifs with h
    · have := (hlt i).2 h
      exact ⟨fun h' => h'.elim, fun h' => by omega⟩
    · have : ¬ i < Nat.clog 2 X := fun h' => h ((hlt i).1 h')
      exact ⟨fun _ => by omega, fun _ => rfl⟩
  · rintro i ρ hi ⟨hp, hc, -, hx, ho⟩
    have h2 : 2 ^ i < X := (hlt i).1 hi
    have h3 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; omega
    have h4 : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
    rw [wp_seq, wp_alu]
    simp only [AluOp.eval, hp]
    refine ⟨by omega, ?_⟩
    rw [wp_seq, wp_alu]
    simp only [AluOp.eval, HState.setVar_apply, Ne.symm hpc, Ne.symm hpo, ↓reduceIte, hc, ho]
    refine ⟨by omega, ?_⟩
    rw [wp_alu]
    simp only [AluOp.eval, HState.setVar_apply, hpc, Ne.symm hpx, Ne.symm hcx, hpf, hcf,
      Ne.symm hfx, Ne.symm hpo, Ne.symm hco, Ne.symm hfo, ↓reduceIte, hx, ho, ← h3, and_true]
    split_ifs <;> omega
  · rintro ρ ⟨-, hc, -⟩
    exact ⟨by omega, hc⟩
  · simp only [HState.setVar_apply, hpc, Ne.symm hpx, Ne.symm hcx, hpf, hcf, Ne.symm hfx,
      Ne.symm hpo, Ne.symm hco, Ne.symm hfo, ↓reduceIte, hX, h1, pow_zero, and_self]

/-- **The scales**: from `n` in the variable `t` and the constant one in the variable `t + 4`,
put `b n`, `ℓ n`, `b n + 1` and `n + 1` into the variables `v`, `v + 1`, `v + 2`, `v + 3`
(scratch variables `v + 4, …, v + 8`). -/
def scales (t v : ℕ) : Stmt :=
  .seq (.alu .add (v + 3) t (t + 4)) <| .seq (.alu .add (v + 4) (v + 3) (t + 4)) <|
    .seq (clogProg (v + 4) (t + 4) (v + 5) v (v + 6)) <| .seq (.alu .add (v + 2) v (t + 4)) <|
    .seq (clogProg v (t + 4) (v + 5) (v + 7) (v + 6)) <| .seq (.const (v + 8) 2) <|
    .seq (.alu .lt (v + 6) (v + 7) (v + 8)) <|
    .ite (v + 6) (.const (v + 1) 2) (.alu .mul (v + 1) (v + 7) (t + 4))

/-- The scales assign only the variables `v, …, v + 8`. -/
theorem scales_assigns {t v x : ℕ} (h : (scales t v).Assigns x) : v ≤ x ∧ x ≤ v + 8 := by
  simp only [scales, clogProg, Stmt.Assigns] at h
  omega

/-- The scales write no array, read no input, print nothing and do not move the tape head. -/
theorem scales_quiet {t v : ℕ} :
    (∀ B, ¬ (scales t v).Writes B) ∧ (∀ B, ¬ (scales t v).Pushes B) ∧ ¬ (scales t v).Reads ∧
      ¬ (scales t v).Prints ∧ ¬ (scales t v).Moves := by
  simp [scales, clogProg, Stmt.Writes, Stmt.Pushes, Stmt.Reads, Stmt.Prints, Stmt.Moves]

/-- The values computed by the scales, and their cost. -/
theorem scales_vals {t v n : ℕ} {σ : HState} (h0 : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hs : t + 5 ≤ v ∨ v + 200 ≤ t) (hw : 4 * (n + 2) < 2 ^ w) :
    WP w (scales t v) (fun c τ => c ≤ 20 * (b n + 1) ∧ τ.var v = b n ∧ τ.var (v + 1) = ℓ n ∧
      τ.var (v + 2) = b n + 1 ∧ τ.var (v + 3) = n + 1) σ := by
  have hb : b n ≤ n + 1 := Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  have hcb : Nat.clog 2 (b n) ≤ b n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  rw [scales, wp_seq, wp_alu, h0, h1]
  simp only [AluOp.eval]
  refine ⟨by omega, ?_⟩
  set σ₁ := σ.setVar (v + 3) (n + 1) with hσ₁
  have a1 : σ₁.var (v + 3) = n + 1 := by simp [hσ₁]
  have a2 : σ₁.var (t + 4) = 1 := by simp [hσ₁, h1, show t + 4 ≠ v + 3 by omega]
  rw [wp_seq, wp_alu, a1, a2]
  simp only [AluOp.eval]
  refine ⟨by omega, ?_⟩
  set σ₂ := σ₁.setVar (v + 4) (n + 1 + 1) with hσ₂
  have b1 : σ₂.var (v + 4) = n + 2 := by simp [hσ₂]
  have b2 : σ₂.var (t + 4) = 1 := by simp [hσ₂, a2, show t ≠ v by omega]
  have b3 : σ₂.var (v + 3) = n + 1 := by simp [hσ₂, a1]
  rw [wp_seq]
  refine ((clogProg_wp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) b1 b2 (by omega)).frame).mono
    fun c₁ σ₃ ⟨⟨hc₁, hv⟩, hfr, _⟩ => ?_
  have c1 : σ₃.var v = b n := hv
  have c2 : σ₃.var (t + 4) = 1 := by
    rw [hfr _ (by simp only [clogProg, Stmt.Assigns]; omega), b2]
  have c3 : σ₃.var (v + 3) = n + 1 := by
    rw [hfr _ (by simp only [clogProg, Stmt.Assigns]; omega), b3]
  rw [wp_seq, wp_alu, c1, c2]
  simp only [AluOp.eval]
  refine ⟨by omega, ?_⟩
  set σ₄ := σ₃.setVar (v + 2) (b n + 1) with hσ₄
  have d1 : σ₄.var v = b n := by simp [hσ₄, c1]
  have d2 : σ₄.var (t + 4) = 1 := by simp [hσ₄, c2, show t + 4 ≠ v + 2 by omega]
  have d3 : σ₄.var (v + 3) = n + 1 := by simp [hσ₄, c3]
  have d4 : σ₄.var (v + 2) = b n + 1 := by simp [hσ₄]
  rw [wp_seq]
  refine ((clogProg_wp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) d1 d2 (by omega)).frame).mono
    fun c₂ σ₅ ⟨⟨hc₂, hv'⟩, hfr', _⟩ => ?_
  have e1 : σ₅.var v = b n := by
    rw [hfr' _ (by simp only [clogProg, Stmt.Assigns]; omega), d1]
  have e2 : σ₅.var (t + 4) = 1 := by
    rw [hfr' _ (by simp only [clogProg, Stmt.Assigns]; omega), d2]
  have e3 : σ₅.var (v + 3) = n + 1 := by
    rw [hfr' _ (by simp only [clogProg, Stmt.Assigns]; omega), d3]
  have e4 : σ₅.var (v + 2) = b n + 1 := by
    rw [hfr' _ (by simp only [clogProg, Stmt.Assigns]; omega), d4]
  have hℓ : ℓ n = if Nat.clog 2 (b n) < 2 then 2 else Nat.clog 2 (b n) := by
    rw [ℓ]
    split_ifs with h
    · exact max_eq_left (by omega)
    · exact max_eq_right (by omega)
  by_cases h : Nat.clog 2 (b n) < 2
  · simp only [h, ↓reduceIte] at hℓ
    wp_simp [hv', e1, e2, e3, e4, h, hℓ, show v + 7 ≠ v + 8 by omega, show t ≠ v + 2 by omega,
      show t ≠ v + 4 by omega]
    omega
  · simp only [h, ↓reduceIte] at hℓ
    wp_simp [hv', e1, e2, e3, e4, h, hℓ, show v + 7 ≠ v + 8 by omega, show t ≠ v + 2 by omega,
      show t ≠ v + 4 by omega]
    omega

/-- **The scales on the word RAM** (`model def::scales`). From `n` in the variable `t` and the
constant one in the variable `t + 4`, `scales t v` puts `b n`, `ℓ n`, `b n + 1` and `n + 1`
into the variables `v, …, v + 3`, in at most `20 (b n + 1)` operations; it changes only the
variables `v, …, v + 19` and nothing else. -/
theorem scales_wp (w t v n : ℕ) (σ : HState) (h0 : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hs : t + 5 ≤ v ∨ v + 200 ≤ t) (hw : 4 * (n + 2) < 2 ^ w) :
    WP w (scales t v) (fun c τ => c ≤ 20 * (b n + 1) ∧ τ.var v = b n ∧
      τ.var (v + 1) = ℓ n ∧ τ.var (v + 2) = b n + 1 ∧ τ.var (v + 3) = n + 1 ∧
      τ.inp = σ.inp ∧ Ext (win v 0 20) (fun _ => False) [] 0 σ τ) σ := by
  refine (((scales_vals h0 h1 hs hw).frame').used_frame
    fun B _ => scales_quiet.2.1 B).mono fun c τ ⟨⟨⟨hc, hv0, hv1, hv2, hv3⟩, hf⟩, hu⟩ => ?_
  refine ⟨hc, hv0, hv1, hv2, hv3, hf.inp scales_quiet.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine hf.var x fun h => hx ?_
    have := scales_assigns h
    simp only [win]
    omega
  · exact fun B _ => hf.arr B (scales_quiet.1 B)
  · simpa using hf.live
  · simpa using hu
  · exact hf.out scales_quiet.2.2.2.1
  · exact (hf.tape scales_quiet.2.2.2.2).1
  · exact (hf.tape scales_quiet.2.2.2.2).2

end GraphLinear.Routines.ScaleInit
