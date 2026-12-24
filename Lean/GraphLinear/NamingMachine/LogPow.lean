import GraphLinear.NamingMachine.GlueFacts
import GraphLinear.Dense.Init

/-!
# `⌊log₂ N⌋` and the table of powers on the word RAM

`logPassImpl` computes `⌊log₂ N⌋` by halving (`x := N; k := 0; while 1 < x do x := x / 2;
k := k + 1`) in at most `4 ⌊log₂ N⌋ + 5` operations (`logPassImpl_spec`); `powTabImpl` writes
`POW[k] = 2^k` for `k ≤ ⌊log₂ N⌋` by doubling in at most `5 ⌊log₂ N⌋ + 10` operations
(`powTabImpl_spec`).
-/

namespace GraphLinear.NamingMachine

open Finset Machine Structured Routines

variable {w : ℕ}

namespace LogPow

/-- One halving: `x := x / 2`, `k := k + 1` and the test `1 < x`. -/
def logRound (t v : ℕ) : Stmt :=
  .seq (.alu .div (v + 40) (v + 40) (v + 42)) <| .seq (.alu .add (v + 26) (v + 26) (t + 4))
    (.alu .lt (v + 41) (t + 4) (v + 40))

/-- One doubling: `POW[k] := p`, `p := p + p`. -/
def powRound (v d : ℕ) : Stmt :=
  .seq (.store (d + 27) (v + 42) (v + 41)) (.alu .add (v + 41) (v + 41) (v + 41))

/-- Before the last halving the quotient exceeds `1`. -/
theorem one_lt_div_pow_iff {N i : ℕ} (hi : i ≤ Nat.log 2 N) : 1 < N / 2 ^ i ↔ i < Nat.log 2 N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp at hi ⊢
  rw [show (1 < N / 2 ^ i) ↔ (2 ≤ N / 2 ^ i) from Iff.rfl,
    Nat.le_div_iff_mul_le (Nat.two_pow_pos i), ← pow_succ',
    ← Nat.le_log_iff_pow_le (by norm_num) hN.ne']
  omega

end LogPow

open LogPow

/-- `⌊log₂ N⌋` by halving, from `N` in `v + 20` into `v + 26`. -/
def logPassImpl (t v : ℕ) : Stmt :=
  .seq (.const (v + 42) 2) <| .seq (.alu .mul (v + 40) (v + 20) (t + 4)) <|
  .seq (.const (v + 26) 0) <| .seq (.alu .lt (v + 41) (t + 4) (v + 40)) <|
    .loop (v + 41) (logRound t v)

/-- `⌊log₂ N⌋` costs at most `4 ⌊log₂ N⌋ + 5` operations. -/
theorem logPassImpl_spec : LogPassSpec logPassImpl := by
  intro w t v N σ hN h1 hsep hNw h2w
  set L := Nat.log 2 N with hL
  have hLN : L ≤ N := Nat.log_le_self 2 N
  suffices hres : WP w (logPassImpl t v) (fun c τ => c ≤ 10 * (L + 1) ∧ τ.var (v + 26) = L) σ by
    refine (GlueFacts.wp_frm (Q := fun c τ => c ≤ 10 * (L + 1) ∧ τ.var (v + 26) = L)
      (V := fun x => x = v + 26 ∨ v + 40 ≤ x ∧ x < v + 60) (As := fun _ => False)
      (hres.mono fun c τ h => ⟨h, fun B hB => by simp [logPassImpl, logRound, Stmt.Writes] at hB⟩)
      (fun x hx => by simp [logPassImpl, logRound, Stmt.Assigns] at hx; omega)
      (fun B hB => by simp [logPassImpl, logRound, Stmt.Writes] at hB)
      (by simp [logPassImpl, logRound, Stmt.Reads]) (by simp [logPassImpl, logRound, Stmt.Prints])
      (by simp [logPassImpl, logRound, Stmt.Moves])).mono fun c τ ⟨⟨hc, hk⟩, hf⟩ => ⟨hc, hk, hf⟩
  have e1 : t + 4 ≠ v + 40 := by omega
  have e2 : t + 4 ≠ v + 41 := by omega
  have e3 : t + 4 ≠ v + 42 := by omega
  have e4 : t + 4 ≠ v + 26 := by omega
  rw [logPassImpl, wp_seq, wp_const]
  refine ⟨h2w, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.setVar_apply, e3, ↓reduceIte, hN, h1, Nat.mul_one,
    show v + 20 ≠ v + 42 by omega]
  refine ⟨hNw, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.setVar_apply, e1, e3, e4, ↓reduceIte, h1,
    show v + 40 ≠ v + 26 by omega]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count L (fun i ρ => ρ.var (v + 40) = N / 2 ^ i ∧ ρ.var (v + 26) = i ∧
      ρ.var (v + 41) = (if 1 < N / 2 ^ i then 1 else 0) ∧ ρ.var (v + 42) = 2 ∧
      ρ.var (t + 4) = 1) (fun _ => 3) ?_ ?_ ?_ ?_
  · rintro i ρ hi ⟨-, -, hf, -, -⟩
    rw [hf]
    by_cases h : 1 < N / 2 ^ i
    · have := (one_lt_div_pow_iff hi).1 h
      rw [ite_eq_left h]
      omega
    · have : ¬ i < L := fun h' => h ((one_lt_div_pow_iff hi).2 h')
      rw [ite_eq_right h]
      omega
  · rintro i ρ hi ⟨hx, hk, -, h2, h1'⟩
    wp_simp [logRound, hx, hk, h2, h1', e1, e2, e3, e4]
    have hd : N / 2 ^ i / 2 = N / 2 ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    refine ⟨by
      calc N / 2 ^ i / 2 ≤ N := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
        _ < 2 ^ w := hNw, by omega, by split_ifs <;> omega, hd, ?_⟩
    rw [hd]
  · rintro ρ ⟨-, hk, -, -, -⟩
    refine ⟨?_, hk⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · simp only [HState.setVar_apply, pow_zero, Nat.div_one, e1, e2, e3, e4, ↓reduceIte,
      show v + 40 ≠ v + 41 by omega, show v + 40 ≠ v + 26 by omega,
      show v + 26 ≠ v + 41 by omega, show v + 42 ≠ v + 41 by omega,
      show v + 42 ≠ v + 40 by omega, show v + 42 ≠ v + 26 by omega, h1, and_self]

/-- The table of powers `POW[k] = 2^k`, `k ≤ L`, with `L` in `v + 26`. -/
def powTabImpl (t v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 40) (v + 26) (t + 4)) <| .seq (.const (v + 41) 1) <|
    forLoop (v + 42) (v + 40) (v + 43) (t + 4) (powRound v d)

/-- The table of powers costs at most `5 ⌊log₂ N⌋ + 10` operations. -/
theorem powTabImpl_spec : PowTabSpec powTabImpl := by
  intro w t v d N σ hL h1 hsep hN hw hlen
  set L := Nat.log 2 N with hLdef
  have hpL : 2 ^ L ≤ N := Nat.pow_log_le_self 2 hN.ne'
  have hLp : L < 2 ^ L := Nat.lt_two_pow_self
  set g : ℕ → ℕ := fun i => (σ.arr (d + 27))[i]?.getD 0 with hg
  suffices hres : WP w (powTabImpl t v d) (fun c τ => c ≤ 10 * (L + 2) ∧
      τ.arr (d + 27) = tab (L + 1) (2 ^ ·)) σ by
    refine (GlueFacts.wp_frm (Q := fun c τ => c ≤ 10 * (L + 2) ∧
        τ.arr (d + 27) = tab (L + 1) (2 ^ ·))
      (V := fun x => v + 40 ≤ x ∧ x < v + 60) (As := (· = d + 27))
      (hres.mono fun c τ h => ⟨h, fun B hB => by
        simp [powTabImpl, powRound, forLoop, Stmt.Writes] at hB
        subst hB
        rw [h.2, length_tab, hlen]⟩)
      (fun x hx => by simp [powTabImpl, powRound, forLoop, Stmt.Assigns] at hx; omega)
      (fun B hB => by simpa [powTabImpl, powRound, forLoop, Stmt.Writes] using hB)
      (by simp [powTabImpl, powRound, forLoop, Stmt.Reads])
      (by simp [powTabImpl, powRound, forLoop, Stmt.Prints])
      (by simp [powTabImpl, powRound, forLoop, Stmt.Moves])).mono
        fun c τ ⟨⟨hc, hk⟩, hf⟩ => ⟨hc, hk, hf⟩
  have e0 : t + 4 ≠ v + 40 := by omega
  have e1 : t + 4 ≠ v + 41 := by omega
  have e2 : t + 4 ≠ v + 42 := by omega
  have e3 : t + 4 ≠ v + 43 := by omega
  rw [powTabImpl, wp_seq, wp_alu]
  simp only [AluOp.eval, hL, h1]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp_const (L + 1) (fun k ρ => ρ.var (v + 41) = 2 ^ k ∧
      ρ.arr (d + 27) = tab (L + 1) (fun i => if i < k then 2 ^ i else g i)) 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [powRound, Stmt.Assigns]) (by simp [powRound, Stmt.Assigns])
    (by simp [powRound, Stmt.Assigns]; omega)
    (by simp [HState.setVar_apply])
    (by simp [HState.setVar_apply, show t ≠ v + 36 by omega, show t ≠ v + 37 by omega, h1])
    (by omega)
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h) ?_
    (fun k ρ hk ⟨hp, hT⟩ hi hl ho => ?_) (fun c ρ hc ⟨_, hT⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · refine ⟨by simp, ?_⟩
    simp only [Nat.not_lt_zero, ↓reduceIte, HState.setVar_arr]
    exact eq_tab hlen
  · have hk2 : 2 ^ k + 2 ^ k < 2 ^ w := by
      have : 2 ^ k ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    wp_simp [powRound, hi, hp, hT]
    refine ⟨by simpa using hk, hk2, le_rfl, by rw [pow_succ]; omega,
      Dense.InitLoops.set_tab_lt _ _ rfl⟩
  · rw [hT]
    exact tab_congr fun i hi => by simp [hi]

end GraphLinear.NamingMachine
