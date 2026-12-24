import GraphLinear.NamingMachine.PrefixLoops
import GraphLinear.NamingMachine.ContractsSide

/-!
# The prefix on the word RAM

`Prefix(Q, h, r)` (Algorithm batches, `Naming.prefixCells`, on lists `prefixL`) as the routine
`prefixStepImpl` of the naming, with its contract `PrefixStepSpec` (`prefixStepImpl_spec`):

* `paramTest`: the parameter test `ParamOK N h r` by comparisons only (`h < 40`, `h < r`,
  `⌊L / 8⌋ < r`), so that no power is read out of range and `h + 1` is never computed;
* `prefixMain`: `2^h` and `2^r` from the table of powers, the scan of the supply
  (`supLoop_wp`), the test `N ≤ 2^h · supply` and the scan of the cut (`cutLoop_wp`);
* `prefix_some`: on success the batch is the list of the eligible cells among the first
  `cutL N (2^h) r ls 0` cells (`prefixL_toCells`, `eligibleL_take_cutL`).

The routine costs at most `28 nq + 28` operations and writes no array.
-/

namespace GraphLinear.NamingMachine

open Structured Routines CellScan
open Naming (prefixCells ParamOK)

variable {n : ℕ} {w : ℕ}

/-- The parameter test: `v + 58 := 1` iff `40 ≤ h`, `h < r` and `r ≤ ⌊L / 8⌋`, for `h`, `r`,
`L` in `v + 28`, `v + 29`, `v + 26`, as `[h < 40] + [⌊L / 8⌋ < r] < [h < r]`. -/
def paramTest (v : ℕ) : Stmt :=
  .seq (.const (v + 40) 40) <| .seq (.alu .lt (v + 41) (v + 28) (v + 40)) <|
  .seq (.alu .lt (v + 42) (v + 28) (v + 29)) <| .seq (.const (v + 43) 8) <|
  .seq (.alu .div (v + 44) (v + 26) (v + 43)) <| .seq (.alu .lt (v + 45) (v + 44) (v + 29)) <|
  .seq (.alu .add (v + 46) (v + 41) (v + 45)) (.alu .lt (v + 58) (v + 46) (v + 42))

/-- The cut: the scan of the cut from zero counters, then the flag `v + 4 := 1`. -/
def cutPart (v d : ℕ) : Stmt :=
  .seq (.const (v + 35) 0) <| .seq (.const (v + 36) 0) <| .seq (.const (v + 37) 0) <|
  .seq (.const (v + 56) 0) <| .seq (cutLoop v d) (.const (v + 4) 1)

/-- The prefix after the parameter test: `2^h`, `2^r` into `v + 46`, `v + 38`; the supply into
`v + 47`; the test `N ≤ 2^h · supply`; the cut. -/
def prefixMain (v d : ℕ) : Stmt :=
  .seq (.load (v + 46) (d + 27) (v + 28)) <| .seq (.load (v + 38) (d + 27) (v + 29)) <|
  .seq (.const (v + 47) 0) <| .seq (supLoop v d) <|
  .seq (.alu .mul (v + 54) (v + 46) (v + 47)) <| .seq (.alu .lt (v + 55) (v + 54) (v + 20)) <|
  .ite (v + 55) .skip (cutPart v d)

/-- **`Prefix(Q, h, r)`** with `(h, r)` in `v + 28`, `v + 29`: the constant `1` into `v + 57`,
the parameter test, the flag `v + 4 := 0`, and on success of the test `prefixMain`. -/
def prefixStepImpl (_t v d : ℕ) : Stmt :=
  .seq (.const (v + 57) 1) <| .seq (paramTest v) <| .seq (.const (v + 4) 0) <|
    .ite (v + 58) (prefixMain v d) .skip

/-- **The parameter test**, in `8` operations. -/
theorem paramTest_wp {v N h r : ℕ} {ρ : HState} (hh : ρ.var (v + 28) = h)
    (hr : ρ.var (v + 29) = r) (hL : ρ.var (v + 26) = Nat.log 2 N) (hw : 100 < 2 ^ w)
    (hLw : Nat.log 2 N < 2 ^ w) :
    WP w (paramTest v) (fun c τ => c = 8 ∧ τ.var (v + 58) = (if ParamOK N h r then 1 else 0) ∧
      τ.arr = ρ.arr ∧ ∀ x, x < v + 40 ∨ v + 46 < x ∧ x ≠ v + 58 → τ.var x = ρ.var x) ρ := by
  wp_simp [paramTest, hh, hr, hL]
  have h8 : Nat.log 2 N / 8 ≤ Nat.log 2 N := Nat.div_le_self _ _
  refine ⟨by omega, by split_ifs <;> omega, by split_ifs <;> omega, by omega, by omega,
    by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_, fun x hx => ?_⟩
  · by_cases hP : ParamOK N h r
    · obtain ⟨p1, p2, p3⟩ := hP
      rw [ite_eq_left (show ParamOK N h r from ⟨p1, p2, p3⟩)]
      unfold Naming.h₀ at p1
      rw [ite_eq_right (by omega : ¬ h < 40), ite_eq_left (by omega : h < r),
        ite_eq_right (by omega : ¬ Nat.log 2 N / 8 < r)]
      rfl
    · rw [ite_eq_right hP, ite_eq_right_iff]
      intro hC
      refine absurd ⟨?_, ?_, ?_⟩ hP
      · by_contra h1
        unfold Naming.h₀ at h1
        rw [ite_eq_left (by omega : h < 40)] at hC
        split_ifs at hC <;> omega
      · by_contra h2
        rw [ite_eq_right (by omega : ¬ h < r)] at hC
        omega
      · by_contra h3
        rw [ite_eq_left (by omega : Nat.log 2 N / 8 < r)] at hC
        split_ifs at hC <;> omega
  · split_ifs <;> omega

/-- **The cut**, in at most `17 nq + 8` operations: the scan of the cut and the flag `1`. -/
theorem cutPart_wp {v d N h r : ℕ} {ls : CellsL n} {ρ : HState}
    (hqo : (ρ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls))
    (hnq : ρ.var (v + 25) = ls.length) (h1 : ρ.var (v + 57) = 1) (hN : ρ.var (v + 20) = N)
    (hpr : ρ.var (v + 38) = 2 ^ r) (hph : ρ.var (v + 46) = 2 ^ h)
    (hw : ls.length + 1 < 2 ^ w) (hfl : ls.flatten.length ≤ n) (hrn : 2 ^ r ≤ n)
    (hhn : 2 ^ h ≤ n) (hnn : n * n + n < 2 ^ w) :
    WP w (cutPart v d) (fun c τ => c ≤ 17 * ls.length + 8 ∧ τ.var (v + 4) = 1 ∧
      τ.var (v + 35) = cutL N (2 ^ h) r ls 0 ∧
      τ.var (v + 36) = (eligibleL N r (ls.take (cutL N (2 ^ h) r ls 0))).flatten.length ∧
      τ.var (v + 37) = (eligibleL N r (ls.take (cutL N (2 ^ h) r ls 0))).length ∧
      τ.var (v + 38) = 2 ^ r) ρ := by
  wp_simp [cutPart]
  refine (cutLoop_wp (N := N) (h := h) (r := r) (by simpa using hqo) (by simpa using hnq)
    (by simpa using h1) (by simpa using hN) (by simpa using hpr) (by simpa using hph) (by simp)
    (by simp) (by simp) (by simp) hw hfl hrn hhn hnn).frame.mono
    fun c τ ⟨⟨hc, h35, h36, h37⟩, hf, _⟩ => ⟨by omega, by omega, h35, h36, h37, ?_⟩
  rw [hf _ (by simp [cutLoop, forLoop, cutBody, cellSize, Stmt.Assigns])]
  simpa using hpr

/-- **The prefix after the parameter test**, in at most `28 nq + 17` operations: with
`h < r ≤ L`, the flag `v + 4` (`0` before) becomes `1` iff `N ≤ 2^h · supply`, and then the cut,
the size and the number of the cells of the batch and `2^r` are in `v + 35, …, v + 38`. -/
theorem prefixMain_wp {v d N h r : ℕ} {ls : CellsL n} {ρ : HState}
    (hqo : (ρ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls))
    (hnq : ρ.var (v + 25) = ls.length) (h1 : ρ.var (v + 57) = 1) (hN : ρ.var (v + 20) = N)
    (hh : ρ.var (v + 28) = h) (hr : ρ.var (v + 29) = r)
    (hpow : ρ.arr (d + 27) = tab (Nat.log 2 N + 1) (2 ^ ·)) (hhr : h < r)
    (hrL : r ≤ Nat.log 2 N) (h4 : ρ.var (v + 4) = 0) (hw : ls.length + 1 < 2 ^ w)
    (hfl : ls.flatten.length ≤ n) (hrn : 2 ^ r ≤ n) (hnn : n * n + n < 2 ^ w) :
    WP w (prefixMain v d) (fun c τ => c ≤ 28 * ls.length + 17 ∧
      τ.var (v + 4) = (if N ≤ 2 ^ h * (eligibleL N r ls).flatten.length then 1 else 0) ∧
      (N ≤ 2 ^ h * (eligibleL N r ls).flatten.length →
        τ.var (v + 35) = cutL N (2 ^ h) r ls 0 ∧
        τ.var (v + 36) = (eligibleL N r (ls.take (cutL N (2 ^ h) r ls 0))).flatten.length ∧
        τ.var (v + 37) = (eligibleL N r (ls.take (cutL N (2 ^ h) r ls 0))).length ∧
        τ.var (v + 38) = 2 ^ r)) ρ := by
  have hhn : 2 ^ h ≤ n := (Nat.pow_le_pow_right two_pos hhr.le).trans hrn
  have hE := length_eligibleL_le N r ls.length ls
  rw [List.take_of_length_le le_rfl] at hE
  rw [prefixMain]
  wp_simp [hh, hr, hpow, getD_tab _ (show h < Nat.log 2 N + 1 by omega),
    getD_tab _ (show r < Nat.log 2 N + 1 by omega)]
  refine ⟨by simp; omega, by simp; omega, ?_⟩
  refine (supLoop_wp (N := N) (r := r) (by simpa using hqo) (by simpa using hnq)
    (by simpa using h1) (by simpa using hN) (by simp) (by simp) hw hfl hrn hnn).frame'.mono
    fun c₁ ρ₁ ⟨⟨hc₁, hs₁⟩, hf₁⟩ => ?_
  have e : ∀ x, x ≠ v + 47 → x ≠ v + 48 → x ≠ v + 49 → x ≠ v + 50 → x ≠ v + 51 →
      x ≠ v + 52 → x ≠ v + 53 → x ≠ v + 54 → x ≠ v + 55 → ρ₁.var x =
        (((ρ.setVar (v + 46) (2 ^ h)).setVar (v + 38) (2 ^ r)).setVar (v + 47) 0).var x :=
    fun x a1 a2 a3 a4 a5 a6 a7 a8 a9 => hf₁.var x (by
      simp only [supLoop, forLoop, supBody, cellSize, Stmt.Assigns, false_or]
      omega)
  have ne : ∀ x, x < v + 47 → ρ₁.var x =
      (((ρ.setVar (v + 46) (2 ^ h)).setVar (v + 38) (2 ^ r)).setVar (v + 47) 0).var x :=
    fun x hx => e x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have e4 : ρ₁.var (v + 4) = 0 := by rw [ne _ (by omega)]; simpa using h4
  have e20 : ρ₁.var (v + 20) = N := by rw [ne _ (by omega)]; simpa using hN
  have e25 : ρ₁.var (v + 25) = ls.length := by rw [ne _ (by omega)]; simpa using hnq
  have e38 : ρ₁.var (v + 38) = 2 ^ r := by rw [ne _ (by omega)]; simp
  have e46 : ρ₁.var (v + 46) = 2 ^ h := by rw [ne _ (by omega)]; simp
  have e57 : ρ₁.var (v + 57) = 1 := by
    rw [e _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; simpa using h1
  have ea : ρ₁.arr (d + 26) = ρ.arr (d + 26) := by
    rw [hf₁.arr _ (by simp [supLoop, forLoop, supBody, cellSize, Stmt.Writes])]; simp
  rw [e46, hs₁, e20]
  have hm : 2 ^ h * (eligibleL N r ls).flatten.length ≤ n * n := Nat.mul_le_mul hhn (by omega)
  by_cases hsup : N ≤ 2 ^ h * (eligibleL N r ls).flatten.length
  · rw [ite_eq_right (by omega : ¬ 2 ^ h * (eligibleL N r ls).flatten.length < N),
      ite_eq_left rfl]
    refine ⟨by omega, by omega, ?_⟩
    refine (cutPart_wp (N := N) (h := h) (r := r) (by simpa [ea] using hqo)
      (by simpa using e25) (by simpa using e57) (by simpa using e20) (by simpa using e38)
      (by simpa using e46) hw hfl hrn hhn hnn).mono
      fun c₂ τ ⟨hc₂, h4', h35, h36, h37, h38⟩ =>
        ⟨by omega, by rw [h4', ite_eq_left hsup], fun _ => ⟨h35, h36, h37, h38⟩⟩
  · rw [ite_eq_left (by omega : 2 ^ h * (eligibleL N r ls).flatten.length < N),
      ite_eq_right one_ne_zero]
    exact ⟨by omega, by omega, by omega, by rw [e4, ite_eq_right hsup],
      fun h' => absurd h' hsup⟩

/-- **The prefix on lists**: `Prefix(Q, h, r)` succeeds iff the parameters are admissible and
the eligible cells hold at least `N / 2^h` vertices, and then the batch is the list of the
eligible cells among the first `cutL N (2^h) r ls 0` cells. -/
theorem prefix_some {N h r : ℕ} {ls : CellsL n} (hw : WF ls) :
    ((prefixCells N h r (toCells ls)).isSome ↔
      ParamOK N h r ∧ N ≤ 2 ^ h * (eligibleL N r ls).flatten.length) ∧
    ∀ S, prefixCells N h r (toCells ls) = some S →
      S = toCells (eligibleL N r (ls.take (cutL N (2 ^ h) r ls 0))) := by
  rw [← prefixL_toCells N h r hw]
  unfold prefixL
  split_ifs with hc
  · refine ⟨iff_of_true (by simp) hc, fun S hS => ?_⟩
    simp only [Option.map_some, Option.some.injEq] at hS
    rw [← hS, eligibleL_take_cutL]
  · exact ⟨iff_of_false (by simp) hc, fun S hS => by simp at hS⟩

/-- **`Prefix(Q, h, r)` meets its contract**, in at most `28 nq + 28` operations. -/
theorem prefixStepImpl_spec : PrefixStepSpec prefixStepImpl := by
  intro w t a v d n r N h r' X es st ls σ hI hB hS hNn hh hr
  obtain ⟨hW1, hW2, -⟩ := hI.words
  have hnn : n * n + n < 2 ^ w := by nlinarith
  have hfl := length_flatten_le hS.wf
  have hlq : ls.length ≤ N := by
    have := congrArg List.length hS.qo
    rw [List.length_take, length_tab, hB.lenQO] at this
    omega
  have hw : ls.length + 1 < 2 ^ w := by nlinarith
  have hN0 : N ≠ 0 := by
    rintro rfl
    have := hB.large
    simp at this
  have hLN : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hN0
  have hLw : Nat.log 2 N < 2 ^ w := by
    have := Nat.lt_two_pow_self (n := Nat.log 2 N)
    nlinarith
  have hP := prefix_some (N := N) (h := h) (r := r') hS.wf
  rw [hS.cells] at hP
  have core : WP w (prefixStepImpl t v d) (fun c τ => c ≤ 40 * (ls.length + 1) ∧
      τ.var (v + 4) = (if (prefixCells N h r' st.Q).isSome then 1 else 0) ∧
      (∀ S, prefixCells N h r' st.Q = some S → PrefAt v N r' ls S τ)) σ := by
    rw [prefixStepImpl, wp_seq, wp_const]
    refine ⟨by omega, ?_⟩
    rw [wp_seq]
    refine (paramTest_wp (N := N) (h := h) (r := r') (by simpa using hh) (by simpa using hr)
      (by simpa using hB.vl) (by omega) hLw).mono fun c₁ ρ₁ ⟨hc₁, h58, ha₁, hv₁⟩ => ?_
    rw [wp_seq, wp_const]
    refine ⟨by omega, ?_⟩
    rw [wp_ite]
    simp only [HState.setVar_apply, h58, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte]
    have ev : ∀ x, x ≠ v + 4 → (x < v + 40 ∨ v + 46 < x ∧ x ≠ v + 58) →
        (ρ₁.setVar (v + 4) 0).var x = (σ.setVar (v + 57) 1).var x := fun x e1 e2 => by
      rw [HState.setVar_apply, ite_eq_right e1, hv₁ x e2]
    by_cases hpk : ParamOK N h r'
    · rw [ite_eq_left hpk, ite_eq_right one_ne_zero]
      have hrL : r' ≤ Nat.log 2 N := hpk.2.2.trans (Nat.div_le_self _ _)
      have hrn : 2 ^ r' ≤ n := ((Nat.pow_le_pow_right two_pos hrL).trans hLN).trans hNn
      refine (prefixMain_wp (N := N) (h := h) (r := r') (ρ := ρ₁.setVar (v + 4) 0)
        (by rw [HState.setVar_arr, ha₁]; simpa using hS.qo)
        (by rw [ev _ (by omega) (by omega)]; simpa using hS.nq)
        (by rw [ev _ (by omega) (by omega)]; simp)
        (by rw [ev _ (by omega) (by omega)]; simpa using hB.vn)
        (by rw [ev _ (by omega) (by omega)]; simpa using hh)
        (by rw [ev _ (by omega) (by omega)]; simpa using hr)
        (by rw [HState.setVar_arr, ha₁]; simpa using hB.pow) (by unfold ParamOK at hpk; omega)
        hrL (by simp) hw hfl hrn hnn).mono fun c₂ τ ⟨hc₂, h4, hcut⟩ => ⟨by omega, ?_, ?_⟩
      · by_cases hsup : N ≤ 2 ^ h * (eligibleL N r' ls).flatten.length
        · rw [h4, ite_eq_left hsup, ite_eq_left (hP.1.2 ⟨hpk, hsup⟩)]
        · rw [h4, ite_eq_right hsup, ite_eq_right (fun h' => hsup (hP.1.1 h').2)]
      · intro S hS'
        have hsup := (hP.1.1 (by rw [hS']; rfl)).2
        obtain ⟨h35, h36, h37, h38⟩ := hcut hsup
        have hSe := hP.2 S hS'
        have hnd : ∀ l ∈ eligibleL N r' (ls.take (cutL N (2 ^ h) r' ls 0)), l.Nodup :=
          fun l hl => hS.wf.nodup (List.mem_of_mem_take (List.mem_of_mem_filter hl))
        exact ⟨by rw [h35]; exact cutL_le _ _ _ _ _, by rw [h35]; exact hSe,
          by rw [h36, hSe, size_toCells' hnd], by rw [h37, hSe, length_toCells], h38⟩
    · rw [ite_eq_right hpk, ite_eq_left rfl, wp_skip]
      have hn : ¬ (prefixCells N h r' st.Q).isSome := fun h' => hpk (hP.1.1 h').1
      exact ⟨by omega, by rw [HState.setVar_apply, ite_eq_left rfl, ite_eq_right hn],
        fun S hS' => absurd (by rw [hS']; rfl) hn⟩
  have hA : ∀ B, ¬ (prefixStepImpl t v d).Writes B := fun B => by
    simp [prefixStepImpl, paramTest, prefixMain, cutPart, supLoop, cutLoop, forLoop, supBody,
      cutBody, cellSize, Stmt.Writes]
  refine (core.frame'.used_frame fun B _ => by
    simp [prefixStepImpl, paramTest, prefixMain, cutPart, supLoop, cutLoop, forLoop, supBody,
      cutBody, cellSize, Stmt.Pushes]).mono fun c τ ⟨⟨⟨hc, h4, hPa⟩, hf⟩, hu⟩ =>
    ⟨hc, h4, hPa, ?_⟩
  refine ⟨⟨fun x hx => hf.var x ?_, fun B _ => hf.arr B (hA B), by rw [hf.live]; rfl, hu,
    hf.out ?_, (hf.tape ?_).1, (hf.tape ?_).2⟩, hf.inp ?_, fun B => by rw [hf.arr B (hA B)]⟩
  · beta_reduce at hx
    simp only [prefixStepImpl, paramTest, prefixMain, cutPart, supLoop, cutLoop, forLoop,
      supBody, cutBody, cellSize, Stmt.Assigns, false_or, or_false]
    omega
  all_goals simp [prefixStepImpl, paramTest, prefixMain, cutPart, supLoop, cutLoop, forLoop,
    supBody, cutBody, cellSize, Stmt.Prints, Stmt.Moves, Stmt.Reads]

end GraphLinear.NamingMachine
