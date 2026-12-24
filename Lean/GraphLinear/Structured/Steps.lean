import GraphLinear.Structured.Layout

/-!
# Machine runs of the compiled code pieces

The pieces of the simulation theorem that are not plain single instructions: the zero-filling
loop of a scope (`fill_loop`), the code that clears the registers of a called program
(`zero_run`), `push` (`sim_push`), and the calls of the two external programs (`sim_tapeCall`,
`sim_rotCall`). A call places the external program with its registers renamed by `nr`
(`Machine.Embeds.reaches`); for Shiloach's routine the specification is applied to the
standalone state that the machine state represents.
-/

namespace GraphLinear.Structured

open Machine External

variable {w : ℕ} {P : Program}

/-! ### Registers not named by a program -/

/-- An instruction changes no register beyond those it names. -/
theorem _root_.GraphLinear.Machine.Instr.next_reg_of_le {i : Instr} (s : State) {r : ℕ}
    (hr : i.regBound ≤ r) : (i.next s).reg r = s.reg r := by
  cases i <;> simp only [Instr.regBound] at hr <;>
    first
    | rfl
    | (simp only [Instr.next, Function.update_apply]; split_ifs <;> first | rfl | omega)

/-- A run changes no register beyond those named by the program. -/
theorem _root_.GraphLinear.Machine.Reaches.reg_frame {s s' : State} {t : ℕ}
    (h : Reaches w P s t s') {r : ℕ} (hr : Program.regBound P ≤ r) : s'.reg r = s.reg r := by
  induction h with
  | refl => rfl
  | step h₁ _ ih =>
    obtain ⟨i, hi, -, rfl⟩ := step_eq_some.1 h₁
    rw [ih, Instr.next_reg_of_le _ ((Program.regBound_le (List.mem_of_getElem? hi)).trans hr)]

/-! ### Clearing the registers of a called program -/

/-- The code `zeroCode B` sets `nr 0, …, nr (B - 1)` to `0` in `B` steps and changes nothing
else. -/
theorem zero_run {o : ℕ} : ∀ (B : ℕ), CodeAt P o (zeroCode B) → ∀ m : State, m.pc = o →
    ∃ m', Reaches w P m B m' ∧ m'.pc = o + B ∧ (∀ r, r < B → m'.reg (nr r) = 0) ∧
      (∀ r, (∀ r', r' < B → nr r' ≠ r) → m'.reg r = m.reg r) ∧
      m'.mem = m.mem ∧ m'.inp = m.inp ∧ m'.out = m.out ∧ m'.tape = m.tape ∧ m'.head = m.head
  | 0, _, m, hpc => ⟨m, .refl _, by simp [hpc], fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  | B + 1, hc, m, hpc => by
    have hsplit : zeroCode (B + 1) = zeroCode B ++ [.const (nr B) 0] := by
      simp [zeroCode, List.range_succ]
    rw [hsplit] at hc
    obtain ⟨m₁, r₁, p₁, z₁, f₁, e₁, e₂, e₃, e₄, e₅⟩ := zero_run B hc.left m hpc
    have hP : P[m₁.pc]? = some (.const (nr B) 0) := by
      rw [p₁]; simpa using hc.right.head
    refine ⟨_, (r₁.trans (Reaches.instr hP (by simp [Instr.fits]) (.refl _))), ?_, ?_, ?_,
      ?_⟩
    · simp [Instr.next, p₁]; omega
    · intro r hr
      simp only [Instr.next, Function.update_apply, nr_inj]
      split_ifs with h
      · rfl
      · exact z₁ r (by omega)
    · intro r hr
      simp only [Instr.next]
      rw [Function.update_of_ne (hr B (by omega)).symm]
      exact f₁ r (fun r' hr' => hr r' (by omega))
    · simp [Instr.next, e₁, e₂, e₃, e₄, e₅]

/-! ### The zero-filling loop of a scope -/

theorem fill_loop {o A e : ℕ} (hc : CodeAt P o (fillCode A e o)) :
    ∀ (k : ℕ) (m : State), m.pc = o + 3 → m.reg 3 + k = m.reg (vr e) →
      m.reg (ar A) + m.reg (vr e) < 2 ^ w → m.reg 1 = 0 →
      ∃ m', Reaches w P m (7 * k + 2) m' ∧ m'.pc = o + 10 ∧
        (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 4 → m'.reg r = m.reg r) ∧
        (∀ a, m'.mem a = if m.reg (ar A) + m.reg 3 ≤ a ∧ a < m.reg (ar A) + m.reg (vr e)
          then 0 else m.mem a) ∧
        m'.inp = m.inp ∧ m'.out = m.out ∧ m'.tape = m.tape ∧ m'.head = m.head := by
  intro k
  induction k with
  | zero =>
    intro m hpc h3 hcap h1
    have h3' : m.reg (vr e) = m.reg 3 := by omega
    have hP₁ : P[m.pc]? = some (.alu .lt 4 3 (vr e)) := by rw [hpc]; exact hc.fetch rfl
    have hP₂ : P[(Instr.next (.alu .lt 4 3 (vr e)) m).pc]? = some (.jz 4 (o + 10)) := by
      simp only [Instr.next, hpc]; exact hc.fetch (i := 4) rfl
    refine ⟨_, Reaches.instr hP₁ (by simp [Instr.fits, AluOp.eval, h3'])
      (Reaches.instr hP₂ rfl (.refl _)), ?_, ?_, ?_, ?_⟩
    · simp [Instr.next, AluOp.eval, h3']
    · intro r h2 h3'' h4
      simp [Instr.next, h4]
    · intro a
      simp only [Instr.next]
      split_ifs with hc
      · omega
      · rfl
    · simp [Instr.next]
  | succ k ih =>
    intro m hpc h3 hcap h1
    have hw : 1 < 2 ^ w := by omega
    have hlt : m.reg 3 < m.reg (vr e) := by omega
    let m₁ := Instr.next (.alu .lt 4 3 (vr e)) m
    let m₂ := Instr.next (.jz 4 (o + 10)) m₁
    let m₃ := Instr.next (.alu .add 2 (ar A) 3) m₂
    let m₄ := Instr.next (.store 2 1) m₃
    let m₅ := Instr.next (.const 4 1) m₄
    let m₆ := Instr.next (.alu .add 3 3 4) m₅
    let m₇ := Instr.next (.jmp (o + 3)) m₆
    have e₁ : m₁.pc = o + 4 := by simp [m₁, Instr.next, hpc]
    have e₂ : m₂.pc = o + 5 := by simp [m₂, m₁, Instr.next, hpc, AluOp.eval, hlt]
    have e₃ : m₃.pc = o + 6 := by simp only [m₃, Instr.next, e₂]
    have e₄ : m₄.pc = o + 7 := by simp only [m₄, Instr.next, e₃]
    have e₅ : m₅.pc = o + 8 := by simp only [m₅, Instr.next, e₄]
    have e₆ : m₆.pc = o + 9 := by simp only [m₆, Instr.next, e₅]
    have f₃ : (Instr.alu .add 2 (ar A) 3).fits w m₂ = true := by
      simp [Instr.fits, m₂, m₁, Instr.next, AluOp.eval]; omega
    have f₆ : (Instr.alu .add 3 3 4).fits w m₅ = true := by
      simp [Instr.fits, m₅, m₄, m₃, m₂, m₁, Instr.next, AluOp.eval]; omega
    have r₇ : Reaches w P m 7 m₇ :=
      Reaches.instr (by rw [hpc]; exact hc.fetch rfl)
        (by simp [Instr.fits, AluOp.eval, hlt, hw]) <|
      Reaches.instr (by rw [e₁]; exact hc.fetch (i := 4) rfl) rfl <|
      Reaches.instr (by rw [e₂]; exact hc.fetch (i := 5) rfl) f₃ <|
      Reaches.instr (by rw [e₃]; exact hc.fetch (i := 6) rfl) rfl <|
      Reaches.instr (by rw [e₄]; exact hc.fetch (i := 7) rfl) (by simp [Instr.fits, hw]) <|
      Reaches.instr (by rw [e₅]; exact hc.fetch (i := 8) rfl) f₆ <|
      Reaches.instr (by rw [e₆]; exact hc.fetch (i := 9) rfl) rfl (.refl _)
    have g_pc : m₇.pc = o + 3 := rfl
    have g_reg : ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 4 → m₇.reg r = m.reg r := by
      intro r h2 h3' h4
      simp [m₇, m₆, m₅, m₄, m₃, m₂, m₁, Instr.next, h2, h3', h4]
    have g_3 : m₇.reg 3 = m.reg 3 + 1 := by
      simp [m₇, m₆, m₅, m₄, m₃, m₂, m₁, Instr.next, AluOp.eval]
    have g_mem : m₇.mem = Function.update m.mem (m.reg (ar A) + m.reg 3) 0 := by
      simp [m₇, m₆, m₅, m₄, m₃, m₂, m₁, Instr.next, AluOp.eval, h1]
    have gA := g_reg (ar A) (by simp) (by simp) (by simp)
    have gE := g_reg (vr e) (by simp) (by simp) (by simp)
    obtain ⟨m', r', p', hr', hm', hi', ho', ht', hh'⟩ :=
      ih m₇ g_pc (by rw [g_3, gE]; omega) (by rw [gA, gE]; exact hcap)
        (by rw [g_reg 1 (by simp) (by simp) (by simp)]; exact h1)
    refine ⟨m', (r₇.trans r').cast (by ring), p', ?_, ?_, ?_⟩
    · intro r h2 h3' h4; rw [hr' r h2 h3' h4, g_reg r h2 h3' h4]
    · intro a
      rw [hm' a, g_mem, gA, g_3, gE, Function.update_apply]
      by_cases ha : a = m.reg (ar A) + m.reg 3
      · simp [ha]; omega
      · simp only [ha, ↓reduceIte]
        split_ifs with hb hb' hb' <;> first | rfl | omega
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp_all [m₇, m₆, m₅, m₄, m₃, m₂, m₁, Instr.next]

/-! ### Appending to the top array -/

theorem sim_push {A y : ℕ} {σ : HState} (hA : σ.live.head? = some A) (hcap : σ.used + 1 < 2 ^ w)
    {o : ℕ} {m : State} (hc : CodeAt P o (comp (.push A y) o)) (hs : Sim w σ m)
    (hpc : m.pc = o) :
    ∃ k m', Reaches w P m k m' ∧ m'.pc = o + (Stmt.push A y).size ∧
      Sim w { σ with arr := Function.update σ.arr A (σ.arr A ++ [σ.var y]) } m' ∧ k ≤ 7 * 1 := by
  obtain ⟨L, hL⟩ : ∃ L, σ.live = A :: L := by
    rcases h : σ.live with _ | ⟨B, L⟩
    · rw [h] at hA; cases hA
    · rw [h] at hA; cases hA; exact ⟨L, rfl⟩
  have hw : 1 < 2 ^ w := by omega
  simp only [comp] at hc
  let m₁ := Instr.next (.store 0 (vr y)) m
  let m₂ := Instr.next (.const 2 1) m₁
  let m₃ := Instr.next (.alu .add 0 0 2) m₂
  have r₃ : Reaches w P m 3 m₃ :=
    Reaches.instr (by rw [hpc]; exact hc.fetch (i := 0) rfl) rfl <|
    Reaches.instr (by simp only [Instr.next, hpc]; exact hc.fetch (i := 1) rfl)
      (by simp [Instr.fits, hw]) <|
    Reaches.instr (by simp only [Instr.next, hpc]; exact hc.fetch (i := 2) rfl)
      (by simp [Instr.fits, Instr.next, AluOp.eval, hs.sp]; omega) (.refl _)
  have hnd := hs.wf.1
  rw [hL] at hnd
  have hAL : A ∉ L := (List.nodup_cons.1 hnd).1
  have hlay := hs.layout
  rw [hL] at hlay
  have hused : σ.used = usedOf σ.arr (A :: L) := by rw [HState.used, hL]
  have hpush := hlay.push hAL (σ.var y)
  have hused' : usedOf (Function.update σ.arr A (σ.arr A ++ [σ.var y])) (A :: L) =
      σ.used + 1 := by
    rw [hused, usedOf_cons, usedOf_cons, Function.update_self, List.length_append,
      List.length_singleton]
    rw [usedOf_congr (fun B hB => by rw [Function.update_of_ne (by rintro rfl; exact hAL hB)])]
    omega
  refine ⟨3, m₃, r₃, by simp [m₃, m₂, m₁, Instr.next, hpc, Stmt.size], ?_, by omega⟩
  constructor
  · intro x; simp [m₃, m₂, m₁, Instr.next, hs.var]
  · simp [m₃, m₂, m₁, Instr.next, hs.zero]
  · simp only [m₃, m₂, m₁, Instr.next, Function.update_self, AluOp.eval]
    simp only [Function.update_of_ne (show (0 : ℕ) ≠ 2 by decide)]
    simp only [HState.used, hL]
    rw [hused', hs.sp]
  · simp only [hL]
    refine hpush.congr (fun _ _ => rfl) (fun B _ => ?_) (fun a _ => ?_)
    · simp [m₃, m₂, m₁, Instr.next]
    · simp only [m₃, m₂, m₁, Instr.next, hs.var, hs.sp, hused]
  · refine ⟨by rw [hL]; exact hnd, fun B hB => ?_⟩
    have hBA : B ≠ A := by rintro rfl; exact hB (by rw [hL]; exact List.mem_cons_self)
    simp only [Function.update_of_ne hBA]
    exact hs.wf.2 B hB
  · simp only [HState.used, hL]; rw [hused']; omega
  · simp [m₃, m₂, m₁, Instr.next, hs.inp]
  · simp [m₃, m₂, m₁, Instr.next, hs.out]
  · simp [m₃, m₂, m₁, Instr.next, hs.tape]
  · simp [m₃, m₂, m₁, Instr.next, hs.head]

end GraphLinear.Structured
