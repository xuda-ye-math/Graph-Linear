import GraphLinear.Machine.Facts

/-!
# Placing code inside a larger program

`CodeAt P o code` says that the instructions `code` occur in `P` from the position `o` on.
`Program.relabel ρ o Q` is the program `Q` prepared for placement at `o` inside a larger program:
its registers are renamed by `ρ` and its jump targets are shifted by `o`, a jump beyond the end of
`Q` becoming a jump to the end. The simulation theorem `Embeds.reaches` shows that every run of
the standalone program `Q` is a run of the placed copy, with the same number of steps, as long as
the renamed registers hold the values of the original ones; registers outside the image of `ρ`
are not changed. This is how the hypothesized external programs are called.
-/

namespace GraphLinear.Machine

/-- The instructions `code` occur in `P` from the position `o` on. -/
def CodeAt (P : Program) (o : ℕ) (code : Program) : Prop :=
  ∀ i, i < code.length → P[o + i]? = code[i]?

namespace CodeAt

variable {P : Program} {o : ℕ}

theorem head {a : Instr} {l : Program} (h : CodeAt P o (a :: l)) : P[o]? = some a := by
  simpa using h 0 (by simp)

theorem tail {a : Instr} {l : Program} (h : CodeAt P o (a :: l)) : CodeAt P (o + 1) l := by
  intro i hi
  rw [show o + 1 + i = o + (i + 1) by omega, h (i + 1) (by simp; omega)]
  simp

theorem left {l₁ l₂ : Program} (h : CodeAt P o (l₁ ++ l₂)) : CodeAt P o l₁ := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]

theorem right {l₁ l₂ : Program} (h : CodeAt P o (l₁ ++ l₂)) : CodeAt P (o + l₁.length) l₂ := by
  intro i hi
  rw [show o + l₁.length + i = o + (l₁.length + i) by omega, h _ (by simp; omega),
    List.getElem?_append_right (by omega)]
  simp

theorem cast {o' : ℕ} {code : Program} (h : CodeAt P o code) (e : o = o') : CodeAt P o' code :=
  e ▸ h

theorem fetch {code : Program} (h : CodeAt P o code) {i : ℕ} {ins : Instr}
    (hi : code[i]? = some ins) : P[o + i]? = some ins := by
  have hl : i < code.length := by
    by_contra hh
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  rw [h i hl, hi]

theorem whole (P : Program) : CodeAt P 0 P := fun i _ => by simp

end CodeAt

/-! ### Registers named by a program -/

/-- One more than the largest register named by the instruction (`0` if it names none). -/
def Instr.regBound : Instr → ℕ
  | .const d _ => d + 1
  | .alu _ d a b => max d (max a b) + 1
  | .load d a => max d a + 1
  | .store a s => max a s + 1
  | .jmp _ => 0
  | .jz a _ => a + 1
  | .read d => d + 1
  | .write s => s + 1
  | .tread d => d + 1
  | .twrite s => s + 1
  | .tmove _ => 0

/-- One more than the largest register named by the program. -/
def Program.regBound (P : Program) : ℕ := (P.map Instr.regBound).foldr max 0

theorem Program.regBound_le {P : Program} {i : Instr} (h : i ∈ P) :
    i.regBound ≤ Program.regBound P := by
  induction P with
  | nil => simp at h
  | cons a P ih =>
    simp only [Program.regBound, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-! ### Renaming and shifting -/

/-- The instruction with its registers renamed by `ρ` and its jump targets `t` replaced by
`min t L + o`. -/
def Instr.relabel (ρ : ℕ → ℕ) (o L : ℕ) : Instr → Instr
  | .const d k => .const (ρ d) k
  | .alu op d a b => .alu op (ρ d) (ρ a) (ρ b)
  | .load d a => .load (ρ d) (ρ a)
  | .store a s => .store (ρ a) (ρ s)
  | .jmp t => .jmp (min t L + o)
  | .jz a t => .jz (ρ a) (min t L + o)
  | .read d => .read (ρ d)
  | .write s => .write (ρ s)
  | .tread d => .tread (ρ d)
  | .twrite s => .twrite (ρ s)
  | .tmove r => .tmove r

/-- The program `Q` prepared for the position `o`: registers renamed by `ρ`, jump targets
shifted by `o`, and jumps beyond the end of `Q` sent to its end. -/
def Program.relabel (ρ : ℕ → ℕ) (o : ℕ) (Q : Program) : Program :=
  Q.map (Instr.relabel ρ o Q.length)

@[simp] theorem Program.length_relabel (ρ : ℕ → ℕ) (o : ℕ) (Q : Program) :
    (Q.relabel ρ o).length = Q.length := by
  simp [Program.relabel]

/-- The host state `m` represents the state `q` of the standalone program `Q`, placed at `o`
with registers renamed by `ρ`: corresponding program counters, the registers of `Q` in their
renamed places, and the same memory, streams and tape. -/
structure Embeds (ρ : ℕ → ℕ) (o : ℕ) (Q : Program) (q m : State) : Prop where
  pc : m.pc = min q.pc Q.length + o
  reg : ∀ r, r < Q.regBound → m.reg (ρ r) = q.reg r
  mem : m.mem = q.mem
  inp : m.inp = q.inp
  out : m.out = q.out
  tape : m.tape = q.tape
  head : m.head = q.head

variable {w : ℕ} {P Q : Program} {ρ : ℕ → ℕ} {o : ℕ}

/-- One step of the standalone program is one step of its placed copy. -/
theorem Embeds.step (hρ : Function.Injective ρ) (hc : CodeAt P o (Q.relabel ρ o))
    {q q' m : State} (he : Embeds ρ o Q q m) (hs : Machine.step w Q q = some q') :
    ∃ m', Machine.step w P m = some m' ∧ Embeds ρ o Q q' m' ∧
      ∀ r, (∀ r', r' < Q.regBound → ρ r' ≠ r) → m'.reg r = m.reg r := by
  obtain ⟨i, hi, hf, rfl⟩ := step_eq_some.1 hs
  have hB := Program.regBound_le (List.mem_of_getElem? hi)
  have hlt : q.pc < Q.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  have hpc : m.pc = q.pc + o := by rw [he.pc, min_eq_left hlt.le]
  have hm : P[m.pc]? = some (i.relabel ρ o Q.length) := by
    rw [hpc, add_comm]
    exact hc.fetch (by simp [Program.relabel, hi])
  have hr := he.reg
  obtain ⟨_, _, hmem, hinp, hout, htape, hhead⟩ := he
  have hupd : ∀ {d : ℕ} (v : ℕ), d < Q.regBound → ∀ r, r < Q.regBound →
      Function.update m.reg (ρ d) v (ρ r) = Function.update q.reg d v r :=
    fun v _ r hr' => by simp only [Function.update_apply, hρ.eq_iff, hr r hr']
  have hfr : ∀ {d : ℕ} (v : ℕ), d < Q.regBound → ∀ r, (∀ r', r' < Q.regBound → ρ r' ≠ r) →
      Function.update m.reg (ρ d) v r = m.reg r :=
    fun v hd r hr' => Function.update_of_ne (hr' _ hd).symm _ _
  have hpc1 : min (q.pc + 1) Q.length + o = m.pc + 1 := by
    rw [hpc, min_eq_left (by omega)]; omega
  have hpc1' : m.pc + 1 = min (q.pc + 1) Q.length + o := hpc1.symm
  cases i with
  | const d k =>
    simp only [Instr.regBound] at hB
    refine ⟨_, step_eq_some.2 ⟨_, hm, by simpa [Instr.relabel, Instr.fits] using hf, rfl⟩,
      ⟨hpc1', fun r hr' => hupd _ (by omega) r hr', hmem, hinp, hout, htape, hhead⟩,
      fun r hr' => hfr _ (by omega) r hr'⟩
  | alu op d a b =>
    simp only [Instr.regBound] at hB
    have ha := hr a (by omega)
    have hb := hr b (by omega)
    refine ⟨_, step_eq_some.2 ⟨_, hm, by simpa [Instr.relabel, Instr.fits, ha, hb] using hf,
      rfl⟩, ⟨hpc1', fun r hr' => ?_, hmem, hinp, hout, htape, hhead⟩,
      fun r hr' => hfr _ (by omega) r hr'⟩
    simp only [Instr.relabel, Instr.next, ha, hb]
    exact hupd _ (by omega) r hr'
  | load d a =>
    simp only [Instr.regBound] at hB
    have ha := hr a (by omega)
    refine ⟨_, step_eq_some.2 ⟨_, hm, rfl, rfl⟩,
      ⟨hpc1', fun r hr' => ?_, hmem, hinp, hout, htape, hhead⟩,
      fun r hr' => hfr _ (by omega) r hr'⟩
    simp only [Instr.relabel, Instr.next, ha, hmem]
    exact hupd _ (by omega) r hr'
  | store a v =>
    simp only [Instr.regBound] at hB
    have ha := hr a (by omega)
    have hv := hr v (by omega)
    refine ⟨_, step_eq_some.2 ⟨_, hm, rfl, rfl⟩,
      ⟨hpc1', hr, ?_, hinp, hout, htape, hhead⟩, fun r _ => rfl⟩
    simp only [Instr.relabel, Instr.next, ha, hv, hmem]
  | jmp t =>
    refine ⟨_, step_eq_some.2 ⟨_, hm, rfl, rfl⟩,
      ⟨?_, hr, hmem, hinp, hout, htape, hhead⟩, fun r _ => rfl⟩
    simp only [Instr.relabel, Instr.next]
  | jz a t =>
    simp only [Instr.regBound] at hB
    have ha := hr a (by omega)
    refine ⟨_, step_eq_some.2 ⟨_, hm, rfl, rfl⟩,
      ⟨?_, hr, hmem, hinp, hout, htape, hhead⟩, fun r _ => rfl⟩
    simp only [Instr.relabel, Instr.next, ha]
    split_ifs
    · rfl
    · exact hpc1'
  | read d =>
    simp only [Instr.regBound] at hB
    refine ⟨_, step_eq_some.2 ⟨_, hm, by simpa [Instr.relabel, Instr.fits, hinp] using hf,
      rfl⟩, ⟨hpc1', fun r hr' => ?_, hmem, ?_, hout, htape, hhead⟩,
      fun r hr' => hfr _ (by omega) r hr'⟩
    · simp only [Instr.relabel, Instr.next, hinp]
      exact hupd _ (by omega) r hr'
    · simp only [Instr.relabel, Instr.next, hinp]
  | write v =>
    simp only [Instr.regBound] at hB
    have hv := hr v (by omega)
    refine ⟨_, step_eq_some.2 ⟨_, hm, rfl, rfl⟩,
      ⟨hpc1', hr, hmem, hinp, ?_, htape, hhead⟩, fun r _ => rfl⟩
    simp only [Instr.relabel, Instr.next, hv, hout]
  | tread d =>
    simp only [Instr.regBound] at hB
    refine ⟨_, step_eq_some.2 ⟨_, hm,
      by simpa [Instr.relabel, Instr.fits, htape, hhead] using hf, rfl⟩,
      ⟨hpc1', fun r hr' => ?_, hmem, hinp, hout, htape, hhead⟩,
      fun r hr' => hfr _ (by omega) r hr'⟩
    simp only [Instr.relabel, Instr.next, htape, hhead]
    exact hupd _ (by omega) r hr'
  | twrite v =>
    simp only [Instr.regBound] at hB
    have hv := hr v (by omega)
    refine ⟨_, step_eq_some.2 ⟨_, hm, rfl, rfl⟩,
      ⟨hpc1', hr, hmem, hinp, hout, ?_, hhead⟩, fun r _ => rfl⟩
    simp only [Instr.relabel, Instr.next, hv, htape, hhead]
  | tmove b =>
    refine ⟨_, step_eq_some.2 ⟨_, hm, rfl, rfl⟩,
      ⟨hpc1', hr, hmem, hinp, hout, htape, ?_⟩, fun r _ => rfl⟩
    simp only [Instr.relabel, Instr.next, hhead]

/-- **Simulation.** Every run of the standalone program `Q` is a run of its placed copy with the
same number of steps; registers outside the image of `ρ` keep their values. -/
theorem Embeds.reaches (hρ : Function.Injective ρ) (hc : CodeAt P o (Q.relabel ρ o))
    {q q' m : State} {t : ℕ} (h : Reaches w Q q t q') (he : Embeds ρ o Q q m) :
    ∃ m', Reaches w P m t m' ∧ Embeds ρ o Q q' m' ∧
      ∀ r, (∀ r', r' < Q.regBound → ρ r' ≠ r) → m'.reg r = m.reg r := by
  induction h generalizing m with
  | refl => exact ⟨m, .refl _, he, fun _ _ => rfl⟩
  | step h₁ _ ih =>
    obtain ⟨m₁, hm₁, he₁, hf₁⟩ := he.step hρ hc h₁
    obtain ⟨m', hm', he', hf'⟩ := ih he₁
    exact ⟨m', .step hm₁ hm', he', fun r hr => (hf' r hr).trans (hf₁ r hr)⟩

/-- When the standalone program halts, its placed copy has reached the end of its code. -/
theorem Embeds.pc_of_halted {q m : State} (he : Embeds ρ o Q q m) (hq : Halted Q q) :
    m.pc = o + Q.length := by
  rw [he.pc, min_eq_right hq]; omega

end GraphLinear.Machine
