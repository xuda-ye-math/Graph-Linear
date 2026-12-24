import GraphLinear.Machine.Basic

/-!
# Basic facts about runs of the word RAM

* Every register and every memory cell of a reachable state holds a word (`Reaches.words`).
* A run that does not fault on words of `w` bits is the same run on longer words
  (`Reaches.mono`, `HaltsIn.mono`): no instruction observes the word size except by faulting.
* Two syntactic fragments used by the external hypotheses. A *tape program* uses only its
  registers and the tape; its runs leave the memory and the streams unchanged and do not depend
  on them (`Reaches.tapeOnly`). A *RAM routine* uses no stream and no tape instruction; its runs
  leave the streams and the tape unchanged (`Reaches.ramOnly`).
-/

namespace GraphLinear.Machine

variable {w : ℕ} {P : Program}

theorem step_eq_some {s s' : State} :
    step w P s = some s' ↔ ∃ i, P[s.pc]? = some i ∧ i.fits w s = true ∧ i.next s = s' := by
  unfold step
  rcases h : P[s.pc]? with _ | i
  · simp
  · by_cases hf : i.fits w s = true <;> simp [hf]

/-! ### Words -/

/-- Every register and every memory cell holds a word of `w` bits. -/
def Words (w : ℕ) (s : State) : Prop := (∀ r, s.reg r < 2 ^ w) ∧ ∀ a, s.mem a < 2 ^ w

theorem words_init (w : ℕ) (inp : List ℕ) (g : Garbage w) : Words w (init w inp g) := by
  refine ⟨fun _ => Nat.two_pow_pos w, fun a => ?_⟩
  simp only [init]
  split_ifs
  · exact (g _).2
  · exact Nat.two_pow_pos w

theorem update_lt {f : ℕ → ℕ} {N d v : ℕ} (hf : ∀ r, f r < N) (hv : v < N) (r : ℕ) :
    Function.update f d v r < N := by
  rw [Function.update_apply]
  split_ifs
  exacts [hv, hf r]

theorem Instr.words_next {i : Instr} {s : State} (hs : Words w s) (hf : i.fits w s = true) :
    Words w (i.next s) := by
  obtain ⟨hr, hm⟩ := hs
  cases i with
  | const d k => exact ⟨update_lt hr (by simpa [Instr.fits] using hf), hm⟩
  | alu o d a b => exact ⟨update_lt hr (by simpa [Instr.fits] using hf), hm⟩
  | load d a => exact ⟨update_lt hr (hm _), hm⟩
  | store a v => exact ⟨hr, update_lt hm (hr v)⟩
  | read d =>
    refine ⟨update_lt hr ?_, hm⟩
    simp only [Instr.fits] at hf
    split at hf
    · cases hf
    · rename_i v rest h
      simpa [h] using hf
  | tread d => exact ⟨update_lt hr (by simpa [Instr.fits] using hf), hm⟩
  | _ => exact ⟨hr, hm⟩

theorem words_step {s s' : State} (hs : Words w s) (h : step w P s = some s') : Words w s' := by
  obtain ⟨i, -, hf, rfl⟩ := step_eq_some.1 h
  exact Instr.words_next hs hf

/-- Every state reachable from a state of words holds words. -/
theorem Reaches.words {s s' : State} {t : ℕ} (h : Reaches w P s t s') (hs : Words w s) :
    Words w s' := by
  induction h with
  | refl => exact hs
  | step h₁ _ ih => exact ih (words_step hs h₁)

/-! ### Longer words -/

theorem Instr.fits_mono {w' : ℕ} (hw : w ≤ w') {i : Instr} {s : State}
    (h : i.fits w s = true) : i.fits w' s = true := by
  have hp : 2 ^ w ≤ 2 ^ w' := Nat.pow_le_pow_right two_pos hw
  cases i with
  | read d =>
    simp only [Instr.fits] at h ⊢
    split at h
    · cases h
    · simp only [decide_eq_true_eq] at h ⊢
      omega
  | const d k => simp only [Instr.fits, decide_eq_true_eq] at h ⊢; omega
  | alu o d a b => simp only [Instr.fits, decide_eq_true_eq] at h ⊢; omega
  | tread d => simp only [Instr.fits, decide_eq_true_eq] at h ⊢; omega
  | _ => rfl

theorem step_mono {w' : ℕ} (hw : w ≤ w') {s s' : State} (h : step w P s = some s') :
    step w' P s = some s' := by
  obtain ⟨i, hi, hf, rfl⟩ := step_eq_some.1 h
  exact step_eq_some.2 ⟨i, hi, Instr.fits_mono hw hf, rfl⟩

/-- A run on words of `w` bits is the same run on words of `w' ≥ w` bits. -/
theorem Reaches.mono {w' : ℕ} (hw : w ≤ w') {s s' : State} {t : ℕ} (h : Reaches w P s t s') :
    Reaches w' P s t s' := by
  induction h with
  | refl => exact .refl _
  | step h₁ _ ih => exact .step (step_mono hw h₁) ih

theorem HaltsIn.mono {w' : ℕ} (hw : w ≤ w') {s s' : State} {t : ℕ} (h : HaltsIn w P s t s') :
    HaltsIn w' P s t s' :=
  ⟨h.1.mono hw, h.2⟩

/-! ### Tape programs and RAM routines -/

/-- The instruction uses only registers and the tape: no memory access and no stream. -/
def Instr.TapeOnly : Instr → Prop
  | .load .. => False
  | .store .. => False
  | .read _ => False
  | .write _ => False
  | _ => True

/-- The instruction uses only registers and memory: no stream and no tape. -/
def Instr.RamOnly : Instr → Prop
  | .read _ => False
  | .write _ => False
  | .tread _ => False
  | .twrite _ => False
  | .tmove _ => False
  | _ => True

/-- A tape program: every instruction uses only registers and the tape. -/
def TapeProgram (P : Program) : Prop := ∀ i ∈ P, i.TapeOnly

/-- A RAM routine: every instruction uses only registers and memory. -/
def RamRoutine (P : Program) : Prop := ∀ i ∈ P, i.RamOnly

/-- The state `s` with its memory and its streams replaced. -/
def State.withData (s : State) (mem : ℕ → ℕ) (inp out : List ℕ) : State :=
  { s with mem := mem, inp := inp, out := out }

theorem Instr.TapeOnly.next {i : Instr} (hi : i.TapeOnly) (s : State) :
    (i.next s).mem = s.mem ∧ (i.next s).inp = s.inp ∧ (i.next s).out = s.out := by
  cases i <;> simp_all [Instr.TapeOnly, Instr.next]

theorem Instr.TapeOnly.next_withData {i : Instr} (hi : i.TapeOnly) (s : State)
    (mem : ℕ → ℕ) (inp out : List ℕ) :
    i.next (s.withData mem inp out) = (i.next s).withData mem inp out := by
  cases i <;> first | exact hi.elim | rfl

theorem Instr.TapeOnly.fits_withData {i : Instr} (hi : i.TapeOnly) (s : State)
    (mem : ℕ → ℕ) (inp out : List ℕ) :
    i.fits w (s.withData mem inp out) = i.fits w s := by
  cases i <;> first | exact hi.elim | rfl

/-- A run of a tape program leaves the memory and the streams unchanged, and the same run
exists from any other memory and streams. -/
theorem Reaches.tapeOnly (hP : TapeProgram P) {s s' : State} {t : ℕ}
    (h : Reaches w P s t s') :
    s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      ∀ mem inp out, Reaches w P (s.withData mem inp out) t (s'.withData mem inp out) := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, fun _ _ _ => .refl _⟩
  | @step s s₁ s₂ t h₁ _ ih =>
    obtain ⟨i, hi, hf, rfl⟩ := step_eq_some.1 h₁
    have hT : i.TapeOnly := hP i (List.mem_of_getElem? hi)
    obtain ⟨e₁, e₂, e₃, ih⟩ := ih
    obtain ⟨g₁, g₂, g₃⟩ := hT.next s
    refine ⟨e₁.trans g₁, e₂.trans g₂, e₃.trans g₃, fun mem inp out => .step ?_ (ih mem inp out)⟩
    refine step_eq_some.2 ⟨i, hi, by rw [hT.fits_withData]; exact hf, ?_⟩
    exact hT.next_withData s mem inp out

theorem Instr.RamOnly.next {i : Instr} (hi : i.RamOnly) (s : State) :
    (i.next s).inp = s.inp ∧ (i.next s).out = s.out ∧ (i.next s).tape = s.tape ∧
      (i.next s).head = s.head := by
  cases i <;> simp_all [Instr.RamOnly, Instr.next]

/-- A run of a RAM routine leaves the streams and the tape unchanged. -/
theorem Reaches.ramOnly (hP : RamRoutine P) {s s' : State} {t : ℕ} (h : Reaches w P s t s') :
    s'.inp = s.inp ∧ s'.out = s.out ∧ s'.tape = s.tape ∧ s'.head = s.head := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl⟩
  | @step s s₁ s₂ t h₁ _ ih =>
    obtain ⟨i, hi, -, rfl⟩ := step_eq_some.1 h₁
    obtain ⟨g₁, g₂, g₃, g₄⟩ := (hP i (List.mem_of_getElem? hi)).next s
    obtain ⟨e₁, e₂, e₃, e₄⟩ := ih
    exact ⟨e₁.trans g₁, e₂.trans g₂, e₃.trans g₃, e₄.trans g₄⟩

end GraphLinear.Machine
