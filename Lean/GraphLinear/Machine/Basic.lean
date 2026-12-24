import Mathlib.Data.ENat.Lattice
import GraphLinear.Scales

/-!
# The word RAM

This file fixes the machine on which all running times of the project are counted
(`model def::input`, `def::cost`). It is a unit-cost word RAM with words of `w` bits:

* finitely many registers, named by constants of the program text;
* a memory addressed by words, hence with `2 ^ w` reachable cells;
* a read-only input stream, read one word per step;
* a write-only output stream, written one word per step;
* a sequential work tape of bits with one head, one step per bit operation or head move.

A program is a finite list of instructions with absolute jump targets. Every instruction costs
one step. An instruction **faults** when the value it puts into a register is not a word
(a constant, an arithmetic result, an input word or a tape bit of `w + 1` or more bits) or when
it reads past the end of the input; a faulting run never halts. Hence no register or memory
cell ever holds a value of more than `w` bits, and every address is below `2 ^ w`.

The machine halts when the program counter leaves the program. `runTime` counts the steps until
halting and is `⊤` for a run that faults or never halts. The initial state (`init`) has the
input stream, an empty output, a blank tape, registers `0` and an arbitrary content of the
`2 ^ w` memory cells (`Garbage`): nothing is initialized for free, and every statement about
running times takes the maximum over all initial memories. Words have
`wordSize κ n = κ * ⌈log₂ (n + 2)⌉` bits for graphs of order `n`, with a fixed constant `κ`.
-/

namespace GraphLinear.Machine

/-- The arithmetic and comparison operations of the machine. -/
inductive AluOp
  | add
  | sub
  | mul
  | div
  | mod
  | lt
  | eq
  deriving DecidableEq

/-- The value of an operation. Subtraction is truncated at zero, division and remainder follow
the conventions of `ℕ` (`a / 0 = 0`, `a % 0 = a`), and comparisons give `1` or `0`. -/
def AluOp.eval : AluOp → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .lt, a, b => if a < b then 1 else 0
  | .eq, a, b => if a = b then 1 else 0

/-- The instructions. Every operand is a register name, a constant or a jump target written in
the program text. -/
inductive Instr
  /-- `r d := k`. -/
  | const (d k : ℕ)
  /-- `r d := o (r a) (r b)`. -/
  | alu (o : AluOp) (d a b : ℕ)
  /-- `r d := M[r a]`. -/
  | load (d a : ℕ)
  /-- `M[r a] := r s`. -/
  | store (a s : ℕ)
  /-- Jump to the position `t`. -/
  | jmp (t : ℕ)
  /-- Jump to the position `t` if `r a = 0`. -/
  | jz (a t : ℕ)
  /-- `r d :=` the next input word. -/
  | read (d : ℕ)
  /-- Append `r s` to the output. -/
  | write (s : ℕ)
  /-- `r d :=` the tape bit under the head (`1` or `0`). -/
  | tread (d : ℕ)
  /-- Write the bit `r s ≠ 0` under the head. -/
  | twrite (s : ℕ)
  /-- Move the head one cell to the right (`true`) or to the left (`false`). -/
  | tmove (right : Bool)

/-- A program is a finite list of instructions. -/
abbrev Program := List Instr

/-- A state of the machine. -/
structure State where
  /-- The program counter. -/
  pc : ℕ
  /-- The registers. -/
  reg : ℕ → ℕ
  /-- The memory. -/
  mem : ℕ → ℕ
  /-- The unread part of the input stream. -/
  inp : List ℕ
  /-- The output written so far. -/
  out : List ℕ
  /-- The work tape. -/
  tape : ℤ → Bool
  /-- The position of the tape head. -/
  head : ℤ

/-- The state after an instruction that does not fault. -/
def Instr.next : Instr → State → State
  | .const d k, s => { s with pc := s.pc + 1, reg := Function.update s.reg d k }
  | .alu o d a b, s =>
      { s with pc := s.pc + 1, reg := Function.update s.reg d (o.eval (s.reg a) (s.reg b)) }
  | .load d a, s => { s with pc := s.pc + 1, reg := Function.update s.reg d (s.mem (s.reg a)) }
  | .store a v, s => { s with pc := s.pc + 1, mem := Function.update s.mem (s.reg a) (s.reg v) }
  | .jmp t, s => { s with pc := t }
  | .jz a t, s => { s with pc := if s.reg a = 0 then t else s.pc + 1 }
  | .read d, s =>
      { s with pc := s.pc + 1, reg := Function.update s.reg d (s.inp.headD 0),
               inp := s.inp.tail }
  | .write v, s => { s with pc := s.pc + 1, out := s.out ++ [s.reg v] }
  | .tread d, s =>
      { s with pc := s.pc + 1, reg := Function.update s.reg d (if s.tape s.head then 1 else 0) }
  | .twrite v, s => { s with pc := s.pc + 1, tape := Function.update s.tape s.head (s.reg v ≠ 0) }
  | .tmove r, s => { s with pc := s.pc + 1, head := if r then s.head + 1 else s.head - 1 }

/-- The instruction does not fault on words of `w` bits: the value it puts into a register is
below `2 ^ w`, and a `read` finds an unread input word. -/
def Instr.fits (w : ℕ) : Instr → State → Bool
  | .const _ k, _ => decide (k < 2 ^ w)
  | .alu o _ a b, s => decide (o.eval (s.reg a) (s.reg b) < 2 ^ w)
  | .read _, s =>
      match s.inp with
      | [] => false
      | v :: _ => decide (v < 2 ^ w)
  | .tread _, s => decide ((if s.tape s.head then 1 else 0) < 2 ^ w)
  | _, _ => true

/-- One step on words of `w` bits; `none` when the program counter is outside the program
(the machine has halted) or when the instruction faults. -/
def step (w : ℕ) (P : Program) (s : State) : Option State :=
  match P[s.pc]? with
  | none => none
  | some i => if i.fits w s then some (i.next s) else none

/-- The machine has halted: the program counter has left the program. -/
def Halted (P : Program) (s : State) : Prop := P.length ≤ s.pc

/-- `Reaches w P s t s'`: started in `s`, the machine is in `s'` after exactly `t` steps. -/
inductive Reaches (w : ℕ) (P : Program) : State → ℕ → State → Prop
  | refl (s : State) : Reaches w P s 0 s
  | step {s s₁ s₂ : State} {t : ℕ} :
      step w P s = some s₁ → Reaches w P s₁ t s₂ → Reaches w P s (t + 1) s₂

/-- Started in `s`, the machine halts after exactly `t` steps in the state `s'`. -/
def HaltsIn (w : ℕ) (P : Program) (s : State) (t : ℕ) (s' : State) : Prop :=
  Reaches w P s t s' ∧ Halted P s'

/-- The running time from `s`: the number of steps until the machine halts, and `⊤` if it
faults or never halts. -/
noncomputable def runTime (w : ℕ) (P : Program) (s : State) : ℕ∞ :=
  ⨅ (t : ℕ) (s' : State) (_ : HaltsIn w P s t s'), (t : ℕ∞)

/-- An initial content of the `2 ^ w` reachable memory cells: one word for each address. -/
abbrev Garbage (w : ℕ) := Fin (2 ^ w) → Fin (2 ^ w)

/-- The initial state on the input stream `inp` with the memory content `g`: program counter
`0`, registers `0`, empty output, blank tape with the head at `0`. -/
def init (w : ℕ) (inp : List ℕ) (g : Garbage w) : State where
  pc := 0
  reg := fun _ => 0
  mem := fun a => if h : a < 2 ^ w then (g ⟨a, h⟩ : ℕ) else 0
  inp := inp
  out := []
  tape := fun _ => false
  head := 0

/-- The word length `κ * ⌈log₂ (n + 2)⌉` for graphs of order `n`. -/
def wordSize (κ n : ℕ) : ℕ := κ * Scales.b n

/-! ### Runs -/

variable {w : ℕ} {P : Program}

namespace Reaches

theorem trans {s₁ s₂ s₃ : State} {a b : ℕ} (h₁ : Reaches w P s₁ a s₂)
    (h₂ : Reaches w P s₂ b s₃) : Reaches w P s₁ (a + b) s₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih =>
    have := Reaches.step hs (ih h₂)
    rwa [Nat.add_right_comm]

theorem cast {s s' : State} {t t' : ℕ} (h : Reaches w P s t s') (e : t = t') :
    Reaches w P s t' s' := e ▸ h

/-- One instruction that does not fault, followed by a run. -/
theorem instr {s s' : State} {i : Instr} {t : ℕ} (hP : P[s.pc]? = some i)
    (hf : i.fits w s = true) (h : Reaches w P (i.next s) t s') : Reaches w P s (t + 1) s' :=
  .step (by simp [Machine.step, hP, hf]) h

end Reaches

theorem step_of_halted {s : State} (h : Halted P s) : step w P s = none := by
  simp [step, List.getElem?_eq_none h]

/-- The machine is deterministic: a halting run is unique. -/
theorem HaltsIn.unique {s s₁ s₂ : State} {t₁ t₂ : ℕ} (h₁ : HaltsIn w P s t₁ s₁)
    (h₂ : HaltsIn w P s t₂ s₂) : t₁ = t₂ ∧ s₁ = s₂ := by
  obtain ⟨r₁, e₁⟩ := h₁
  obtain ⟨r₂, e₂⟩ := h₂
  induction r₁ generalizing t₂ with
  | refl =>
    cases r₂ with
    | refl => exact ⟨rfl, rfl⟩
    | step hs _ => rw [step_of_halted e₁] at hs; cases hs
  | step hs _ ih =>
    cases r₂ with
    | refl => rw [step_of_halted e₂] at hs; cases hs
    | step hs' r' =>
      rw [hs] at hs'
      cases hs'
      obtain ⟨h, h'⟩ := ih e₁ r'
      exact ⟨by rw [h], h'⟩

theorem runTime_le {s s' : State} {t : ℕ} (h : HaltsIn w P s t s') :
    runTime w P s ≤ (t : ℕ∞) :=
  iInf₂_le_of_le t s' (iInf_le_of_le h le_rfl)

/-- The running time of a halting run is its number of steps. -/
theorem runTime_eq {s s' : State} {t : ℕ} (h : HaltsIn w P s t s') :
    runTime w P s = (t : ℕ∞) := by
  refine le_antisymm (runTime_le h) (le_iInf₂ fun t' s'' => le_iInf fun h' => ?_)
  rw [(h.unique h').1]

/-- A run that never halts has running time `⊤`. -/
theorem runTime_eq_top {s : State} (h : ∀ t s', ¬ HaltsIn w P s t s') : runTime w P s = ⊤ :=
  iInf₂_eq_top.2 fun t s' => iInf_eq_top.2 fun h' => (h t s' h').elim

/-! ### Word sizes -/

/-- With `κ` bits per unit of `⌈log₂ (n + 2)⌉`, words hold `(n + 2) ^ κ`. -/
theorem pow_le_two_pow_wordSize (κ n : ℕ) : (n + 2) ^ κ ≤ 2 ^ wordSize κ n := by
  calc (n + 2) ^ κ ≤ (2 ^ Scales.b n) ^ κ := Nat.pow_le_pow_left (Scales.add_two_le_two_pow_b n) κ
    _ = 2 ^ wordSize κ n := by rw [← pow_mul, wordSize, mul_comm]

/-- For `κ ≥ 1` every vertex `v ≤ n + 1` is a word. -/
theorem lt_two_pow_wordSize {κ n v : ℕ} (hκ : 1 ≤ κ) (hv : v ≤ n + 1) :
    v < 2 ^ wordSize κ n :=
  calc v < (n + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (n + 2) ^ κ := Nat.pow_le_pow_right (by omega) hκ
    _ ≤ 2 ^ wordSize κ n := pow_le_two_pow_wordSize κ n

/-- For `κ ≥ 2` every number `v < (n + 2) ^ 2` is a word. -/
theorem lt_two_pow_wordSize_of_lt_sq {κ n v : ℕ} (hκ : 2 ≤ κ) (hv : v < (n + 2) ^ 2) :
    v < 2 ^ wordSize κ n :=
  lt_of_lt_of_le hv ((Nat.pow_le_pow_right (by omega) hκ).trans (pow_le_two_pow_wordSize κ n))

instance (w : ℕ) : Nonempty (Garbage w) := ⟨fun _ => ⟨0, Nat.two_pow_pos w⟩⟩

end GraphLinear.Machine
