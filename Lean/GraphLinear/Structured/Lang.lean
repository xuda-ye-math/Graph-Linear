import GraphLinear.External.Hypotheses
import GraphLinear.Machine.Link

/-!
# Structured programs

The algorithms of the project are written and verified in a small structured language and then
compiled to the word RAM (`GraphLinear.Structured.Bridge`). Its state has word variables, word
arrays that are separate objects, the two streams and the tape. Its statements are the
instructions of the machine on variables, array access with bound checks, appending to the most
recent array (`push`), `if`, `while`, scoped arrays initialized with zeros (`scope`), and calls
of the two hypothesized external programs (`tapeCall`, `rotCall`).

`Exec w s σ c σ'` is a big-step semantics on words of `w` bits with an exact operation count
`c`: every atomic statement and every test costs `1`, a scoped array of length `e` costs `e + 1`
for its allocation and initialization, a call of a tape program costs its number of machine
steps plus the number of its registers, and a call of Shiloach's routine costs its stated bound.
Like the machine, a statement gets stuck (has no execution) when it would put a value of more
than `w` bits into a variable, read past the input or access an array out of bounds. The
semantics is deterministic (`Exec.det`).

This file also proves the basic reasoning rules: determinism, the frame rule for variables
(`Exec.var_frame`) and the amortized loop rule (`Exec.loop_potential`).
-/

namespace GraphLinear.Structured

open Machine External

/-- Structured programs. Variables and arrays are named by natural numbers. -/
inductive Stmt
  /-- Do nothing. -/
  | skip
  /-- `x := k`. -/
  | const (x k : ℕ)
  /-- `x := o a b`. -/
  | alu (o : AluOp) (x a b : ℕ)
  /-- `x := A[i]`. -/
  | load (x A i : ℕ)
  /-- `A[i] := y`. -/
  | store (A i y : ℕ)
  /-- Append `y` to the array `A`, which must be the most recently allocated live array. -/
  | push (A y : ℕ)
  /-- `x :=` the next input word. -/
  | read (x : ℕ)
  /-- Output `y`. -/
  | write (y : ℕ)
  /-- `x :=` the tape bit under the head. -/
  | tread (x : ℕ)
  /-- Write the bit `y ≠ 0` under the head. -/
  | twrite (y : ℕ)
  /-- Move the tape head. -/
  | tmove (right : Bool)
  /-- Sequential composition. -/
  | seq (s t : Stmt)
  /-- `if c ≠ 0 then s else t`. -/
  | ite (c : ℕ) (s t : Stmt)
  /-- `while c ≠ 0 do s`. -/
  | loop (c : ℕ) (s : Stmt)
  /-- Allocate the array `A` holding `e` zeros, run `s`, and free `A`. -/
  | scope (A e : ℕ) (s : Stmt)
  /-- Run the tape program `W` on the tape. -/
  | tapeCall (W : Program)
  /-- `x :=` the least start of a least rotation of the most recent array `A`, computed by the
  RAM routine `S` with the constant `cS` of `ShiloachSpec`. -/
  | rotCall (cS : ℕ) (S : Program) (x A : ℕ)

/-- The total length of the arrays in the list `L`. -/
def usedOf (arr : ℕ → List ℕ) (L : List ℕ) : ℕ := (L.map fun A => (arr A).length).sum

/-- A state of a structured program. -/
structure HState where
  /-- The word variables. -/
  var : ℕ → ℕ
  /-- The arrays; a dead array is empty. -/
  arr : ℕ → List ℕ
  /-- The live arrays, the most recently allocated first. -/
  live : List ℕ
  /-- The unread input. -/
  inp : List ℕ
  /-- The output written so far. -/
  out : List ℕ
  /-- The tape. -/
  tape : ℤ → Bool
  /-- The tape head. -/
  head : ℤ

namespace HState

/-- Assign the variable `x`. -/
def setVar (σ : HState) (x v : ℕ) : HState := { σ with var := Function.update σ.var x v }

@[simp] theorem setVar_var (σ : HState) (x v : ℕ) :
    (σ.setVar x v).var = Function.update σ.var x v := rfl
@[simp] theorem setVar_arr (σ : HState) (x v : ℕ) : (σ.setVar x v).arr = σ.arr := rfl
@[simp] theorem setVar_live (σ : HState) (x v : ℕ) : (σ.setVar x v).live = σ.live := rfl
@[simp] theorem setVar_inp (σ : HState) (x v : ℕ) : (σ.setVar x v).inp = σ.inp := rfl
@[simp] theorem setVar_out (σ : HState) (x v : ℕ) : (σ.setVar x v).out = σ.out := rfl
@[simp] theorem setVar_tape (σ : HState) (x v : ℕ) : (σ.setVar x v).tape = σ.tape := rfl
@[simp] theorem setVar_head (σ : HState) (x v : ℕ) : (σ.setVar x v).head = σ.head := rfl

/-- The number of memory cells occupied by the live arrays. -/
def used (σ : HState) : ℕ := usedOf σ.arr σ.live

/-- Allocate the array `A` holding `e` zeros. -/
def alloc (σ : HState) (A e : ℕ) : HState :=
  { σ with arr := Function.update σ.arr A (List.replicate e 0), live := A :: σ.live }

/-- Free the most recent array `A`. -/
def free (σ : HState) (A : ℕ) : HState :=
  { σ with arr := Function.update σ.arr A [], live := σ.live.tail }

/-- Well-formed states: the live arrays are distinct and the dead arrays are empty. -/
def WF (σ : HState) : Prop := σ.live.Nodup ∧ ∀ A, A ∉ σ.live → σ.arr A = []

/-- The start state on the input `inp`. -/
def start (inp : List ℕ) : HState where
  var := fun _ => 0
  arr := fun _ => []
  live := []
  inp := inp
  out := []
  tape := fun _ => false
  head := 0

end HState

/-- `Exec w s σ c σ'`: on words of `w` bits, `s` runs from `σ` to `σ'` with exactly `c`
operations. -/
inductive Exec (w : ℕ) : Stmt → HState → ℕ → HState → Prop
  | skip (σ : HState) : Exec w .skip σ 0 σ
  | const (x k : ℕ) (σ : HState) (h : k < 2 ^ w) : Exec w (.const x k) σ 1 (σ.setVar x k)
  | alu (o : AluOp) (x a b : ℕ) (σ : HState) (h : o.eval (σ.var a) (σ.var b) < 2 ^ w) :
      Exec w (.alu o x a b) σ 1 (σ.setVar x (o.eval (σ.var a) (σ.var b)))
  | load (x A i : ℕ) (σ : HState) (h : σ.var i < (σ.arr A).length) :
      Exec w (.load x A i) σ 1 (σ.setVar x ((σ.arr A)[σ.var i]))
  | store (A i y : ℕ) (σ : HState) (h : σ.var i < (σ.arr A).length) :
      Exec w (.store A i y) σ 1
        { σ with arr := Function.update σ.arr A ((σ.arr A).set (σ.var i) (σ.var y)) }
  | push (A y : ℕ) (σ : HState) (hA : σ.live.head? = some A) (h : σ.used + 1 < 2 ^ w) :
      Exec w (.push A y) σ 1 { σ with arr := Function.update σ.arr A (σ.arr A ++ [σ.var y]) }
  | read (x : ℕ) (σ : HState) {v : ℕ} {rest : List ℕ} (hi : σ.inp = v :: rest)
      (h : v < 2 ^ w) : Exec w (.read x) σ 1 { σ.setVar x v with inp := rest }
  | write (y : ℕ) (σ : HState) : Exec w (.write y) σ 1 { σ with out := σ.out ++ [σ.var y] }
  | tread (x : ℕ) (σ : HState) (h : (if σ.tape σ.head then 1 else 0) < 2 ^ w) :
      Exec w (.tread x) σ 1 (σ.setVar x (if σ.tape σ.head then 1 else 0))
  | twrite (y : ℕ) (σ : HState) :
      Exec w (.twrite y) σ 1 { σ with tape := Function.update σ.tape σ.head (σ.var y ≠ 0) }
  | tmove (r : Bool) (σ : HState) :
      Exec w (.tmove r) σ 1 { σ with head := if r then σ.head + 1 else σ.head - 1 }
  | seq {s t : Stmt} {σ₁ σ₂ σ₃ : HState} {c₁ c₂ : ℕ} :
      Exec w s σ₁ c₁ σ₂ → Exec w t σ₂ c₂ σ₃ → Exec w (.seq s t) σ₁ (c₁ + c₂) σ₃
  | iteT {c : ℕ} {s t : Stmt} {σ σ' : HState} {k : ℕ} :
      σ.var c ≠ 0 → Exec w s σ k σ' → Exec w (.ite c s t) σ (k + 1) σ'
  | iteF {c : ℕ} {s t : Stmt} {σ σ' : HState} {k : ℕ} :
      σ.var c = 0 → Exec w t σ k σ' → Exec w (.ite c s t) σ (k + 1) σ'
  | loopT {c : ℕ} {s : Stmt} {σ σ₁ σ₂ : HState} {k₁ k₂ : ℕ} :
      σ.var c ≠ 0 → Exec w s σ k₁ σ₁ → Exec w (.loop c s) σ₁ k₂ σ₂ →
      Exec w (.loop c s) σ (k₁ + k₂ + 1) σ₂
  | loopF {c : ℕ} {s : Stmt} {σ : HState} : σ.var c = 0 → Exec w (.loop c s) σ 1 σ
  | scope {A e : ℕ} {s : Stmt} {σ σ' : HState} {k : ℕ} :
      A ∉ σ.live → σ.used + σ.var e < 2 ^ w → Exec w s (σ.alloc A (σ.var e)) k σ' →
      Exec w (.scope A e s) σ (k + σ.var e + 1) (σ'.free A)
  | tapeCall {W : Program} {σ : HState} {t : ℕ} {m : State} (hW : TapeProgram W)
      (h : HaltsIn w W (tapeStart σ.tape σ.head) t m) :
      Exec w (.tapeCall W) σ (t + Program.regBound W) { σ with tape := m.tape, head := m.head }
  | rotCall {cS : ℕ} {S : Program} {x A v : ℕ} {σ : HState} (hS : ShiloachSpec cS S)
      (hA : σ.live.head? = some A) (hne : σ.arr A ≠ [])
      (hcap : σ.used + cS * ((σ.arr A).length + 1) ≤ 2 ^ w)
      (hv : IsLeastRotation (σ.arr A) v) :
      Exec w (.rotCall cS S x A) σ (cS * ((σ.arr A).length + 1) + Program.regBound S + 3)
        (σ.setVar x v)

/-- The cost of a structured program from `σ`: its operation count, and `⊤` if it gets stuck
or does not terminate. -/
noncomputable def cost (w : ℕ) (s : Stmt) (σ : HState) : ℕ∞ :=
  ⨅ (c : ℕ) (σ' : HState) (_ : Exec w s σ c σ'), (c : ℕ∞)

/-! ## Reasoning rules -/

variable {w : ℕ}

theorem Exec.cast {s : Stmt} {σ σ' : HState} {c c' : ℕ} (h : Exec w s σ c σ') (e : c = c') :
    Exec w s σ c' σ' := e ▸ h

/-- Name the final state of a run, keeping its value as an equation. -/
theorem Exec.named {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ') :
    ∃ τ, τ = σ' ∧ Exec w s σ c τ := ⟨σ', rfl, h⟩

/-- Runs keep the list of live arrays. -/
theorem Exec.live_eq {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ') :
    σ'.live = σ.live := by
  induction h with
  | seq _ _ ih₁ ih₂ => rw [ih₂, ih₁]
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | loopT _ _ _ ih₁ ih₂ => rw [ih₂, ih₁]
  | scope _ _ _ ih => simp [HState.free, ih, HState.alloc]
  | _ => rfl

/-- Structured programs are deterministic: the cost and the final state are unique. -/
theorem Exec.det {s : Stmt} {σ σ₁ σ₂ : HState} {c₁ c₂ : ℕ}
    (h₁ : Exec w s σ c₁ σ₁) (h₂ : Exec w s σ c₂ σ₂) : c₁ = c₂ ∧ σ₁ = σ₂ := by
  induction h₁ generalizing c₂ σ₂ with
  | read x σ hi _ =>
    cases h₂ with
    | read _ _ hi' _ => rw [hi] at hi'; cases hi'; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h h' =>
      obtain ⟨rfl, rfl⟩ := ih₁ h
      obtain ⟨rfl, rfl⟩ := ih₂ h'
      exact ⟨rfl, rfl⟩
  | iteT hc _ ih =>
    cases h₂ with
    | iteT _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
    | iteF hc' _ => exact absurd hc' hc
  | iteF hc _ ih =>
    cases h₂ with
    | iteT hc' _ => exact absurd hc hc'
    | iteF _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | loopT hc _ _ ih₁ ih₂ =>
    cases h₂ with
    | loopT _ h h' =>
      obtain ⟨rfl, rfl⟩ := ih₁ h
      obtain ⟨rfl, rfl⟩ := ih₂ h'
      exact ⟨rfl, rfl⟩
    | loopF hc' => exact absurd hc' hc
  | loopF hc =>
    cases h₂ with
    | loopT hc' _ _ => exact absurd hc hc'
    | loopF _ => exact ⟨rfl, rfl⟩
  | scope _ _ _ ih =>
    cases h₂ with
    | scope _ _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | tapeCall _ h =>
    cases h₂ with
    | tapeCall _ h' => obtain ⟨rfl, rfl⟩ := h.unique h'; exact ⟨rfl, rfl⟩
  | rotCall _ _ _ _ hv =>
    cases h₂ with
    | rotCall _ _ _ _ hv' => rw [hv.unique hv']; exact ⟨rfl, rfl⟩
  | _ => cases h₂; exact ⟨rfl, rfl⟩

/-- The cost of a run is its operation count. -/
theorem cost_eq {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ') :
    cost w s σ = c := by
  refine le_antisymm (iInf₂_le_of_le c σ' (iInf_le_of_le h le_rfl))
    (le_iInf₂ fun c' σ'' => le_iInf fun h' => ?_)
  rw [(h.det h').1]

/-- The variables a statement may assign (a syntactic over-approximation). -/
def Stmt.Assigns : Stmt → ℕ → Prop
  | .const x _, y => y = x
  | .alu _ x _ _, y => y = x
  | .load x _ _, y => y = x
  | .read x, y => y = x
  | .tread x, y => y = x
  | .rotCall _ _ x _, y => y = x
  | .seq s t, y => s.Assigns y ∨ t.Assigns y
  | .ite _ s t, y => s.Assigns y ∨ t.Assigns y
  | .loop _ s, y => s.Assigns y
  | .scope _ _ s, y => s.Assigns y
  | _, _ => False

/-- **Frame rule for variables.** A run leaves every variable that the program text does not
assign unchanged. Subroutines are composed by choosing disjoint names. -/
theorem Exec.var_frame {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ')
    {y : ℕ} (hy : ¬ s.Assigns y) : σ'.var y = σ.var y := by
  induction h with
  | const x k σ => simp only [Stmt.Assigns] at hy; simp [hy]
  | alu o x a b σ => simp only [Stmt.Assigns] at hy; simp [hy]
  | load x A i σ _ => simp only [Stmt.Assigns] at hy; simp [hy]
  | read x σ => simp only [Stmt.Assigns] at hy; simp [hy]
  | tread x σ => simp only [Stmt.Assigns] at hy; simp [hy]
  | rotCall => simp only [Stmt.Assigns] at hy; simp [hy]
  | seq _ _ ih₁ ih₂ =>
    simp only [Stmt.Assigns, not_or] at hy
    rw [ih₂ hy.2, ih₁ hy.1]
  | iteT _ _ ih => simp only [Stmt.Assigns, not_or] at hy; exact ih hy.1
  | iteF _ _ ih => simp only [Stmt.Assigns, not_or] at hy; exact ih hy.2
  | loopT _ _ _ ih₁ ih₂ => rw [ih₂ hy, ih₁ hy]
  | scope _ _ _ ih => exact ih hy
  | _ => rfl

/-- **Amortized loop rule.** If every iteration from a state satisfying `I` with a nonzero flag
preserves `I` and pays its cost plus the test out of the potential `Φ`, the loop terminates and
costs at most `Φ σ + 1`. This covers counting loops (`Φ` = remaining iterations times the round
cost) and amortized scans such as breadth-first search. -/
theorem Exec.loop_potential {c : ℕ} {body : Stmt} (I : HState → Prop) (Φ : HState → ℕ)
    (hstep : ∀ σ, I σ → σ.var c ≠ 0 →
      ∃ k σ', Exec w body σ k σ' ∧ I σ' ∧ k + 1 + Φ σ' ≤ Φ σ) :
    ∀ σ, I σ → ∃ k σ', Exec w (.loop c body) σ k σ' ∧ I σ' ∧ σ'.var c = 0 ∧ k ≤ Φ σ + 1 := by
  suffices H : ∀ N σ, Φ σ ≤ N → I σ →
      ∃ k σ', Exec w (.loop c body) σ k σ' ∧ I σ' ∧ σ'.var c = 0 ∧ k ≤ Φ σ + 1 from
    fun σ hI => H _ σ le_rfl hI
  intro N
  induction N with
  | zero =>
    intro σ hΦ hI
    by_cases hc : σ.var c = 0
    · exact ⟨1, σ, .loopF hc, hI, hc, by omega⟩
    · obtain ⟨k, σ₁, -, -, hk⟩ := hstep σ hI hc
      omega
  | succ N ih =>
    intro σ hΦ hI
    by_cases hc : σ.var c = 0
    · exact ⟨1, σ, .loopF hc, hI, hc, by omega⟩
    · obtain ⟨k, σ₁, hb, hI₁, hk⟩ := hstep σ hI hc
      obtain ⟨k₂, σ₂, hl, hI₂, hc₂, hk₂⟩ := ih σ₁ (by omega) hI₁
      exact ⟨k + k₂ + 1, σ₂, .loopT hc hb hl, hI₂, hc₂, by omega⟩

end GraphLinear.Structured
