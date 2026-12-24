import GraphLinear.Structured.Lang

/-!
# Weakest preconditions with costs

`WP w s Q σ` says that `s`, started in `σ` on words of `w` bits, terminates with some cost `c`
in some state `σ'` with `Q c σ'`. Since the semantics is deterministic (`Exec.det`) this is the
total-correctness weakest precondition, and the cost is part of the postcondition, so exact
operation counts and cost bounds are proved together with the functional behaviour.

Every statement form has a rule stated as an equivalence (`wp_const`, `wp_seq`, `wp_scope`,
`wp_tapeCall`, ...). The rules of the atomic statements and of `seq`, `ite` and `scope` are
collected by the tactic `wp_simp`, which executes straight-line code symbolically: it turns
`WP w s Q σ` into the side conditions of the statements of `s` (word bounds, index bounds,
available input) and `Q` at the final state, written with the state updates `HState.setVar`,
`HState.setArr`, `HState.setInp`, `HState.setOut`, whose projections it simplifies. Loops are
handled by the rules of `GraphLinear.Structured.Loops`.
-/

namespace GraphLinear.Structured

open Machine External

/-! ### Named state updates -/

namespace HState

/-- Replace the array `A` by `L`. -/
def setArr (σ : HState) (A : ℕ) (L : List ℕ) : HState := { σ with arr := Function.update σ.arr A L }

/-- Replace the unread input by `l`. -/
def setInp (σ : HState) (l : List ℕ) : HState := { σ with inp := l }

/-- Replace the output by `l`. -/
def setOut (σ : HState) (l : List ℕ) : HState := { σ with out := l }

/-- Replace the tape and the head position. -/
def setTape (σ : HState) (t : ℤ → Bool) (h : ℤ) : HState := { σ with tape := t, head := h }

variable (σ : HState)

@[simp] theorem setVar_apply (x v y : ℕ) :
    (σ.setVar x v).var y = if y = x then v else σ.var y := Function.update_apply ..

@[simp] theorem setArr_var (A : ℕ) (L : List ℕ) : (σ.setArr A L).var = σ.var := rfl
@[simp] theorem setArr_arr (A B : ℕ) (L : List ℕ) :
    (σ.setArr A L).arr B = if B = A then L else σ.arr B := Function.update_apply ..
@[simp] theorem setArr_live (A : ℕ) (L : List ℕ) : (σ.setArr A L).live = σ.live := rfl
@[simp] theorem setArr_inp (A : ℕ) (L : List ℕ) : (σ.setArr A L).inp = σ.inp := rfl
@[simp] theorem setArr_out (A : ℕ) (L : List ℕ) : (σ.setArr A L).out = σ.out := rfl
@[simp] theorem setArr_tape (A : ℕ) (L : List ℕ) : (σ.setArr A L).tape = σ.tape := rfl
@[simp] theorem setArr_head (A : ℕ) (L : List ℕ) : (σ.setArr A L).head = σ.head := rfl

@[simp] theorem setInp_var (l : List ℕ) : (σ.setInp l).var = σ.var := rfl
@[simp] theorem setInp_arr (l : List ℕ) : (σ.setInp l).arr = σ.arr := rfl
@[simp] theorem setInp_live (l : List ℕ) : (σ.setInp l).live = σ.live := rfl
@[simp] theorem setInp_inp (l : List ℕ) : (σ.setInp l).inp = l := rfl
@[simp] theorem setInp_out (l : List ℕ) : (σ.setInp l).out = σ.out := rfl
@[simp] theorem setInp_tape (l : List ℕ) : (σ.setInp l).tape = σ.tape := rfl
@[simp] theorem setInp_head (l : List ℕ) : (σ.setInp l).head = σ.head := rfl

@[simp] theorem setOut_var (l : List ℕ) : (σ.setOut l).var = σ.var := rfl
@[simp] theorem setOut_arr (l : List ℕ) : (σ.setOut l).arr = σ.arr := rfl
@[simp] theorem setOut_live (l : List ℕ) : (σ.setOut l).live = σ.live := rfl
@[simp] theorem setOut_inp (l : List ℕ) : (σ.setOut l).inp = σ.inp := rfl
@[simp] theorem setOut_out (l : List ℕ) : (σ.setOut l).out = l := rfl
@[simp] theorem setOut_tape (l : List ℕ) : (σ.setOut l).tape = σ.tape := rfl
@[simp] theorem setOut_head (l : List ℕ) : (σ.setOut l).head = σ.head := rfl

@[simp] theorem setTape_var (t : ℤ → Bool) (h : ℤ) : (σ.setTape t h).var = σ.var := rfl
@[simp] theorem setTape_arr (t : ℤ → Bool) (h : ℤ) : (σ.setTape t h).arr = σ.arr := rfl
@[simp] theorem setTape_live (t : ℤ → Bool) (h : ℤ) : (σ.setTape t h).live = σ.live := rfl
@[simp] theorem setTape_inp (t : ℤ → Bool) (h : ℤ) : (σ.setTape t h).inp = σ.inp := rfl
@[simp] theorem setTape_out (t : ℤ → Bool) (h : ℤ) : (σ.setTape t h).out = σ.out := rfl
@[simp] theorem setTape_tape (t : ℤ → Bool) (h : ℤ) : (σ.setTape t h).tape = t := rfl
@[simp] theorem setTape_head (t : ℤ → Bool) (h : ℤ) : (σ.setTape t h).head = h := rfl

@[simp] theorem alloc_var (A e : ℕ) : (σ.alloc A e).var = σ.var := rfl
@[simp] theorem alloc_arr (A e B : ℕ) :
    (σ.alloc A e).arr B = if B = A then List.replicate e 0 else σ.arr B :=
  Function.update_apply ..
@[simp] theorem alloc_live (A e : ℕ) : (σ.alloc A e).live = A :: σ.live := rfl
@[simp] theorem alloc_inp (A e : ℕ) : (σ.alloc A e).inp = σ.inp := rfl
@[simp] theorem alloc_out (A e : ℕ) : (σ.alloc A e).out = σ.out := rfl
@[simp] theorem alloc_tape (A e : ℕ) : (σ.alloc A e).tape = σ.tape := rfl
@[simp] theorem alloc_head (A e : ℕ) : (σ.alloc A e).head = σ.head := rfl

@[simp] theorem free_var (A : ℕ) : (σ.free A).var = σ.var := rfl
@[simp] theorem free_arr (A B : ℕ) : (σ.free A).arr B = if B = A then [] else σ.arr B :=
  Function.update_apply ..
@[simp] theorem free_live (A : ℕ) : (σ.free A).live = σ.live.tail := rfl
@[simp] theorem free_inp (A : ℕ) : (σ.free A).inp = σ.inp := rfl
@[simp] theorem free_out (A : ℕ) : (σ.free A).out = σ.out := rfl
@[simp] theorem free_tape (A : ℕ) : (σ.free A).tape = σ.tape := rfl
@[simp] theorem free_head (A : ℕ) : (σ.free A).head = σ.head := rfl

@[simp] theorem used_setVar (x v : ℕ) : (σ.setVar x v).used = σ.used := rfl
@[simp] theorem used_setInp (l : List ℕ) : (σ.setInp l).used = σ.used := rfl
@[simp] theorem used_setOut (l : List ℕ) : (σ.setOut l).used = σ.used := rfl
@[simp] theorem used_setTape (t : ℤ → Bool) (h : ℤ) : (σ.setTape t h).used = σ.used := rfl

variable (inp : List ℕ)

@[simp] theorem start_var (x : ℕ) : (start inp).var x = 0 := rfl
@[simp] theorem start_arr (A : ℕ) : (start inp).arr A = [] := rfl
@[simp] theorem start_live : (start inp).live = [] := rfl
@[simp] theorem start_inp : (start inp).inp = inp := rfl
@[simp] theorem start_out : (start inp).out = [] := rfl
@[simp] theorem start_used : (start inp).used = 0 := rfl

end HState

/-! ### Weakest preconditions -/

/-- `WP w s Q σ`: on words of `w` bits, `s` runs from `σ` with some cost `c` to some state `σ'`
such that `Q c σ'`. -/
def WP (w : ℕ) (s : Stmt) (Q : ℕ → HState → Prop) (σ : HState) : Prop :=
  ∃ c σ', Exec w s σ c σ' ∧ Q c σ'

variable {w : ℕ} {s t : Stmt} {Q Q' : ℕ → HState → Prop} {σ : HState}

theorem WP.of_exec {c : ℕ} {σ' : HState} (h : Exec w s σ c σ') (hQ : Q c σ') : WP w s Q σ :=
  ⟨c, σ', h, hQ⟩

/-- **Consequence rule.** -/
theorem WP.mono (h : WP w s Q σ) (hQ : ∀ c σ', Q c σ' → Q' c σ') : WP w s Q' σ := by
  obtain ⟨c, σ', he, hq⟩ := h
  exact ⟨c, σ', he, hQ c σ' hq⟩

/-- Two postconditions established for the same statement and state hold together, since runs
are unique. -/
theorem WP.and (h₁ : WP w s Q σ) (h₂ : WP w s Q' σ) :
    WP w s (fun c σ' => Q c σ' ∧ Q' c σ') σ := by
  obtain ⟨c, σ', he, hq⟩ := h₁
  obtain ⟨c', σ'', he', hq'⟩ := h₂
  obtain ⟨rfl, rfl⟩ := he.det he'
  exact ⟨c, σ', he, hq, hq'⟩

/-- A postcondition holds of the unique run. -/
theorem WP.post {c : ℕ} {σ' : HState} (h : WP w s Q σ) (he : Exec w s σ c σ') : Q c σ' := by
  obtain ⟨c', σ'', he', hq⟩ := h
  obtain ⟨rfl, rfl⟩ := he.det he'
  exact hq

/-- The cost of a statement with a weakest precondition is the cost of its run. -/
theorem WP.cost_le {B : ℕ} (h : WP w s (fun c _ => c ≤ B) σ) : cost w s σ ≤ B := by
  obtain ⟨c, σ', he, hc⟩ := h
  rw [cost_eq he]
  exact_mod_cast hc

/-- **Frame rule.** The run leaves the variables that `s` does not assign and the list of live
arrays unchanged. -/
theorem WP.frame (h : WP w s Q σ) :
    WP w s (fun c σ' => Q c σ' ∧ (∀ y, ¬ s.Assigns y → σ'.var y = σ.var y) ∧
      σ'.live = σ.live) σ := by
  obtain ⟨c, σ', he, hq⟩ := h
  exact ⟨c, σ', he, hq, fun _ hy => he.var_frame hy, he.live_eq⟩

/-! ### The rules -/

theorem wp_skip : WP w .skip Q σ ↔ Q 0 σ :=
  ⟨fun ⟨_, _, h, hq⟩ => by cases h; exact hq, fun h => ⟨_, _, .skip σ, h⟩⟩

theorem wp_const {x k : ℕ} : WP w (.const x k) Q σ ↔ k < 2 ^ w ∧ Q 1 (σ.setVar x k) :=
  ⟨fun ⟨_, _, h, hq⟩ => by cases h; exact ⟨‹_›, hq⟩, fun h => ⟨_, _, .const x k σ h.1, h.2⟩⟩

theorem wp_alu {o : AluOp} {x a b : ℕ} :
    WP w (.alu o x a b) Q σ ↔
      o.eval (σ.var a) (σ.var b) < 2 ^ w ∧ Q 1 (σ.setVar x (o.eval (σ.var a) (σ.var b))) :=
  ⟨fun ⟨_, _, h, hq⟩ => by cases h; exact ⟨‹_›, hq⟩, fun h => ⟨_, _, .alu o x a b σ h.1, h.2⟩⟩

theorem wp_load {x A i : ℕ} :
    WP w (.load x A i) Q σ ↔
      σ.var i < (σ.arr A).length ∧ Q 1 (σ.setVar x ((σ.arr A)[σ.var i]?.getD 0)) := by
  constructor
  · rintro ⟨_, _, h, hq⟩
    cases h with
    | load _ _ _ _ hi => exact ⟨hi, by rwa [List.getElem?_eq_getElem hi, Option.getD_some]⟩
  · rintro ⟨hi, hq⟩
    refine ⟨_, _, .load x A i σ hi, ?_⟩
    rwa [List.getElem?_eq_getElem hi, Option.getD_some] at hq

theorem wp_store {A i y : ℕ} :
    WP w (.store A i y) Q σ ↔
      σ.var i < (σ.arr A).length ∧ Q 1 (σ.setArr A ((σ.arr A).set (σ.var i) (σ.var y))) :=
  ⟨fun ⟨_, _, h, hq⟩ => by cases h; exact ⟨‹_›, hq⟩, fun h => ⟨_, _, .store A i y σ h.1, h.2⟩⟩

theorem wp_push {A y : ℕ} :
    WP w (.push A y) Q σ ↔
      σ.live.head? = some A ∧ σ.used + 1 < 2 ^ w ∧ Q 1 (σ.setArr A (σ.arr A ++ [σ.var y])) :=
  ⟨fun ⟨_, _, h, hq⟩ => by cases h; exact ⟨‹_›, ‹_›, hq⟩,
    fun h => ⟨_, _, .push A y σ h.1 h.2.1, h.2.2⟩⟩

theorem wp_read {x : ℕ} :
    WP w (.read x) Q σ ↔ σ.inp ≠ [] ∧ σ.inp.headD 0 < 2 ^ w ∧
      Q 1 ((σ.setVar x (σ.inp.headD 0)).setInp σ.inp.tail) := by
  constructor
  · rintro ⟨_, _, h, hq⟩
    cases h with
    | read _ _ hi hv => rw [hi]; exact ⟨List.cons_ne_nil _ _, hv, hq⟩
  · rintro ⟨hne, hv, hq⟩
    obtain ⟨v, rest, hi⟩ := List.exists_cons_of_ne_nil hne
    rw [hi] at hv hq
    exact ⟨_, _, .read x σ hi hv, hq⟩

/-- The rule of `read` for a known input. -/
theorem wp_read_of {x v : ℕ} {rest : List ℕ} (hi : σ.inp = v :: rest) :
    WP w (.read x) Q σ ↔ v < 2 ^ w ∧ Q 1 ((σ.setVar x v).setInp rest) := by
  rw [wp_read, hi]
  simp

theorem wp_write {y : ℕ} : WP w (.write y) Q σ ↔ Q 1 (σ.setOut (σ.out ++ [σ.var y])) :=
  ⟨fun ⟨_, _, h, hq⟩ => by cases h; exact hq, fun h => ⟨_, _, .write y σ, h⟩⟩

theorem wp_tread {x : ℕ} :
    WP w (.tread x) Q σ ↔ (if σ.tape σ.head then 1 else 0) < 2 ^ w ∧
      Q 1 (σ.setVar x (if σ.tape σ.head then 1 else 0)) :=
  ⟨fun ⟨_, _, h, hq⟩ => by cases h; exact ⟨‹_›, hq⟩, fun h => ⟨_, _, .tread x σ h.1, h.2⟩⟩

theorem wp_twrite {y : ℕ} :
    WP w (.twrite y) Q σ ↔
      Q 1 (σ.setTape (Function.update σ.tape σ.head (σ.var y ≠ 0)) σ.head) :=
  ⟨fun ⟨_, _, h, hq⟩ => by cases h; exact hq, fun h => ⟨_, _, .twrite y σ, h⟩⟩

theorem wp_tmove {r : Bool} :
    WP w (.tmove r) Q σ ↔ Q 1 (σ.setTape σ.tape (if r then σ.head + 1 else σ.head - 1)) :=
  ⟨fun ⟨_, _, h, hq⟩ => by cases h; exact hq, fun h => ⟨_, _, .tmove r σ, h⟩⟩

/-- **Sequencing**: costs add up. -/
theorem wp_seq :
    WP w (.seq s t) Q σ ↔ WP w s (fun c σ' => WP w t (fun c' σ'' => Q (c + c') σ'') σ') σ := by
  constructor
  · rintro ⟨_, _, h, hq⟩
    cases h with
    | seq h₁ h₂ => exact ⟨_, _, h₁, _, _, h₂, hq⟩
  · rintro ⟨_, _, h₁, _, _, h₂, hq⟩
    exact ⟨_, _, h₁.seq h₂, hq⟩

/-- **Conditional**: the test costs one operation. -/
theorem wp_ite {c : ℕ} :
    WP w (.ite c s t) Q σ ↔ if σ.var c = 0 then WP w t (fun k σ' => Q (k + 1) σ') σ
      else WP w s (fun k σ' => Q (k + 1) σ') σ := by
  constructor
  · rintro ⟨_, _, h, hq⟩
    cases h with
    | iteT hc h => simp only [hc, ↓reduceIte]; exact ⟨_, _, h, hq⟩
    | iteF hc h => simp only [hc, ↓reduceIte]; exact ⟨_, _, h, hq⟩
  · intro h
    split_ifs at h with hc
    · obtain ⟨_, _, h, hq⟩ := h; exact ⟨_, _, .iteF hc h, hq⟩
    · obtain ⟨_, _, h, hq⟩ := h; exact ⟨_, _, .iteT hc h, hq⟩

/-- One unfolding of a loop: the test costs one operation. -/
theorem wp_loop_unfold {c : ℕ} {body : Stmt} :
    WP w (.loop c body) Q σ ↔ if σ.var c = 0 then Q 1 σ
      else WP w body (fun k σ' => WP w (.loop c body) (fun k' σ'' => Q (k + k' + 1) σ'') σ') σ := by
  constructor
  · rintro ⟨_, _, h, hq⟩
    cases h with
    | loopT hc h₁ h₂ => simp only [hc, ↓reduceIte]; exact ⟨_, _, h₁, _, _, h₂, hq⟩
    | loopF hc => simp only [hc, ↓reduceIte]; exact hq
  · intro h
    split_ifs at h with hc
    · exact ⟨_, _, .loopF hc, h⟩
    · obtain ⟨_, _, h₁, _, _, h₂, hq⟩ := h
      exact ⟨_, _, .loopT hc h₁ h₂, hq⟩

/-- **Scoped arrays**: allocating and zero-filling `σ.var e` cells costs `σ.var e + 1`; the
array is freed at the end. -/
theorem wp_scope {A e : ℕ} :
    WP w (.scope A e s) Q σ ↔ A ∉ σ.live ∧ σ.used + σ.var e < 2 ^ w ∧
      WP w s (fun k σ' => Q (k + σ.var e + 1) (σ'.free A)) (σ.alloc A (σ.var e)) := by
  constructor
  · rintro ⟨_, _, h, hq⟩
    cases h with
    | scope hA hcap h => exact ⟨hA, hcap, _, _, h, hq⟩
  · rintro ⟨hA, hcap, _, _, h, hq⟩
    exact ⟨_, _, .scope hA hcap h, hq⟩

/-- A call of a tape program costs its number of steps plus the number of its registers. -/
theorem wp_tapeCall {W : Program} :
    WP w (.tapeCall W) Q σ ↔ TapeProgram W ∧ ∃ t m, HaltsIn w W (tapeStart σ.tape σ.head) t m ∧
      Q (t + Program.regBound W) (σ.setTape m.tape m.head) := by
  constructor
  · rintro ⟨_, _, h, hq⟩
    cases h with
    | tapeCall hW h => exact ⟨hW, _, _, h, hq⟩
  · rintro ⟨hW, t, m, h, hq⟩
    exact ⟨_, _, .tapeCall hW h, hq⟩

/-- A call of Shiloach's routine on the most recent array `A`, which must be nonempty and leave
room for the work space of the routine, returns the least start of a least rotation. -/
theorem wp_rotCall {cS : ℕ} {S : Program} {x A : ℕ} :
    WP w (.rotCall cS S x A) Q σ ↔ ShiloachSpec cS S ∧ σ.live.head? = some A ∧
      σ.arr A ≠ [] ∧ σ.used + cS * ((σ.arr A).length + 1) ≤ 2 ^ w ∧
      ∃ v, IsLeastRotation (σ.arr A) v ∧
        Q (cS * ((σ.arr A).length + 1) + Program.regBound S + 3) (σ.setVar x v) := by
  constructor
  · rintro ⟨_, _, h, hq⟩
    cases h with
    | rotCall hS hA hne hcap hv => exact ⟨hS, hA, hne, hcap, _, hv, hq⟩
  · rintro ⟨hS, hA, hne, hcap, v, hv, hq⟩
    exact ⟨_, _, .rotCall hS hA hne hcap hv, hq⟩

/-- The rule of `rotCall` with a postcondition for the least rotation, whichever it is. -/
theorem wp_rotCall_of {cS : ℕ} {S : Program} {x A : ℕ} (hS : ShiloachSpec cS S)
    (hA : σ.live.head? = some A) (hne : σ.arr A ≠ [])
    (hcap : σ.used + cS * ((σ.arr A).length + 1) ≤ 2 ^ w)
    (hQ : ∀ v, IsLeastRotation (σ.arr A) v →
      Q (cS * ((σ.arr A).length + 1) + Program.regBound S + 3) (σ.setVar x v)) :
    WP w (.rotCall cS S x A) Q σ := by
  obtain ⟨v, hv⟩ := exists_isLeastRotation hne
  exact wp_rotCall.2 ⟨hS, hA, hne, hcap, v, hv, hQ v hv⟩

/-! ### Symbolic execution -/

/-- `wp_simp` executes straight-line code symbolically: it applies the rules of the atomic
statements, of `seq`, `ite` and `scope`, and simplifies the projections of the updated states
and the arithmetic on numerals. Extra simp lemmas (for example the definitions of named program
pieces and facts about the current state) can be given. Loops are left to the loop rules. -/
syntax "wp_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| wp_simp) => `(tactic| wp_simp [])
  | `(tactic| wp_simp [$xs,*]) => `(tactic|
      simp only [wp_skip, wp_const, wp_alu, wp_load, wp_store, wp_push, wp_read, wp_write,
        wp_tread, wp_twrite, wp_tmove, wp_seq, wp_ite, wp_scope, AluOp.eval,
        HState.used_setVar, HState.used_setInp, HState.used_setOut, HState.used_setTape,
        HState.setVar_apply, HState.setVar_arr, HState.setVar_live, HState.setVar_inp,
        HState.setVar_out, HState.setVar_tape, HState.setVar_head,
        HState.setArr_var, HState.setArr_arr, HState.setArr_live, HState.setArr_inp,
        HState.setArr_out, HState.setArr_tape, HState.setArr_head,
        HState.setInp_var, HState.setInp_arr, HState.setInp_live, HState.setInp_inp,
        HState.setInp_out, HState.setInp_tape, HState.setInp_head,
        HState.setOut_var, HState.setOut_arr, HState.setOut_live, HState.setOut_inp,
        HState.setOut_out, HState.setOut_tape, HState.setOut_head,
        HState.setTape_var, HState.setTape_arr, HState.setTape_live, HState.setTape_inp,
        HState.setTape_out, HState.setTape_tape, HState.setTape_head,
        HState.alloc_var, HState.alloc_arr, HState.alloc_live, HState.alloc_inp,
        HState.alloc_out, HState.alloc_tape, HState.alloc_head,
        HState.free_var, HState.free_arr, HState.free_live, HState.free_inp,
        HState.free_out, HState.free_tape, HState.free_head,
        HState.start_var, HState.start_arr, HState.start_live, HState.start_inp,
        HState.start_out, HState.start_used, List.head?_cons, Option.some.injEq,
        List.not_mem_nil, not_false_eq_true, Nat.two_pow_pos, Nat.add_zero, Nat.zero_add,
        reduceIte, reduceCtorEq, Nat.reduceEqDiff, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
        Nat.add_left_cancel_iff, Nat.add_right_cancel_iff, Nat.left_eq_add, Nat.add_eq_left,
        List.headD_cons, List.tail_cons, ne_eq, true_and, and_true, List.length_append,
        List.length_cons, List.length_nil, List.length_set, List.length_singleton,
        List.nil_append, Option.getD_some, List.mem_cons, or_false, false_or,
        $xs,*])

end GraphLinear.Structured
