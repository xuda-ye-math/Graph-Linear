import GraphLinear.Structured.Lang

/-!
# The compiler and the simulation relation

`compile s` is the machine program of a structured program `s`. Registers `0`–`4` are
reserved: `0` is the stack pointer, `1` is always zero and `2`–`4` are scratch registers. The
variable `x` lives in register `vr x = 3 x + 5`, the base address of the array `A` in register
`ar A = 3 A + 6`, and register `r` of a called external program in register `nr r = 3 r + 7`.
Live arrays are stacked in memory from address `0`, the most recent one on top; the stack
pointer is the end of the top array. A scope allocates its array at the stack pointer and fills
it with zeros by a loop, `push` writes at the stack pointer, and a call of an external program
places the program, with its registers renamed by `nr`, after code that clears these registers.

`Sim w σ m` says that the machine state `m` represents the structured state `σ`.
-/

namespace GraphLinear.Structured

open Machine External

/-- The register of the variable `x`. -/
def vr (x : ℕ) : ℕ := 3 * x + 5

/-- The register holding the base address of the array `A`. -/
def ar (A : ℕ) : ℕ := 3 * A + 6

/-- The register that takes the place of register `r` of a called external program. -/
def nr (r : ℕ) : ℕ := 3 * r + 7

section Registers

variable {x y A B r r' k : ℕ}

@[simp] theorem vr_inj : vr x = vr y ↔ x = y := ⟨fun h => by unfold vr at h; omega, (· ▸ rfl)⟩
@[simp] theorem ar_inj : ar A = ar B ↔ A = B := ⟨fun h => by unfold ar at h; omega, (· ▸ rfl)⟩
@[simp] theorem nr_inj : nr r = nr r' ↔ r = r' := ⟨fun h => by unfold nr at h; omega, (· ▸ rfl)⟩
theorem nr_injective : Function.Injective nr := fun _ _ h => nr_inj.1 h
@[simp] theorem ar_eq_vr : ar A = vr x ↔ False := ⟨fun h => by unfold ar vr at h; omega, False.elim⟩
@[simp] theorem vr_eq_ar : vr x = ar A ↔ False := ⟨fun h => by unfold ar vr at h; omega, False.elim⟩
@[simp] theorem nr_eq_vr : nr r = vr x ↔ False := ⟨fun h => by unfold nr vr at h; omega, False.elim⟩
@[simp] theorem vr_eq_nr : vr x = nr r ↔ False := ⟨fun h => by unfold nr vr at h; omega, False.elim⟩
@[simp] theorem nr_eq_ar : nr r = ar A ↔ False := ⟨fun h => by unfold nr ar at h; omega, False.elim⟩
@[simp] theorem ar_eq_nr : ar A = nr r ↔ False := ⟨fun h => by unfold nr ar at h; omega, False.elim⟩
@[simp] theorem vr_eq_lit (hk : k < 5) : vr x = k ↔ False :=
  ⟨fun h => by unfold vr at h; omega, False.elim⟩
@[simp] theorem lit_eq_vr (hk : k < 5) : k = vr x ↔ False :=
  ⟨fun h => by unfold vr at h; omega, False.elim⟩
@[simp] theorem ar_eq_lit (hk : k < 5) : ar A = k ↔ False :=
  ⟨fun h => by unfold ar at h; omega, False.elim⟩
@[simp] theorem lit_eq_ar (hk : k < 5) : k = ar A ↔ False :=
  ⟨fun h => by unfold ar at h; omega, False.elim⟩
@[simp] theorem nr_eq_lit (hk : k < 5) : nr r = k ↔ False :=
  ⟨fun h => by unfold nr at h; omega, False.elim⟩
@[simp] theorem lit_eq_nr (hk : k < 5) : k = nr r ↔ False :=
  ⟨fun h => by unfold nr at h; omega, False.elim⟩

end Registers

/-! ### The compiler -/

/-- The code that sets the registers `nr 0, …, nr (B - 1)` to `0`. -/
def zeroCode (B : ℕ) : Program := (List.range B).map fun r => .const (nr r) 0

/-- The code that allocates `A` with `r e` cells at the stack pointer and fills them with zeros;
placed at the position `o`, it has length `10`. -/
def fillCode (A e o : ℕ) : Program :=
  [.alu .add (ar A) 0 1, .alu .add 0 0 (vr e), .const 3 0,
   .alu .lt 4 3 (vr e), .jz 4 (o + 10), .alu .add 2 (ar A) 3, .store 2 1, .const 4 1,
   .alu .add 3 3 4, .jmp (o + 3)]

/-- The number of machine instructions produced for a statement. -/
def Stmt.size : Stmt → ℕ
  | .skip => 0
  | .load .. => 2
  | .store .. => 2
  | .push .. => 3
  | .seq s t => s.size + t.size
  | .ite _ s t => s.size + t.size + 2
  | .loop _ s => s.size + 2
  | .scope _ _ s => s.size + 11
  | .tapeCall W => Program.regBound W + W.length
  | .rotCall _ S _ _ => Program.regBound S + 2 + S.length + 1
  | _ => 1

/-- Compilation of a statement placed at the position `o`. -/
def comp : Stmt → ℕ → Program
  | .skip, _ => []
  | .const x k, _ => [.const (vr x) k]
  | .alu op x a b, _ => [.alu op (vr x) (vr a) (vr b)]
  | .load x A i, _ => [.alu .add 2 (ar A) (vr i), .load (vr x) 2]
  | .store A i y, _ => [.alu .add 2 (ar A) (vr i), .store 2 (vr y)]
  | .push _ y, _ => [.store 0 (vr y), .const 2 1, .alu .add 0 0 2]
  | .read x, _ => [.read (vr x)]
  | .write y, _ => [.write (vr y)]
  | .tread x, _ => [.tread (vr x)]
  | .twrite y, _ => [.twrite (vr y)]
  | .tmove r, _ => [.tmove r]
  | .seq s t, o => comp s o ++ comp t (o + s.size)
  | .ite c s t, o =>
      .jz (vr c) (o + s.size + 2) :: comp s (o + 1) ++
        .jmp (o + s.size + 2 + t.size) :: comp t (o + s.size + 2)
  | .loop c s, o => .jz (vr c) (o + s.size + 2) :: comp s (o + 1) ++ [.jmp o]
  | .scope A e s, o => fillCode A e o ++ comp s (o + 10) ++ [.alu .add 0 (ar A) 1]
  | .tapeCall W, o => zeroCode (Program.regBound W) ++ W.relabel nr (o + Program.regBound W)
  | .rotCall _ S x A, o =>
      zeroCode (Program.regBound S) ++ [.alu .add (nr 0) (ar A) 1, .alu .sub (nr 1) 0 (ar A)] ++
        S.relabel nr (o + Program.regBound S + 2) ++ [.alu .add (vr x) (nr 0) 1]

/-- The machine program of a structured program. -/
def compile (s : Stmt) : Program := comp s 0

@[simp] theorem length_zeroCode (B : ℕ) : (zeroCode B).length = B := by simp [zeroCode]

theorem length_comp (s : Stmt) (o : ℕ) : (comp s o).length = s.size := by
  induction s generalizing o with
  | seq s t ihs iht => simp [comp, Stmt.size, ihs, iht]
  | ite c s t ihs iht => simp [comp, Stmt.size, ihs, iht]; omega
  | loop c s ih => simp [comp, Stmt.size, ih]
  | scope A e s ih => simp [comp, Stmt.size, ih, fillCode]
  | tapeCall W => simp [comp, Stmt.size]
  | rotCall cS S x A => simp [comp, Stmt.size]; omega
  | _ => simp [comp, Stmt.size]

/-! ### The memory layout of the live arrays -/

theorem usedOf_cons (arr : ℕ → List ℕ) (A : ℕ) (L : List ℕ) :
    usedOf arr (A :: L) = (arr A).length + usedOf arr L := by
  simp [usedOf]

theorem usedOf_congr {arr arr' : ℕ → List ℕ} {L : List ℕ}
    (h : ∀ B ∈ L, (arr' B).length = (arr B).length) : usedOf arr' L = usedOf arr L := by
  induction L with
  | nil => rfl
  | cons B L ih =>
    rw [usedOf_cons, usedOf_cons, h B (by simp), ih (fun C hC => h C (by simp [hC]))]

/-- The live arrays `L` (most recent first) lie on top of each other from address `0`: the base
register of each array points just above the arrays allocated before it. -/
def Layout (arr : ℕ → List ℕ) (reg mem : ℕ → ℕ) : List ℕ → Prop
  | [] => True
  | A :: L => reg (ar A) = usedOf arr L ∧
      (∀ i, i < (arr A).length → (arr A)[i]? = some (mem (usedOf arr L + i))) ∧
      Layout arr reg mem L

theorem Layout.congr {arr arr' : ℕ → List ℕ} {reg reg' mem mem' : ℕ → ℕ} {L : List ℕ}
    (h : Layout arr reg mem L) (harr : ∀ B ∈ L, arr' B = arr B)
    (hreg : ∀ B ∈ L, reg' (ar B) = reg (ar B)) (hmem : ∀ a, a < usedOf arr L → mem' a = mem a) :
    Layout arr' reg' mem' L := by
  induction L with
  | nil => trivial
  | cons A L ih =>
    obtain ⟨h1, h2, h3⟩ := h
    have hu : usedOf arr' L = usedOf arr L :=
      usedOf_congr (fun B hB => by rw [harr B (by simp [hB])])
    have hA := harr A (by simp)
    refine ⟨?_, ?_, ?_⟩
    · rw [hreg A (by simp), h1, hu]
    · intro i hi
      rw [hA] at hi ⊢
      rw [hu, hmem _ (by rw [usedOf_cons]; omega)]
      exact h2 i hi
    · exact ih h3 (fun B hB => harr B (by simp [hB])) (fun B hB => hreg B (by simp [hB]))
        (fun a ha => hmem a (by rw [usedOf_cons]; omega))

theorem Layout.get {arr : ℕ → List ℕ} {reg mem : ℕ → ℕ} {L : List ℕ} {A : ℕ}
    (h : Layout arr reg mem L) (hA : A ∈ L) :
    (∀ i, i < (arr A).length → (arr A)[i]? = some (mem (reg (ar A) + i))) ∧
      reg (ar A) + (arr A).length ≤ usedOf arr L := by
  induction L with
  | nil => simp at hA
  | cons B L ih =>
    obtain ⟨h1, h2, h3⟩ := h
    by_cases hAB : A = B
    · subst hAB
      rw [h1, usedOf_cons]
      exact ⟨h2, by omega⟩
    · obtain ⟨g1, g2⟩ := ih h3 (by simpa [hAB] using hA)
      exact ⟨g1, by rw [usedOf_cons]; omega⟩

theorem Layout.set {arr : ℕ → List ℕ} {reg mem : ℕ → ℕ} {L : List ℕ} {A i v : ℕ}
    (h : Layout arr reg mem L) (hnd : L.Nodup) (hA : A ∈ L) (hi : i < (arr A).length) :
    Layout (Function.update arr A ((arr A).set i v)) reg
      (Function.update mem (reg (ar A) + i) v) L := by
  have hlen : ∀ C, (Function.update arr A ((arr A).set i v) C).length = (arr C).length := by
    intro C
    by_cases hC : C = A
    · subst hC; simp
    · rw [Function.update_of_ne hC]
  induction L with
  | nil => simp at hA
  | cons B L ih =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨hBL, hnd'⟩ := List.nodup_cons.1 hnd
    have hu : usedOf (Function.update arr A ((arr A).set i v)) L = usedOf arr L :=
      usedOf_congr (fun C _ => hlen C)
    by_cases hAB : A = B
    · subst hAB
      refine ⟨by rw [hu, h1], ?_, ?_⟩
      · intro j hj
        rw [hlen] at hj
        rw [hu, Function.update_self, h1]
        by_cases hij : i = j
        · subst hij; rw [List.getElem?_set_self hi, Function.update_self]
        · rw [List.getElem?_set_ne hij, Function.update_of_ne (by omega)]
          exact h2 j hj
      · refine h3.congr (fun C hC => ?_) (fun _ _ => rfl) (fun a ha => ?_)
        · rw [Function.update_of_ne (by rintro rfl; exact hBL hC)]
        · rw [Function.update_of_ne (by rw [h1]; omega)]
    · have hAL : A ∈ L := by simpa [hAB] using hA
      have hlt := (h3.get hAL).2
      refine ⟨by rw [hu, h1], ?_, ih h3 hnd' hAL⟩
      intro j hj
      rw [hlen] at hj
      rw [hu, Function.update_of_ne (Ne.symm hAB), Function.update_of_ne (by omega)]
      exact h2 j hj

/-- Appending to the top array writes at the end of the layout. -/
theorem Layout.push {arr : ℕ → List ℕ} {reg mem : ℕ → ℕ} {A : ℕ} {L : List ℕ}
    (h : Layout arr reg mem (A :: L)) (hAL : A ∉ L) (v : ℕ) :
    Layout (Function.update arr A (arr A ++ [v])) reg
      (Function.update mem (usedOf arr (A :: L)) v) (A :: L) := by
  obtain ⟨h1, h2, h3⟩ := h
  have harr : ∀ B ∈ L, Function.update arr A (arr A ++ [v]) B = arr B :=
    fun B hB => Function.update_of_ne (by rintro rfl; exact hAL hB) _ _
  have hu : usedOf (Function.update arr A (arr A ++ [v])) L = usedOf arr L :=
    usedOf_congr (fun B hB => by rw [harr B hB])
  rw [usedOf_cons]
  refine ⟨by rw [hu, h1], fun i hi => ?_, h3.congr harr (fun _ _ => rfl) (fun a ha => ?_)⟩
  · rw [hu, Function.update_self]
    rw [Function.update_self, List.length_append, List.length_singleton] at hi
    by_cases hil : i < (arr A).length
    · rw [List.getElem?_append_left hil, Function.update_of_ne (by omega)]
      exact h2 i hil
    · have hi' : i = (arr A).length := by omega
      subst hi'
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, show (arr A).length + usedOf arr L =
        usedOf arr L + (arr A).length by omega, Function.update_self]
      rfl
  · exact Function.update_of_ne (by omega) _ _

/-! ### The simulation relation -/

/-- The machine state `m` represents the structured state `σ`: variables in their registers,
register `1` zero, the stack pointer at the end of the live arrays, the live arrays laid out in
memory, and the same streams and tape. -/
structure Sim (w : ℕ) (σ : HState) (m : State) : Prop where
  var : ∀ x, m.reg (vr x) = σ.var x
  zero : m.reg 1 = 0
  sp : m.reg 0 = σ.used
  layout : Layout σ.arr m.reg m.mem σ.live
  wf : σ.WF
  cap : σ.used < 2 ^ w
  inp : m.inp = σ.inp
  out : m.out = σ.out
  tape : m.tape = σ.tape
  head : m.head = σ.head

/-- `Sim` survives changes of variables, streams and tape that are mirrored in the registers
of the variables, as long as the stack pointer, the zero register, the base registers, the
memory below the stack pointer and the arrays are unchanged. -/
theorem Sim.regs {w : ℕ} {σ σ' : HState} {m m' : State} (h : Sim w σ m)
    (hvar : ∀ x, m'.reg (vr x) = σ'.var x) (h0 : m'.reg 0 = m.reg 0)
    (h1 : m'.reg 1 = m.reg 1) (har : ∀ A, m'.reg (ar A) = m.reg (ar A))
    (hmem : ∀ a, a < σ.used → m'.mem a = m.mem a) (harr : σ'.arr = σ.arr)
    (hlive : σ'.live = σ.live)
    (hinp : m'.inp = σ'.inp) (hout : m'.out = σ'.out) (htape : m'.tape = σ'.tape)
    (hhead : m'.head = σ'.head) : Sim w σ' m' where
  var := hvar
  zero := h1.trans h.zero
  sp := by rw [h0, h.sp]; simp [HState.used, harr, hlive]
  layout := by
    rw [harr, hlive]
    exact h.layout.congr (fun _ _ => rfl) (fun B _ => har B) hmem
  wf := by unfold HState.WF; rw [harr, hlive]; exact h.wf
  cap := by simpa [HState.used, harr, hlive] using h.cap
  inp := hinp
  out := hout
  tape := htape
  head := hhead

theorem Sim.mem_live {w : ℕ} {σ : HState} {m : State} (h : Sim w σ m) {A : ℕ}
    (hA : (σ.arr A) ≠ []) : A ∈ σ.live := by
  by_contra hA'
  exact hA (h.wf.2 A hA')

end GraphLinear.Structured
