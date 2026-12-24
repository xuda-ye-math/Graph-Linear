import GraphLinear.Structured.Calls

/-!
# The simulation theorem

`sim`: a structured run of cost `c` from a state represented by the machine state `m` becomes a
machine run of the compiled code of at most `7 c` steps that ends just after the code, in a
state representing the final structured state. Faults cannot occur: every value that the
compiled code puts into a register is either the value of the structured run, which is a word
because the structured run did not get stuck, or an address below the stack pointer bound.
The constant `7` comes from the zero-filling loop of a scope; every other statement costs at
most `3` machine steps per operation.
-/

namespace GraphLinear.Structured

open Machine External

variable {w : ℕ}

theorem Sim.load_val {σ : HState} {m : State} (h : Sim w σ m) {A i : ℕ}
    (hi : σ.var i < (σ.arr A).length) :
    m.reg (ar A) + σ.var i < 2 ^ w ∧ m.mem (m.reg (ar A) + σ.var i) = (σ.arr A)[σ.var i] := by
  have hA : A ∈ σ.live := h.mem_live (by intro h'; rw [h'] at hi; simp at hi)
  obtain ⟨g1, g2⟩ := h.layout.get hA
  have hcap := h.cap
  unfold HState.used at hcap
  refine ⟨by omega, ?_⟩
  have := g1 _ hi
  rw [List.getElem?_eq_getElem hi] at this
  exact (Option.some.inj this).symm

/-- **Simulation.** A structured run of cost `c` is simulated by at most `7 c` machine steps of
its compiled code. -/
theorem sim {s : Stmt} {σ : HState} {c : ℕ} {σ' : HState} (h : Exec w s σ c σ') :
    ∀ {P : Program} {o : ℕ} {m : State}, CodeAt P o (comp s o) → Sim w σ m → Words w m →
      m.pc = o → ∃ k m', Reaches w P m k m' ∧ m'.pc = o + s.size ∧ Sim w σ' m' ∧ k ≤ 7 * c := by
  induction h with
  | skip σ =>
    intro P o m _ hs _ hpc
    exact ⟨0, m, .refl _, by simp [Stmt.size, hpc], hs, le_refl _⟩
  | const x k σ hk =>
    intro P o m hc hs _ hpc
    refine ⟨1, _, Reaches.instr (by rw [hpc]; exact hc.head) (by simp [Instr.fits, hk])
      (.refl _), ?_, ?_, by omega⟩
    · simp [Instr.next, Stmt.size, hpc]
    · refine hs.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Instr.next, HState.setVar, Function.update_apply, hs.var, hs.inp, hs.out,
          hs.tape, hs.head]
  | alu op x a b σ hv =>
    intro P o m hc hs _ hpc
    refine ⟨1, _, Reaches.instr (by rw [hpc]; exact hc.head) (by simp [Instr.fits, hs.var, hv])
      (.refl _), ?_, ?_, by omega⟩
    · simp [Instr.next, Stmt.size, hpc]
    · refine hs.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Instr.next, HState.setVar, Function.update_apply, hs.var, hs.inp, hs.out,
          hs.tape, hs.head]
  | load x A i σ hi =>
    intro P o m hc hs _ hpc
    obtain ⟨hv1, hv2⟩ := hs.load_val hi
    refine ⟨2, _, Reaches.instr (by rw [hpc]; exact hc.head)
      (by simp [Instr.fits, AluOp.eval, hs.var, hv1])
      (Reaches.instr (by simp only [Instr.next, hpc]; exact hc.tail.head) rfl (.refl _)),
      ?_, ?_, by omega⟩
    · simp [Instr.next, Stmt.size, hpc]
    · refine hs.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Instr.next, HState.setVar, Function.update_apply, hs.var, hs.inp, hs.out,
          hs.tape, hs.head, AluOp.eval, hv2]
  | store A i y σ hi =>
    intro P o m hc hs _ hpc
    obtain ⟨hv1, -⟩ := hs.load_val hi
    have hA : A ∈ σ.live := hs.mem_live (by intro h'; rw [h'] at hi; simp at hi)
    refine ⟨2, _, Reaches.instr (by rw [hpc]; exact hc.head)
      (by simp [Instr.fits, AluOp.eval, hs.var, hv1])
      (Reaches.instr (by simp only [Instr.next, hpc]; exact hc.tail.head) rfl (.refl _)),
      ?_, ?_, by omega⟩
    · simp [Instr.next, Stmt.size, hpc]
    · have hlen : ∀ C, (Function.update σ.arr A ((σ.arr A).set (σ.var i) (σ.var y)) C).length
          = (σ.arr C).length := by
        intro C
        by_cases hC : C = A
        · subst hC; simp
        · rw [Function.update_of_ne hC]
      have hu : usedOf (Function.update σ.arr A ((σ.arr A).set (σ.var i) (σ.var y))) σ.live
          = σ.used := usedOf_congr (fun C _ => hlen C)
      constructor
      · intro x'; simp [Instr.next, hs.var]
      · simp [Instr.next, hs.zero]
      · simp only [Instr.next, HState.used]
        rw [hu, Function.update_of_ne (by simp), hs.sp]
      · simp only [Instr.next, AluOp.eval]
        rw [Function.update_self, Function.update_of_ne (by simp), hs.var y, hs.var i]
        have := hs.layout.set (v := σ.var y) hs.wf.1 hA hi
        exact this.congr (fun _ _ => rfl) (fun B _ => by simp) (fun _ _ => rfl)
      · refine ⟨hs.wf.1, fun C hC => ?_⟩
        dsimp only at hC ⊢
        rw [Function.update_of_ne (by rintro rfl; exact hC hA)]
        exact hs.wf.2 C hC
      · simp only [HState.used]; rw [hu]; exact hs.cap
      · simp [Instr.next, hs.inp]
      · simp [Instr.next, hs.out]
      · simp [Instr.next, hs.tape]
      · simp [Instr.next, hs.head]
  | push A y σ hA hcap =>
    intro P o m hc hs _ hpc
    exact sim_push hA hcap hc hs hpc
  | read x σ hi hv =>
    intro P o m hc hs _ hpc
    have hm : m.inp = _ := hs.inp.trans hi
    refine ⟨1, _, Reaches.instr (by rw [hpc]; exact hc.head) (by simp [Instr.fits, hm, hv])
      (.refl _), ?_, ?_, by omega⟩
    · simp [Instr.next, Stmt.size, hpc]
    · refine hs.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Instr.next, HState.setVar, Function.update_apply, hs.var, hm, hs.out,
          hs.tape, hs.head]
  | write y σ =>
    intro P o m hc hs _ hpc
    refine ⟨1, _, Reaches.instr (by rw [hpc]; exact hc.head) rfl (.refl _), ?_, ?_, by omega⟩
    · simp [Instr.next, Stmt.size, hpc]
    · refine hs.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Instr.next, hs.var, hs.inp, hs.out, hs.tape, hs.head]
  | tread x σ hv =>
    intro P o m hc hs _ hpc
    refine ⟨1, _, Reaches.instr (by rw [hpc]; exact hc.head)
      (by simp only [Instr.fits, hs.tape, hs.head, decide_eq_true_eq]; exact hv)
      (.refl _), ?_, ?_, by omega⟩
    · simp [Instr.next, Stmt.size, hpc]
    · refine hs.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Instr.next, HState.setVar, Function.update_apply, hs.var, hs.inp, hs.out,
          hs.tape, hs.head]
  | twrite y σ =>
    intro P o m hc hs _ hpc
    refine ⟨1, _, Reaches.instr (by rw [hpc]; exact hc.head) rfl (.refl _), ?_, ?_, by omega⟩
    · simp [Instr.next, Stmt.size, hpc]
    · refine hs.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Instr.next, hs.var, hs.inp, hs.out, hs.tape, hs.head]
  | tmove r σ =>
    intro P o m hc hs _ hpc
    refine ⟨1, _, Reaches.instr (by rw [hpc]; exact hc.head) rfl (.refl _), ?_, ?_, by omega⟩
    · simp [Instr.next, Stmt.size, hpc]
    · refine hs.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Instr.next, hs.var, hs.inp, hs.out, hs.tape, hs.head]
  | @seq s t σ₁ σ₂ σ₃ c₁ c₂ _ _ ih₁ ih₂ =>
    intro P o m hc hs hw hpc
    simp only [comp] at hc
    obtain ⟨k₁, m₁, r₁, p₁, s₁, b₁⟩ := ih₁ hc.left hs hw hpc
    obtain ⟨k₂, m₂, r₂, p₂, s₂, b₂⟩ :=
      ih₂ (hc.right.cast (by rw [length_comp])) s₁ (r₁.words hw) p₁
    exact ⟨k₁ + k₂, m₂, r₁.trans r₂, by simp [Stmt.size, p₂]; omega, s₂, by omega⟩
  | @iteT c s t σ σ' k hc0 _ ih =>
    intro P o m hc hs hw hpc
    simp only [comp] at hc
    have hjz := hc.left.head
    have hcs := hc.left.tail
    have hjmp := hc.right.head
    have r₁ : Reaches w P m 1 (Instr.next (.jz (vr c) (o + s.size + 2)) m) :=
      Reaches.instr (by rw [hpc]; exact hjz) rfl (.refl _)
    have hm₁ : (Instr.next (.jz (vr c) (o + s.size + 2)) m).pc = o + 1 := by
      simp [Instr.next, hs.var, hc0, hpc]
    have hs₁ : Sim w σ (Instr.next (.jz (vr c) (o + s.size + 2)) m) := by
      refine hs.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Instr.next, hs.var, hs.inp, hs.out, hs.tape, hs.head]
    obtain ⟨k₁, m₂, r₂, p₂, s₂, b₂⟩ := ih hcs hs₁ (r₁.words hw) hm₁
    refine ⟨1 + k₁ + 1, _, (r₁.trans r₂).trans (Reaches.instr (by
        rw [p₂, show o + 1 + s.size = o + (s.size + 1) by omega]
        simpa [length_comp] using hjmp) rfl (.refl _)),
      ?_, ?_, by omega⟩
    · simp [Instr.next, Stmt.size]; omega
    · refine s₂.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Instr.next, s₂.var, s₂.inp, s₂.out, s₂.tape, s₂.head]
  | @iteF c s t σ σ' k hc0 _ ih =>
    intro P o m hc hs hw hpc
    simp only [comp] at hc
    have hjz := hc.left.head
    have hct := hc.right.tail
    have r₁ : Reaches w P m 1 (Instr.next (.jz (vr c) (o + s.size + 2)) m) :=
      Reaches.instr (by rw [hpc]; exact hjz) rfl (.refl _)
    have hm₁ : (Instr.next (.jz (vr c) (o + s.size + 2)) m).pc = o + s.size + 2 := by
      simp [Instr.next, hs.var, hc0]
    have hs₁ : Sim w σ (Instr.next (.jz (vr c) (o + s.size + 2)) m) := by
      refine hs.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Instr.next, hs.var, hs.inp, hs.out, hs.tape, hs.head]
    obtain ⟨k₁, m₂, r₂, p₂, s₂, b₂⟩ :=
      ih (hct.cast (by simp [length_comp]; omega)) hs₁ (r₁.words hw) hm₁
    refine ⟨1 + k₁, m₂, r₁.trans r₂, ?_, s₂, by omega⟩
    rw [p₂]; simp [Stmt.size]; omega
  | @loopT c s σ σ₁ σ₂ k₁ k₂ hc0 _ _ ih₁ ih₂ =>
    intro P o m hc hs hw hpc
    have hc' := hc
    simp only [comp] at hc'
    have hjz := hc'.left.head
    have hcs := hc'.left.tail
    have hjmp := hc'.right.head
    have r₁ : Reaches w P m 1 (Instr.next (.jz (vr c) (o + s.size + 2)) m) :=
      Reaches.instr (by rw [hpc]; exact hjz) rfl (.refl _)
    have hm₁ : (Instr.next (.jz (vr c) (o + s.size + 2)) m).pc = o + 1 := by
      simp [Instr.next, hs.var, hc0, hpc]
    have hs₁ : Sim w σ (Instr.next (.jz (vr c) (o + s.size + 2)) m) := by
      refine hs.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Instr.next, hs.var, hs.inp, hs.out, hs.tape, hs.head]
    obtain ⟨j₁, m₂, r₂, p₂, s₂, b₂⟩ := ih₁ hcs hs₁ (r₁.words hw) hm₁
    have r₃ : Reaches w P m₂ 1 (Instr.next (.jmp o) m₂) :=
      Reaches.instr (by
        rw [p₂, show o + 1 + s.size = o + (s.size + 1) by omega]
        simpa [length_comp] using hjmp) rfl (.refl _)
    have hs₃ : Sim w σ₁ (Instr.next (.jmp o) m₂) := by
      refine s₂.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Instr.next, s₂.var, s₂.inp, s₂.out, s₂.tape, s₂.head]
    have hw₃ := r₃.words (r₂.words (r₁.words hw))
    obtain ⟨j₂, m₄, r₄, p₄, s₄, b₄⟩ := ih₂ hc hs₃ hw₃ rfl
    exact ⟨1 + j₁ + 1 + j₂, m₄, ((r₁.trans r₂).trans r₃).trans r₄, p₄, s₄, by omega⟩
  | @loopF c s σ hc0 =>
    intro P o m hc hs _ hpc
    simp only [comp] at hc
    have hjz := hc.left.head
    refine ⟨1, _, Reaches.instr (by rw [hpc]; exact hjz) rfl (.refl _), ?_, ?_, by omega⟩
    · simp [Instr.next, Stmt.size, hs.var, hc0]; omega
    · refine hs.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Instr.next, hs.var, hs.inp, hs.out, hs.tape, hs.head]
  | @scope A e s σ σ' k hA hcap hs' ih =>
    intro P o m hc hs hw hpc
    simp only [comp] at hc
    have hfill := hc.left.left
    have hcs : CodeAt P (o + 10) (comp s (o + 10)) := hc.left.right.cast (by simp [fillCode])
    have hlast := hc.right.head
    have hu := hs.cap
    -- allocation: base := sp, sp := sp + e, counter := 0
    let m₁ := Instr.next (.alu .add (ar A) 0 1) m
    let m₂ := Instr.next (.alu .add 0 0 (vr e)) m₁
    let m₃ := Instr.next (.const 3 0) m₂
    have e₁ : m₁.pc = o + 1 := by simp [m₁, Instr.next, hpc]
    have e₂ : m₂.pc = o + 2 := by simp only [m₂, Instr.next, e₁]
    have e₃ : m₃.pc = o + 3 := by simp only [m₃, Instr.next, e₂]
    have r₃ : Reaches w P m 3 m₃ :=
      Reaches.instr (by rw [hpc]; exact hfill.fetch (i := 0) rfl)
        (by simp [Instr.fits, AluOp.eval, hs.sp, hs.zero, hu]) <|
      Reaches.instr (by rw [e₁]; exact hfill.fetch (i := 1) rfl)
        (by simp [Instr.fits, AluOp.eval, Instr.next, hs.sp, hs.var, hcap]) <|
      Reaches.instr (by rw [e₂]; exact hfill.fetch (i := 2) rfl)
        (by simp [Instr.fits]) (.refl _)
    have g_A : m₃.reg (ar A) = σ.used := by
      simp [m₃, m₂, m₁, Instr.next, AluOp.eval, hs.sp, hs.zero]
    have g_0 : m₃.reg 0 = σ.used + σ.var e := by
      simp [m₃, m₂, m₁, Instr.next, AluOp.eval, hs.sp, hs.var]
    have g_3 : m₃.reg 3 = 0 := by simp [m₃, Instr.next]
    have g_1 : m₃.reg 1 = 0 := by simp [m₃, m₂, m₁, Instr.next, hs.zero]
    have g_e : m₃.reg (vr e) = σ.var e := by
      simp [m₃, m₂, m₁, Instr.next, hs.var]
    have g_x : ∀ x, m₃.reg (vr x) = σ.var x := by
      intro x; simp [m₃, m₂, m₁, Instr.next, hs.var]
    have g_B : ∀ B, B ≠ A → m₃.reg (ar B) = m.reg (ar B) := by
      intro B hB; simp [m₃, m₂, m₁, Instr.next, hB]
    -- zero-filling
    obtain ⟨m₄, r₄, p₄, hr₄, hm₄, hi₄, ho₄, ht₄, hh₄⟩ :=
      fill_loop hfill (σ.var e) m₃ e₃ (by rw [g_3, g_e]; omega) (by rw [g_A, g_e]; exact hcap)
        g_1
    rw [g_A, g_3, g_e] at hm₄
    have hlive : (σ.alloc A (σ.var e)).live = A :: σ.live := rfl
    have harr : ∀ B ∈ σ.live, (σ.alloc A (σ.var e)).arr B = σ.arr B := by
      intro B hB
      simp only [HState.alloc]
      rw [Function.update_of_ne (by rintro rfl; exact hA hB)]
    have hused : usedOf (σ.alloc A (σ.var e)).arr σ.live = σ.used :=
      usedOf_congr (fun B hB => by rw [harr B hB])
    have hused2 : usedOf (Function.update σ.arr A (List.replicate (σ.var e) 0)) σ.live
        = σ.used := hused
    have hallocUsed : (σ.alloc A (σ.var e)).used = σ.var e + σ.used := by
      show usedOf _ (A :: σ.live) = _
      rw [usedOf_cons, hused]
      simp [HState.alloc]
    have hsim₄ : Sim w (σ.alloc A (σ.var e)) m₄ := by
      constructor
      · intro x
        rw [hr₄ _ (by simp) (by simp) (by simp), g_x]; rfl
      · rw [hr₄ 1 (by simp) (by simp) (by simp), g_1]
      · rw [hr₄ 0 (by simp) (by simp) (by simp), g_0, hallocUsed]; omega
      · rw [hlive]
        refine ⟨?_, ?_, ?_⟩
        · rw [hr₄ _ (by simp) (by simp) (by simp), g_A, hused]
        · intro i hi
          simp only [HState.alloc, Function.update_self, List.length_replicate] at hi ⊢
          rw [hused2, hm₄, ite_eq_left (by omega), List.getElem?_replicate, ite_eq_left hi]
        · refine hs.layout.congr harr (fun B hB => ?_) (fun a ha => ?_)
          · rw [hr₄ _ (by simp) (by simp) (by simp),
              g_B B (by rintro rfl; exact hA hB)]
          · change a < σ.used at ha
            rw [hm₄, ite_eq_right (by omega)]
            simp [m₃, m₂, m₁, Instr.next]
      · refine ⟨by rw [hlive]; exact List.nodup_cons.2 ⟨hA, hs.wf.1⟩, fun B hB => ?_⟩
        rw [hlive] at hB
        have hBA : B ≠ A := fun h => hB (h ▸ List.mem_cons_self)
        simp only [HState.alloc]
        rw [Function.update_of_ne hBA]
        exact hs.wf.2 B (fun h => hB (List.mem_cons_of_mem _ h))
      · rw [hallocUsed]; omega
      · rw [hi₄]; simp [m₃, m₂, m₁, Instr.next, hs.inp, HState.alloc]
      · rw [ho₄]; simp [m₃, m₂, m₁, Instr.next, hs.out, HState.alloc]
      · rw [ht₄]; simp [m₃, m₂, m₁, Instr.next, hs.tape, HState.alloc]
      · rw [hh₄]; simp [m₃, m₂, m₁, Instr.next, hs.head, HState.alloc]
    -- the body
    have hw₄ := r₄.words (r₃.words hw)
    obtain ⟨k₅, m₅, r₅, p₅, s₅, b₅⟩ := ih hcs hsim₄ hw₄ p₄
    have hl : σ'.live = A :: σ.live := hs'.live_eq
    have hlay := s₅.layout
    rw [hl] at hlay
    obtain ⟨hbA, -, hL⟩ := hlay
    have hcap₅ := s₅.cap
    simp only [HState.used, hl, usedOf_cons] at hcap₅
    -- freeing: sp := base
    have hP₆ : P[m₅.pc]? = some (.alu .add 0 (ar A) 1) := by
      have := hlast
      simp only [List.length_append, length_comp, fillCode, List.length_cons,
        List.length_nil] at this
      rw [p₅]
      convert this using 2
      omega
    have harr' : ∀ B ∈ σ.live, (σ'.free A).arr B = σ'.arr B := by
      intro B hB
      simp only [HState.free]
      rw [Function.update_of_ne (by rintro rfl; exact hA hB)]
    have hused' : usedOf (σ'.free A).arr σ.live = usedOf σ'.arr σ.live :=
      usedOf_congr (fun B hB => by rw [harr' B hB])
    have hlive' : (σ'.free A).live = σ.live := by simp [HState.free, hl]
    refine ⟨3 + (7 * σ.var e + 2) + k₅ + 1, Instr.next (.alu .add 0 (ar A) 1) m₅,
      ((r₃.trans r₄).trans r₅).trans (Reaches.instr hP₆
        (by simp [Instr.fits, AluOp.eval, hbA, s₅.zero]; omega) (.refl _)) |>.cast (by omega),
      ?_, ?_, by omega⟩
    · simp [Instr.next, p₅, Stmt.size]; omega
    · constructor
      · intro x; simp [Instr.next, s₅.var, HState.free]
      · simp [Instr.next, s₅.zero]
      · simp only [Instr.next, Function.update_self, AluOp.eval, s₅.zero,
          Nat.add_zero, hbA, HState.used, hlive', hused']
      · rw [hlive']
        refine hL.congr harr' (fun B _ => ?_) (fun _ _ => rfl)
        simp [Instr.next]
      · refine ⟨by rw [hlive']; exact (List.nodup_cons.1 (hl ▸ s₅.wf.1)).2, fun B hB => ?_⟩
        rw [hlive'] at hB
        simp only [HState.free]
        by_cases hBA : B = A
        · subst hBA; simp
        · rw [Function.update_of_ne hBA]
          exact s₅.wf.2 B (by rw [hl]; simp [hBA, hB])
      · simp only [HState.used, hlive', hused']; omega
      · simp [Instr.next, s₅.inp, HState.free]
      · simp [Instr.next, s₅.out, HState.free]
      · simp [Instr.next, s₅.tape, HState.free]
      · simp [Instr.next, s₅.head, HState.free]
  | tapeCall hW h =>
    intro P o m hc hs _ hpc
    exact sim_tapeCall hW h hc hs hpc
  | rotCall hS hA hne hcap hv =>
    intro P o m hc hs hw hpc
    exact sim_rotCall hS hA hne hcap hv hc hs hw hpc

end GraphLinear.Structured
