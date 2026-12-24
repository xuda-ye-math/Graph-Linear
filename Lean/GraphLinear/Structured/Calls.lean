import GraphLinear.Structured.Steps

/-!
# Calls of the external programs

The compiled call of a tape program `W` clears the registers `nr r` of `W` and runs `W` placed
with its registers renamed by `nr`. Since `W` touches neither memory nor streams, its run from
`tapeStart` is a run from the current memory and streams (`Machine.Reaches.tapeOnly`), and the
placed copy simulates it (`Machine.Embeds.reaches`): `sim_tapeCall`.

The compiled call of Shiloach's routine `S` on the top array `A` clears the registers of `S`,
puts the base address and the length of `A` into `nr 0` and `nr 1`, runs the placed copy of `S`
and copies `nr 0` into the result variable. `ShiloachSpec` is applied to the standalone state
represented by the machine state; the memory below the stack pointer is preserved because it
lies below the end of `A`: `sim_rotCall`.
-/

namespace GraphLinear.Structured

open Machine External

variable {w : ℕ} {P : Program}

theorem sim_tapeCall {W : Program} {σ : HState} {t : ℕ} {q : State} (hW : TapeProgram W)
    (h : HaltsIn w W (tapeStart σ.tape σ.head) t q) {o : ℕ} {m : State}
    (hc : CodeAt P o (comp (.tapeCall W) o)) (hs : Sim w σ m) (hpc : m.pc = o) :
    ∃ k m', Reaches w P m k m' ∧ m'.pc = o + (Stmt.tapeCall W).size ∧
      Sim w { σ with tape := q.tape, head := q.head } m' ∧
      k ≤ 7 * (t + Program.regBound W) := by
  simp only [comp] at hc
  obtain ⟨m₁, r₁, p₁, z₁, f₁, e₁, e₂, e₃, e₄, e₅⟩ := zero_run _ hc.left m hpc
  have hcW : CodeAt P (o + Program.regBound W) (W.relabel nr (o + Program.regBound W)) :=
    hc.right.cast (by simp)
  obtain ⟨-, -, -, hrun⟩ := h.1.tapeOnly hW
  have he : Embeds nr (o + Program.regBound W) W
      ((tapeStart σ.tape σ.head).withData m₁.mem m₁.inp m₁.out) m₁ :=
    { pc := by simp [State.withData, tapeStart, p₁]
      reg := fun r hr => by rw [z₁ r hr]; rfl
      mem := rfl
      inp := rfl
      out := rfl
      tape := by rw [e₄, hs.tape]; rfl
      head := by rw [e₅, hs.head]; rfl }
  obtain ⟨m₂, r₂, he₂, f₂⟩ := he.reaches nr_injective hcW (hrun m₁.mem m₁.inp m₁.out)
  have hp₂ : m₂.pc = o + Program.regBound W + W.length := he₂.pc_of_halted h.2
  have hfr : ∀ r, (∀ r', nr r' ≠ r) → m₂.reg r = m.reg r := fun r hr =>
    (f₂ r (fun r' _ => hr r')).trans (f₁ r (fun r' _ => hr r'))
  refine ⟨Program.regBound W + t, m₂, r₁.trans r₂, by rw [hp₂]; simp [Stmt.size]; omega, ?_,
    by omega⟩
  refine hs.regs (fun x => ?_) (hfr 0 (fun r' => by simp)) (hfr 1 (fun r' => by simp))
    (fun A => hfr _ (fun r' => by simp)) (fun a _ => ?_) rfl rfl ?_ ?_ ?_ ?_
  · rw [hfr _ (fun r' => by simp), hs.var]
  · rw [he₂.mem]; simp [State.withData, e₁]
  · rw [he₂.inp]; simp [State.withData, e₂, hs.inp]
  · rw [he₂.out]; simp [State.withData, e₃, hs.out]
  · rw [he₂.tape]; rfl
  · rw [he₂.head]; rfl

theorem sim_rotCall {cS : ℕ} {S : Program} {x A v : ℕ} {σ : HState} (hS : ShiloachSpec cS S)
    (hA : σ.live.head? = some A) (hne : σ.arr A ≠ [])
    (hcap : σ.used + cS * ((σ.arr A).length + 1) ≤ 2 ^ w)
    (hv : IsLeastRotation (σ.arr A) v) {o : ℕ} {m : State}
    (hc : CodeAt P o (comp (.rotCall cS S x A) o)) (hs : Sim w σ m) (hwd : Words w m)
    (hpc : m.pc = o) :
    ∃ k m', Reaches w P m k m' ∧ m'.pc = o + (Stmt.rotCall cS S x A).size ∧
      Sim w (σ.setVar x v) m' ∧
      k ≤ 7 * (cS * ((σ.arr A).length + 1) + Program.regBound S + 3) := by
  obtain ⟨L, hL⟩ : ∃ L, σ.live = A :: L := by
    rcases h : σ.live with _ | ⟨B, L⟩
    · rw [h] at hA; cases hA
    · rw [h] at hA; cases hA; exact ⟨L, rfl⟩
  have hlay := hs.layout
  rw [hL] at hlay
  obtain ⟨hbase, hcont, -⟩ := hlay
  have hused : σ.used = (σ.arr A).length + usedOf σ.arr L := by
    rw [HState.used, hL, usedOf_cons]
  have hcap' := hs.cap
  simp only [comp] at hc
  have hz : CodeAt P o (zeroCode (Program.regBound S)) := hc.left.left.left
  have h2 : CodeAt P (o + Program.regBound S)
      [.alu .add (nr 0) (ar A) 1, .alu .sub (nr 1) 0 (ar A)] := hc.left.left.right.cast (by simp)
  have hcS : CodeAt P (o + Program.regBound S + 2)
      (S.relabel nr (o + Program.regBound S + 2)) :=
    hc.left.right.cast (by simp [Nat.add_assoc])
  have hlast := hc.right.head
  simp only [List.length_append, length_zeroCode, List.length_cons, List.length_nil,
    Program.length_relabel] at hlast
  obtain ⟨m₁, r₁, p₁, z₁, f₁, e₁, e₂, e₃, e₄, e₅⟩ := zero_run _ hz m hpc
  have hm1A : m₁.reg (ar A) = usedOf σ.arr L := by rw [f₁ _ (fun r' _ => by simp), hbase]
  have hm1z : m₁.reg 1 = 0 := by rw [f₁ _ (fun r' _ => by simp), hs.zero]
  have hm1sp : m₁.reg 0 = σ.used := by rw [f₁ _ (fun r' _ => by simp), hs.sp]
  let m₂ := Instr.next (.alu .add (nr 0) (ar A) 1) m₁
  let m₃ := Instr.next (.alu .sub (nr 1) 0 (ar A)) m₂
  have r₃ : Reaches w P m₁ 2 m₃ :=
    Reaches.instr (by rw [p₁]; exact h2.fetch (i := 0) rfl)
      (by simp [Instr.fits, AluOp.eval, hm1A, hm1z]; omega) <|
    Reaches.instr (by simp only [Instr.next, p₁]; exact h2.fetch (i := 1) rfl)
      (by simp [Instr.fits, AluOp.eval, Instr.next, hm1A, hm1sp]; omega) (.refl _)
  have g0 : m₃.reg (nr 0) = usedOf σ.arr L := by
    simp [m₃, m₂, Instr.next, AluOp.eval, hm1A, hm1z]
  have g1 : m₃.reg (nr 1) = (σ.arr A).length := by
    simp [m₃, m₂, Instr.next, AluOp.eval, hm1A, hm1sp]; omega
  have gz : ∀ r, 2 ≤ r → r < Program.regBound S → m₃.reg (nr r) = 0 := by
    intro r hr hrB
    simp only [m₃, m₂, Instr.next, Function.update_apply, nr_inj]
    split_ifs <;> first | omega | exact z₁ r hrB
  have gfr : ∀ r, (∀ r', nr r' ≠ r) → m₃.reg r = m.reg r := by
    intro r hr
    simp only [m₃, m₂, Instr.next]
    rw [Function.update_of_ne (hr 1).symm, Function.update_of_ne (hr 0).symm]
    exact f₁ r (fun r' _ => hr r')
  let q₀ : State :=
    { pc := 0, reg := fun r => if r = 0 then usedOf σ.arr L else if r = 1 then (σ.arr A).length
        else 0, mem := m₃.mem, inp := m₃.inp, out := m₃.out, tape := m₃.tape, head := m₃.head }
  have he : Embeds nr (o + Program.regBound S + 2) S q₀ m₃ :=
    { pc := by simp [q₀, m₃, m₂, Instr.next, p₁]
      reg := fun r hr => by
        simp only [q₀]
        split_ifs with h0 h1
        · rw [h0, g0]
        · rw [h1, g1]
        · exact gz r (by omega) hr
      mem := rfl
      inp := rfl
      out := rfl
      tape := rfl
      head := rfl }
  have gmem : m₃.mem = m.mem := by simp [m₃, m₂, Instr.next, e₁]
  obtain ⟨t, q₁, ht, hh, hrot, hfrm⟩ := hS.2 w (σ.arr A) q₀ hne rfl
    (by simp only [q₀, ↓reduceIte]; omega) (by simp [q₀])
    (fun r hr => by simp only [q₀]; split_ifs <;> omega)
    (fun a => by simp only [q₀]; rw [gmem]; exact hwd.2 a)
    (fun i hi => by
      simp only [q₀, ↓reduceIte]
      rw [gmem]
      have := hcont i hi
      rw [List.getElem?_eq_getElem hi] at this
      exact (Option.some.inj this).symm)
  obtain ⟨m₄, r₄, he₄, f₄⟩ := he.reaches nr_injective hcS hh.1
  have hp₄ : m₄.pc = o + Program.regBound S + 2 + S.length := he₄.pc_of_halted hh.2
  have h40 : m₄.reg (nr 0) = q₁.reg 0 := by
    by_cases hB : 0 < Program.regBound S
    · exact he₄.reg 0 hB
    · rw [f₄ _ (fun r' hr' => by omega), hh.1.reg_frame (by omega), g0]
      simp [q₀]
  have hv' : q₁.reg 0 = v := hrot.unique hv
  have h41 : m₄.reg 1 = 0 := by
    rw [f₄ _ (fun r' _ => by simp), gfr _ (fun r' => by simp), hs.zero]
  have hvlt : v < (σ.arr A).length := hv.1
  let m₅ := Instr.next (.alu .add (vr x) (nr 0) 1) m₄
  have r₅ : Reaches w P m₄ 1 m₅ :=
    Reaches.instr (by rw [hp₄]; convert hlast using 2; omega)
      (by simp [Instr.fits, AluOp.eval, h40, h41, hv']; omega) (.refl _)
  have hfr : ∀ r, (∀ r', nr r' ≠ r) → m₄.reg r = m.reg r := fun r hr =>
    (f₄ r (fun r' _ => hr r')).trans (gfr r hr)
  obtain ⟨i₁, i₂, i₃, i₄⟩ := hh.1.ramOnly hS.1
  refine ⟨Program.regBound S + 2 + t + 1, m₅, ((r₁.trans r₃).trans r₄).trans r₅,
    by simp [m₅, Instr.next, hp₄, Stmt.size]; omega, ?_, by omega⟩
  refine hs.regs (fun y => ?_) ?_ ?_ (fun B => ?_) (fun a ha => ?_) rfl rfl ?_ ?_ ?_ ?_
  · simp only [m₅, Instr.next, HState.setVar_var, Function.update_apply, vr_inj, AluOp.eval,
      h40, h41, hv', Nat.add_zero]
    split_ifs
    · rfl
    · rw [hfr _ (fun r' => by simp), hs.var]
  · simp only [m₅, Instr.next]
    rw [Function.update_of_ne (by simp), hfr _ (fun r' => by simp)]
  · simp only [m₅, Instr.next]
    rw [Function.update_of_ne (by simp), hfr _ (fun r' => by simp)]
  · simp only [m₅, Instr.next]
    rw [Function.update_of_ne (by simp), hfr _ (fun r' => by simp)]
  · simp only [m₅, Instr.next]
    rw [he₄.mem, hfrm a (by simp only [q₀, ↓reduceIte]; omega)]
    simp only [q₀, gmem]
  · simp only [m₅, Instr.next, HState.setVar_inp]
    rw [he₄.inp, i₁]; simp [q₀, m₃, m₂, Instr.next, e₂, hs.inp]
  · simp only [m₅, Instr.next, HState.setVar_out]
    rw [he₄.out, i₂]; simp [q₀, m₃, m₂, Instr.next, e₃, hs.out]
  · simp only [m₅, Instr.next, HState.setVar_tape]
    rw [he₄.tape, i₃]; simp [q₀, m₃, m₂, Instr.next, e₄, hs.tape]
  · simp only [m₅, Instr.next, HState.setVar_head]
    rw [he₄.head, i₄]; simp [q₀, m₃, m₂, Instr.next, e₅, hs.head]

end GraphLinear.Structured
