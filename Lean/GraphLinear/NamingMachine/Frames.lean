import GraphLinear.NamingMachine.ContractsSend
import GraphLinear.Structured.Scopes
import GraphLinear.Structured.Loops

/-!
# Frame lemmas of the naming by sides

The invariants of the naming survive the frames of the routines (`StAtL.of_frm`,
`BCtx.of_frm`, `PrefAt.of_frm`, `NamesAt.of_frm`, …), allocations (`ext_alloc`, `Ins.alloc`) and
scopes that free their array (`Frm.scope`, `wp_scope_post`); the pairs of the schedule are read
at the even and odd positions of `SCH` (`getElem?_pairs`).
-/

namespace GraphLinear.NamingMachine

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open Naming (sideOf sideSet sideNames sides sidesData sidesWork sideWork batchesWork sendWork
  sent schedule prefixCells etaInv r₀ h₀ ParamOK)

open scoped Classical

variable {n : ℕ} {v d N : ℕ} {σ τ : HState} {V As : ℕ → Prop}

theorem StAtL.of_frm {st : Naming.State n} {ls : CellsL n} (h : StAtL v d st ls σ)
    (hf : Frm V As σ τ) (hV : ¬ V (v + 24) ∧ ¬ V (v + 25))
    (hA : ¬ As (d + 23) ∧ ¬ As (d + 25) ∧ ¬ As (d + 26)) : StAtL v d st ls τ where
  um := (hf.ext.arr _ hA.1).trans h.um
  nu := (hf.ext.var _ hV.1).trans h.nu
  wf := h.wf
  cells := h.cells
  nq := (hf.ext.var _ hV.2).trans h.nq
  qv := by rw [hf.ext.arr _ hA.2.1]; exact h.qv
  qo := by rw [hf.ext.arr _ hA.2.2]; exact h.qo

/-- The frame of an allocation. -/
theorem ext_alloc (σ : HState) {A : ℕ} (hA : A ∉ σ.live) (e : ℕ) :
    Ext (fun _ => False) (· = A) [A] e σ (σ.alloc A e) where
  var _ _ := rfl
  arr B hB := by simp [show B ≠ A from hB]
  live := rfl
  used := HState.used_alloc σ hA e
  out := rfl
  tape := rfl
  head := rfl

theorem StAtL.of_ext {st : Naming.State n} {ls : CellsL n} {new : List ℕ} {e : ℕ}
    (h : StAtL v d st ls σ) (hf : Ext V As new e σ τ) (hV : ¬ V (v + 24) ∧ ¬ V (v + 25))
    (hA : ¬ As (d + 23) ∧ ¬ As (d + 25) ∧ ¬ As (d + 26)) : StAtL v d st ls τ where
  um := (hf.arr _ hA.1).trans h.um
  nu := (hf.var _ hV.1).trans h.nu
  wf := h.wf
  cells := h.cells
  nq := (hf.var _ hV.2).trans h.nq
  qv := by rw [hf.arr _ hA.2.1]; exact h.qv
  qo := by rw [hf.arr _ hA.2.2]; exact h.qo

theorem NamesAt.of_ext {K : List (Fin n)} {new : List ℕ} {e : ℕ} (h : NamesAt v d K σ)
    (hf : Ext V As new e σ τ) (hV : ¬ V (v + 6)) (hA : ¬ As (d + 3) ∧ ¬ As (d + 4)) :
    NamesAt v d K τ where
  nn := (hf.var _ hV).trans h.nn
  names := by rw [hf.arr _ hA.1]; exact h.names
  marks := (hf.arr _ hA.2).trans h.marks

theorem StAt.of_frm {st : Naming.State n} (h : StAt v d st σ) (hf : Frm V As σ τ)
    (hV : ¬ V (v + 24) ∧ ¬ V (v + 25))
    (hA : ¬ As (d + 23) ∧ ¬ As (d + 25) ∧ ¬ As (d + 26)) : StAt v d st τ :=
  let ⟨ls, hl⟩ := h
  ⟨ls, hl.of_frm hf hV hA⟩

theorem BCtx.of_frm (h : BCtx v d N σ) (hf : Frm V As σ τ)
    (hV : ¬ V (v + 20) ∧ ¬ V (v + 23) ∧ ¬ V (v + 26) ∧ ¬ V (v + 27))
    (hA : ¬ As (d + 27) ∧ ¬ As (d + 28)) : BCtx v d N τ where
  vn := (hf.ext.var _ hV.1).trans h.vn
  vn1 := (hf.ext.var _ hV.2.1).trans h.vn1
  vl := (hf.ext.var _ hV.2.2.1).trans h.vl
  large := h.large
  pow := (hf.ext.arr _ hA.1).trans h.pow
  len := (hf.ext.var _ hV.2.2.2).trans h.len
  sch := by rw [hf.ext.arr _ hA.2]; exact h.sch
  lenSch := (hf.len _).trans h.lenSch
  lenQV := (hf.len _).trans h.lenQV
  lenQO := (hf.len _).trans h.lenQO

theorem PrefAt.of_frm {r : ℕ} {ls : CellsL n} {S : Naming.Cells n} (h : PrefAt v N r ls S σ)
    (hf : Frm V As σ τ) (hV : ∀ i, 35 ≤ i → i ≤ 38 → ¬ V (v + i)) : PrefAt v N r ls S τ := by
  have e : ∀ i, 35 ≤ i → i ≤ 38 → τ.var (v + i) = σ.var (v + i) :=
    fun i h1 h2 => hf.ext.var _ (hV i h1 h2)
  exact ⟨by rw [e 35 le_rfl (by norm_num)]; exact h.cut,
    by rw [e 35 le_rfl (by norm_num)]; exact h.batch,
    (e 36 (by norm_num) (by norm_num)).trans h.size, (e 37 (by norm_num) (by norm_num)).trans h.cnt,
    (e 38 (by norm_num) le_rfl).trans h.pr⟩

theorem NamesAt.of_frm {K : List (Fin n)} (h : NamesAt v d K σ) (hf : Frm V As σ τ)
    (hV : ¬ V (v + 6)) (hA : ¬ As (d + 3) ∧ ¬ As (d + 4)) : NamesAt v d K τ where
  nn := (hf.ext.var _ hV).trans h.nn
  names := by rw [hf.ext.arr _ hA.1]; exact h.names
  marks := (hf.ext.arr _ hA.2).trans h.marks

/-- The pairs of a list at the even and odd positions of its flattening. -/
theorem getElem?_pairs (l : List (ℕ × ℕ)) (k : ℕ) :
    (l.flatMap fun p => [p.1, p.2])[2 * k]? = (l[k]?).map Prod.fst ∧
      (l.flatMap fun p => [p.1, p.2])[2 * k + 1]? = (l[k]?).map Prod.snd := by
  induction l generalizing k with
  | nil => simp
  | cons p l ih =>
    cases k with
    | zero => simp
    | succ k =>
      have e1 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
      rw [e1, List.flatMap_cons]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_succ]
      exact ⟨(ih k).1, (ih k).2⟩

/-- The frame of a chain of assignments. -/
theorem frm_setVar (σ : HState) (x y : ℕ) : Frm (· = x) (fun _ => False) σ (σ.setVar x y) :=
  Frm.setVar (V := fun z => z = x) (As := fun _ => False) (Frm.refl σ) rfl y

/-- A scope that frees its array: the frame inside the scope becomes a frame of the scope. -/
theorem Frm.scope {V As : ℕ → Prop} {σ ρ : HState} {A e : ℕ} (hA : A ∉ σ.live)
    (h0 : σ.arr A = []) (h : Frm V As (σ.alloc A e) ρ) :
    Frm V (fun B => As B ∨ B = A) σ (ρ.free A) := by
  have hlive : ρ.live = A :: σ.live := by rw [h.ext.live]; rfl
  have hlenA : (ρ.arr A).length = e := by rw [h.len]; simp
  have hu := HState.used_free ρ hlive hA
  have hu' : ρ.used = σ.used + e := by rw [h.ext.used, HState.used_alloc _ hA]; rfl
  refine ⟨⟨fun x hx => ?_, fun B hB => ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun B => ?_⟩
  · rw [HState.free_var, h.ext.var x hx]; rfl
  · have hne : B ≠ A := fun e => hB (Or.inr e)
    simp only [HState.free_arr, hne, ↓reduceIte]
    rw [h.ext.arr B fun h' => hB (Or.inl h')]
    simp [hne]
  · rw [HState.free_live, hlive]; rfl
  · omega
  · rw [HState.free_out, h.ext.out]; rfl
  · rw [HState.free_tape, h.ext.tape]; rfl
  · rw [HState.free_head, h.ext.head]; rfl
  · rw [HState.free_inp, h.inp]; rfl
  · rw [HState.free_arr]
    split_ifs with hB
    · rw [hB, h0]
    · rw [h.len]
      simp [hB]

/-- Allocating an array outside the arrays read by `Ins` uses reserved cells. -/
theorem Ins.alloc {w t a v d n r e : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} {σ : HState}
    {A : ℕ} (h : Ins w t a v d n X es r σ) (hA : A ∉ σ.live) (hA1 : A = d + 27 ∨ A = d + 28 ∨
      A = d + 25 ∨ A = d + 26) (he : e ≤ r) : Ins w t a v d n X es (r - e) (σ.alloc A e) := by
  obtain ⟨hs1, hs2⟩ := h.sep
  have hne : ∀ B, (B < d + 25 ∨ d + 28 < B) → (σ.alloc A e).arr B = σ.arr B := fun B hB => by
    have : B ≠ A := by omega
    simp [this]
  exact
    { rows := h.rows.congr rfl rfl rfl (hne _ (by omega)) (hne _ (by omega)) (hne _ (by omega))
      sep := h.sep
      words := h.words
      edges := h.edges
      side := (hne _ (by omega)).trans h.side
      vs := (hne _ (by omega)).trans h.vs
      v0 := h.v0
      lenN := fun i h1 h2 => by rw [hne _ (by omega)]; exact h.lenN i h1 h2
      lenNames := by rw [hne _ (by omega)]; exact h.lenNames
      lenMarks := by rw [hne _ (by omega)]; exact h.lenMarks
      lenLog := by rw [hne _ (by omega)]; exact h.lenLog
      scratch := fun i h1 h2 => by
        rw [HState.alloc_live, List.mem_cons, not_or]
        exact ⟨by omega, h.scratch i h1 h2⟩
      dead := fun i h1 h2 => by rw [hne _ (by omega)]; exact h.dead i h1 h2
      cap := by rw [HState.used_alloc _ hA]; have := h.cap; omega }

/-- One scope around a routine whose postcondition is a cost bound, a property kept by freeing
the array and a frame. -/
theorem wp_scope_post {w A e B : ℕ} {s : Stmt} {V As : ℕ → Prop} {Post : HState → Prop}
    {σ : HState} (hA : A ∉ σ.live) (h0 : σ.arr A = []) (hcap : σ.used + σ.var e < 2 ^ w)
    (hPost : ∀ ρ, Post ρ → Post (ρ.free A))
    (h : WP w s (fun c ρ => c ≤ B ∧ Post ρ ∧ Frm V As (σ.alloc A (σ.var e)) ρ)
      (σ.alloc A (σ.var e))) :
    WP w (.scope A e s) (fun c ρ => c ≤ B + σ.var e + 1 ∧ Post ρ ∧
      Frm V (fun B => As B ∨ B = A) σ ρ) σ :=
  wp_scope.2 ⟨hA, hcap, h.mono fun c ρ ⟨hc, hP, hF⟩ =>
    ⟨by omega, hPost ρ hP, Frm.scope hA h0 hF⟩⟩

/-- The marks of a state vanish outside its unused set. -/
theorem StAt.umIn {v d : ℕ} {st : Naming.State n} {σ : HState} (h : StAt v d st σ) :
    UmIn d st.U σ := by
  obtain ⟨ls, hl⟩ := h
  intro x hx
  rw [hl.um, List.getElem?_ofFn]
  simp [hx]

end GraphLinear.NamingMachine
