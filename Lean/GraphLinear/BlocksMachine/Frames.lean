import GraphLinear.BlocksMachine.Rows
import GraphLinear.Routines.ListFamily
import GraphLinear.Structured.Runs

/-!
# The representation in a state and the frames of statements

The data of the operations on blocks live in **capacity arrays**: arrays allocated once by the
caller, at least as long as the data, which are their prefixes, with the sizes in variables
(the phases run `Cut` in a loop whose instance shrinks, and a loop round cannot allocate arrays
that outlive it). `RowsAt` is the rows form of a compact matrix (offsets and entries), `ColAt` a
colouring and `PairsAt` the pair form of a directed matrix. The frame `Fr` of a statement keeps
the variables and arrays outside two given sets, the length of every array, the live arrays, the
streams and the tape; `Dead` says that scratch arrays are dead and empty, and `wp_scope_fr` is
the rule of a scope inside a frame.
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured Routines

/-! ## The representation in a state, frames and dead scratch arrays -/

section Repr

variable {u : ℕ}

/-- **The rows form** of the compact matrix `M`: the `u + 1` offsets of its rows are a prefix
of the array `OFF`, the concatenation of its rows (`h = onesOn M univ` entries, every row in
increasing order) a prefix of the array `ADJ`. -/
structure RowsAt (M : Mat u) (OFF ADJ : ℕ) (σ : HState) : Prop where
  off : tab (u + 1) (offs (rowsOf M)) <+: σ.arr OFF
  adj : (rowsOf M).flatten <+: σ.arr ADJ

/-- **A colouring** of `Fin u` is a prefix of the array `C`. -/
def ColAt (c : Fin u → ℕ) (C : ℕ) (σ : HState) : Prop := List.ofFn c <+: σ.arr C

/-- **The pair form** of a directed matrix `M`: some list of its ones, each once, has its
count in the variable `n`, its first components as a prefix of the array `S` and its second
components as a prefix of the array `D`. -/
def PairsAt (M : Mat u) (n S D : ℕ) (σ : HState) : Prop :=
  ∃ P, PairsOf M P ∧ σ.var n = P.length ∧ P.map Prod.fst <+: σ.arr S ∧
    P.map Prod.snd <+: σ.arr D

theorem RowsAt.of_eq {M : Mat u} {OFF ADJ : ℕ} {σ τ : HState} (h : RowsAt M OFF ADJ σ)
    (h₁ : τ.arr OFF = σ.arr OFF) (h₂ : τ.arr ADJ = σ.arr ADJ) : RowsAt M OFF ADJ τ :=
  ⟨h₁ ▸ h.off, h₂ ▸ h.adj⟩

theorem ColAt.of_eq {c : Fin u → ℕ} {C : ℕ} {σ τ : HState} (h : ColAt c C σ)
    (h₁ : τ.arr C = σ.arr C) : ColAt c C τ := by
  unfold ColAt at h ⊢
  rw [h₁]
  exact h

theorem PairsAt.of_eq {M : Mat u} {n S D : ℕ} {σ τ : HState} (h : PairsAt M n S D σ)
    (hn : τ.var n = σ.var n) (h₁ : τ.arr S = σ.arr S) (h₂ : τ.arr D = σ.arr D) :
    PairsAt M n S D τ := by
  obtain ⟨P, hP, h0, h1, h2⟩ := h
  exact ⟨P, hP, hn.trans h0, h₁ ▸ h1, h₂ ▸ h2⟩

/-- The count of a pair form is the number of ones. -/
theorem PairsAt.var_eq {M : Mat u} {n S D : ℕ} {σ : HState} (h : PairsAt M n S D σ) :
    σ.var n = onesOn M univ := by
  obtain ⟨P, hP, h0, -⟩ := h
  rw [h0, hP.length_eq]

/-- Transposition exchanges the two arrays. -/
theorem PairsAt.swap {M : Mat u} {n S D : ℕ} {σ : HState} (h : PairsAt M n S D σ) :
    PairsAt (transp M) n D S σ := by
  obtain ⟨P, hP, h0, h1, h2⟩ := h
  refine ⟨P.map Prod.swap, hP.swap, by rw [h0, List.length_map], ?_, ?_⟩
  · rw [List.map_map]
    exact h2
  · rw [List.map_map]
    exact h1

/-- The rows give the pair form with the row indices in `S` and the entries in `ADJ`. -/
theorem RowsAt.pairsAt {M : Mat u} {OFF ADJ n S : ℕ} {σ : HState} (h : RowsAt M OFF ADJ σ)
    (hn : σ.var n = onesOn M univ) (hS : (rowPairs M).map Prod.fst <+: σ.arr S) :
    PairsAt M n S ADJ σ :=
  ⟨rowPairs M, pairsOf_rowPairs M, by rw [hn, (pairsOf_rowPairs M).length_eq], hS,
    by rw [map_snd_rowPairs]; exact h.adj⟩

/-! ### Frames of statements -/

/-- **The frame of a statement**: the variables outside `W` and the arrays outside `B` are
unchanged, every array keeps its length (a statement only stores; its scratch arrays are freed
again), the live arrays, the streams and the tape are unchanged. -/
structure Fr (W B : ℕ → Prop) (σ τ : HState) : Prop where
  var : ∀ x, ¬ W x → τ.var x = σ.var x
  arr : ∀ A, ¬ B A → τ.arr A = σ.arr A
  len : ∀ A, (τ.arr A).length = (σ.arr A).length
  live : τ.live = σ.live
  inp : τ.inp = σ.inp
  out : τ.out = σ.out
  tape : τ.tape = σ.tape
  head : τ.head = σ.head

namespace Fr

variable {W W' B B' : ℕ → Prop} {σ τ ρ : HState}

theorem refl (σ : HState) : Fr W B σ σ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem trans (h₁ : Fr W B σ τ) (h₂ : Fr W B τ ρ) : Fr W B σ ρ where
  var x hx := (h₂.var x hx).trans (h₁.var x hx)
  arr A hA := (h₂.arr A hA).trans (h₁.arr A hA)
  len A := (h₂.len A).trans (h₁.len A)
  live := h₂.live.trans h₁.live
  inp := h₂.inp.trans h₁.inp
  out := h₂.out.trans h₁.out
  tape := h₂.tape.trans h₁.tape
  head := h₂.head.trans h₁.head

theorem mono (h : Fr W B σ τ) (hW : ∀ x, W x → W' x) (hB : ∀ A, B A → B' A) : Fr W' B' σ τ where
  var x hx := h.var x fun h' => hx (hW x h')
  arr A hA := h.arr A fun h' => hA (hB A h')
  len := h.len
  live := h.live
  inp := h.inp
  out := h.out
  tape := h.tape
  head := h.head

theorem used (h : Fr W B σ τ) : τ.used = σ.used := by
  rw [HState.used, HState.used, h.live]
  exact usedOf_congr fun A _ => h.len A

/-- The frame as the frame `Ext` of the routine contracts. -/
theorem ext (h : Fr W B σ τ) : Ext W B [] 0 σ τ :=
  ⟨h.var, h.arr, by rw [h.live, List.nil_append], by rw [h.used, Nat.add_zero], h.out, h.tape,
    h.head⟩

theorem setVar (σ : HState) {x : ℕ} (hx : W x) (y : ℕ) : Fr W B σ (σ.setVar x y) where
  var z hz := by
    have hne : z ≠ x := fun e => hz (e ▸ hx)
    simp [hne]
  arr _ _ := rfl
  len _ := rfl
  live := rfl
  inp := rfl
  out := rfl
  tape := rfl
  head := rfl

end Fr

/-- The scratch arrays `e, …, e + E - 1` are dead and empty. -/
def Dead (e E : ℕ) (σ : HState) : Prop := ∀ i, i < E → e + i ∉ σ.live ∧ σ.arr (e + i) = []

theorem Dead.of_fr {W B : ℕ → Prop} {e E : ℕ} {σ τ : HState} (h : Dead e E σ)
    (hf : Fr W B σ τ) : Dead e E τ := fun i hi =>
  ⟨by rw [hf.live]; exact (h i hi).1, List.eq_nil_of_length_eq_zero (by
    rw [hf.len, (h i hi).2, List.length_nil])⟩

theorem Dead.mono {e E e' E' : ℕ} {σ : HState} (h : Dead e E σ) (h₁ : e ≤ e')
    (h₂ : e' + E' ≤ e + E) : Dead e' E' σ := fun i hi => by
  have := h (e' - e + i) (by omega)
  rwa [show e + (e' - e + i) = e' + i by omega] at this

/-- The live list after allocations. -/
macro "live_tac" : tactic => `(tactic| simp only [HState.alloc_live, List.mem_cons, not_or])

/-- **A scope inside a frame.** A scope over a dead, empty array: the frame of the body from
the state after the allocation gives the frame of the scope (the array is empty again after
it). -/
theorem wp_scope_fr {w A x N : ℕ} {s : Stmt} {σ : HState} {W B : ℕ → Prop}
    {Q : ℕ → HState → Prop} (hA : A ∉ σ.live) (h0 : σ.arr A = []) (hx : σ.var x = N)
    (hcap : σ.used + N < 2 ^ w)
    (h : WP w s (fun k τ => Q (k + N + 1) (τ.free A) ∧ Fr W B (σ.alloc A N) τ)
      (σ.alloc A N)) :
    WP w (.scope A x s) (fun k τ => Q k τ ∧ Fr W B σ τ) σ := by
  rw [wp_scope]
  refine ⟨hA, by rw [hx]; exact hcap, ?_⟩
  rw [hx]
  refine h.mono fun k τ ⟨hq, hf⟩ => ⟨hq, ?_⟩
  refine ⟨fun y hy => ?_, fun A' hA' => ?_, fun A' => ?_, ?_, hf.inp, hf.out, hf.tape, hf.head⟩
  · simp only [HState.free_var]
    exact hf.var y hy
  · simp only [HState.free_arr]
    split_ifs with e
    · rw [e, h0]
    · rw [hf.arr A' hA']
      simp [e]
  · simp only [HState.free_arr]
    split_ifs with e
    · rw [e, h0]
    · rw [hf.len A']
      simp [e]
  · simp [hf.live]

end Repr

end GraphLinear.BlocksMachine
