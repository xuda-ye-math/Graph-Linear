import GraphLinear.Routines.DenseRank
import GraphLinear.Routines.Peel
import GraphLinear.Routines.TapeDecode
import GraphLinear.Structured.Parse.Build
import GraphLinear.Structured.Runs

/-!
# The frames of the routines as `Ext`

Every routine of the library describes what it leaves unchanged by a structure of its own:
`Parse.Window` (the parsers), `Incidence.Built` (the incidence lists), `Tape.Decoded` (the call
of the tape program), `Peel.Peeled` (peeling), and `Keeps` with the live arrays and the used
cells (the sorting and ranking routines: `CSorted`, `Ranked`). Each of them is an instance of
the frame `Structured.Ext` of the contracts of routines with continuations, for its window of
variables, its set of arrays, its new live arrays and its new cells; conversely an `Ext` frame
with an unchanged input is a `Keeps` relation (`Ext.keeps`).
-/

namespace GraphLinear.Routines

open Machine Input Structured Structured.Incidence

variable {σ τ : HState} {V A : ℕ → Prop} {new : List ℕ} {e : ℕ}

/-- A `Keeps` relation with the live arrays and the used cells is an `Ext` frame. -/
theorem Keeps.ext (h : Keeps V A σ τ) (hl : τ.live = new ++ σ.live) (hu : τ.used = σ.used + e) :
    Ext V A new e σ τ where
  var := h.var
  arr := h.arr
  live := hl
  used := hu
  out := h.out
  tape := h.tape
  head := h.head

/-- An `Ext` frame with an unchanged input is a `Keeps` relation. -/
theorem _root_.GraphLinear.Structured.Ext.keeps (h : Ext V A new e σ τ) (hi : τ.inp = σ.inp) :
    Keeps V A σ τ where
  var := h.var
  arr := h.arr
  inp := hi
  out := h.out
  tape := h.tape
  head := h.head

/-- The frame of a parser: the variables `t, …, t + 11` and the array `a`. -/
theorem _root_.GraphLinear.Structured.Parse.Window.ext {t a : ℕ} (h : Parse.Window t a σ τ)
    (hu : τ.used = σ.used + e) : Ext (win t 0 12) (· = a) [a] e σ τ where
  var x hx := h.var x (by simp only [win] at hx; omega)
  arr := h.arr
  live := h.live
  used := hu
  out := h.out
  tape := h.tape
  head := h.head

/-- The frame of a parser after a complete presentation. -/
theorem _root_.GraphLinear.Structured.Parse.Parsed.ext {t a n : ℕ} {G : Graph n}
    {rest : List ℕ} (h : Parse.Parsed t a n G rest σ τ) :
    Ext (win t 0 12) (· = a) [a] (2 * edgeCount G) σ τ :=
  h.toWindow.ext h.used

/-- The frame of a parser after the cutoff fired. -/
theorem _root_.GraphLinear.Structured.Parse.Failed.ext {t a n B : ℕ}
    (h : Parse.Failed t a n B σ τ) : Ext (win t 0 12) (· = a) [a] (τ.arr a).length σ τ :=
  h.toWindow.ext h.used

/-- The frame of the incidence lists: the variables `t + 2, …, t + 8` and the arrays
`a + 1, a + 2, a + 3`. -/
theorem _root_.GraphLinear.Structured.Incidence.Built.ext {t a n : ℕ} {es : List (ℕ × ℕ)}
    (h : Built t a n es σ τ) :
    Ext (win t 2 9) (fun B => a + 1 ≤ B ∧ B ≤ a + 3) [a + 3, a + 2, a + 1]
      (2 * n + 2 * es.length + 1) σ τ where
  var x hx := h.var x (by simp only [win] at hx; omega)
  arr B hB := h.arr B (by omega) (by omega) (by omega)
  live := h.live
  used := by rw [h.used]; ring
  out := h.out
  tape := h.tape
  head := h.head

/-- The frame of the call of the tape program, from a blank tape with the head at `0`: the
variables `v + 1, …, v + 10` and the array `a + 4`. -/
theorem _root_.GraphLinear.Routines.Tape.Decoded.ext {v a u : ℕ} {π : Equiv.Perm (Fin u)}
    (h : Tape.Decoded v a u π σ τ) (hT : σ.tape = fun _ => false) (hh : σ.head = 0) :
    Ext (win v 1 11) (· = a + 4) [a + 4] u σ τ where
  var x hx := h.var x (by simp only [win] at hx; omega)
  arr := h.arr
  live := h.live
  used := h.used
  out := h.out
  tape := h.tape.trans hT.symm
  head := h.head.trans hh.symm

/-- The frame of peeling: the variables `t, …, t + 14` and the arrays `a, …, a + 3`. -/
theorem _root_.GraphLinear.Routines.Peel.Peeled.ext {t a O N n k : ℕ} {R : ℕ → List ℕ}
    (h : Peel.Peeled t a O N n k R σ τ) :
    Ext (win t 0 15) (fun B => a ≤ B ∧ B ≤ a + 3) [a + 3, a + 2, a + 1, a] (4 * n) σ τ where
  var x hx := h.var x (by simp only [win] at hx; omega)
  arr B hB := h.arr B (by omega) (by omega) (by omega) (by omega)
  live := h.live
  used := h.used
  out := h.out
  tape := h.tape
  head := h.head

/-- The frame of the stable counting sort: its scratch variables and the arrays `C`, `OUT`. -/
theorem CSorted.ext {t C OUT K : ℕ} {key : ℕ → ℕ} {l : List ℕ} (h : CSorted t C OUT K key l σ τ) :
    Ext (Scratch t) (fun B => B = C ∨ B = OUT) [C, OUT] (l.length + K) σ τ :=
  h.keeps.ext h.live (by rw [h.used]; ring)

/-- The frame of the dense ranks: the variables `t, …, t + 11`, the rank array and the work
arrays. -/
theorem Ranked.ext {t RK N : ℕ} {W : ℕ → Prop} {r : ℕ → ℕ} (h : Ranked t RK W N r σ τ) :
    Ext (ScanVars t) (fun B => B = RK ∨ W B) [RK] N σ τ :=
  h.keeps.ext h.live h.used

end GraphLinear.Routines
