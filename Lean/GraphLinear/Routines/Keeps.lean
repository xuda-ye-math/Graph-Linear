import GraphLinear.Structured.Arrays

/-!
# What a routine leaves unchanged

`Keeps V A σ τ`: the state `τ` agrees with `σ` on every variable outside the set `V`, on every
array outside the set `A`, on the two streams and on the tape. A run of a statement that assigns
only variables in `V`, writes only arrays in `A` and neither reads, prints nor uses the tape
keeps everything else (`Frame.keeps`); the relation composes along sequences of such statements
(`Keeps.trans`) and weakens to larger sets (`Keeps.mono`). The list of live arrays is not part
of the relation, since a routine with scoped arrays runs its continuation with more live arrays.
-/

namespace GraphLinear.Routines

open Structured

/-- `τ` agrees with `σ` outside the variables `V` and the arrays `A`. -/
structure Keeps (V A : ℕ → Prop) (σ τ : HState) : Prop where
  var : ∀ x, ¬ V x → τ.var x = σ.var x
  arr : ∀ B, ¬ A B → τ.arr B = σ.arr B
  inp : τ.inp = σ.inp
  out : τ.out = σ.out
  tape : τ.tape = σ.tape
  head : τ.head = σ.head

namespace Keeps

variable {V A V' A' : ℕ → Prop} {σ τ ρ : HState}

theorem refl (σ : HState) : Keeps V A σ σ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem trans (h₁ : Keeps V A σ τ) (h₂ : Keeps V A τ ρ) : Keeps V A σ ρ where
  var x hx := (h₂.var x hx).trans (h₁.var x hx)
  arr B hB := (h₂.arr B hB).trans (h₁.arr B hB)
  inp := h₂.inp.trans h₁.inp
  out := h₂.out.trans h₁.out
  tape := h₂.tape.trans h₁.tape
  head := h₂.head.trans h₁.head

theorem mono (h : Keeps V A σ τ) (hV : ∀ x, V x → V' x) (hA : ∀ B, A B → A' B) :
    Keeps V' A' σ τ where
  var x hx := h.var x fun h' => hx (hV x h')
  arr B hB := h.arr B fun h' => hB (hA B h')
  inp := h.inp
  out := h.out
  tape := h.tape
  head := h.head

/-- Assigning a variable of `V` keeps the rest. -/
theorem setVar (h : Keeps V A σ τ) {x : ℕ} (hx : V x) (v : ℕ) : Keeps V A σ (τ.setVar x v) where
  var y hy := by
    have hne : y ≠ x := by rintro rfl; exact hy hx
    simp only [HState.setVar_apply, hne, ↓reduceIte]
    exact h.var y hy
  arr := h.arr
  inp := h.inp
  out := h.out
  tape := h.tape
  head := h.head

/-- Replacing an array of `A` keeps the rest. -/
theorem setArr (h : Keeps V A σ τ) {B : ℕ} (hB : A B) (L : List ℕ) :
    Keeps V A σ (τ.setArr B L) where
  var := h.var
  arr C hC := by
    have hne : C ≠ B := by rintro rfl; exact hC hB
    simp only [HState.setArr_arr, hne, ↓reduceIte]
    exact h.arr C hC
  inp := h.inp
  out := h.out
  tape := h.tape
  head := h.head

/-- Allocating an array of `A` keeps the rest. -/
theorem alloc (h : Keeps V A σ τ) {B : ℕ} (hB : A B) (e : ℕ) : Keeps V A σ (τ.alloc B e) where
  var := h.var
  arr C hC := by
    have hne : C ≠ B := by rintro rfl; exact hC hB
    simp only [HState.alloc_arr, hne, ↓reduceIte]
    exact h.arr C hC
  inp := h.inp
  out := h.out
  tape := h.tape
  head := h.head

/-- Releasing an array of `A` keeps the rest. -/
theorem free (h : Keeps V A σ τ) {B : ℕ} (hB : A B) : Keeps V A σ (τ.free B) where
  var := h.var
  arr C hC := by
    have hne : C ≠ B := by rintro rfl; exact hC hB
    simp only [HState.free_arr, hne, ↓reduceIte]
    exact h.arr C hC
  inp := h.inp
  out := h.out
  tape := h.tape
  head := h.head

end Keeps

variable {w : ℕ}

/-- A run of a statement that assigns only variables in `V`, writes only arrays in `A`, and
neither reads, prints nor uses the tape, keeps everything else. -/
theorem _root_.GraphLinear.Structured.Frame.keeps {V A : ℕ → Prop} {s : Stmt} {σ τ : HState}
    (hf : Frame s σ τ)
    (hV : ∀ x, s.Assigns x → V x) (hA : ∀ B, s.Writes B → A B) (hr : ¬ s.Reads)
    (hp : ¬ s.Prints) (hm : ¬ s.Moves) : Keeps V A σ τ where
  var x hx := hf.var x fun h => hx (hV x h)
  arr B hB := hf.arr B fun h => hB (hA B h)
  inp := hf.inp hr
  out := hf.out hp
  tape := (hf.tape hm).1
  head := (hf.tape hm).2

end GraphLinear.Routines
