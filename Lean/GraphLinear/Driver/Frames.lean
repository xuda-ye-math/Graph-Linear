import GraphLinear.Structured.Runs

/-!
# Frames and contracts of the driver of the combined algorithm

The driver composes routines whose scopes stay open while their continuations run, and whose
lists of new arrays are not known to the caller. This module collects the vocabulary for such
compositions:

* `Runs2 w r pre dec post postN cost`: the contract of a routine with two continuations, one
  for each outcome of a test of the routine;
* `Grows V As c σ τ`: a frame in which the new live arrays are only known to lie in the set
  `As` and the new cells are only bounded by `c`; an `Ext` frame whose new arrays lie in its
  set of arrays is such a frame (`Ext.grows`), and frames compose (`Grows.trans`);
* `Base S u σ`: every array outside the set `S` is dead and empty, at most `u` cells are used,
  the tape is blank and the head is at the origin; this is kept by a frame, with the set and
  the cells enlarged (`Base.grow`), and it holds in the start state (`Base.start`).
-/

namespace GraphLinear.Driver

open Machine Structured

variable {w : ℕ}

/-! ### Routines with two continuations -/

/-- **Contracts of routines with two continuations.** The routine `r` takes the continuation
`k` of the accepting case and the continuation `kN` of the declining case. Started in a state
`σ` with `pre σ`, it runs `kN` once from a state `τ` with `postN σ τ` when `dec σ`, and `k` once
from a state `τ` with `post σ τ` otherwise; in both cases it spends at most `cost σ` operations
itself. -/
def Runs2 (w : ℕ) (r : Stmt → Stmt → Stmt) (pre dec : HState → Prop)
    (post postN : HState → HState → Prop) (cost : HState → ℕ) : Prop :=
  ∀ (k kN : Stmt) (Q : ℕ → List ℕ → Prop) (σ : HState), CostAntitone Q → pre σ →
    (dec σ → ∀ τ, postN σ τ → WP w kN (fun c τ' => Q (cost σ + c) τ'.out) τ) →
    (¬ dec σ → ∀ τ, post σ τ → WP w k (fun c τ' => Q (cost σ + c) τ'.out) τ) →
    WP w (r k kN) (fun c τ' => Q c τ'.out) σ

/-- Weakening of a contract with two continuations. -/
theorem Runs2.mono {r : Stmt → Stmt → Stmt} {pre pre' dec dec' : HState → Prop}
    {post post' postN postN' : HState → HState → Prop} {cost cost' : HState → ℕ}
    (h : Runs2 w r pre dec post postN cost) (hpre : ∀ σ, pre' σ → pre σ)
    (hdec : ∀ σ, pre' σ → (dec' σ ↔ dec σ))
    (hpost : ∀ σ τ, pre' σ → ¬ dec σ → post σ τ → post' σ τ)
    (hpostN : ∀ σ τ, pre' σ → dec σ → postN σ τ → postN' σ τ)
    (hcost : ∀ σ, pre' σ → cost σ ≤ cost' σ) : Runs2 w r pre' dec' post' postN' cost' := by
  intro k kN Q σ hQ hp hN hk
  have hc := hcost σ hp
  refine h k kN Q σ hQ (hpre σ hp) (fun hd τ hτ => ?_) fun hd τ hτ => ?_
  · exact (hN ((hdec σ hp).2 hd) τ (hpostN σ τ hp hd hτ)).mono fun c τ' hq =>
      hQ _ _ _ (by omega) hq
  · exact (hk (fun h' => hd ((hdec σ hp).1 h')) τ (hpost σ τ hp hd hτ)).mono fun c τ' hq =>
      hQ _ _ _ (by omega) hq

/-! ### Frames with unknown new arrays -/

/-- The frame of a routine whose new live arrays are only known to lie in `As`: the variables
outside `V` and the arrays outside `As` are unchanged, an array outside `As` is live after the
routine only if it was live before, at most `c` cells are added, and the streams and the tape
are unchanged. -/
structure Grows (V As : ℕ → Prop) (c : ℕ) (σ τ : HState) : Prop where
  var : ∀ x, ¬ V x → τ.var x = σ.var x
  arr : ∀ B, ¬ As B → τ.arr B = σ.arr B
  live : ∀ B, ¬ As B → B ∈ τ.live → B ∈ σ.live
  used : τ.used ≤ σ.used + c
  inp : τ.inp = σ.inp
  out : τ.out = σ.out
  tape : τ.tape = σ.tape
  head : τ.head = σ.head

/-- An `Ext` frame that keeps the input and whose new arrays lie in its set of arrays. -/
theorem _root_.GraphLinear.Structured.Ext.grows {V As : ℕ → Prop} {new : List ℕ} {e c : ℕ}
    {σ τ : HState} (h : Ext V As new e σ τ) (hi : τ.inp = σ.inp) (hn : ∀ B ∈ new, As B)
    (he : e ≤ c) : Grows V As c σ τ where
  var := h.var
  arr := h.arr
  live B hB hl := by
    rw [h.live, List.mem_append] at hl
    exact hl.resolve_left fun h' => hB (hn B h')
  used := by rw [h.used]; omega
  inp := hi
  out := h.out
  tape := h.tape
  head := h.head

namespace Grows

variable {V V' As As' : ℕ → Prop} {c c' : ℕ} {σ τ ρ : HState}

theorem refl (σ : HState) : Grows V As 0 σ σ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h, le_rfl, rfl, rfl, rfl, rfl⟩

theorem trans (h₁ : Grows V As c σ τ) (h₂ : Grows V' As' c' τ ρ) :
    Grows (fun x => V x ∨ V' x) (fun B => As B ∨ As' B) (c + c') σ ρ where
  var x hx := (h₂.var x fun h => hx (Or.inr h)).trans (h₁.var x fun h => hx (Or.inl h))
  arr B hB := (h₂.arr B fun h => hB (Or.inr h)).trans (h₁.arr B fun h => hB (Or.inl h))
  live B hB hl := h₁.live B (fun h => hB (Or.inl h)) (h₂.live B (fun h => hB (Or.inr h)) hl)
  used := by have := h₁.used; have := h₂.used; omega
  inp := h₂.inp.trans h₁.inp
  out := h₂.out.trans h₁.out
  tape := h₂.tape.trans h₁.tape
  head := h₂.head.trans h₁.head

theorem mono (h : Grows V As c σ τ) (hV : ∀ x, V x → V' x) (hA : ∀ B, As B → As' B)
    (hc : c ≤ c') : Grows V' As' c' σ τ where
  var x hx := h.var x fun h' => hx (hV x h')
  arr B hB := h.arr B fun h' => hB (hA B h')
  live B hB := h.live B fun h' => hB (hA B h')
  used := h.used.trans (by omega)
  inp := h.inp
  out := h.out
  tape := h.tape
  head := h.head

/-- An array outside the frame that was dead stays dead. -/
theorem not_live (h : Grows V As c σ τ) {B : ℕ} (hB : ¬ As B) (hl : B ∉ σ.live) :
    B ∉ τ.live :=
  fun h' => hl (h.live B hB h')

end Grows

/-! ### The untouched part of the memory -/

/-- Every array outside `S` is dead and empty, at most `u` cells are used, the tape is blank
and the head is at the origin. -/
structure Base (S : ℕ → Prop) (u : ℕ) (σ : HState) : Prop where
  fresh : ∀ B, ¬ S B → B ∉ σ.live ∧ σ.arr B = []
  used : σ.used ≤ u
  tape : σ.tape = fun _ => false
  head : σ.head = 0

namespace Base

variable {S S' V As : ℕ → Prop} {u u' c : ℕ} {σ τ : HState}

/-- The start state. -/
theorem start (inp : List ℕ) : Base (fun _ => False) 0 (HState.start inp) :=
  ⟨fun _ _ => ⟨by simp, rfl⟩, by simp, rfl, rfl⟩

theorem mono (h : Base S u σ) (hS : ∀ B, S B → S' B) (hu : u ≤ u') : Base S' u' σ :=
  ⟨fun B hB => h.fresh B fun h' => hB (hS B h'), h.used.trans hu, h.tape, h.head⟩

/-- A frame keeps the untouched part of the memory, outside its arrays. -/
theorem grow (h : Base S u σ) (g : Grows V As c σ τ) :
    Base (fun B => S B ∨ As B) (u + c) τ where
  fresh B hB := by
    have h1 := h.fresh B fun h' => hB (Or.inl h')
    have h2 : ¬ As B := fun h' => hB (Or.inr h')
    exact ⟨g.not_live h2 h1.1, (g.arr B h2).trans h1.2⟩
  used := by have := g.used; have := h.used; omega
  tape := g.tape.trans h.tape
  head := g.head.trans h.head

/-- A frame keeps the untouched part of the memory; the set and the cells are given. -/
theorem grow' (h : Base S u σ) (g : Grows V As c σ τ) (hS : ∀ B, S B ∨ As B → S' B)
    (hu : u + c ≤ u') : Base S' u' τ :=
  (h.grow g).mono hS hu

theorem not_live (h : Base S u σ) {B : ℕ} (hB : ¬ S B) : B ∉ σ.live := (h.fresh B hB).1

theorem arr_nil (h : Base S u σ) {B : ℕ} (hB : ¬ S B) : σ.arr B = [] := (h.fresh B hB).2

end Base

end GraphLinear.Driver
