import GraphLinear.Pilot.Code
import GraphLinear.Scales

/-!
# The layout of the dense branch and the frame of its stages

The dense branch on a graph `X` uses the block of variables `v, …, v + 199` and the block of
arrays `d, …, d + 99`; the incidence lists of `X` are those of `Incidence.build t a`
(`Pilot.HasRows t a`), outside these blocks (`Sep`).

Variables: `v` = `b n`; `v + 1` = `ℓ n`; `v + 2` = `b n + 1`; `v + 3` = `n + 1`; `v + 4` = the
success flag of the selection; `v + 5` = the result `ok` of the last check; `v + 6` = the number
of names; `v + 7` = the number of active vertices; `v + 8` = the step counter; `v + 9` = the
number of residual components; `v + 10, …, v + 19` = the drivers of the loops (`v + 10` the
scale, `v + 11` the result of a test, `v + 12` the loop flag, `v + 13` and `v + 14`
temporaries); `v + 20, …, v + 199` = the scratch variables of the stages.

Arrays, all allocated once: `d` = the colouring of the selection phase, later the colours on
the remaining vertices (`n` cells); `d + 1` = the output of a refinement; `d + 2` = the
indicator of the selected set; `d + 3` = the names; `d + 4` = the codes of the active vertices,
later the marks of the remaining vertices; `d + 5` = the active vertices; `d + 6` = their
colours; `d + 7` = the sizes of the active sets (`b n + 1` cells); `d + 8` = the table of the
component histogram (`n + 1` cells); `d + 9` = the labelling; `d + 10` = the global colours;
`d + 11` = the component of each remaining vertex; `d + 12` = the remaining vertices, component
by component; `d + 13` = the offsets of the components (`n + 1` cells); `d + 20, …, d + 99` =
the scratch arrays of the stages, dead and empty between the stages.

`Env` is the static environment of the stages and `Fr` their frame; a stage keeps the
environment (`Env.of_fr`).
-/

namespace GraphLinear.Dense

open Scales Structured Pilot

variable {n : ℕ}

/-- The block of the branch is separated from the variables and arrays of the incidence
lists. -/
def Sep (t a v d : ℕ) : Prop := (t + 5 ≤ v ∨ v + 200 ≤ t) ∧ (a + 4 ≤ d ∨ d + 100 ≤ a)

/-- The word conditions of the branch: the constant `10¹⁰` of the size test, four times a
product of two numbers up to `n + 2` (which covers `4 m`, the products `n · deg` and the
squares of the scales), and the start scale `ℓ⁶` are words. -/
def Words (w n : ℕ) : Prop :=
  10 ^ 10 < 2 ^ w ∧ 4 * ((n + 2) * (n + 2)) < 2 ^ w ∧ ℓ n ^ 6 < 2 ^ w

/-- The static environment of the stages: the incidence lists, the scales, the allocated arrays
of the block with their lengths, the dead and empty scratch arrays, the blank tape and the free
cells (`200 (n + m + 1)` for the stages, `n²` for the adjacency table of a residual component
and `M` for its local call). -/
structure Env (w M t a v d n : ℕ) (es : List (ℕ × ℕ)) (σ : HState) : Prop where
  rows : HasRows t a n es σ
  sep : Sep t a v d
  vb : σ.var v = b n
  vl : σ.var (v + 1) = ℓ n
  vb1 : σ.var (v + 2) = b n + 1
  vn1 : σ.var (v + 3) = n + 1
  len : ∀ i, i < 13 → i ≠ 7 → i ≠ 8 → (σ.arr (d + i)).length = n
  lenLog : (σ.arr (d + 7)).length = b n + 1
  lenHist : (σ.arr (d + 8)).length = n + 1
  lenOff : (σ.arr (d + 13)).length = n + 1
  scratch : ∀ i, 20 ≤ i → i < 100 → d + i ∉ σ.live
  dead : ∀ i, 20 ≤ i → i < 100 → σ.arr (d + i) = []
  tape : σ.tape = fun _ => false
  head : σ.head = 0
  cap : σ.used + 200 * (n + es.length + 1) + n * n + M < 2 ^ w

/-- The frame of a stage: it changes only the variables `v + lo, …, v + 199` and the arrays of
the block (the array `d + 7` of the sizes only when `L` holds), keeps the lengths of all arrays,
the live arrays, the used cells, the streams and the tape. -/
structure Fr (lo : ℕ) (L : Prop) (v d : ℕ) (σ τ : HState) : Prop where
  ext : Ext (win v lo 200) (fun B => d ≤ B ∧ B < d + 100 ∧ (L ∨ B ≠ d + 7)) [] 0 σ τ
  inp : τ.inp = σ.inp
  len : ∀ B, (τ.arr B).length = (σ.arr B).length

namespace Fr

variable {lo lo' : ℕ} {L L' : Prop} {v d : ℕ} {σ τ ρ : HState}

theorem refl (lo : ℕ) (L : Prop) (v d : ℕ) (σ : HState) : Fr lo L v d σ σ :=
  ⟨Ext.refl σ, rfl, fun _ => rfl⟩

theorem mono (h : Fr lo L v d σ τ) (hlo : lo' ≤ lo) (hL : L → L') : Fr lo' L' v d σ τ :=
  ⟨h.ext.mono (fun x hx => by simp only [win] at hx ⊢; omega)
    (fun B hB => ⟨hB.1, hB.2.1, hB.2.2.imp hL id⟩), h.inp, h.len⟩

theorem trans (h₁ : Fr lo L v d σ τ) (h₂ : Fr lo L v d τ ρ) : Fr lo L v d σ ρ :=
  ⟨(h₁.ext.trans h₂.ext).mono (fun _ hx => hx.elim id id) (fun _ hB => hB.elim id id),
    h₂.inp.trans h₁.inp, fun B => (h₂.len B).trans (h₁.len B)⟩

/-- Assigning a variable of the window keeps a frame. -/
theorem setVar (h : Fr lo L v d σ τ) {i : ℕ} (hi : lo ≤ i) (hi' : i < 200) (y : ℕ) :
    Fr lo L v d σ (τ.setVar (v + i) y) where
  ext :=
    { var := fun x hx => by
        have hne : x ≠ v + i := fun e => hx (by simp only [win]; omega)
        simp only [HState.setVar_var, Function.update_of_ne hne]
        exact h.ext.var x hx
      arr := h.ext.arr
      live := h.ext.live
      used := h.ext.used
      out := h.ext.out
      tape := h.ext.tape
      head := h.ext.head }
  inp := h.inp
  len := h.len

/-- Replacing the array of the sizes by a list of the same length keeps a frame that may write
it. -/
theorem setLog (h : Fr lo True v d σ τ) {l : List ℕ} (hl : l.length = (τ.arr (d + 7)).length) :
    Fr lo True v d σ (τ.setArr (d + 7) l) where
  ext :=
    { var := h.ext.var
      arr := fun B hB => by
        have hne : B ≠ d + 7 := fun e => hB ⟨by omega, by omega, Or.inl trivial⟩
        simp only [HState.setArr_arr, hne, ↓reduceIte]
        exact h.ext.arr B hB
      live := h.ext.live
      used := by rw [HState.used_setArr _ hl]; exact h.ext.used
      out := h.ext.out
      tape := h.ext.tape
      head := h.ext.head }
  inp := h.inp
  len := fun B => by
    simp only [HState.setArr_arr]
    split_ifs with e
    · rw [hl, e, h.len]
    · exact h.len B

end Fr

/-- A frame inside the block of the branch that keeps the lengths is a frame of a stage. -/
theorem Fr.of_ext {lo v d : ℕ} {L : Prop} {σ τ : HState} {V As : ℕ → Prop}
    (he : Ext V As [] 0 σ τ) (hV : ∀ x, V x → win v lo 200 x)
    (hA : ∀ B, As B → d ≤ B ∧ B < d + 100 ∧ (L ∨ B ≠ d + 7)) (hi : τ.inp = σ.inp)
    (hlen : ∀ B, (τ.arr B).length = (σ.arr B).length) : Fr lo L v d σ τ :=
  ⟨he.mono hV hA, hi, hlen⟩


/-- A stage keeps the environment. -/
theorem Env.of_fr {w M t a v d n lo : ℕ} {L : Prop} {es : List (ℕ × ℕ)} {σ τ : HState}
    (h : Env w M t a v d n es σ) (hf : Fr lo L v d σ τ) (hlo : 4 ≤ lo) :
    Env w M t a v d n es τ := by
  obtain ⟨hs1, hs2⟩ := h.sep
  have hv : ∀ x, (x < v + 4 ∨ v + 200 ≤ x) → τ.var x = σ.var x := fun x hx =>
    hf.ext.var x (by simp only [win]; omega)
  have ha : ∀ B, (B < d ∨ d + 100 ≤ B) → τ.arr B = σ.arr B := fun B hB =>
    hf.ext.arr B (by omega)
  exact
    { rows := h.rows.congr (hv _ (by omega)) (hv _ (by omega)) (hv _ (by omega))
        (ha _ (by omega)) (ha _ (by omega)) (ha _ (by omega))
      sep := h.sep
      vb := (hv _ (by omega)).trans h.vb
      vl := (hv _ (by omega)).trans h.vl
      vb1 := (hv _ (by omega)).trans h.vb1
      vn1 := (hv _ (by omega)).trans h.vn1
      len := fun i h1 h2 h3 => (hf.len _).trans (h.len i h1 h2 h3)
      lenLog := (hf.len _).trans h.lenLog
      lenHist := (hf.len _).trans h.lenHist
      lenOff := (hf.len _).trans h.lenOff
      scratch := fun i h1 h2 => by rw [hf.ext.live]; exact h.scratch i h1 h2
      dead := fun i h1 h2 =>
        List.eq_nil_of_length_eq_zero (by rw [hf.len, h.dead i h1 h2]; rfl)
      tape := hf.ext.tape.trans h.tape
      head := hf.ext.head.trans h.head
      cap := by rw [hf.ext.used]; exact h.cap }

end GraphLinear.Dense
