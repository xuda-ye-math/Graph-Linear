import GraphLinear.NamingMachine.Lists
import GraphLinear.Dense.Invariants

/-!
# The invariants of the naming by sides on the word RAM

The naming runs inside the block of the dense branch (`Dense.Env`: variables `v, …, v + 199`,
arrays `d, …, d + 99`), from the incidence lists of `HasRows t a`. Its layout:

* variables: `v + 4` the flag, `v + 5` `ok`, `v + 6` the number of names, `v + 20` `N` (the
  order of the current side), `v + 21` the start of the side in `VS`, `v + 22` `|V₀|`,
  `v + 23` `N + 1`, `v + 24` `|U|`, `v + 25` the number of current cells, `v + 26`
  `L = ⌊log₂ N⌋`, `v + 27` the length of the schedule, `v + 28`, `v + 29` the pair `(h, r)`,
  `v + 30, …, v + 34` temporaries of the written code, `v + 35` the number of cells scanned by
  the prefix, `v + 36` `|S|`, `v + 37` the number of cells of `S`, `v + 38` `2^r`, `v + 40`
  the degree sum `D` of the batch, `v + 41` `nr`, `v + 42` `np`, `v + 43` `nr + 1`; the
  routines use `v + 40, …, v + 199` as scratch;
* arrays: `d` the sides, `d + 3` the names, `d + 4` the marks of the remaining vertices, `d + 7`
  the log; `d + 20` `VS`, `d + 21` `mB`, `d + 22` `mB0`, `d + 23` `um` (the unused set),
  `d + 24` `seen` (all of `n` cells); `d + 25` `QV` (the current cells, `N` cells), `d + 26`
  `QO` (their offsets, `N + 1` cells); `d + 27` `POW` (`2^k` for `k ≤ L`), `d + 28` `SCH` (the
  schedule as pairs, `2 L` cells); `d + 30, …, d + 99` scratch, dead and empty between the
  routines.

The invariants: the frame of a routine (`Frm`), the static facts (`Ins`), clean marks (`Clean`,
`CleanOff`, `UmIn`), the names written so far (`NamesAt`), the state of the naming procedure
(`StAtL`, `StAt`), the context of `Batches` (`BCtx`), the result of a prefix (`PrefAt`) and the
compared data of an earlier run (`RecIn`, `RefMode`).
-/

namespace GraphLinear.NamingMachine

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open Naming (sideOf sideSet schedule r₀)
open scoped Classical

variable {n : ℕ}

/-- The frame of a routine: variables in `V` and arrays in `As` may change; the live arrays, the
used cells, the streams, the tape and the lengths of all arrays are kept. -/
structure Frm (V As : ℕ → Prop) (σ τ : HState) : Prop where
  ext : Ext V As [] 0 σ τ
  inp : τ.inp = σ.inp
  len : ∀ B, (τ.arr B).length = (σ.arr B).length

namespace Frm

variable {V V' As As' : ℕ → Prop} {σ τ ρ : HState}

theorem refl (σ : HState) : Frm V As σ σ := ⟨Ext.refl σ, rfl, fun _ => rfl⟩

theorem trans (h₁ : Frm V As σ τ) (h₂ : Frm V' As' τ ρ) :
    Frm (fun x => V x ∨ V' x) (fun B => As B ∨ As' B) σ ρ :=
  ⟨h₁.ext.trans h₂.ext, h₂.inp.trans h₁.inp, fun B => (h₂.len B).trans (h₁.len B)⟩

theorem mono (h : Frm V As σ τ) (hV : ∀ x, V x → V' x) (hA : ∀ B, As B → As' B) :
    Frm V' As' σ τ :=
  ⟨h.ext.mono hV hA, h.inp, h.len⟩

theorem trans' (h₁ : Frm V As σ τ) (h₂ : Frm V As τ ρ) : Frm V As σ ρ :=
  (h₁.trans h₂).mono (fun _ h => h.elim id id) (fun _ h => h.elim id id)

/-- Assigning a variable of the frame. -/
theorem setVar (h : Frm V As σ τ) {x : ℕ} (hx : V x) (y : ℕ) : Frm V As σ (τ.setVar x y) :=
  ⟨⟨fun z hz => by
      have hne : z ≠ x := fun e => hz (e ▸ hx)
      simp only [HState.setVar_var, Function.update_of_ne hne]
      exact h.ext.var z hz, h.ext.arr, h.ext.live, h.ext.used, h.ext.out, h.ext.tape,
      h.ext.head⟩, h.inp, h.len⟩

end Frm

/-- The static facts inside the naming: the incidence lists, the separation of the block, the
word conditions, the edge list, the sides `d`, the array `VS`, `|V₀|`, the lengths of the
arrays the naming writes, the dead and empty scratch arrays `d + 30, …, d + 99`, and the free
cells: `r` cells reserved for later scopes and `100 (n + m + 1)` for every routine. -/
structure Ins (w t a v d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (r : ℕ)
    (σ : HState) : Prop where
  rows : HasRows t a n (Incidence.vals es) σ
  sep : Dense.Sep t a v d
  words : Dense.Words w n
  edges : IsEdgeList X es
  side : σ.arr d = sideTab X
  vs : σ.arr (d + 20) = sideOrder X
  v0 : σ.var (v + 22) = #(sideSet X 0)
  lenN : ∀ i, 21 ≤ i → i ≤ 24 → (σ.arr (d + i)).length = n
  lenNames : (σ.arr (d + 3)).length = n
  lenMarks : (σ.arr (d + 4)).length = n
  lenLog : (σ.arr (d + 7)).length = b n + 1
  scratch : ∀ i, 30 ≤ i → i < 100 → d + i ∉ σ.live
  dead : ∀ i, 30 ≤ i → i < 100 → σ.arr (d + i) = []
  cap : σ.used + r + 100 * (n + es.length + 1) < 2 ^ w

/-- The variables a routine of the naming may change: the flag, `ok`, the number of names and
the variables from `v + 20` on except `|V₀|`. -/
def RoutVar (v : ℕ) (x : ℕ) : Prop :=
  x = v + 4 ∨ x = v + 5 ∨ x = v + 6 ∨ v + 20 ≤ x ∧ x < v + 200 ∧ x ≠ v + 22

/-- The arrays a routine of the naming may change: the names, the marks, the log, the marks
`mB, …, seen`, the current cells, `POW`, `SCH` and the scratch arrays. -/
def RoutArr (d : ℕ) (B : ℕ) : Prop :=
  B = d + 3 ∨ B = d + 4 ∨ B = d + 7 ∨ d + 21 ≤ B ∧ B ≤ d + 28 ∨ d + 30 ≤ B ∧ B < d + 100

theorem Ins.of_frm {w t a v d n r : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {V As : ℕ → Prop} {σ τ : HState} (h : Ins w t a v d n X es r σ) (hf : Frm V As σ τ)
    (hV : ∀ x, V x → RoutVar v x) (hA : ∀ B, As B → RoutArr d B) :
    Ins w t a v d n X es r τ := by
  obtain ⟨hs1, hs2⟩ := h.sep
  have hv : ∀ x, ¬ RoutVar v x → τ.var x = σ.var x := fun x hx =>
    hf.ext.var x fun h' => hx (hV x h')
  have ha : ∀ B, ¬ RoutArr d B → τ.arr B = σ.arr B := fun B hB =>
    hf.ext.arr B fun h' => hB (hA B h')
  exact
    { rows := h.rows.congr (hv _ (by simp only [RoutVar]; omega))
        (hv _ (by simp only [RoutVar]; omega)) (hv _ (by simp only [RoutVar]; omega))
        (ha _ (by simp only [RoutArr]; omega)) (ha _ (by simp only [RoutArr]; omega))
        (ha _ (by simp only [RoutArr]; omega))
      sep := h.sep
      words := h.words
      edges := h.edges
      side := (ha _ (by simp only [RoutArr]; omega)).trans h.side
      vs := (ha _ (by simp only [RoutArr]; omega)).trans h.vs
      v0 := (hv _ (by simp only [RoutVar]; omega)).trans h.v0
      lenN := fun i h1 h2 => (hf.len _).trans (h.lenN i h1 h2)
      lenNames := (hf.len _).trans h.lenNames
      lenMarks := (hf.len _).trans h.lenMarks
      lenLog := (hf.len _).trans h.lenLog
      scratch := fun i h1 h2 => by rw [hf.ext.live]; exact h.scratch i h1 h2
      dead := fun i h1 h2 =>
        List.eq_nil_of_length_eq_zero (by rw [hf.len, h.dead i h1 h2]; rfl)
      cap := by rw [hf.ext.used]; exact h.cap }

theorem Ins.mono {w t a v d n r r' : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} {σ : HState}
    (h : Ins w t a v d n X es r σ) (hr : r' ≤ r) : Ins w t a v d n X es r' σ :=
  { h with cap := by have := h.cap; omega }

/-- The marks of the naming are zero (between two sides). -/
def Clean (d n : ℕ) (σ : HState) : Prop :=
  ∀ i, 21 ≤ i → i ≤ 24 → σ.arr (d + i) = List.replicate n 0

/-- The marks of the naming are zero outside the set `S` and `seen` is zero. -/
def CleanOff (d n : ℕ) (S : Finset (Fin n)) (σ : HState) : Prop :=
  (∀ i, 21 ≤ i → i ≤ 23 → (σ.arr (d + i)).length = n ∧
    ∀ x : Fin n, x ∉ S → (σ.arr (d + i))[x.val]? = some 0) ∧
    σ.arr (d + 24) = List.replicate n 0

/-- The marks `um` are zero outside `W`. -/
def UmIn (d : ℕ) (W : Finset (Fin n)) (σ : HState) : Prop :=
  ∀ x : Fin n, x ∉ W → (σ.arr (d + 23))[x.val]? = some 0

/-- The names `K` written so far: their number in `v + 6`, the first cells of `d + 3`, and the
marks of the vertices not named in `d + 4`. -/
structure NamesAt (v d : ℕ) (K : List (Fin n)) (σ : HState) : Prop where
  nn : σ.var (v + 6) = K.length
  names : (σ.arr (d + 3)).take K.length = K.map (·.val)
  marks : σ.arr (d + 4) = List.ofFn fun x : Fin n => if x ∈ K then 0 else 1

/-- The names and the sides give the input of the residual completion. -/
theorem NamesAt.named {v d : ℕ} {X : Graph n} {K : List (Fin n)} {σ : HState}
    (h : NamesAt v d K σ) (hd : σ.arr d = sideTab X) : Dense.Named v d ⟨K, sideOf X⟩ σ where
  nn := h.nn
  names := h.names
  marks := by
    rw [h.marks]
    congr 1
    funext x
    by_cases hx : x ∈ K <;> simp [Residual.rest, hx]
  cols := fun x _ => by
    rw [hd, sideTab, tab, List.getElem?_map, List.getElem?_range x.isLt]
    simp

/-- The state `st` of the naming procedure on the machine, with its cells given by the lists
`ls`: the marks of the unused set in `um`, its size in `v + 24`, the number of cells in
`v + 25`, the cells concatenated in `QV` and their offsets in `QO`. -/
structure StAtL (v d : ℕ) (st : Naming.State n) (ls : CellsL n) (σ : HState) : Prop where
  um : σ.arr (d + 23) = List.ofFn fun x : Fin n => if x ∈ st.U then 1 else 0
  nu : σ.var (v + 24) = #st.U
  wf : WF ls
  cells : toCells ls = st.Q
  nq : σ.var (v + 25) = ls.length
  qv : (σ.arr (d + 25)).take ls.flatten.length = cellVals ls
  qo : (σ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls)

/-- The state `st` on the machine, for some lists of its cells. -/
def StAt (v d : ℕ) (st : Naming.State n) (σ : HState) : Prop := ∃ ls, StAtL v d st ls σ

/-- The schedule as consecutive pairs (the array `SCH`). -/
def schedVals (N : ℕ) : List ℕ := (schedule N).flatMap fun p => [p.1, p.2]

/-- The context of a run of `Batches` with `N` vertices: `N`, `N + 1`, `L = ⌊log₂ N⌋`, the
threshold passed, the table of powers, the schedule and its length, the lengths of `QV`, `QO`. -/
structure BCtx (v d N : ℕ) (σ : HState) : Prop where
  vn : σ.var (v + 20) = N
  vn1 : σ.var (v + 23) = N + 1
  vl : σ.var (v + 26) = Nat.log 2 N
  large : r₀ < Nat.log 2 N / 16
  pow : σ.arr (d + 27) = tab (Nat.log 2 N + 1) (2 ^ ·)
  len : σ.var (v + 27) = (schedule N).length
  sch : (σ.arr (d + 28)).take (2 * (schedule N).length) = schedVals N
  lenSch : (σ.arr (d + 28)).length = 2 * Nat.log 2 N
  lenQV : (σ.arr (d + 25)).length = N
  lenQO : (σ.arr (d + 26)).length = N + 1

/-- The result of `Prefix(Q, h, r)` with the cells `ls` of `Q`: the batch `S` is the list of
the eligible cells among the first `jcut` cells; `jcut`, `|S|`, the number of cells of `S` and
`2^r` are in `v + 35`, …, `v + 38`. -/
structure PrefAt (v N r : ℕ) (ls : CellsL n) (S : Naming.Cells n) (σ : HState) : Prop where
  cut : σ.var (v + 35) ≤ ls.length
  batch : S = toCells (eligibleL N r (ls.take (σ.var (v + 35))))
  size : σ.var (v + 36) = Naming.size S
  cnt : σ.var (v + 37) = S.length
  pr : σ.var (v + 38) = 2 ^ r

/-- The compared data `R` of an earlier run in the block `vref`, `dref`: the flag in
`vref + 4`, the data in the cells `1`, `2` of the log `dref + 7`. -/
structure RecIn (vref dref : ℕ) (R : Option (ℕ × ℕ)) (σ : HState) : Prop where
  flag : σ.var (vref + 4) = if R.isSome then 1 else 0
  data : ∀ p : ℕ × ℕ, R = some p →
    (σ.arr (dref + 7))[1]? = some p.1 ∧ (σ.arr (dref + 7))[2]? = some p.2

/-- The two modes: the run records (the reference block is its own block and `R` its own
data), or it compares with the data of an earlier run in a separate block. -/
def RefMode (v d vref dref : ℕ) (X : Graph n) (R : Option (ℕ × ℕ)) (σ : HState) : Prop :=
  (vref = v ∧ dref = d ∧ R = Naming.sidesData X) ∨
    ((vref + 200 ≤ v ∨ v + 200 ≤ vref) ∧ (dref + 100 ≤ d ∨ d + 100 ≤ dref) ∧
      RecIn vref dref R σ)

end GraphLinear.NamingMachine
