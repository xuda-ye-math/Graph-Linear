import GraphLinear.PhasesMachine.Words
import GraphLinear.PhasesMachine.Local
import GraphLinear.BlocksMachine.Contracts
import GraphLinear.Dense.Layout

/-!
# The layout and the invariants of the phases

The new second procedure runs inside the block of the driver: the variables `v, …, v + 5999`
and the arrays `d, …, d + 1999` (`DriverV2.SecondSpecV`); the working graph `X` is given by its
incidence lists `Pilot.HasRows t a` (`n` in `t`, `2 m` in `t + 1`, `1` in `t + 4`).

**The naming part** is the block of the dense branch at `v`, `d` (`Dense.Env`): `v` = `b n`,
`v + 1` = `ℓ n`, `v + 2` = `b n + 1`, `v + 3` = `n + 1`, `v + 4` the flag of the naming (the
flag of `DriverV2.SecondPostV`), `v + 5` `ok`, `v + 6` the number of names, `v + 20, …,
v + 199` scratch of the naming and of `Dense.compStage`; the arrays `d, …, d + 13`: `d` the
sides, `d + 3` the names, `d + 4` the marks of the unnamed vertices, `d + 7` the log of the
naming (`1`, then `Naming.sidesData` in the cells `1`, `2`), `d + 8` the histogram table of
`Dense.compStage` (not used further), `d + 9` the labelling `π` (`n` cells, the output of
`SecondPostV`), `d + 10` `Residual.sigRank X I`, `d + 11, …, d + 13` the residual components
of `Dense.compStage` (not used); `d + 20, …, d + 99` scratch.

**Variables of the phases**: `v + 200` `pos` (the length of the phase log written so far),
`v + 201` the phase `i`, `v + 202` `off` (the running offset of the labelling,
`|names| + |V \ S_i|`), `v + 203` the loop flag, `v + 204` the constant `1`, `v + 205, …,
v + 207` temporaries, `v + 208` `r` (the order of the removed set), `v + 209` `2 m_R`,
`v + 210` `4 m`, `v + 211` `8 m`, `v + 212` `logCap n`, `v + 214` the number of components.
**The stage block** `vS = v + 1000` of the block operations: `vS` = `u`, `vS + 1` = `h`,
`vS + 2` = `t = 2 ^ i`, `vS + 3` the ones of the output of a stage; `vS + 5, …, vS + 199` their
scratch. The scratch variables of the routines of the phases: `v + 1200, …, v + 1399`. The
local run: incidence variables `v + 2000, …, v + 2011`, dense block `v + 2200, …, v + 2399`.

**Arrays of the phases** (capacity arrays, allocated once after a successful naming; the data
are prefixes): `d + 100` `LOG` (`logCap n` cells, the phase words), `d + 101` `ORIG` (the
active set in increasing order), `d + 102` `COL` (the compressed colours), `d + 103` `COL2`
(the last colours), `d + 104`, `d + 105` `OFFA`, `ADJA` (`n + 1`, `4 m` cells: the rows of the
compact fixed matrix), `d + 106`, `d + 107` `OFFE`, `ADJE` (`n + 1`, `8 m`: the rows of the cut
matrix), `d + 108` `CID` (the component of every point), `d + 109` `COFF` (the offsets of the
components), `d + 110` `CL` (the points, component by component), `d + 111` `RL` (the removed
points), `d + 112` `RCOL` (the colours of the local instance), `d + 113` `EDG` (`8 m`: its edge
list), `d + 114`, `d + 115` `OFFJ`, `ADJJ` (`n + 1`, `2 m`: the rows of `J`), `d + 116, …,
d + 118` the colours of the three rounds; every other one has `n` cells. Scratch arrays:
`d + 200, …, d + 279` the stages, `d + 300, …, d + 399` the routines of the phases,
`d + 400, …, d + 403` the incidence arrays and `d + 500, …, d + 599` the dense block of the
local run (its labelling in `d + 509`). The reference block of the comparison mode is `vref`,
`dref`: the flag in `vref + 4`, the data of the naming in `dref + 7`, the phase words of the
first graph in `dref + 100`.

`PCtx` is the static context of the phases, `PInst` the compact instance of phase `i` in the
block, `PSt` the state before phase `i` and `PAt` the loop invariant.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Phases Scales Input Pilot
open scoped Classical

variable {n : ℕ}

/-- The two modes of the phases: the reference log is the own log, or the log of a first graph
in a separate block, which holds its phase words `phaseWords (b n) DG`. -/
def PMode (v d vref dref n : ℕ) (DG : RunData) (σ : HState) : Prop :=
  (vref = v ∧ dref = d) ∨
    ((vref + 6000 ≤ v ∨ v + 6000 ≤ vref) ∧ (dref + 2000 ≤ d ∨ d + 2000 ≤ dref) ∧
      phaseWords (b n) DG <+: σ.arr (dref + 100) ∧ (σ.arr (dref + 100)).length = logCap n)

/-- The free cells that the phases need beyond the allocated capacity arrays: the stages
(`80 (u + h + 1)`), the new routines (`300 (n + 8 m + 1)`), the local run (`200 (r + m_R + 1) +
r² + M` and its arrays). -/
def phaseCells (n m M : ℕ) : ℕ := 2000 * (n + m + 1) + n * n + M

/-- **The static context of the phases**: what every routine of the phases keeps. -/
structure PCtx (w M t v d vref dref n m : ℕ) (DG : RunData) (σ : HState) : Prop where
  /-- The word conditions. -/
  words : Dense.Words w n
  /-- The mode. -/
  mode : PMode v d vref dref n DG σ
  /-- The constants: `b n` in `v`, `n + 1` in `v + 3`, `1` in `v + 204`, `n` in `t`. -/
  bn : σ.var v = b n
  n1 : σ.var (v + 3) = n + 1
  one : σ.var (v + 204) = 1
  tn : σ.var t = n
  /-- The lengths of the labelling and of the capacity arrays. -/
  lenOut : (σ.arr (d + 9)).length = n
  lenLog : (σ.arr (d + 100)).length = logCap n
  lenN : ∀ i ∈ [101, 102, 103, 108, 110, 111, 112, 116, 117, 118],
    (σ.arr (d + i)).length = n
  lenN1 : ∀ i ∈ [104, 106, 109, 114], (σ.arr (d + i)).length = n + 1
  lenA : (σ.arr (d + 105)).length = 4 * m
  lenE : (σ.arr (d + 107)).length = 8 * m
  lenEdg : (σ.arr (d + 113)).length = 8 * m
  lenJ : (σ.arr (d + 115)).length = 2 * m
  /-- The scratch arrays are dead and empty. -/
  dead : Dead (d + 200) 400 σ
  /-- A blank tape (the local calls need it). -/
  tape : σ.tape = fun _ => false
  head : σ.head = 0
  /-- The free cells. -/
  cap : σ.used + phaseCells n m M < 2 ^ w

variable (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop)

/-- **The compact instance of phase `i`** in the block: `u` and `h` in the stage block, the
rows of `matC` in `OFFA`, `ADJA`, the colours `colC` in `COL`, the active set `origL` in
`ORIG`. -/
structure PInst (v d : ℕ) (X : Graph n) (I : Residual.Input n) (i : ℕ) (σ : HState) :
    Prop where
  vu : σ.var (v + 1000) = uC (matOf X I) (stateOf X I) i
  vh : σ.var (v + 1001) = onesOn (matC (matOf X I) (stateOf X I) i) univ
  rows : RowsAt (matC (matOf X I) (stateOf X I) i) (d + 104) (d + 105) σ
  col : ColAt (colC (matOf X I) (stateOf X I) i) (d + 102) σ
  orig : origL (matOf X I) (stateOf X I) i <+: σ.arr (d + 101)

/-- **The state before phase `i`** (without the counters): the compact instance of phase `i`,
the log of the phases before `i` (equal to the reference words), the running offset and the
labelling of the vertices removed before `i`, and `ok = 1`. -/
structure PSt (v d : ℕ) (X : Graph n) (I : Residual.Input n) (DX DG : RunData) (i : ℕ)
    (σ : HState) : Prop where
  inst : PInst v d X I i σ
  pos : σ.var (v + 200) = (phaseWords i DX).length
  log : phaseWords i DX <+: σ.arr (d + 100)
  agree : ∀ i' < i, turnWords DX i' = turnWords DG i'
  off : σ.var (v + 202) =
    I.names.length + #((stateOf X I).act \ actAt (matOf X I) (stateOf X I) i)
  out : ∃ g : Fin n → ℕ, σ.arr (d + 9) = List.ofFn g ∧ OutAt lc X I i g
  ok : σ.var (v + 5) = 1

/-- **The loop invariant when no test failed**: the state before phase `i` with the counters
`i` (`v + 201`) and `t = 2^i` (`v + 1002`). -/
def PAt (v d : ℕ) (X : Graph n) (I : Residual.Input n) (DX DG : RunData) (i : ℕ)
    (σ : HState) : Prop :=
  PSt lc v d X I DX DG i σ ∧ σ.var (v + 201) = i ∧ σ.var (v + 1002) = 2 ^ i

theorem PCtx.of_fr {w M t v d vref dref n m : ℕ} {DG : RunData} {σ τ : HState}
    {W B : ℕ → Prop} (h : PCtx w M t v d vref dref n m DG σ) (hf : Fr W B σ τ)
    (hW : ¬ W v ∧ ¬ W (v + 3) ∧ ¬ W (v + 204) ∧ ¬ W t)
    (hB : ∀ X, B X → d ≤ X ∧ X < d + 2000) : PCtx w M t v d vref dref n m DG τ where
  words := h.words
  mode := by
    rcases h.mode with h' | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h'
    · have e : τ.arr (dref + 100) = σ.arr (dref + 100) :=
        hf.arr _ fun hb => by have := hB _ hb; omega
      exact Or.inr ⟨h1, h2, e ▸ h3, e ▸ h4⟩
  bn := (hf.var _ hW.1).trans h.bn
  n1 := (hf.var _ hW.2.1).trans h.n1
  one := (hf.var _ hW.2.2.1).trans h.one
  tn := (hf.var _ hW.2.2.2).trans h.tn
  lenOut := (hf.len _).trans h.lenOut
  lenLog := (hf.len _).trans h.lenLog
  lenN := fun i hi => (hf.len _).trans (h.lenN i hi)
  lenN1 := fun i hi => (hf.len _).trans (h.lenN1 i hi)
  lenA := (hf.len _).trans h.lenA
  lenE := (hf.len _).trans h.lenE
  lenEdg := (hf.len _).trans h.lenEdg
  lenJ := (hf.len _).trans h.lenJ
  dead := Dead.of_fr h.dead hf
  tape := hf.tape.trans h.tape
  head := hf.head.trans h.head
  cap := by rw [hf.used]; exact h.cap

theorem rowsAt_cast {u u' : ℕ} {M : Mat u} {K : Finset (Fin u)} (h : #K = u') {OFF ADJ : ℕ}
    {σ : HState} (hr : RowsAt (compressMat M K rfl) OFF ADJ σ) :
    RowsAt (compressMat M K h) OFF ADJ σ := by
  subst h
  exact hr

theorem onesOn_cast {u u' : ℕ} {M : Mat u} {K : Finset (Fin u)} (h : #K = u') :
    onesOn (compressMat M K h) univ = onesOn (compressMat M K rfl) univ := by
  subst h
  rfl

theorem colAt_cast {u u' : ℕ} {K : Finset (Fin u)} (h : #K = u') (F : Fin u → ℕ) {C : ℕ}
    {σ : HState} (hc : ColAt (fun b : Fin #K => F (K.orderEmbOfFin rfl b)) C σ) :
    ColAt (fun b : Fin u' => F (K.orderEmbOfFin h b)) C σ := by
  subst h
  exact hc

/-- The variables of the block that the phases may assign (not the scales, the flag of the
naming: `v + 5, …, v + 5999`). -/
def BV (v x : ℕ) : Prop := v + 5 ≤ x ∧ x < v + 6000

/-- The arrays of the block that the phases may write (not the arrays of the naming before the
labelling: `d + 9, …, d + 1999`). -/
def BA (d B : ℕ) : Prop := d + 9 ≤ B ∧ B < d + 2000

theorem PInst.of_fr {v d i : ℕ} {X : Graph n} {I : Residual.Input n} {σ τ : HState}
    {W B : ℕ → Prop} (h : PInst v d X I i σ) (hf : Fr W B σ τ)
    (hW : ¬ W (v + 1000) ∧ ¬ W (v + 1001))
    (hB : ¬ B (d + 101) ∧ ¬ B (d + 102) ∧ ¬ B (d + 104) ∧ ¬ B (d + 105)) :
    PInst v d X I i τ :=
  ⟨(hf.var _ hW.1).trans h.vu, (hf.var _ hW.2).trans h.vh,
    h.rows.of_eq (hf.arr _ hB.2.2.1) (hf.arr _ hB.2.2.2), h.col.of_eq (hf.arr _ hB.2.1),
    by rw [hf.arr _ hB.1]; exact h.orig⟩

theorem PSt.of_fr {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop} {v d i : ℕ}
    {X : Graph n} {I : Residual.Input n} {DX DG : RunData} {σ τ : HState} {W B : ℕ → Prop}
    (h : PSt lc v d X I DX DG i σ) (hf : Fr W B σ τ)
    (hW : ¬ W (v + 5) ∧ ¬ W (v + 200) ∧ ¬ W (v + 202) ∧ ¬ W (v + 1000) ∧ ¬ W (v + 1001))
    (hB : ¬ B (d + 9) ∧ ¬ B (d + 100) ∧ ¬ B (d + 101) ∧ ¬ B (d + 102) ∧ ¬ B (d + 104) ∧
      ¬ B (d + 105)) :
    PSt lc v d X I DX DG i τ where
  inst := h.inst.of_fr hf ⟨hW.2.2.2.1, hW.2.2.2.2⟩
    ⟨hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2⟩
  pos := (hf.var _ hW.2.1).trans h.pos
  log := by rw [hf.arr _ hB.2.1]; exact h.log
  agree := h.agree
  off := (hf.var _ hW.2.2.1).trans h.off
  out := by rw [hf.arr _ hB.1]; exact h.out
  ok := (hf.var _ hW.1).trans h.ok

/-- The reference log has the capacity of the log, in both modes. -/
theorem PCtx.lenRef {w M t v d vref dref n m : ℕ} {DG : RunData} {σ : HState}
    (h : PCtx w M t v d vref dref n m DG σ) : (σ.arr (dref + 100)).length = logCap n := by
  rcases h.mode with ⟨-, rfl⟩ | ⟨-, -, -, h4⟩
  · exact h.lenLog
  · exact h4

theorem PCtx.dref {w M t v d vref dref n m : ℕ} {DG : RunData} {σ : HState}
    (h : PCtx w M t v d vref dref n m DG σ) :
    dref = d ∨ dref + 2000 ≤ d ∨ d + 2000 ≤ dref := by
  rcases h.mode with ⟨-, h2⟩ | ⟨-, h2, -⟩
  · exact Or.inl h2
  · exact Or.inr h2

end GraphLinear.PhasesMachine
