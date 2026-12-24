import GraphLinear.PhasesMachine.Links
import GraphLinear.PhasesMachine.Contracts
import GraphLinear.NamingMachine.Main
import GraphLinear.DriverV2.Contracts

/-!
# The log of the procedure, the glue and the facts the compositions use

`pLog` is the log of the new second procedure: the flag of the naming in `v + 4`, its data in
the cells `0, 1, 2` of `d + 7` (`NamingMachine.DataAt`) and the phase words as a prefix of the
array `d + 100` of `logCap n` cells; it depends on the block only (`logCongr_pLog`). `SRef`
is the pair of modes of the procedure.

The end of a turn and the sizes of the capacity arrays are proved here (`turnEnd_wp`,
`sizes_wp`). The contracts of the rest of the written glue (the log of `(u, h)`, the histogram of
an empty phase, the start of the phases, the local run on the removed set) are the fields of
`GlueSpec` and `LocalRunSpec`; with `CompactLinks`, `WordLinks`
and `RecordLinks` they form `Facts`, the hypothesis of the compositions. `NamingSpec` is the
contract of the naming that the procedure uses; `namingSpec_of` proves it from the contracts of
the routines of the naming (`NamingMachine.naming_wp`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Phases Scales Input Pilot
open scoped Classical

variable {n : ℕ}

/-! ### The log of the procedure and the two modes -/

/-- **The log of the new second procedure** in the block `v`, `d` (the recorded data of
`DriverV2.SecondPostV`): the flag of the naming in `v + 4`, the data of the naming in the cells
`0, 1, 2` of `d + 7`, and, on a successful naming, the phase words `phaseWords (b n) D` of the
compared data `D = Phases.dataOf sidesRule X` as a prefix of the array `d + 100` of `logCap n`
cells. With the flag and the sizes these are the words `DriverV2.dataWords n (dataOf sidesRule
X)` (`dataWords_some`). -/
structure PLog (w v d n : ℕ) (X : Graph n) (σ : HState) : Prop where
  flag : σ.var (v + 4) = if LinearV2.secondSide.fails X then 0 else 1
  data : NamingMachine.DataAt d X σ
  len : ¬ LinearV2.secondSide.fails X → (σ.arr (d + 100)).length = logCap n
  words : ∀ D, dataOf sidesRule X = some D → phaseWords (b n) D <+: σ.arr (d + 100)

/-- The log as a `Driver.LogPred`. -/
def pLog : Driver.LogPred := fun w v d n X σ => PLog w v d n X σ

/-- The log depends only on the block. -/
theorem logCongr_pLog : DriverV2.LogCongr pLog := by
  intro w v d n X σ τ h hv ha
  have h4 := hv (v + 4) (by omega) (by omega)
  have h7 := ha (d + 7) (by omega) (by omega)
  have h100 := ha (d + 100) (by omega) (by omega)
  exact ⟨h4.trans h.flag, fun p hp => by rw [h7]; exact h.data p hp,
    fun hf => by rw [h100]; exact h.len hf, fun D hD => by rw [h100]; exact h.words D hD⟩

/-- **The two modes of the procedure**: the run records (the reference block is its own block,
the reference graph `G` is `X`), or it compares with the log of a first graph `G` in a separate
block. -/
def SRef (w v d vref dref n : ℕ) (X G : Graph n) (σ : HState) : Prop :=
  (vref = v ∧ dref = d ∧ G = X) ∨
    ((vref + 6000 ≤ v ∨ v + 6000 ≤ vref) ∧ (dref + 2000 ≤ d ∨ d + 2000 ≤ dref) ∧
      PLog w vref dref n G σ)

/-! ### The naming -/

/-- **The contract of the naming** that the procedure uses: inside the block of the dense
branch, the flag of the naming, the residual input, the compared data in the log `d + 7`, `ok`
against the compared data `R`, at most `65000 (n + m + 1)` operations, the frame of a stage of
the block. -/
def NamingSpec (naming : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ (w M t a v d vref dref n : ℕ) (X : Graph n) (es : List (Fin n × Fin n))
    (R : Option (ℕ × ℕ)) (σ : HState), IsEdgeList X es → Dense.Words w n →
    Dense.Env w M t a v d n (Incidence.vals es) σ → NamingMachine.RefMode v d vref dref X R σ →
    WP w (naming t a v d vref dref) (fun c τ => c ≤ 65000 * (n + es.length + 1) ∧
      NamingMachine.NOut v d X R τ ∧ Dense.Fr 4 True v d σ τ) σ

/-- The naming of routines that meet the contracts of the naming meets `NamingSpec`
(`NamingMachine.naming_wp`, `NamingMachine.namingCost_le`). -/
theorem namingSpec_of (P : NamingMachine.Procs) (hC : NamingMachine.Contracts P)
    (hS : NamingMachine.SendSpec P.send) : NamingSpec P.naming := by
  intro w M t a v d vref dref n X es R σ hes hW hE hM
  refine (NamingMachine.naming_wp P hC hS hes hW hE hM).mono fun c τ ⟨hc, hN, hF⟩ =>
    ⟨hc.trans ?_, hN, hF⟩
  have := NamingMachine.namingCost_le X
  rwa [← hes.length_eq] at this

/-! ### The contracts of the glue -/

/-- **The end of a turn** (written): `t := 2 t`, `i := i + 1`, the loop flag
`[i + 1 < b n] · ok`; four operations. -/
theorem turnEnd_wp {w v i tt ok : ℕ} {σ : HState} (hi : σ.var (v + 201) = i)
    (ht : σ.var (v + 1002) = tt) (h1 : σ.var (v + 204) = 1) (hok : σ.var (v + 5) = ok)
    (hok1 : ok ≤ 1) (hw : 2 * tt < 2 ^ w) (hiw : i + 1 < 2 ^ w) :
    WP w (turnEnd v) (fun c τ => c ≤ 4 ∧ τ.var (v + 1002) = 2 * tt ∧ τ.var (v + 201) = i + 1 ∧
      τ.var (v + 203) = (if i + 1 < σ.var v then 1 else 0) * ok ∧
      Fr (fun x => x = v + 1002 ∨ x = v + 201 ∨ x = v + 203) (fun _ => False) σ τ) σ := by
  unfold turnEnd
  simp only [wp_seq, wp_alu, Machine.AluOp.eval, HState.setVar_apply]
  simp
  rw [ht, hi, h1, hok]
  refine ⟨by omega, by omega, by split_ifs <;> omega, by split_ifs <;> omega, by omega, rfl,
    rfl, ?_⟩
  exact (((Fr.setVar σ (Or.inl rfl) _).trans (Fr.setVar _ (Or.inr (Or.inl rfl)) _)).trans
    (Fr.setVar _ (Or.inr (Or.inr rfl)) _)).trans (Fr.setVar _ (Or.inr (Or.inr rfl)) _)

/-- **The sizes of the capacity arrays** (written): `1`, `4 m`, `8 m`, `logCap n` into
`v + 204, …, v + 212`; nine operations. -/
theorem sizes_wp {w t v n m : ℕ} {σ : HState} (hn : σ.var t = n) (hm : σ.var (t + 1) = 2 * m)
    (hb : σ.var v = b n) (hsep : t + 5 ≤ v ∨ v + 6000 ≤ t)
    (hw : 8 * m + logCap n < 2 ^ w) :
    WP w (sizes t v) (fun c τ => c ≤ 9 ∧ τ.var (v + 204) = 1 ∧ τ.var (v + 210) = 4 * m ∧
      τ.var (v + 211) = 8 * m ∧ τ.var (v + 212) = logCap n ∧
      Fr (fun x => x = v + 204 ∨ x = v + 210 ∨ x = v + 211 ∨ x = v + 212) (fun _ => False)
        σ τ) σ := by
  have e1 : t ≠ v + 203 := by omega
  have e2 : t ≠ v + 204 := by omega
  have e4 : t ≠ v + 210 := by omega
  have e5 : t ≠ v + 211 := by omega
  have e6 : t ≠ v + 212 := by omega
  unfold sizes
  simp only [wp_seq, wp_alu, wp_const, Machine.AluOp.eval, HState.setVar_apply]
  simp [e1, e2, e4, e5, e6, hn, hm, hb]
  have hl : logCap n = 3 * b n + 2 * n + 1 := rfl
  have hw0 : w ≠ 0 := by rintro rfl; rw [hl, pow_zero] at hw; omega
  refine ⟨hw0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, ?_⟩
  have a1 : (fun x => x = v + 204 ∨ x = v + 210 ∨ x = v + 211 ∨ x = v + 212) (v + 212) :=
    Or.inr (Or.inr (Or.inr rfl))
  exact (((((((Fr.setVar σ (Or.inl rfl) _).trans (Fr.setVar _ (Or.inr (Or.inl rfl)) _)).trans
    (Fr.setVar _ (Or.inr (Or.inr (Or.inl rfl))) _)).trans (Fr.setVar _ a1 _)).trans
    (Fr.setVar _ a1 _)).trans (Fr.setVar _ a1 _)).trans (Fr.setVar _ a1 _)).trans
    (Fr.setVar _ a1 _)

/-- **The contracts of the written glue** (straight-line code and the start of the phases):
* `logAct`: `u`, `h` (in `v + 1000`, `v + 1001`) written at `pos` and compared with the
  reference log; ten operations; the flag `ok` (`v + 5`, at most `1`) is multiplied by the
  result of the comparison (a flag above `1` could make the product leave the words);
* `emptyHist`: the count `0` written at `pos` and compared; six operations;
* `startStage`: three rounds on the compact `J` (`BlocksMachine.RoundSpec`) and `Thin`
  (`BlocksMachine.thinStage_wp`): the rows of the compact first matrix and the compact colours
  of the first state, in at most `3 · 600 (u + h + 1) + 2200 (u + h + 1) + 1 ≤ 4100 (u + h + 1)`
  operations. -/
structure GlueSpec : Prop where
  logAct : ∀ {w v d dref pos u h : ℕ} {σ : HState}, σ.var (v + 1000) = u →
    σ.var (v + 1001) = h → σ.var (v + 200) = pos → σ.var (v + 204) = 1 → σ.var (v + 5) ≤ 1 →
    (dref = d ∨ dref + 2000 ≤ d ∨ d + 2000 ≤ dref) →
    pos + 2 ≤ (σ.arr (d + 100)).length → pos + 2 ≤ (σ.arr (dref + 100)).length →
    pos + 2 < 2 ^ w →
    WP w (logAct v d dref) (fun c τ => c ≤ 10 ∧ Wrote σ τ d pos [u, h] ∧
      τ.var (v + 200) = pos + 2 ∧
      τ.var (v + 5) = σ.var (v + 5) * (if At (τ.arr (dref + 100)) pos [u, h] then 1 else 0) ∧
      Fr (fun x => x = v + 5 ∨ x = v + 200 ∨ x = v + 205 ∨ x = v + 206) (· = d + 100) σ τ) σ
  emptyHist : ∀ {w v d dref pos : ℕ} {σ : HState}, σ.var (v + 200) = pos →
    σ.var (v + 204) = 1 → σ.var (v + 5) ≤ 1 → (dref = d ∨ dref + 2000 ≤ d ∨ d + 2000 ≤ dref) →
    pos + 1 ≤ (σ.arr (d + 100)).length → pos + 1 ≤ (σ.arr (dref + 100)).length →
    pos + 1 < 2 ^ w →
    WP w (emptyHist v d dref) (fun c τ => c ≤ 6 ∧ Wrote σ τ d pos [0] ∧
      τ.var (v + 200) = pos + 1 ∧
      τ.var (v + 5) = σ.var (v + 5) * (if At (τ.arr (dref + 100)) pos [0] then 1 else 0) ∧
      Fr (fun x => x = v + 5 ∨ x = v + 200 ∨ x = v + 205 ∨ x = v + 206 ∨ x = v + 207)
        (· = d + 100) σ τ) σ
  startStage : ∀ {BP : BlocksMachine.Procs}, BlocksMachine.Contracts BP →
    ∀ {w v d n : ℕ} {J : Graph n} {V : Finset (Fin n)} {c₀ : Fin n → ℕ} {σ : HState},
    σ.var (v + 1000) = #V → σ.var (v + 1001) = onesOn (matJ J V) univ →
    σ.var (v + 204) = 1 → RowsAt (matJ J V) (d + 114) (d + 115) σ →
    ColAt (colJ V c₀) (d + 102) σ → (∀ x, colJ V c₀ x < #V) →
    (∀ i ∈ [102, 116, 117, 118], #V ≤ (σ.arr (d + i)).length) →
    #V + 1 ≤ (σ.arr (d + 104)).length →
    2 * onesOn (matJ J V) univ ≤ (σ.arr (d + 105)).length →
    Dead (d + 200) 80 σ → σ.used + 80 * (#V + onesOn (matJ J V) univ + 1) < 2 ^ w →
    WP w (startStage BP v d) (fun c τ => c ≤ 4100 * (#V + onesOn (matJ J V) univ + 1) ∧
      RowsAt (compressMat (startMat J V c₀) V rfl) (d + 104) (d + 105) τ ∧
      ColAt (compressCol (start J V c₀).col V rfl) (d + 102) τ ∧
      τ.var (v + 1001) = onesOn (compressMat (startMat J V c₀) V rfl) univ ∧
      Fr (fun x => win v 1001 1200 x)
        (fun B => B = d + 102 ∨ B = d + 104 ∨ B = d + 105 ∨ B = d + 116 ∨ B = d + 117 ∨
          B = d + 118 ∨ d + 200 ≤ B ∧ B < d + 280) σ τ) σ

/-- **The contract of the local run** (written code, composed of the library routines
`Incidence.build`, `Dense.denseInit`, `Dense.denseAlloc`, `Dense.fillArr`, `Dense.copyArr`,
`Dense.compStage`, `Dense.complete` and `place`): on the local instance
`(compressMat E K, compressCol q K)` of the removed set `K = smallSet E t` (`r` in `v + 208`, its
edge list in `EDG`, its colours in `RCOL`, the points in `RL`, the active set `o` in `ORIG`), the
dense completion with the local routine `loc` (`Dense.LocalSpec` at size `n` gives it at size
`r ≤ n`) gives an output `π` of the residual completion with no names, and the placement writes
`off + π b` at the vertex `o[K_b]` of the labelling for every `b < r`, leaving the other cells;
the active set `o` lists distinct vertices and the labels fit (`off + r ≤ n`), so that the
labels are words and no two of them share a cell.
Cost at most `3000 (r + m_R + 1)` plus the local calls (hand count with the library constants:
the copy of the edges `10 m_R + 4`, `build` `12 r + 30 m_R + 19`, `denseInit` `20 (b r + 1)`,
`denseAlloc` `13 r + b r + 17`, the input `12 r + 20`, `compStage` `800 (r + m_R + 1)`,
`complete` `1200 (r + m_R + 1)` and the calls, `place` `9 r + 4`; in all at most
`2100 (r + m_R + 1)` and the calls). -/
structure LocalRunSpec : Prop where
  localRun : ∀ {loc : ℕ → ℕ → Stmt} {w M v d n u t off : ℕ} {C : Relations.GraphCanonizer}
    {Fl : ℕ → ℕ}, Dense.LocalSpec w n C Fl M loc → ∀ (E : Mat u) (q : Fin u → ℕ)
    (o : List ℕ), u ≤ n → ∀ (esR : List (Fin #(smallSet E t) × Fin #(smallSet E t))),
    IsEdgeList (Pieces.graph (compressMat E (smallSet E t) rfl) univ) esR → ∀ {σ : HState},
    σ.var (v + 208) = #(smallSet E t) → σ.var (v + 209) = 2 * esR.length →
    σ.var (v + 204) = 1 → σ.var (v + 202) = off →
    flat (Incidence.vals esR) <+: σ.arr (d + 113) →
    List.ofFn (rcolOf (compressMat E (smallSet E t) rfl)
      (compressCol q (smallSet E t) rfl)) <+: σ.arr (d + 112) →
    List.ofFn (fun b : Fin #(smallSet E t) =>
      ((smallSet E t).orderEmbOfFin rfl b).val) <+: σ.arr (d + 111) →
    o.length = u → o <+: σ.arr (d + 101) → (∀ x ∈ o, x < n) →
    (σ.arr (d + 9)).length = n → Dead (d + 400) 200 σ →
    σ.tape = (fun _ => false) → σ.head = 0 → Dense.Words w n →
    σ.used + 300 * (u + esR.length + 1) + u * u + M < 2 ^ w →
    o.Nodup → off + #(smallSet E t) ≤ n →
    WP w (localRun loc v d) (fun c τ =>
      c ≤ 3000 * (#(smallSet E t) + esR.length + 1) +
        Residual.componentCost (Dense.compCost Fl)
          (Pieces.graph (compressMat E (smallSet E t) rfl) univ)
          ⟨[], rcolOf (compressMat E (smallSet E t) rfl) (compressCol q (smallSet E t) rfl)⟩ ∧
      (∃ π : Equiv.Perm (Fin #(smallSet E t)),
        Residual.IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y)
          (Pieces.graph (compressMat E (smallSet E t) rfl) univ)
          ⟨[], rcolOf (compressMat E (smallSet E t) rfl) (compressCol q (smallSet E t) rfl)⟩
          π ∧
        (∀ b, (τ.arr (d + 9))[o.getD ((smallSet E t).orderEmbOfFin rfl b).val 0]? =
          some (off + (π b : ℕ))) ∧
        ∀ x, (∀ b, x ≠ o.getD ((smallSet E t).orderEmbOfFin rfl b).val 0) →
          (τ.arr (d + 9))[x]? = (σ.arr (d + 9))[x]?) ∧
      τ.tape = σ.tape ∧ τ.head = σ.head ∧
      Fr (fun x => win v 1200 1400 x ∨ win v 2000 2400 x)
        (fun B => B = d + 9 ∨ d + 400 ≤ B ∧ B < d + 600) σ τ) σ

/-- **The facts the compositions of the phases use**: the links of the compact instance, the
facts about the words of the log and the records, the contracts of the glue and of the local
run. -/
structure Facts : Prop where
  compact : CompactLinks
  words : WordLinks
  records : RecordLinks
  glue : GlueSpec
  run : LocalRunSpec

end GraphLinear.PhasesMachine
