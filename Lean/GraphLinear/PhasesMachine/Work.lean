import GraphLinear.PhasesMachine.Records
import GraphLinear.BlocksMachine.CutStage

/-!
# The work of a non-empty phase

`work_wp`: after a passed test of `(u_i, h_i)`, `Cut` (`BlocksMachine.cutStage_wp`), the
components (`CompsSpec`), the histogram with its test (`HistSpec`), then the records
(`records_wp`) or a failed test; at most `30000 t (u + h)` operations and the general calls of
the phase when the histogram test passed.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Phases Scales Input Pilot
open scoped Classical

variable {n : ℕ}

/-- **The work of a non-empty phase** after a passed test of `(u_i, h_i)` (from
`BlocksMachine.cutStage_wp`, `CompsSpec`, `HistSpec` and `records_wp`): `Cut`, the components, the
histogram with its test, then the records or a failed test. -/
theorem work_wp {Pr : Procs} (hC : Contracts Pr) (hF : Facts) {BP : BlocksMachine.Procs}
    (hB : BlocksMachine.Contracts BP)
    {loc : ℕ → ℕ → Stmt} {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ}
    {w M t v d vref dref : ℕ} {X : Graph n} {I : Residual.Input n}
    {es : List (Fin n × Fin n)} {DX DG : RunData} {i : ℕ} {σ₀ σ : HState}
    (hL : Dense.LocalSpec w n C Fl M loc) (hes : IsEdgeList X es)
    (hsep : t + 5 ≤ v ∨ v + 6000 ≤ t) (hnd : I.names.Nodup)
    (hDXs : dataOf sidesRule X = some DX)
    (hDX : DX = phaseData DX.size (matOf X I) (stateOf X I)) (hrec : dref = d → DG = DX)
    (hctx : PCtx w M t v d vref dref n es.length DG σ) (hfr : Fr (BV v) (BA d) σ₀ σ)
    (hiv : σ.var (v + 201) = i) (htv : σ.var (v + 1002) = 2 ^ i)
    (hinst : PInst v d X I i σ)
    (hpos : σ.var (v + 200) = (phaseWords i DX).length + 2)
    (hlog : phaseWords i DX ++ [(DX.act i).1, (DX.act i).2] <+: σ.arr (d + 100))
    (hag : ∀ i' < i, turnWords DX i' = turnWords DG i') (hact : DX.act i = DG.act i)
    (hoff : σ.var (v + 202) =
      I.names.length + #((stateOf X I).act \ actAt (matOf X I) (stateOf X I) i))
    (hout : ∃ g : Fin n → ℕ, σ.arr (d + 9) = List.ofFn g ∧
      OutAt (fun _ Y ρ => ρ = Relations.localCanon C Y) X I i g)
    (hok : σ.var (v + 5) = 1) (hi : i < b n) (hu0 : uC (matOf X I) (stateOf X I) i ≠ 0) :
    WP w (work Pr BP loc v d dref) (fun c τ =>
      c + 20 ≤ 30000 * phaseWork (matOf X I) (stateOf X I) i +
        (if PassHist DG (matOf X I) (stateOf X I) i then
          phaseCalls (Dense.compCost Fl) (matOf X I) (stateOf X I) i else 0) ∧
      PreEnd (fun _ Y ρ => ρ = Relations.localCanon C Y) w M t v d vref dref n es.length
        X I DX DG i σ₀ τ) σ := by
  obtain ⟨hu, hhA, hhE⟩ := inst_bounds (I := I) hes i
  have hcap := hctx.cap
  unfold phaseCells at hcap
  have h2 : 2 ^ i < n + 2 := two_pow_lt_of_lt_b hi
  have hW := hctx.words
  have l103 := hctx.lenN 103 (by simp)
  have l106 := hctx.lenN1 106 (by simp)
  have l108 := hctx.lenN 108 (by simp)
  have l109 := hctx.lenN1 109 (by simp)
  have l110 := hctx.lenN 110 (by simp)
  have lE := hctx.lenE
  have hpw : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hw5 : 5 * 2 ^ i + 2 < 2 ^ w := by have := hW.2.1; nlinarith
  unfold work
  rw [wp_seq]
  refine (cutStage_wp hB (v := v + 1000) (e := d + 200) (OFF := d + 104) (ADJ := d + 105)
    (COL := d + 102)
    (OFF2 := d + 106) (ADJ2 := d + 107) (COL2 := d + 103)
    ⟨hinst.vu, hinst.vh, hinst.rows, hinst.col, colC_lt (stateOf_col_lt X I) i,
      by omega, by omega, by omega, by simp, by simp,
      Dead.mono hctx.dead (by omega) (by omega)⟩
    htv hpw hw5 (by omega)).mono fun c₂ σ₂ ⟨hc₂, hE₂, hE1₂, hq₂, hf₂⟩ => ?_
  have hE₂' : RowsAt (cutC (matOf X I) (stateOf X I) i) (d + 106) (d + 107) σ₂ := hE₂
  have hq₂' : ColAt (lastC (matOf X I) (stateOf X I) i) (d + 103) σ₂ := hq₂
  have hE1₂' : σ₂.var (v + 1003) = onesOn (cutC (matOf X I) (stateOf X I) i) univ := hE1₂
  have hctx₂ := hctx.of_fr hf₂ ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩
    fun _ hB => by omega
  have hfr₂ : Fr (BV v) (BA d) σ₀ σ₂ := hfr.trans (hf₂.mono
    (fun x hx => by simp only [win] at hx; unfold BV; omega) fun B hB => by unfold BA; omega)
  rw [wp_seq]
  refine (hC.comps w v d _ (cutC (matOf X I) (stateOf X I) i) σ₂
    ((hf₂.var _ (by frame_tac)).trans hinst.vu) hE1₂' hctx₂.one (cutC_isSymmOn X I i) hE₂'
    (by rw [hctx₂.lenN 108 (by simp)]; exact hu) (by rw [hctx₂.lenN1 109 (by simp)]; omega)
    (by rw [hctx₂.lenN 110 (by simp)]; exact hu) (Dead.mono hctx₂.dead (by omega) (by omega))
    (by have := hctx₂.cap; unfold phaseCells at this; omega)).mono
    fun c₃ σ₃ ⟨hc₃, hcomps₃, hf₃⟩ => ?_
  have hctx₃ := hctx₂.of_fr hf₃ ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩
    fun _ hB => by omega
  have hfr₃ : Fr (BV v) (BA d) σ₀ σ₃ := hfr₂.trans (hf₃.mono
    (fun x hx => by simp only [win] at hx; unfold BV; omega) fun B hB => by unfold BA; omega)
  -- the facts kept from the start of the work
  have kv : ∀ x, ¬ win (v + 1000) 3 200 x → ¬ (x = v + 214 ∨ win v 1200 1400 x) →
      σ₃.var x = σ.var x := fun x h1 h2 => (hf₃.var x h2).trans (hf₂.var x h1)
  have ka : ∀ B, ¬ (B = d + 106 ∨ B = d + 107 ∨ B = d + 103 ∨ d + 200 ≤ B ∧ B < d + 200 + 80) →
      ¬ (B = d + 108 ∨ B = d + 109 ∨ B = d + 110 ∨ d + 300 ≤ B ∧ B < d + 400) →
      σ₃.arr B = σ.arr B := fun B h1 h2 => (hf₃.arr B h2).trans (hf₂.arr B h1)
  have e200 := (kv (v + 200) (by frame_tac) (by frame_tac)).trans hpos
  have e5 := (kv (v + 5) (by frame_tac) (by frame_tac)).trans hok
  have e1000 := (kv (v + 1000) (by frame_tac) (by frame_tac)).trans hinst.vu
  have elog : σ₃.arr (d + 100) = σ.arr (d + 100) := ka _ (by frame_tac) (by frame_tac)
  have hlenT : (phaseWords (i + 1) DX).length =
      (phaseWords i DX).length + 2 + (histWords (cutC (matOf X I) (stateOf X I) i)).length := by
    rw [phaseWords_succ, List.length_append, histWords, hF.compact.hist_cutC,
      ← hist_phaseData hDX i]
    simp [turnWords]
    omega
  have hroom : (phaseWords (i + 1) DX).length ≤ logCap n :=
    (length_phaseWords_mono DX (show i + 1 ≤ b n by omega)).trans
      (hF.words.length_phaseWords_le X hDXs)
  have hlc := logCap_le n
  rw [wp_seq]
  refine (hC.hist w v d dref _ (cutC (matOf X I) (stateOf X I) i) σ₃ e1000 hctx₃.one hcomps₃
    hctx₃.dref (by rw [e200, hctx₃.lenLog]; omega) (by rw [e200, hctx₃.lenRef]; omega)
    (Dead.mono hctx₃.dead (by omega) (by omega))
    (by have := hctx₃.cap; unfold phaseCells at this; omega)).mono
    fun c₄ σ₄ ⟨hc₄, hW₄, hpos₄, hok₄, hf₄⟩ => ?_
  have hctx₄ := hctx₃.of_fr hf₄ ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩
    fun _ hB => by omega
  have hfr₄ : Fr (BV v) (BA d) σ₀ σ₄ := hfr₃.trans (hf₄.mono
    (fun x hx => by simp only [win] at hx; unfold BV; omega) fun B hB => by unfold BA; omega)
  have kv4 : ∀ x, ¬ win (v + 1000) 3 200 x → ¬ (x = v + 214 ∨ win v 1200 1400 x) →
      ¬ (x = v + 5 ∨ x = v + 200 ∨ win v 1200 1400 x) → σ₄.var x = σ.var x :=
    fun x h1 h2 h3 => (hf₄.var x h3).trans (kv x h1 h2)
  have ka4 : ∀ B, ¬ (B = d + 106 ∨ B = d + 107 ∨ B = d + 103 ∨ d + 200 ≤ B ∧ B < d + 200 + 80) →
      ¬ (B = d + 108 ∨ B = d + 109 ∨ B = d + 110 ∨ d + 300 ≤ B ∧ B < d + 400) →
      ¬ (B = d + 100 ∨ d + 300 ≤ B ∧ B < d + 400) → σ₄.arr B = σ.arr B :=
    fun B h1 h2 h3 => (hf₄.arr B h3).trans (ka B h1 h2)
  have hinst₄ : PInst v d X I i σ₄ :=
    ⟨(kv4 _ (by frame_tac) (by frame_tac) (by frame_tac)).trans hinst.vu,
      (kv4 _ (by frame_tac) (by frame_tac) (by frame_tac)).trans hinst.vh,
      hinst.rows.of_eq (ka4 _ (by frame_tac) (by frame_tac) (by frame_tac))
        (ka4 _ (by frame_tac) (by frame_tac) (by frame_tac)),
      hinst.col.of_eq (ka4 _ (by frame_tac) (by frame_tac) (by frame_tac)),
      by rw [ka4 _ (by frame_tac) (by frame_tac) (by frame_tac)]; exact hinst.orig⟩
  have hE₄ := (hE₂'.of_eq (hf₃.arr _ (by frame_tac)) (hf₃.arr _ (by frame_tac))).of_eq
    (hf₄.arr _ (by frame_tac)) (hf₄.arr _ (by frame_tac))
  have hE1₄ : σ₄.var (v + 1003) = onesOn (cutC (matOf X I) (stateOf X I) i) univ :=
    (hf₄.var _ (by frame_tac)).trans ((hf₃.var _ (by frame_tac)).trans hE1₂')
  have hq₄ := (hq₂'.of_eq (hf₃.arr _ (by frame_tac))).of_eq (hf₄.arr _ (by frame_tac))
  have hcomps₄ := hcomps₃.of_fr hf₄ (by frame_tac) ⟨by frame_tac, by frame_tac, by frame_tac⟩
  have hiv₄ := (kv4 _ (by frame_tac) (by frame_tac) (by frame_tac)).trans hiv
  have htv₄ := (kv4 _ (by frame_tac) (by frame_tac) (by frame_tac)).trans htv
  have hoff₄ := (kv4 _ (by frame_tac) (by frame_tac) (by frame_tac)).trans hoff
  have hout₄ : ∃ g : Fin n → ℕ, σ₄.arr (d + 9) = List.ofFn g ∧
      OutAt (fun _ Y ρ => ρ = Relations.localCanon C Y) X I i g := by
    rw [ka4 _ (by frame_tac) (by frame_tac) (by frame_tac)]; exact hout
  have hP : phaseWords i DX ++ [(DX.act i).1, (DX.act i).2] <+: σ₃.arr (d + 100) := by
    rw [elog]; exact hlog
  have hPl : (phaseWords i DX ++ [(DX.act i).1, (DX.act i).2]).length = σ₃.var (v + 200) := by
    rw [e200]; simp
  have hhw : histWords (cutC (matOf X I) (stateOf X I) i) =
      Multiset.card (DX.hist i) :: (DX.hist i).sort (· ≤ ·) := by
    rw [histWords, hF.compact.hist_cutC, ← hist_phaseData hDX i]
  have hTW : phaseWords (i + 1) DX =
      phaseWords i DX ++ [(DX.act i).1, (DX.act i).2] ++
        histWords (cutC (matOf X I) (stateOf X I) i) := by
    rw [phaseWords_succ, hhw, List.append_assoc]
    rfl
  have hlog₄ : phaseWords (i + 1) DX <+: σ₄.arr (d + 100) := by
    rw [hTW]; exact hW₄ _ hPl hP
  have hpos₄' : σ₄.var (v + 200) = (phaseWords (i + 1) DX).length := by
    rw [hpos₄, e200, hlenT]
  have hiff : At (σ₄.arr (dref + 100)) (σ₃.var (v + 200))
      (histWords (cutC (matOf X I) (stateOf X I) i)) ↔ turnWords DX i = turnWords DG i := by
    rcases hctx₄.mode with ⟨-, hdd⟩ | ⟨-, -, hL, -⟩
    · have hDG := hrec hdd
      subst hDG hdd
      exact ⟨fun _ => rfl, fun _ => at_of_wrote hW₄ hPl hP⟩
    · rw [e200, hhw, ← at_turnWords_iff hi _ hL hag]
      exact ⟨fun h => ⟨(at_act_iff hi _ hL hag).2 hact, h⟩, fun h => h.2⟩
  have hpwk : phaseWork (matOf X I) (stateOf X I) i = 2 ^ i *
      (uC (matOf X I) (stateOf X I) i + onesOn (matC (matOf X I) (stateOf X I) i) univ) := by
    rw [phaseWork, onesOn_matC, uC_eq]
  have harith := work_arith hpw (Nat.one_le_iff_ne_zero.2 hu0) hhE
  unfold cutCost at hc₂
  by_cases hm : turnWords DX i = turnWords DG i
  · have hok1 : σ₄.var (v + 5) = 1 := by rw [hok₄, e5, ite_eq_left (hiff.2 hm)]
    refine wp_ite_of_ne (by rw [hok1]; omega) ?_
    have hag' : ∀ i' < i + 1, turnWords DX i' = turnWords DG i' := fun i' hi' => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
      · exact hag i' h
      · exact hm
    have hPH : PassHist DG (matOf X I) (stateOf X I) i :=
      passHist_of_turnWords hDX fun i' hi' => (hag' i' (by omega)).symm
    rw [ite_eq_left hPH]
    refine (records_wp hC hF hL hes hsep hctx₄ hfr₄ hiv₄ htv₄ hinst₄ hE₄ hE1₄ hq₄ hcomps₄ hpos₄'
      hlog₄ hag' hoff₄ hout₄ hok1 hi hnd).mono fun c₅ τ ⟨hc₅, hpre⟩ => ⟨?_, hpre⟩
    rw [hpwk]
    linarith
  · have hok0 : σ₄.var (v + 5) = 0 := by rw [hok₄, ite_eq_right (mt hiff.1 hm)]; simp
    refine wp_ite_of_eq hok0 ?_
    rw [wp_skip]
    refine ⟨?_, hctx₄, hfr₄, hiv₄, htv₄, Or.inr ⟨hok0, hm⟩⟩
    rw [hpwk]
    have h0 : 0 ≤ (if PassHist DG (matOf X I) (stateOf X I) i then
      phaseCalls (Dense.compCost Fl) (matOf X I) (stateOf X I) i else 0) := Nat.zero_le _
    linarith

end GraphLinear.PhasesMachine
