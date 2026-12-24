import GraphLinear.PhasesMachine.Work

/-!
# One turn of the phase loop

`turn_wp`: the log and the test of `(u_i, h_i)`, then either a failed test, or the histogram of
an empty phase, or the work of the phase, and the end of the turn; the cost is at most
`turnCost` (components lem::order: the work only after passed tests, the calls only after a
passed histogram test).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Phases Scales Input Pilot
open scoped Classical

variable {n : ℕ}

/-- **One turn of the phase loop** (proved from the contracts): the log and the test of
`(u_i, h_i)`, then either a failed test, or the histogram of an empty phase, or the work of the
phase (`work_wp`), and the end of the turn (`turnEnd_post`). The cost is at most
`turnCost Fl DG A s₀ i`: a constant, the work `30000 t (u + h)` only after passed tests
(`PassAct`), the local calls only after a passed histogram test (`PassHist`). -/
theorem turn_wp {Pr : Procs} (hC : Contracts Pr) (hF : Facts) {BP : BlocksMachine.Procs}
    (hB : BlocksMachine.Contracts BP)
    {loc : ℕ → ℕ → Stmt} {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ}
    {w M t v d vref dref : ℕ} {X : Graph n} {I : Residual.Input n}
    {es : List (Fin n × Fin n)} {DX DG : RunData} {i : ℕ} {σ : HState}
    (hL : Dense.LocalSpec w n C Fl M loc) (hes : IsEdgeList X es)
    (hsep : t + 5 ≤ v ∨ v + 6000 ≤ t) (hnd : I.names.Nodup)
    (hDXs : dataOf sidesRule X = some DX)
    (hDX : DX = phaseData DX.size (matOf X I) (stateOf X I)) (hrec : dref = d → DG = DX)
    (hctx : PCtx w M t v d vref dref n es.length DG σ)
    (hP : PAt (fun _ Y ρ => ρ = Relations.localCanon C Y) v d X I DX DG i σ) (hi : i < b n) :
    WP w (turn Pr BP loc v d dref) (fun c τ =>
      c ≤ turnCost Fl DG (matOf X I) (stateOf X I) i ∧
      TurnPost (fun _ Y ρ => ρ = Relations.localCanon C Y) w M t v d vref dref n es.length
        X I DX DG i σ τ) σ := by
  obtain ⟨hst, hiv, htv⟩ := hP
  have hW := hctx.words
  have hlc := logCap_le n
  have hroom : (phaseWords (i + 1) DX).length ≤ logCap n :=
    (length_phaseWords_mono DX (show i + 1 ≤ b n by omega)).trans
      (hF.words.length_phaseWords_le X hDXs)
  have hlen1 : (phaseWords (i + 1) DX).length = (phaseWords i DX).length + 3 +
      Multiset.card (DX.hist i) := by
    rw [phaseWords_succ, List.length_append]
    simp [turnWords]
    omega
  have hact : DX.act i = (uC (matOf X I) (stateOf X I) i,
      onesOn (matC (matOf X I) (stateOf X I) i) univ) := by
    rw [act_phaseData hDX i, onesOn_matC, uC_eq]
  have hww : (phaseWords i DX).length + 3 < 2 ^ w := by have := hW.2.1; nlinarith
  unfold turn
  rw [wp_seq]
  refine (hF.glue.logAct hst.inst.vu hst.inst.vh hst.pos hctx.one hst.ok.le hctx.dref
    (by rw [hctx.lenLog]; omega) (by rw [hctx.lenRef]; omega) (by omega)).mono
    fun c₁ σ₁ ⟨hc₁, hW₁, hpos₁, hok₁, hf₁⟩ => ?_
  have hctx₁ := hctx.of_fr hf₁ ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩
    fun _ hB => by omega
  have hfr₁ : Fr (BV v) (BA d) σ σ₁ := hf₁.mono (fun x hx => by unfold BV; omega)
    fun B hB => by unfold BA; omega
  have kv : ∀ x, ¬ (x = v + 5 ∨ x = v + 200 ∨ x = v + 205 ∨ x = v + 206) →
      σ₁.var x = σ.var x := fun x h => hf₁.var x h
  have hinst₁ : PInst v d X I i σ₁ := hst.inst.of_fr hf₁ ⟨by frame_tac, by frame_tac⟩
    ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩
  have hP₁ : phaseWords i DX <+: σ.arr (d + 100) := hst.log
  have hlog₁ : phaseWords i DX ++ [(DX.act i).1, (DX.act i).2] <+: σ₁.arr (d + 100) := by
    rw [hact]; exact hW₁ _ rfl hP₁
  have hout₁ : ∃ g : Fin n → ℕ, σ₁.arr (d + 9) = List.ofFn g ∧
      OutAt (fun _ Y ρ => ρ = Relations.localCanon C Y) X I i g := by
    rw [hf₁.arr _ (by frame_tac)]; exact hst.out
  have hoff₁ := (kv _ (by frame_tac)).trans hst.off
  have hiv₁ := (kv _ (by frame_tac)).trans hiv
  have htv₁ := (kv _ (by frame_tac)).trans htv
  -- the test of `(u, h)`
  have hiff : At (σ₁.arr (dref + 100)) (phaseWords i DX).length
      [uC (matOf X I) (stateOf X I) i, onesOn (matC (matOf X I) (stateOf X I) i) univ] ↔
      DX.act i = DG.act i := by
    rcases hctx₁.mode with ⟨-, hdd⟩ | ⟨-, -, hL, -⟩
    · have hDG := hrec hdd
      subst hDG hdd
      exact ⟨fun _ => rfl, fun _ => at_of_wrote hW₁ rfl hP₁⟩
    · rw [← at_act_iff hi _ hL hst.agree, hact]
  rw [wp_seq]
  by_cases hm : DX.act i = DG.act i
  · have hok1 : σ₁.var (v + 5) = 1 := by rw [hok₁, hst.ok, ite_eq_left (hiff.2 hm)]
    refine wp_ite_of_ne (by rw [hok1]; omega) ?_
    have hPA : PassAct DG (matOf X I) (stateOf X I) i :=
      passAct_of_turnWords hDX (fun i' hi' => (hst.agree i' hi').symm) hm.symm
    by_cases hu0 : uC (matOf X I) (stateOf X I) i = 0
    · -- the histogram of an empty phase
      refine wp_ite_of_eq (by rw [hinst₁.vu, hu0]) ?_
      have hh0 : Multiset.card (DX.hist i) = 0 := by
        rw [hist_phaseData hDX i, histAt_of_uC_eq_zero hu0]; rfl
      refine (hF.glue.emptyHist hpos₁ hctx₁.one hok1.le hctx₁.dref (by rw [hctx₁.lenLog]; omega)
        (by rw [hctx₁.lenRef]; omega) (by omega)).mono
        fun c₂ σ₂ ⟨hc₂, hW₂, hpos₂, hok₂, hf₂⟩ => ?_
      have hctx₂ := hctx₁.of_fr hf₂ ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩
        fun _ hB => by omega
      have hfr₂ : Fr (BV v) (BA d) σ σ₂ := hfr₁.trans (hf₂.mono (fun x hx => by unfold BV; omega)
        fun B hB => by unfold BA; omega)
      have hist0 : DX.hist i = 0 := by rw [hist_phaseData hDX i, histAt_of_uC_eq_zero hu0]
      have hTW : turnWords DX i = [(DX.act i).1, (DX.act i).2, 0] := by
        unfold turnWords; rw [hist0]; simp
      have hiff2 : At (σ₂.arr (dref + 100)) ((phaseWords i DX).length + 2) [0] ↔
          turnWords DX i = turnWords DG i := by
        rcases hctx₂.mode with ⟨-, hdd⟩ | ⟨-, -, hL, -⟩
        · have hDG := hrec hdd
          subst hDG hdd
          exact ⟨fun _ => rfl, fun _ => at_of_wrote hW₂ (by simp) hlog₁⟩
        · rw [← at_turnWords_iff hi _ hL hst.agree, hist0]
          have e : (Multiset.card (0 : Multiset ℕ) :: (0 : Multiset ℕ).sort (· ≤ ·)) = [0] := by
            simp
          rw [e]
          exact ⟨fun h => ⟨(at_act_iff hi _ hL hst.agree).2 hm, h⟩, fun h => h.2⟩
      have kv2 : ∀ x, ¬ (x = v + 5 ∨ x = v + 200 ∨ x = v + 205 ∨ x = v + 206 ∨ x = v + 207) →
          σ₂.var x = σ₁.var x := fun x h => hf₂.var x h
      have hpre : PreEnd (fun _ Y ρ => ρ = Relations.localCanon C Y) w M t v d vref dref n
          es.length X I DX DG i σ σ₂ := by
        refine ⟨hctx₂, hfr₂, (kv2 _ (by frame_tac)).trans hiv₁, (kv2 _ (by frame_tac)).trans htv₁,
          ?_⟩
        by_cases hm2 : turnWords DX i = turnWords DG i
        · have hok2 : σ₂.var (v + 5) = 1 := by rw [hok₂, hok1, ite_eq_left (hiff2.2 hm2)]
          refine Or.inl ⟨hF.compact.pinst_succ_of_empty hu0
            (hinst₁.of_fr hf₂ ⟨by frame_tac, by frame_tac⟩
            ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩), ?_, ?_, ?_, ?_, ?_, hok2⟩
          · rw [hpos₂, hlen1, hh0]
          · rw [phaseWords_succ, hTW]
            have := hW₂ _ (by simp) hlog₁
            simpa using this
          · intro i' hi'
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
            · exact hst.agree i' h
            · exact hm2
          · rw [kv2 _ (by frame_tac), hoff₁, card_sdiff_actAt_succ, removedAt_of_uC_eq_zero hu0]
            simp
          · rw [hf₂.arr _ (by frame_tac)]
            obtain ⟨g, hg, hgo⟩ := hout₁
            exact ⟨g, hg, outAt_succ_of_empty hgo (removedAt_of_uC_eq_zero hu0)⟩
        · refine Or.inr ⟨?_, hm2⟩
          rw [hok₂, ite_eq_right (mt hiff2.1 hm2)]
          simp
      refine (turnEnd_post hsep hi hpre).mono fun c₃ τ ⟨hc₃, hpost⟩ => ⟨?_, hpost⟩
      unfold turnCost
      omega
    · refine wp_ite_of_ne (by rw [hinst₁.vu]; exact hu0) ?_
      refine (work_wp hC hF hB hL hes hsep hnd hDXs hDX hrec hctx₁ hfr₁ hiv₁ htv₁ hinst₁
        hpos₁ hlog₁ hst.agree hm hoff₁ hout₁ hok1 hi hu0).mono
        fun c₂ σ₂ ⟨hc₂, hpre⟩ => ?_
      refine (turnEnd_post hsep hi hpre).mono fun c₃ τ ⟨hc₃, hpost⟩ => ⟨?_, hpost⟩
      unfold turnCost
      rw [ite_eq_left hPA]
      omega
  · have hok0 : σ₁.var (v + 5) = 0 := by rw [hok₁, ite_eq_right (mt hiff.1 hm)]; simp
    refine wp_ite_of_eq hok0 ?_
    rw [wp_skip]
    have hne : turnWords DX i ≠ turnWords DG i := fun h => hm (by
      have e : (DX.act i).1 = (DG.act i).1 ∧ (DX.act i).2 = (DG.act i).2 := by
        unfold turnWords at h
        simp only [List.cons.injEq] at h
        exact ⟨h.1, h.2.1⟩
      exact Prod.ext e.1 e.2)
    refine (turnEnd_post hsep hi ⟨hctx₁, hfr₁, hiv₁, htv₁, Or.inr ⟨hok0, hne⟩⟩).mono
      fun c₃ τ ⟨hc₃, hpost⟩ => ⟨?_, hpost⟩
    unfold turnCost
    omega

end GraphLinear.PhasesMachine
