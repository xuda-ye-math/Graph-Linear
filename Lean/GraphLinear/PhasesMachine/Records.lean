import GraphLinear.PhasesMachine.Turn

/-!
# The records of a phase

`records_wp`: after a passed histogram test, the removed set and its local instance
(`PiecesSpec`), the dense completion with one local call per component and the placement into
the labelling (`LocalRunSpec`), the restriction to the survivors (`RestrictSpec`); the result is
the state before the next phase, in at most `4000 (u + h + 1)` operations plus the general calls
of the phase (records lem::pieces, components def::phases step 3).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Phases Scales Input Pilot
open scoped Classical

variable {n : ℕ}

/-- The active set of a phase lists distinct vertices (what `ORIG` holds). -/
theorem origL_nodup (A : Mat n) (s₀ : State n) (i : ℕ) : (origL A s₀ i).Nodup :=
  List.nodup_ofFn.2 fun _ _ h => (embC A s₀ i).injective (Fin.ext h)

/-- The labels of the removed set of a phase fit: the names, the vertices removed before the
phase and the removed set of the phase number at most `n`. -/
theorem off_add_card_smallSet_le (hK : CompactLinks) {X : Graph n}
    {I : Residual.Input n} (hnd : I.names.Nodup) (i : ℕ) :
    I.names.length + #((stateOf X I).act \ actAt (matOf X I) (stateOf X I) i) +
      #(smallSet (cutC (matOf X I) (stateOf X I) i) (2 ^ i)) ≤ n := by
  have h1 := length_add_card_rest hnd
  have h2 : #(smallSet (cutC (matOf X I) (stateOf X I) i) (2 ^ i)) =
      #(removedAt (matOf X I) (stateOf X I) i) := hK.card_remC_eq _ _ i
  have h3 : #(removedAt (matOf X I) (stateOf X I) i) ≤
      #(actAt (matOf X I) (stateOf X I) i) := card_le_card (removedAt_subset _ _ i)
  have h4 : #((stateOf X I).act \ actAt (matOf X I) (stateOf X I) i) +
      #(actAt (matOf X I) (stateOf X I) i) = #(stateOf X I).act :=
    card_sdiff_add_card_eq_card (actAt_subset _ _ i)
  have h5 : #(Residual.rest I) = #(stateOf X I).act := rfl
  omega

/-- **The records of a phase** (from `PiecesSpec`, `LocalRunSpec`, `RestrictSpec` and the links
of `Facts`): after a passed histogram test, the removed set and its local
instance, the dense completion with the local calls and the placement into the labelling, the
restriction to the survivors; the state before phase `i + 1`. Cost at most
`4000 (u + h + 1)` plus the general calls of the phase. -/
theorem records_wp {Pr : Procs} (hC : Contracts Pr) (hF : Facts) {loc : ℕ → ℕ → Stmt}
    {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ} {w M t v d vref dref : ℕ} {X : Graph n}
    {I : Residual.Input n} {es : List (Fin n × Fin n)} {DX DG : RunData} {i : ℕ}
    {σ₀ σ : HState} (hL : Dense.LocalSpec w n C Fl M loc) (hes : IsEdgeList X es)
    (hsep : t + 5 ≤ v ∨ v + 6000 ≤ t)
    (hctx : PCtx w M t v d vref dref n es.length DG σ) (hfr : Fr (BV v) (BA d) σ₀ σ)
    (hiv : σ.var (v + 201) = i) (htv : σ.var (v + 1002) = 2 ^ i)
    (hinst : PInst v d X I i σ)
    (hE : RowsAt (cutC (matOf X I) (stateOf X I) i) (d + 106) (d + 107) σ)
    (hE1 : σ.var (v + 1003) = onesOn (cutC (matOf X I) (stateOf X I) i) univ)
    (hq : ColAt (lastC (matOf X I) (stateOf X I) i) (d + 103) σ)
    (hcomps : CompsAt v d (cutC (matOf X I) (stateOf X I) i) σ)
    (hpos : σ.var (v + 200) = (phaseWords (i + 1) DX).length)
    (hlog : phaseWords (i + 1) DX <+: σ.arr (d + 100))
    (hag : ∀ i' < i + 1, turnWords DX i' = turnWords DG i')
    (hoff : σ.var (v + 202) =
      I.names.length + #((stateOf X I).act \ actAt (matOf X I) (stateOf X I) i))
    (hout : ∃ g : Fin n → ℕ, σ.arr (d + 9) = List.ofFn g ∧
      OutAt (fun _ Y ρ => ρ = Relations.localCanon C Y) X I i g)
    (hok : σ.var (v + 5) = 1) (hi : i < b n) (hnd : I.names.Nodup) :
    WP w (records Pr loc v d) (fun c τ =>
      c ≤ 4000 * (uC (matOf X I) (stateOf X I) i +
        onesOn (matC (matOf X I) (stateOf X I) i) univ + 1) +
        phaseCalls (Dense.compCost Fl) (matOf X I) (stateOf X I) i ∧
      PreEnd (fun _ Y ρ => ρ = Relations.localCanon C Y) w M t v d vref dref n es.length
        X I DX DG i σ₀ τ) σ := by
  obtain ⟨hu, hhA, hhE⟩ := inst_bounds (I := I) hes i
  have hcap := hctx.cap
  unfold phaseCells at hcap
  have hdead : Dead (d + 300) 100 σ := Dead.mono hctx.dead (by omega) (by omega)
  have l111 := hctx.lenN 111 (by simp)
  have l112 := hctx.lenN 112 (by simp)
  have hedg := hctx.lenEdg
  have h2 : 2 ^ i < n + 2 := two_pow_lt_of_lt_b hi
  unfold records
  rw [wp_seq]
  refine (hC.pieces w v d _ (2 ^ i) _ _ σ hinst.vu htv hE1 hctx.one (cutC_isSymmOn X I i) hE
    hcomps hq (lastC_lt _ _ i) (by omega) (by omega) (by omega) hdead
    (by omega)).mono fun c₁ σ₁ ⟨hc₁, hr₁, hrl₁, hrc₁, ⟨esR, hesR, hm₁, hedg₁⟩, hf₁⟩ => ?_
  have hctx₁ := hctx.of_fr hf₁ ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩
    fun _ hB => by omega
  have hfr₁ : Fr (BV v) (BA d) σ₀ σ₁ := hfr.trans (hf₁.mono
    (fun x hx => by simp only [win] at hx; unfold BV; omega) fun B hB => by unfold BA; omega)
  have hesl : esR.length ≤ onesOn (matC (matOf X I) (stateOf X I) i) univ := by
    rw [hesR.length_eq, onesOn_matC]
    exact hF.records.edgeCount_graphR_le _ _ i
  have hrl : #(smallSet (cutC (matOf X I) (stateOf X I) i) (2 ^ i)) ≤
      uC (matOf X I) (stateOf X I) i := rC_le _ _ i
  have hoffn := off_le (X := X) hnd i
  rw [wp_seq]
  -- the restriction, after either branch of the local run
  have key : ∀ c₂ σ₂, c₂ ≤ 1 + 3000 * (#(smallSet (cutC (matOf X I) (stateOf X I) i) (2 ^ i)) +
        esR.length + 1) + phaseCalls (Dense.compCost Fl) (matOf X I) (stateOf X I) i →
      PCtx w M t v d vref dref n es.length DG σ₂ →
      Fr (fun x => win v 1200 1400 x ∨ win v 2000 2400 x)
        (fun B => B = d + 9 ∨ d + 400 ≤ B ∧ B < d + 600) σ₁ σ₂ →
      (∃ g : Fin n → ℕ, σ₂.arr (d + 9) = List.ofFn g ∧
        OutAt (fun _ Y ρ => ρ = Relations.localCanon C Y) X I (i + 1) g) →
      WP w (Pr.restrict v d) (fun c τ =>
        c₁ + (c₂ + c) ≤ 4000 * (uC (matOf X I) (stateOf X I) i +
          onesOn (matC (matOf X I) (stateOf X I) i) univ + 1) +
          phaseCalls (Dense.compCost Fl) (matOf X I) (stateOf X I) i ∧
        PreEnd (fun _ Y ρ => ρ = Relations.localCanon C Y) w M t v d vref dref n es.length
          X I DX DG i σ₀ τ) σ₂ := by
    intro c₂ σ₂ hc₂ hctx₂ hf₂ hout₂
    have hdead₂ : Dead (d + 300) 100 σ₂ := Dead.mono hctx₂.dead (by omega) (by omega)
    have hfr₂ : Fr (BV v) (BA d) σ₀ σ₂ := hfr₁.trans (hf₂.mono
      (fun x hx => by simp only [win] at hx; unfold BV; omega) fun B hB => by unfold BA; omega)
    have kv : ∀ x, ¬ (x = v + 208 ∨ x = v + 209 ∨ win v 1200 1400 x) →
        ¬ (win v 1200 1400 x ∨ win v 2000 2400 x) → σ₂.var x = σ.var x :=
      fun x h1 h2 => (hf₂.var x h2).trans (hf₁.var x h1)
    have ka : ∀ B, ¬ (B = d + 111 ∨ B = d + 112 ∨ B = d + 113 ∨ d + 300 ≤ B ∧ B < d + 400) →
        ¬ (B = d + 9 ∨ d + 400 ≤ B ∧ B < d + 600) → σ₂.arr B = σ.arr B :=
      fun B h1 h2 => (hf₂.arr B h2).trans (hf₁.arr B h1)
    have e1000 := (kv (v + 1000) (by frame_tac) (by frame_tac)).trans hinst.vu
    have e1001 := (kv (v + 1001) (by frame_tac) (by frame_tac)).trans hinst.vh
    have e1002 := (kv (v + 1002) (by frame_tac) (by frame_tac)).trans htv
    have e201 := (kv (v + 201) (by frame_tac) (by frame_tac)).trans hiv
    have e200 := (kv (v + 200) (by frame_tac) (by frame_tac)).trans hpos
    have e202 := (kv (v + 202) (by frame_tac) (by frame_tac)).trans hoff
    have e5 := (kv (v + 5) (by frame_tac) (by frame_tac)).trans hok
    have e208 : σ₂.var (v + 208) = #(smallSet (cutC (matOf X I) (stateOf X I) i) (2 ^ i)) :=
      (hf₂.var _ (by frame_tac)).trans hr₁
    have hrows₂ := hinst.rows.of_eq (ka _ (by frame_tac) (by frame_tac))
      (ka _ (by frame_tac) (by frame_tac))
    have hcomps₂ := (hcomps.of_fr hf₁ (by frame_tac)
      ⟨by frame_tac, by frame_tac, by frame_tac⟩).of_fr
      hf₂ (by frame_tac) ⟨by frame_tac, by frame_tac, by frame_tac⟩
    have hq₂ := hq.of_eq (ka _ (by frame_tac) (by frame_tac))
    have horig₂ : origL (matOf X I) (stateOf X I) i <+: σ₂.arr (d + 101) := by
      rw [ka _ (by frame_tac) (by frame_tac)]; exact hinst.orig
    have hlog₂ : phaseWords (i + 1) DX <+: σ₂.arr (d + 100) := by
      rw [ka _ (by frame_tac) (by frame_tac)]; exact hlog
    refine (hC.restrict w v d _ (2 ^ i) _ _ _ (origL (matOf X I) (stateOf X I) i) σ₂ e1000
      e1001 e1002 hctx₂.one e208 hrows₂ hcomps₂ hq₂ (lastC_lt _ _ i) List.length_ofFn horig₂
      (by rw [hctx₂.lenN 102 (by simp)]; omega) hdead₂
      (by have := hctx₂.cap; unfold phaseCells at this; omega)).mono
      fun c₃ τ ⟨hc₃, hu₃, hh₃, hrows₃, hcol₃, horig₃, hoff₃, hf₃⟩ => ⟨by omega, ?_⟩
    have kv3 : ∀ x, ¬ (x = v + 1000 ∨ x = v + 1001 ∨ x = v + 202 ∨ win v 1200 1400 x) →
        τ.var x = σ₂.var x := fun x h => hf₃.var x h
    refine ⟨hctx₂.of_fr hf₃ ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩
        fun _ hB => by omega,
      hfr₂.trans (hf₃.mono (fun x hx => by simp only [win] at hx; unfold BV; omega)
        fun B hB => by unfold BA; omega),
      (kv3 _ (by frame_tac)).trans e201, (kv3 _ (by frame_tac)).trans e1002, Or.inl ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, (kv3 _ (by frame_tac)).trans e200, ?_, hag, ?_, ?_,
      (kv3 _ (by frame_tac)).trans e5⟩
    · exact hu₃.trans (hF.compact.card_survC _ _ i)
    · rw [hF.compact.matC_succ, onesOn_cast]; exact hh₃
    · rw [hF.compact.matC_succ]; exact rowsAt_cast _ hrows₃
    · have e : colC (matOf X I) (stateOf X I) (i + 1) = fun b =>
          Rank.rankIn ((survC (matOf X I) (stateOf X I) i).image
            (lastC (matOf X I) (stateOf X I) i))
            (lastC (matOf X I) (stateOf X I) i
              ((survC (matOf X I) (stateOf X I) i).orderEmbOfFin
                (hF.compact.card_survC _ _ i) b)) :=
        funext (hF.compact.colC_succ _ _ i)
      rw [e]
      exact colAt_cast (hF.compact.card_survC _ _ i) (fun a => Rank.rankIn
        ((survC (matOf X I) (stateOf X I) i).image (lastC (matOf X I) (stateOf X I) i))
          (lastC (matOf X I) (stateOf X I) i a)) hcol₃
    · rw [hF.compact.origL_succ]
      have e : ((List.finRange (uC (matOf X I) (stateOf X I) i)).filter
          (· ∈ survC (matOf X I) (stateOf X I) i)).map
            (fun a : Fin (uC (matOf X I) (stateOf X I) i) =>
              (origL (matOf X I) (stateOf X I) i).getD a.val 0) =
          ((List.finRange (uC (matOf X I) (stateOf X I) i)).filter
            (· ∈ survC (matOf X I) (stateOf X I) i)).map
              (fun a => (embC (matOf X I) (stateOf X I) i a).val) :=
        List.map_congr_left fun a _ => getD_origL _ _ i a
      rw [← e]
      exact horig₃
    · rw [hf₃.arr _ (by frame_tac)]; exact hlog₂
    · rw [hoff₃, e202, e208, card_sdiff_actAt_succ, Nat.add_assoc]
      congr 2
      exact hF.compact.card_remC_eq _ _ i
    · rw [hf₃.arr _ (by frame_tac)]; exact hout₂
  obtain ⟨g, hg, hgo⟩ := hout
  have hg₁ : σ₁.arr (d + 9) = List.ofFn g := (hf₁.arr _ (by frame_tac)).trans hg
  by_cases hr0 : #(smallSet (cutC (matOf X I) (stateOf X I) i) (2 ^ i)) = 0
  · refine wp_ite_of_eq (hr₁.trans hr0) ?_
    rw [wp_skip]
    have hR0 : removedAt (matOf X I) (stateOf X I) i = ∅ := by
      rw [← card_eq_zero, ← hF.compact.card_remC_eq]; exact hr0
    exact key (0 + 1) σ₁ (by omega) hctx₁ (Fr.refl σ₁)
      ⟨g, hg₁, outAt_succ_of_empty hgo hR0⟩
  · refine wp_ite_of_ne (by rw [hr₁]; exact hr0) ?_
    have horig₁ : origL (matOf X I) (stateOf X I) i <+: σ₁.arr (d + 101) := by
      rw [hf₁.arr _ (by frame_tac)]; exact hinst.orig
    have ho' : ∀ x ∈ origL (matOf X I) (stateOf X I) i, x < n := by
      intro x hx
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
      exact (embC _ _ i a).isLt
    have e202 : σ₁.var (v + 202) =
        I.names.length + #((stateOf X I).act \ actAt (matOf X I) (stateOf X I) i) :=
      (hf₁.var _ (by frame_tac)).trans hoff
    have hcap₁ := hctx₁.cap
    unfold phaseCells at hcap₁
    have huu : uC (matOf X I) (stateOf X I) i * uC (matOf X I) (stateOf X I) i ≤ n * n :=
      Nat.mul_le_mul hu hu
    refine (hF.run.localRun hL (cutC (matOf X I) (stateOf X I) i)
      (lastC (matOf X I) (stateOf X I) i)
      (origL (matOf X I) (stateOf X I) i) hu esR hesR hr₁ hm₁ hctx₁.one e202 hedg₁ hrc₁ hrl₁
      List.length_ofFn horig₁ ho' hctx₁.lenOut (Dead.mono hctx₁.dead (by omega) (by omega))
      hctx₁.tape hctx₁.head hctx₁.words (by omega) (origL_nodup _ _ i)
      (off_add_card_smallSet_le hF.compact hnd i)).mono
      fun c₂ σ₂ ⟨hc₂, ⟨π, hπ, hw, hk⟩, _, _, hf₂⟩ => ?_
    have hcc : Residual.componentCost (Dense.compCost Fl)
        (Pieces.graph (compressMat (cutC (matOf X I) (stateOf X I) i)
          (smallSet (cutC (matOf X I) (stateOf X I) i) (2 ^ i)) rfl) univ)
        ⟨[], rcolOf (compressMat (cutC (matOf X I) (stateOf X I) i)
          (smallSet (cutC (matOf X I) (stateOf X I) i) (2 ^ i)) rfl)
          (compressCol (lastC (matOf X I) (stateOf X I) i)
            (smallSet (cutC (matOf X I) (stateOf X I) i) (2 ^ i)) rfl)⟩ =
        phaseCalls (Dense.compCost Fl) (matOf X I) (stateOf X I) i :=
      hF.records.componentCost_R hF.compact _ _ _ i
    have hctx₂ := hctx₁.of_fr hf₂ ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩
      fun _ hB => by omega
    refine key (c₂ + 1) σ₂ (by omega) hctx₂ hf₂ ?_
    refine hF.records.outAt_succ hF.compact (C := C) hgo π hπ hctx₂.lenOut (fun b => ?_)
      (fun x hx => ?_)
    · have e := hw b
      rw [getD_origL] at e
      exact e
    · have e := hk x.val (fun b hb => hx b (Fin.ext (by rw [hb, getD_origL]; rfl)))
      rw [e, hg₁]
      simp

end GraphLinear.PhasesMachine
