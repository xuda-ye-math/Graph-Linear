import GraphLinear.PhasesMachine.Loop

/-!
# The body of the phases

`body_wp`: the preparation (`PrepSpec`) and the start (three rounds and `Thin`) give the state
before phase `0`; the loop gives the state after the phases.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Phases Scales Input Pilot
open scoped Classical

variable {n : ℕ}

/-- The precondition of the body of the phases (after `Dense.compStage`, `sizes` and the
allocation of the capacity arrays): the incidence lists, the residual input and `sigRank`, the
static context, `ok = 1`, the separations. -/
structure PhPre (w M t a v d vref dref n : ℕ) (X : Graph n) (es : List (Fin n × Fin n))
    (I : Residual.Input n) (DG : RunData) (ρ : HState) : Prop where
  rows : HasRows t a n (Incidence.vals es) ρ
  named : Dense.Named v d I ρ
  sr : ∀ x ∈ Residual.rest I, (ρ.arr (d + 10))[x.val]? = some (Residual.sigRank X I x)
  ctx : PCtx w M t v d vref dref n es.length DG ρ
  ok : ρ.var (v + 5) = 1
  sept : t + 5 ≤ v ∨ v + 6000 ≤ t
  sepa : a + 4 ≤ d ∨ d + 2000 ≤ a

/-- **The body of the phases** (from `PrepSpec`, `GlueSpec.startStage`, `loopInit_wp`,
`loop_wp`): the preparation and the start give the state before phase `0` (`PAt … 0`), the loop
the state after the phases. -/
theorem body_wp {Pr : Procs} (hC : Contracts Pr) (hF : Facts) {BP : BlocksMachine.Procs}
    (hB : BlocksMachine.Contracts BP)
    {loc : ℕ → ℕ → Stmt} {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ}
    {w M t a v d vref dref : ℕ} {X : Graph n} {I : Residual.Input n}
    {es : List (Fin n × Fin n)} {DX DG : RunData} {ρ : HState}
    (hL : Dense.LocalSpec w n C Fl M loc) (hes : IsEdgeList X es)
    (hI : Naming.sides X = some I) (hDXs : dataOf sidesRule X = some DX)
    (hrec : dref = d → DG = DX) (hpre : PhPre w M t a v d vref dref n X es I DG ρ) :
    WP w (phaseBody Pr BP loc t a v d dref) (fun c τ =>
      c ≤ 600 * (n + es.length + 1) + 4100 * (n + 2 * es.length + 1) + 4 +
        turnsCost Fl DG (matOf X I) (stateOf X I) (b n) ∧
      LoopPost (fun _ Y ρ => ρ = Relations.localCanon C Y) w M t v d vref dref n es.length
        X I DX DG ρ τ) ρ := by
  have hnd := Naming.sides_names_nodup hI
  have hDX := dataOf_eq hI hDXs
  have hctx := hpre.ctx
  have hsep := hpre.sept
  have hcap := hctx.cap
  unfold phaseCells at hcap
  have hV : #(Residual.rest I) ≤ n := by
    have h := card_le_univ (Residual.rest I)
    rwa [Fintype.card_fin] at h
  have hJ : onesOn (matJ (Residual.restGraph X I) (Residual.rest I)) univ ≤ 2 * es.length := by
    rw [hes.length_eq]; exact onesOn_matJ_le X I
  unfold phaseBody
  rw [wp_seq]
  refine (hC.prep w t a v d n X es I ρ hes hnd hpre.rows hpre.named hpre.sr hpre.sept hpre.sepa
    hctx.one hctx.lenOut (hctx.lenN 101 (by simp)) (hctx.lenN 102 (by simp))
    (hctx.lenN1 114 (by simp)) hctx.lenJ (Dead.mono hctx.dead (by omega) (by omega))
    (by omega)).mono
    fun c₁ ρ₁ ⟨hc₁, hu₁, hh₁, hrows₁, hcol₁, horig₁, hnames₁, hoff₁, hpos₁, hf₁⟩ => ?_
  have hctx₁ := hctx.of_fr hf₁ ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩
    fun _ hB => by omega
  rw [wp_seq]
  refine (hF.glue.startStage hB (c₀ := Residual.sigRank X I) hu₁ hh₁ hctx₁.one hrows₁ hcol₁
    (colJ_lt X I) (fun i hi => ?_) (by rw [hctx₁.lenN1 104 (by simp)]; omega)
    (by rw [hctx₁.lenA]; omega) (Dead.mono hctx₁.dead (by omega) (by omega))
    (by have := hctx₁.cap; unfold phaseCells at this; omega)).mono
    fun c₂ ρ₂ ⟨hc₂, hrows₂, hcol₂, hh₂, hf₂⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      · rw [hctx₁.lenN _ (by simp)]; exact hV
  have hctx₂ := hctx₁.of_fr hf₂ ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩
    fun _ hB => by omega
  rw [wp_seq]
  refine (loopInit_wp (v := v) (by have := hctx₂.words.1; omega)).mono
    fun c₃ ρ₃ ⟨hc₃, ht₃, hi₃, hfl₃, hf₃⟩ => ?_
  have hctx₃ := hctx₂.of_fr hf₃ ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩
    fun _ hB => hB.elim
  -- the state before phase `0`
  have kv : ∀ x, ¬ (x = v + 200 ∨ x = v + 202 ∨ x = v + 1000 ∨ x = v + 1001 ∨
      win v 1200 1400 x) → ¬ win v 1001 1200 x →
      ¬ (x = v + 1002 ∨ x = v + 201 ∨ x = v + 203) → ρ₃.var x = ρ.var x :=
    fun x h1 h2 h3 => ((hf₃.var x h3).trans (hf₂.var x h2)).trans (hf₁.var x h1)
  have kv1 : ∀ x, ¬ win v 1001 1200 x → ¬ (x = v + 1002 ∨ x = v + 201 ∨ x = v + 203) →
      ρ₃.var x = ρ₁.var x := fun x h2 h3 => (hf₃.var x h3).trans (hf₂.var x h2)
  have ka2 : ∀ B, ρ₃.arr B = ρ₂.arr B := fun B => hf₃.arr B id
  have ka1 : ∀ B, ¬ (B = d + 102 ∨ B = d + 104 ∨ B = d + 105 ∨ B = d + 116 ∨ B = d + 117 ∨
      B = d + 118 ∨ d + 200 ≤ B ∧ B < d + 280) → ρ₃.arr B = ρ₁.arr B :=
    fun B h => (ka2 B).trans (hf₂.arr B h)
  have hP0 : PAt (fun _ Y ρ => ρ = Relations.localCanon C Y) v d X I DX DG 0 ρ₃ := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _), ?_, ?_, ?_⟩,
      hi₃, ht₃⟩
    · exact (kv1 _ (by frame_tac) (by frame_tac)).trans hu₁
    · exact (hf₃.var _ (by frame_tac)).trans hh₂
    · exact hrows₂.of_eq (ka2 _) (ka2 _)
    · exact hcol₂.of_eq (ka2 _)
    · rw [ka1 _ (by omega)]; exact horig₁
    · rw [kv1 _ (by frame_tac) (by frame_tac), hpos₁]; rfl
    · exact List.nil_prefix
    · rw [kv1 _ (by frame_tac) (by frame_tac), hoff₁]
      simp [actAt_zero, stateOf, Phases.start]
    · refine ⟨fun x => (ρ₁.arr (d + 9)).getD x.val 0, ?_, ?_,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · rw [ka1 _ (by omega)]
        refine List.ext_getElem (by rw [List.length_ofFn, hctx₁.lenOut]) fun k h1 h2 => ?_
        simp only [List.getElem_ofFn]
        exact (List.getD_eq_getElem _ _ h1).symm
      · intro k hk
        have e := hnames₁ k hk
        simp only [List.getD_eq_getElem?_getD, e, Option.getD_some]
    · rw [kv _ (by frame_tac) (by frame_tac) (by frame_tac)]; exact hpre.ok
  have hfl : ρ₃.var (v + 203) = 1 := by
    rw [hfl₃, hctx₂.bn]; have := one_le_b n; simp; omega
  refine (loop_wp hC hF hB hL hes hsep hnd hDXs hDX hrec hctx₃ hP0 hfl).mono
    fun c₄ τ ⟨hc₄, hctx₄, hfr₄, hcase⟩ => ⟨by omega, hctx₄, ?_, hcase⟩
  have f1 : Fr (BV v) (BA d) ρ ρ₁ :=
    hf₁.mono (fun x hx => by simp only [win] at hx; unfold BV; omega)
    fun B hB => by unfold BA; omega
  have f2 : Fr (BV v) (BA d) ρ₁ ρ₂ :=
    hf₂.mono (fun x hx => by simp only [win] at hx; unfold BV; omega)
    fun B hB => by unfold BA; omega
  have f3 : Fr (BV v) (BA d) ρ₂ ρ₃ := hf₃.mono (fun x hx => by unfold BV; omega) fun _ h => h.elim
  exact ((f1.trans f2).trans f3).trans hfr₄

end GraphLinear.PhasesMachine
