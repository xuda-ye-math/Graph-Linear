import GraphLinear.PhasesMachine.TurnRun

/-!
# The loop of the phases

`loop_wp`: the `b n` turns of the phase loop by `wp_loop` (the variant is the number of turns
left while the flag is set), in at most `turnsCost` operations, which is at most
`61 b n + 30000 Phases.cmpPhaseCount` (`turnsCost_le`); `loopInit_wp`, the start of the loop.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Phases Scales Input Pilot
open scoped Classical

variable {n : ℕ}

/-- The cost of the turns `0, …, i - 1` with their loop tests. -/
noncomputable def turnsCost (Fl : ℕ → ℕ) (DG : RunData) (A : Mat n) (s₀ : State n) (i : ℕ) :
    ℕ :=
  ∑ i' ∈ range i, (turnCost Fl DG A s₀ i' + 1)

/-- The state after the loop: the context, the frame of the loop, and either the state after
the last phase (every test passed) or a failed test with `ok = 0` and different turn words. -/
def LoopPost (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop)
    (w M t v d vref dref n m : ℕ) (X : Graph n) (I : Residual.Input n) (DX DG : RunData)
    (σ₀ τ : HState) : Prop :=
  PCtx w M t v d vref dref n m DG τ ∧ Fr (BV v) (BA d) σ₀ τ ∧
    (PAt lc v d X I DX DG (b n) τ ∨
      (τ.var (v + 5) = 0 ∧ ∃ i < b n, turnWords DX i ≠ turnWords DG i))

/-- **The loop of the `b n` phases** (proved from `turn_wp` by `wp_loop`; the variant is the
number of turns left while the flag is set). -/
theorem loop_wp {Pr : Procs} (hC : Contracts Pr) (hF : Facts) {BP : BlocksMachine.Procs}
    (hB : BlocksMachine.Contracts BP)
    {loc : ℕ → ℕ → Stmt} {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ}
    {w M t v d vref dref : ℕ} {X : Graph n} {I : Residual.Input n}
    {es : List (Fin n × Fin n)} {DX DG : RunData} {σ : HState}
    (hL : Dense.LocalSpec w n C Fl M loc) (hes : IsEdgeList X es)
    (hsep : t + 5 ≤ v ∨ v + 6000 ≤ t) (hnd : I.names.Nodup)
    (hDXs : dataOf sidesRule X = some DX)
    (hDX : DX = phaseData DX.size (matOf X I) (stateOf X I)) (hrec : dref = d → DG = DX)
    (hctx : PCtx w M t v d vref dref n es.length DG σ)
    (hP : PAt (fun _ Y ρ => ρ = Relations.localCanon C Y) v d X I DX DG 0 σ)
    (hfl : σ.var (v + 203) = 1) :
    WP w (.loop (v + 203) (turn Pr BP loc v d dref)) (fun c τ =>
      c ≤ turnsCost Fl DG (matOf X I) (stateOf X I) (b n) + 1 ∧
      LoopPost (fun _ Y ρ => ρ = Relations.localCanon C Y) w M t v d vref dref n es.length
        X I DX DG σ τ) σ := by
  have hb := one_le_b n
  refine wp_loop (fun k τ => ∃ i ≤ b n, k ≤ turnsCost Fl DG (matOf X I) (stateOf X I) i ∧
      PCtx w M t v d vref dref n es.length DG τ ∧ Fr (BV v) (BA d) σ τ ∧
      ((PAt (fun _ Y ρ => ρ = Relations.localCanon C Y) v d X I DX DG i τ ∧
          τ.var (v + 203) = if i < b n then 1 else 0) ∨
        (τ.var (v + 5) = 0 ∧ τ.var (v + 203) = 0 ∧
          ∃ i' < b n, turnWords DX i' ≠ turnWords DG i')))
    (fun τ => if τ.var (v + 203) = 0 then 0 else b n + 1 - τ.var (v + 201)) ?_ ?_
    ⟨0, Nat.zero_le _, by simp [turnsCost], hctx, Fr.refl σ, Or.inl ⟨hP, by rw [hfl]; simp; omega⟩⟩
  · rintro k τ ⟨i, hi, hk, hctx', hfr', hcase⟩ hne
    rcases hcase with ⟨hP', hfl'⟩ | ⟨-, h0, -⟩
    · have hib : i < b n := by
        by_contra h
        rw [ite_eq_right h] at hfl'
        exact hne hfl'
      refine (turn_wp hC hF hB hL hes hsep hnd hDXs hDX hrec hctx' hP' hib).mono
        fun c τ' ⟨hc, hctx'', hfr'', hcase'⟩ => ⟨⟨i + 1, hib, ?_, hctx'', hfr'.trans hfr'', ?_⟩, ?_⟩
      · unfold turnsCost at hk ⊢
        rw [sum_range_succ]
        omega
      · rcases hcase' with h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, i, hib, h3⟩
      · have hV : (if τ.var (v + 203) = 0 then 0 else b n + 1 - τ.var (v + 201)) =
            b n + 1 - i := by
          rw [ite_eq_right hne, hP'.2.1]
        rw [hV]
        rcases hcase' with ⟨hP'', hfl''⟩ | ⟨-, h2, -⟩
        · rw [hfl'', hP''.2.1]
          split_ifs <;> omega
        · rw [h2]
          simp
          omega
    · exact absurd h0 hne
  · rintro k τ ⟨i, hi, hk, hctx', hfr', hcase⟩ h0
    refine ⟨?_, hctx', hfr', ?_⟩
    · have := (show turnsCost Fl DG (matOf X I) (stateOf X I) i ≤
          turnsCost Fl DG (matOf X I) (stateOf X I) (b n) from
        sum_le_sum_of_subset (range_mono hi))
      omega
    · rcases hcase with ⟨hP', hfl'⟩ | ⟨h1, -, h3⟩
      · have hib : i = b n := by
          by_contra h
          rw [ite_eq_left (show i < b n by omega)] at hfl'
          rw [hfl'] at h0
          exact absurd h0 one_ne_zero
        subst hib
        exact Or.inl hP'
      · exact Or.inr ⟨h1, h3⟩

/-- The cost of the turns is bounded by the counted cost of the compared phases: `61 b n` for
the constants and the tests, and `30000` times `Phases.cmpPhaseCount` with the cost
`Dense.compCost Fl` of a local call. -/
theorem turnsCost_le (Fl : ℕ → ℕ) (DG : RunData) (A : Mat n) (s₀ : State n) :
    turnsCost Fl DG A s₀ (b n) ≤ 61 * b n + 30000 * cmpPhaseCount (Dense.compCost Fl) DG A s₀ := by
  unfold turnsCost turnCost cmpPhaseCount
  rw [mul_sum]
  have h : ∀ i ∈ range (b n), 60 + (if PassAct DG A s₀ i then 30000 * phaseWork A s₀ i else 0) +
      (if PassHist DG A s₀ i then phaseCalls (Dense.compCost Fl) A s₀ i else 0) + 1 ≤
      61 + 30000 * ((if PassAct DG A s₀ i then phaseWork A s₀ i else 0) +
        if PassHist DG A s₀ i then phaseCalls (Dense.compCost Fl) A s₀ i else 0) := by
    intro i _
    split_ifs <;> omega
  calc _ ≤ ∑ i ∈ range (b n), (61 + 30000 * ((if PassAct DG A s₀ i then phaseWork A s₀ i else 0) +
        if PassHist DG A s₀ i then phaseCalls (Dense.compCost Fl) A s₀ i else 0)) :=
        sum_le_sum h
    _ = _ := by rw [sum_add_distrib]; simp [mul_comm]

/-- The counted cost of the compared phases is monotone in the cost of a call. -/
theorem cmpPhaseCount_mono {fc fc' : ℕ → ℕ} (h : ∀ k, fc k ≤ fc' k) (D : RunData) (A : Mat n)
    (s₀ : State n) : cmpPhaseCount fc D A s₀ ≤ cmpPhaseCount fc' D A s₀ := by
  unfold cmpPhaseCount phaseCalls Pieces.calls
  refine sum_le_sum fun i _ => Nat.add_le_add_left ?_ _
  split_ifs
  · exact sum_le_sum fun T _ => h _
  · exact le_rfl

/-- **The start of the loop** : `t := 1`, `i := 0`, the flag `[0 < b n]`. -/
theorem loopInit_wp {w v : ℕ} {σ : HState} (hw : 1 < 2 ^ w) :
    WP w (loopInit v) (fun c τ => c ≤ 3 ∧ τ.var (v + 1002) = 1 ∧ τ.var (v + 201) = 0 ∧
      τ.var (v + 203) = (if 0 < σ.var v then 1 else 0) ∧
      Fr (fun x => x = v + 1002 ∨ x = v + 201 ∨ x = v + 203) (fun _ => False) σ τ) σ := by
  unfold loopInit
  rw [wp_seq, wp_const]
  refine ⟨hw, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_alu]
  refine ⟨by simp only [Machine.AluOp.eval]; split_ifs <;> omega, by omega, by simp, by simp,
    by simp [Machine.AluOp.eval], ?_⟩
  exact (((Fr.setVar σ (Or.inl rfl) 1).trans (Fr.setVar _ (Or.inr (Or.inl rfl)) 0)).trans
    (Fr.setVar _ (Or.inr (Or.inr rfl)) _))

end GraphLinear.PhasesMachine
