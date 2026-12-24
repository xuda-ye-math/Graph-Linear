import GraphLinear.PhasesMachine.Body

/-!
# The phases as a routine

`phases_runs`: after a successful naming, the global colours `sigRank` (`Dense.compStage_spec`),
the sizes and the allocation of the nineteen capacity arrays, the body; the routine rejects
exactly when the turn words of some phase differ from the reference, and otherwise runs its
continuation inside the scopes of the capacity arrays, with an admissible output in the
labelling and the phase words in the log.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Phases Scales Input Pilot
open scoped Classical

variable {n : ℕ}

/-- The words of an edge list are as many as its edges. -/
theorem length_incidenceVals (es : List (Fin n × Fin n)) :
    (Incidence.vals es).length = es.length := by
  simp [Incidence.vals]

/-- The cells of the capacity arrays. -/
def capCells (n m : ℕ) : ℕ := logCap n + 14 * n + 22 * m + 4

/-- The state in which the phases start: the block of the naming (`Dense.Env`), the residual
input, the flag and `ok` of the naming (both `1`), its data, the mode of the phases, the arrays
of the phases dead and empty, the free cells, the separations. -/
structure PhEntry (w M t a v d vref dref n : ℕ) (X : Graph n) (es : List (Fin n × Fin n))
    (I : Residual.Input n) (DG : RunData) (σ : HState) : Prop where
  env : Dense.Env w M t a v d n (Incidence.vals es) σ
  words : Dense.Words w n
  named : Dense.Named v d I σ
  ok : σ.var (v + 5) = 1
  flag : σ.var (v + 4) = 1
  data : NamingMachine.DataAt d X σ
  mode : PMode v d vref dref n DG σ
  fresh : Dead (d + 100) 500 σ
  cap : σ.used + capCells n es.length + phaseCells n es.length M < 2 ^ w
  sept : t + 5 ≤ v ∨ v + 6000 ≤ t
  sepa : a + 4 ≤ d ∨ d + 2000 ≤ a

/-- The state after the phases (every test passed): the flag, an admissible output in `d + 9`,
the data of the naming, the phase words in `d + 100`, the frame of the block. -/
structure PhOut (C : Relations.GraphCanonizer) (w v d n : ℕ) (X : Graph n)
    (es : List (Fin n × Fin n)) (DX : RunData) (σ τ : HState) : Prop where
  flag : τ.var (v + 4) = 1
  out : ∃ π : Equiv.Perm (Fin n), IndepOutput sidesRule C X π ∧ τ.arr (d + 9) = permWords π
  data : NamingMachine.DataAt d X τ
  len : (τ.arr (d + 100)).length = logCap n
  words : phaseWords (b n) DX <+: τ.arr (d + 100)
  grows : Driver.Grows (win v 0 6000) (fun B => d ≤ B ∧ B < d + 2000) (capCells n es.length) σ τ

/-- **The phases as a routine** (from `Dense.compStage_spec`, `GlueSpec.sizes`, `wp_scopes`,
`body_wp`, `out_final`): after a successful naming, it rejects exactly when the turn words of
some phase differ from the reference, and otherwise runs its continuation after the phases. -/
theorem phases_runs {Pr : Procs} (hC : Contracts Pr) (hF : Facts) {BP : BlocksMachine.Procs}
    (hB : BlocksMachine.Contracts BP) {loc : ℕ → ℕ → Stmt} {C : Relations.GraphCanonizer}
    {Fl : ℕ → ℕ}
    {w M t a v d vref dref : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {I : Residual.Input n} {DX DG : RunData} (hL : Dense.LocalSpec w n C Fl M loc)
    (hes : IsEdgeList X es) (hI : Naming.sides X = some I) (hDXs : dataOf sidesRule X = some DX)
    (hrec : dref = d → DG = DX) :
    Runs w (phases Pr BP loc t a v d dref)
      (PhEntry w M t a v d vref dref n X es I DG)
      (fun _ => ∃ i < b n, turnWords DX i ≠ turnWords DG i)
      (PhOut C w v d n X es DX)
      (fun _ => 12000 * (n + es.length + 1) + logCap n + 61 * b n + 40 +
        30000 * cmpPhaseCount (Dense.compCost Fl) DG (matOf X I) (stateOf X I)) := by
  intro k Q σ hQ hpre hex hk
  obtain ⟨hnd, hcol⟩ := Naming.compStage_inputs hI
  have hE := hpre.env
  have hsep := hpre.sept
  have hsepa := hpre.sepa
  have hcap := hpre.cap
  unfold capCells phaseCells at hcap
  have hm : es.length ≤ n * n := by rw [hes.length_eq]; exact edgeCount_le_sq X
  have hlc := logCap_le n
  have hW := hpre.words
  unfold phases
  rw [wp_seq]
  refine (Dense.compStage_spec w M t a v d n X es I σ hes hnd hcol hE hpre.named).mono
    fun c₁ σ₁ ⟨hc₁, hcomps₁, hfr₁⟩ => ?_
  have v1 : ∀ x, ¬ win v 6 200 x → σ₁.var x = σ.var x := fun x h => hfr₁.ext.var x h
  have a1 : ∀ B, ¬ (d ≤ B ∧ B < d + 100 ∧ (False ∨ B ≠ d + 7)) → σ₁.arr B = σ.arr B :=
    fun B h => hfr₁.ext.arr B h
  have ht₁ : σ₁.var t = n := (v1 t (by frame_tac)).trans hE.rows.var_n
  have ht1₁ : σ₁.var (t + 1) = 2 * es.length := by
    rw [v1 _ (by frame_tac), hE.rows.var_m2, length_incidenceVals]
  have hv₁ : σ₁.var v = b n := (v1 v (by frame_tac)).trans hE.vb
  rw [wp_seq]
  have h2m := two_mul_edgeCount_add_le X
  rw [← hes.length_eq] at h2m
  have hsq : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by ring
  have hW2 := hW.2.1
  rw [hsq] at hW2
  refine (sizes_wp (m := es.length) ht₁ ht1₁ hv₁ hsep (by omega)).mono
    fun c₂ σ₂ ⟨hc₂, h204, h210, h211, h212, hf₂⟩ => ?_
  have v2 : ∀ x, ¬ (x = v + 204 ∨ x = v + 210 ∨ x = v + 211 ∨ x = v + 212) →
      σ₂.var x = σ₁.var x := fun x h => hf₂.var x h
  have a2 : ∀ B, σ₂.arr B = σ₁.arr B := fun B => hf₂.arr B id
  have ht₂ : σ₂.var t = n := (v2 t (by frame_tac)).trans ht₁
  have ht1₂ : σ₂.var (t + 1) = 2 * es.length := (v2 _ (by frame_tac)).trans ht1₁
  have hv3₂ : σ₂.var (v + 3) = n + 1 :=
    (v2 _ (by frame_tac)).trans ((v1 _ (by frame_tac)).trans hE.vn1)
  have hlive₂ : σ₂.live = σ.live := by rw [hf₂.live, hfr₁.ext.live, List.nil_append]
  have hused₂ : σ₂.used = σ.used := by rw [hf₂.used, hfr₁.ext.used, Nat.add_zero]
  have hnd2 : ((capSizes t v d).map Prod.fst).Nodup := by simp [capSizes]
  have hfrl : ∀ B, d + 100 ≤ B → B < d + 600 → B ∉ σ.live ∧ σ.arr B = [] := fun B h1 h2 => by
    have h := hpre.fresh (B - (d + 100)) (by omega)
    rwa [show d + 100 + (B - (d + 100)) = B by omega] at h
  have hlv : ∀ p ∈ capSizes t v d, p.1 ∉ σ₂.live := by
    intro p hp
    rw [hlive₂]
    simp only [capSizes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hfrl _ (by omega) (by omega)).1
  have hsum : ((capSizes t v d).map fun p => σ₂.var p.2).sum = capCells n es.length := by
    simp only [capSizes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht₂, ht1₂,
      hv3₂, h210, h211, h212]
    unfold capCells
    ring
  have hsum1 : ((capSizes t v d).map fun p => σ₂.var p.2 + 1).sum =
      capCells n es.length + 19 := by
    simp only [capSizes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht₂, ht1₂,
      hv3₂, h210, h211, h212]
    unfold capCells
    ring
  refine wp_scopes (capSizes t v d) σ₂ (fun c o => Q (c₁ + (c₂ + c)) o) hnd2 hlv
    (by rw [hsum, hused₂]; unfold capCells; omega) ?_
  rw [hsum1]
  have vρ : ∀ x, (allocs σ₂ (capSizes t v d)).var x = σ₂.var x := fun x => by rw [allocs_var]
  have notcap : ∀ B, (B < d + 100 ∨ d + 119 ≤ B) → B ∉ (capSizes t v d).map Prod.fst := by
    intro B hB
    simp only [capSizes, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have aρ : ∀ B, (B < d + 100 ∨ d + 119 ≤ B) →
      (allocs σ₂ (capSizes t v d)).arr B = σ₂.arr B :=
    fun B h => allocs_arr_of_not_mem _ _ _ (notcap B h)
  have lρ : ∀ p ∈ capSizes t v d, ((allocs σ₂ (capSizes t v d)).arr p.1).length = σ₂.var p.2 :=
    allocs_length _ σ₂ hnd2
  have liveρ : (allocs σ₂ (capSizes t v d)).live =
      ((capSizes t v d).map Prod.fst).reverse ++ σ.live := by rw [allocs_live, hlive₂]
  have usedρ : (allocs σ₂ (capSizes t v d)).used = σ.used + capCells n es.length := by
    rw [allocs_used _ _ hnd2 hlv, hsum, hused₂]
  have kv : ∀ x, ¬ win v 6 200 x → ¬ (x = v + 204 ∨ x = v + 210 ∨ x = v + 211 ∨ x = v + 212) →
      (allocs σ₂ (capSizes t v d)).var x = σ.var x :=
    fun x h1 h2 => ((vρ x).trans (v2 x h2)).trans (v1 x h1)
  have ka1 : ∀ B, (B < d + 100 ∨ d + 119 ≤ B) → (allocs σ₂ (capSizes t v d)).arr B = σ₁.arr B :=
    fun B h => (aρ B h).trans (a2 B)
  have ka : ∀ B, (B < d ∨ d + 119 ≤ B) → (allocs σ₂ (capSizes t v d)).arr B = σ.arr B :=
    fun B h => (ka1 B (by omega)).trans (a1 B (by omega))
  have hnamed : Dense.Named v d I (allocs σ₂ (capSizes t v d)) :=
    ⟨((vρ _).trans (v2 _ (by frame_tac))).trans hcomps₁.named.nn,
      by rw [ka1 _ (by omega)]; exact hcomps₁.named.names,
      (ka1 _ (by omega)).trans hcomps₁.named.marks,
      fun x hx => by rw [ka1 _ (by omega)]; exact hcomps₁.named.cols x hx⟩
  have hctxρ : PCtx w M t v d vref dref n es.length DG (allocs σ₂ (capSizes t v d)) := by
    refine ⟨hW, ?_, (kv _ (by frame_tac) (by frame_tac)).trans hE.vb,
      (kv _ (by frame_tac) (by frame_tac)).trans hE.vn1, (vρ _).trans h204,
      (kv _ (by frame_tac) (by frame_tac)).trans hE.rows.var_n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rcases hpre.mode with h | ⟨h1, h2, h3, h4⟩
      · exact Or.inl h
      · have e : (allocs σ₂ (capSizes t v d)).arr (dref + 100) = σ.arr (dref + 100) :=
          ka _ (by omega)
        exact Or.inr ⟨h1, h2, e ▸ h3, e ▸ h4⟩
    · rw [ka1 _ (by omega), hfr₁.len, hE.len 9 (by omega) (by omega) (by omega)]
    · exact (lρ (d + 100, v + 212) (by simp [capSizes])).trans h212
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (lρ (_, t) (by simp [capSizes])).trans ht₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        exact (lρ (_, v + 3) (by simp [capSizes])).trans hv3₂
    · exact (lρ (d + 105, v + 210) (by simp [capSizes])).trans h210
    · exact (lρ (d + 107, v + 211) (by simp [capSizes])).trans h211
    · exact (lρ (d + 113, v + 211) (by simp [capSizes])).trans h211
    · exact (lρ (d + 115, t + 1) (by simp [capSizes])).trans ht1₂
    · intro i hi
      refine ⟨?_, ?_⟩
      · rw [liveρ, List.mem_append, not_or]
        refine ⟨?_, (hfrl _ (by omega) (by omega)).1⟩
        rw [List.mem_reverse]
        exact notcap _ (by omega)
      · rw [ka _ (by omega)]
        exact (hfrl _ (by omega) (by omega)).2
    · rw [allocs_tape, hf₂.tape, hfr₁.ext.tape]; exact hE.tape
    · rw [allocs_head, hf₂.head, hfr₁.ext.head]; exact hE.head
    · rw [usedρ]; unfold phaseCells capCells; omega
  have hpreρ : PhPre w M t a v d vref dref n X es I DG (allocs σ₂ (capSizes t v d)) :=
    ⟨hE.rows.congr ((kv _ (by frame_tac) (by frame_tac)))
      ((kv _ (by frame_tac) (by frame_tac))) ((kv _ (by frame_tac) (by frame_tac)))
      (ka _ (by omega)) (ka _ (by omega)) (ka _ (by omega)), hnamed,
      fun x hx => by rw [ka1 _ (by omega)]; exact hcomps₁.sr x hx, hctxρ,
      (kv _ (by frame_tac) (by frame_tac)).trans hpre.ok, hsep, hsepa⟩
  rw [wp_seq]
  refine (body_wp hC hF hB hL hes hI hDXs hrec hpreρ).mono
    fun c₃ τ₃ ⟨hc₃, hctx₃, hfr₃, hcase⟩ => ?_
  have hTC := turnsCost_le Fl DG (matOf X I) (stateOf X I)
  have hout₃ : τ₃.out = σ.out := by
    rw [hfr₃.out, allocs_out, hf₂.out, hfr₁.ext.out]
  rcases hcase with hP | ⟨h0, hd⟩
  · refine wp_ite_of_ne (by rw [hP.1.ok]; omega) ?_
    have hnex : ¬ ∃ i < b n, turnWords DX i ≠ turnWords DG i :=
      fun ⟨i, hi, h⟩ => h (hP.1.agree i hi)
    refine (hk hnex τ₃ ?_).mono fun c τ' hq => hQ _ _ _ ?_ hq
    · obtain ⟨g, hg, hgo⟩ := hP.1.out
      obtain ⟨π, hπ, hpw⟩ := hF.records.out_final (lc := fun _ Y ρ => ρ = Relations.localCanon C Y)
        (fun _ Y => ⟨Relations.localCanon C Y, rfl⟩) hnd hgo
      have e7 : τ₃.arr (d + 7) = σ.arr (d + 7) := by
        rw [hfr₃.arr _ (by unfold BA; omega), ka1 _ (by omega)]
        exact a1 _ (by simp)
      refine ⟨?_, ⟨π, Or.inl ⟨I, hI, hπ⟩, hg.trans hpw.symm⟩, ?_, hctx₃.lenLog, hP.1.log, ?_⟩
      · rw [hfr₃.var _ (by unfold BV; omega), kv _ (by frame_tac) (by frame_tac)]
        exact hpre.flag
      · intro p hp
        rw [e7]
        exact hpre.data p hp
      · refine ⟨fun x hx => ?_, fun B hB => ?_, fun B hB hmem => ?_, ?_, ?_, hout₃, ?_, ?_⟩
        · simp only [win] at hx
          rw [hfr₃.var _ (by unfold BV; omega), kv _ (by frame_tac) (by frame_tac)]
        · rw [hfr₃.arr _ (by unfold BA; omega), ka _ (by omega)]
        · rw [hfr₃.live, liveρ, List.mem_append, List.mem_reverse] at hmem
          rcases hmem with h | h
          · exact absurd h (notcap _ (by omega))
          · exact h
        · rw [hfr₃.used, usedρ]
        · rw [hfr₃.inp, allocs_inp, hf₂.inp, hfr₁.inp]
        · rw [hfr₃.tape, allocs_tape, hf₂.tape, hfr₁.ext.tape]
        · rw [hfr₃.head, allocs_head, hf₂.head, hfr₁.ext.head]
    · beta_reduce
      have := hsum1
      unfold capCells at this ⊢
      omega
  · refine wp_ite_of_eq h0 ?_
    refine wp_reject_of (Q := fun c o => Q (c₁ + (c₂ + (c₃ + (c + 1) +
      (capCells n es.length + 19)))) o) ?_
    rw [hout₃]
    have hle : c₁ + (c₂ + (c₃ + (2 + 1) + (capCells n es.length + 19))) ≤
        12000 * (n + es.length + 1) + logCap n + 61 * b n + 40 +
          30000 * cmpPhaseCount (Dense.compCost Fl) DG (matOf X I) (stateOf X I) := by
      unfold capCells; omega
    exact hQ _ _ _ hle (hex hd)

end GraphLinear.PhasesMachine
