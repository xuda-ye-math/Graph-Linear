import GraphLinear.PhasesMachine.PhasesRun
import GraphLinear.Dense.Alloc

/-!
# The new second procedure in both modes

`second_runs`: the scales and the block of the dense branch, the naming with its comparison and
the phases. Against a reference graph `G` (`SRef`: `G = X` when the run records) the routine
rejects exactly when the words of the compared data differ (`DriverV2.dataWords`); otherwise it
runs its continuation in the state of `DriverV2.SecondPostV` with the log `pLog`. The cost is at
most `200000 (Phases.cmpCount A j sidesRule (dataOf G) X + 1)`.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Phases Scales Input Pilot
open scoped Classical
open Routines.Tape Machine External

variable {n : ℕ}

/-- The free cells of the procedure: the block of the naming (`13 n + b n + 3`), the free cells
of the naming and of `Dense.compStage` (`200 (n + m + 1) + n² + M`), the capacity arrays
(`logCap n + 14 n + 22 m + 4`) and the free cells of the phases (`phaseCells n m M`). -/
def secondCells (n m M : ℕ) : ℕ := 3000 * (n + m + 1) + 2 * (n * n) + 2 * M

/-- **The procedure in either mode** (from `Dense.denseInit_spec`,
`Dense.denseAlloc_runs`, `NamingSpec` and `phases_runs`): against the reference graph `G`
(`SRef`: `G = X` when the run records), the routine rejects exactly when the words of the
compared data differ (`DriverV2.dataWords`); otherwise it runs its continuation after the second
procedure on `X` (`DriverV2.SecondPostV` with the log `pLog`). The cost is at most
`200000 (Phases.cmpCount A j sidesRule (dataOf G) X + 1)`. -/
theorem second_runs {Pr : Procs} (hC : Contracts Pr) (hF : Facts) {BP : BlocksMachine.Procs}
    (hB : BlocksMachine.Contracts BP) {naming : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt}
    (hN : NamingSpec naming) {loc : ℕ → ℕ → Stmt}
    {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ} {w M t a v d vref dref e A j : ℕ}
    {X G : Graph n} {es : List (Fin n × Fin n)} (hL : Dense.LocalSpec w n C Fl M loc)
    (hes : IsEdgeList X es) (hW : Dense.Words w n) (hFl : ∀ k, Dense.compCost Fl k ≤ f A j k)
    (hcells : secondCells n es.length M ≤ (n + 2) ^ e) :
    Runs w (second Pr BP naming loc t a v d vref dref)
      (fun σ => Driver.Ready w t a n (Incidence.vals es) (fun B => d ≤ B ∧ B < d + 2000)
          ((n + 2) ^ e) σ ∧ (t + 5 ≤ v ∨ v + 6000 ≤ t) ∧ (a + 4 ≤ d ∨ d + 2000 ≤ a) ∧
        SRef w v d vref dref n X G σ)
      (fun _ => DriverV2.dataWords n (dataOf sidesRule G) ≠
        DriverV2.dataWords n (dataOf sidesRule X))
      (DriverV2.SecondPostV LinearV2.secondSide C pLog w v d X ((n + 2) ^ e))
      (fun _ => 200000 * (cmpCount A j sidesRule (dataOf sidesRule G) X + 1)) := by
  rintro k Q σ hQ ⟨hR, hsept, hsepa, hmode⟩ hex hk
  have hm : es.length ≤ n * n := by rw [hes.length_eq]; exact edgeCount_le_sq X
  have hb := b_le_succ n
  have hlc := logCap_le n
  have hcap := hR.cap
  unfold secondCells at hcells
  have hW2 := hW.2.1
  have hsq : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by ring
  rw [hsq] at hW2
  unfold second
  rw [wp_seq]
  refine (Dense.denseInit_spec w t v n σ hR.rows.var_n hR.rows.var_one (by omega)
    (by omega)).mono fun c₀ σ₀ ⟨hc₀, hvb, hvl, hvb1, hvn1, hi₀, he₀⟩ => ?_
  have hlive₀ : σ₀.live = σ.live := he₀.live
  have hused₀ : σ₀.used = σ.used := he₀.used
  have hfresh : ∀ B, d ≤ B → B < d + 2000 → B ∉ σ.live ∧ σ.arr B = [] :=
    fun B h1 h2 => hR.fresh B ⟨h1, h2⟩
  have hR₀ : HasRows t a n (Incidence.vals es) σ₀ :=
    hR.rows.congr (he₀.var _ (by simp only [win]; omega)) (he₀.var _ (by simp only [win]; omega))
      (he₀.var _ (by simp only [win]; omega)) (he₀.arr _ not_false) (he₀.arr _ not_false)
      (he₀.arr _ not_false)
  refine (Dense.denseAlloc_runs (w := w) t v d n (b n) _ (fun c o => Q (c₀ + c) o) σ₀
    (hQ.shift c₀) ⟨hR₀.var_n, hvb1, hvn1, fun i hi => by rw [hlive₀]; exact (hfresh _ (by omega)
      (by omega)).1, by rw [hused₀]; omega⟩ (fun h => h.elim)
    fun _ σ₁ ⟨hlen, hl7, hl8, hl13, hi₁, he₁⟩ => ?_).mono fun c τ h => h
  have hv₁ : ∀ x, σ₁.var x = σ₀.var x := fun x => he₁.var x not_false
  have hE₁ : Dense.Env w M t a v d n (Incidence.vals es) σ₁ :=
    { rows := hR₀.congr (hv₁ _) (hv₁ _) (hv₁ _) (he₁.arr _ (by omega)) (he₁.arr _ (by omega))
        (he₁.arr _ (by omega))
      sep := ⟨by omega, by omega⟩
      vb := (hv₁ _).trans hvb
      vl := (hv₁ _).trans hvl
      vb1 := (hv₁ _).trans hvb1
      vn1 := (hv₁ _).trans hvn1
      len := hlen
      lenLog := hl7
      lenHist := hl8
      lenOff := hl13
      scratch := fun i h1 h2 hmem => by
        rw [he₁.live, hlive₀] at hmem
        rcases List.mem_append.1 hmem with h | h
        · simp only [Dense.blockArrays, List.mem_cons, List.not_mem_nil, or_false] at h
          omega
        · exact (hfresh _ (by omega) (by omega)).1 h
      dead := fun i h1 h2 => by
        rw [he₁.arr _ (by omega), he₀.arr _ not_false]
        exact (hfresh _ (by omega) (by omega)).2
      tape := he₁.tape.trans (he₀.tape.trans hR.tape)
      head := he₁.head.trans (he₀.head.trans hR.head)
      cap := by rw [he₁.used, hused₀, length_incidenceVals]; omega }
  have hfG : ∀ (G' : Graph n), (LinearV2.secondSide.fails G' ↔ Naming.sides G' = none) :=
    fun G' => LinearV2.secondSide_fails_iff G'
  have hRef : NamingMachine.RefMode v d vref dref X (Naming.sidesData G) σ₁ := by
    rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨h1, h2, hL'⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · refine Or.inr ⟨by omega, by omega, ?_, fun p hp => ?_⟩
      · rw [hv₁, he₀.var _ (by simp only [win]; omega), hL'.flag]
        rcases hs : Naming.sides G with _ | IG
        · rw [ite_eq_left ((hfG G).2 hs)]; simp [Naming.sidesData, hs]
        · rw [ite_eq_right (fun h => by rw [(hfG G).1 h] at hs; exact absurd hs (by simp))]
          simp [Naming.sidesData, hs]
      · rw [he₁.arr _ (by omega), he₀.arr _ not_false]; exact (hL'.data p hp).2
  rw [wp_seq]
  refine (hN w M t a v d vref dref n X es (Naming.sidesData G) σ₁ hes hW hE₁ hRef).mono
    fun c₂ σ₂ ⟨hc₂, hNO, hfr₂⟩ => ?_
  have hE₂ := hE₁.of_fr hfr₂ le_rfl
  have hout₂ : σ₂.out = σ.out := by rw [hfr₂.ext.out, he₁.out, he₀.out]
  have hgr₂ : Driver.Grows (win v 0 6000) (fun B => d ≤ B ∧ B < d + 2000) (13 * n + b n + 3)
      σ σ₂ := by
    have g0 := he₀.grows hi₀ (fun B h => by simp at h) (le_refl 0)
    have g1 := he₁.grows hi₁ (fun B hB => by
      simp only [Dense.blockArrays, List.mem_cons, List.not_mem_nil, or_false] at hB
      omega) (le_refl (13 * n + b n + 3))
    have g2 := hfr₂.ext.grows hfr₂.inp (fun B h => by simp at h) (le_refl 0)
    refine ((g0.trans g1).trans g2).mono (fun x hx => ?_) (fun B hB => ?_) (by omega)
    · beta_reduce at hx
      simp only [win, or_false] at hx ⊢
      omega
    · beta_reduce at hB
      simp only [false_or, true_or, and_true] at hB
      omega
  have hcmp : n + es.length ≤ cmpCount A j sidesRule (dataOf sidesRule G) X := by
    unfold cmpCount; rw [← hes.length_eq]; omega
  have hQa : ∀ c c' o, c ≤ c' → Q c' o → Q c o := hQ
  by_cases hok : Naming.sidesData X = Naming.sidesData G
  · have hok1 : σ₂.var (v + 5) = 1 := by rw [hNO.ok, ite_eq_left hok]
    refine wp_ite_of_ne (by rw [hok1]; omega) ?_
    rcases hsx : Naming.sides X with _ | I
    · -- the naming declines: the continuation with the flag `0`
      have hf0 : σ₂.var (v + 4) = 0 := by rw [hNO.flag, hsx]; rfl
      refine wp_ite_of_eq hf0 ?_
      have hfx : LinearV2.secondSide.fails X := (hfG X).2 hsx
      have hsG : Naming.sides G = none := by
        have h1 : Naming.sidesData G = none := by rw [← hok]; simp [Naming.sidesData, hsx]
        simpa [Naming.sidesData] using h1
      have hnD : ¬ (DriverV2.dataWords n (dataOf sidesRule G) ≠
          DriverV2.dataWords n (dataOf sidesRule X)) := by
        rw [dataOf_of_fails sidesRule (G := G) hsG, dataOf_of_fails sidesRule (G := X) hsx]
        simp
      refine (hk hnD σ₂ ⟨?_, fun h => absurd hfx h, ?_, ?_⟩).mono
        fun c τ hq => hQa _ _ _ ?_ hq
      · rw [hf0, ite_eq_left hfx]
      · refine ⟨by rw [hf0, ite_eq_left hfx], hNO.data, fun h => absurd hfx h,
          fun D hD => ?_⟩
        rw [dataOf_of_fails sidesRule (G := X) hsx] at hD
        exact absurd hD (by simp)
      · exact hgr₂.mono (fun _ h => h) (fun _ h => h) (by omega)
      · beta_reduce
        omega
    · -- the phases
      have hf1 : σ₂.var (v + 4) = 1 := by rw [hNO.flag, hsx]; rfl
      refine wp_ite_of_ne (by rw [hf1]; omega) ?_
      obtain ⟨hnd, -⟩ := Naming.compStage_inputs hsx
      have hDX : dataOf sidesRule X = some (phaseData (#(Residual.rest I),
          edgeCount (Residual.restGraph X I)) (matOf X I) (stateOf X I)) :=
        dataOf_of_sides sidesRule hsx
      set DX := phaseData (#(Residual.rest I), edgeCount (Residual.restGraph X I)) (matOf X I)
        (stateOf X I) with hDXd
      have hsdX : Naming.sidesData X = some (#(Residual.rest I),
          edgeCount (Residual.restGraph X I)) := by simp [Naming.sidesData, hsx]
      obtain ⟨IG, hsG⟩ : ∃ IG, Naming.sides G = some IG := by
        rcases hs : Naming.sides G with _ | IG
        · rw [hok] at hsdX; simp [Naming.sidesData, hs] at hsdX
        · exact ⟨IG, rfl⟩
      obtain ⟨DG, hDG⟩ : ∃ DG, dataOf sidesRule G = some DG := ⟨_, dataOf_of_sides sidesRule hsG⟩
      have hsz : DG.size = (#(Residual.rest I), edgeCount (Residual.restGraph X I)) := by
        have h1 := map_size_dataOf_sidesRule G
        rw [hDG, ← hok, hsdX] at h1
        simpa using h1
      have hrec : dref = d → DG = DX := by
        intro hdd
        rcases hmode with ⟨-, -, rfl⟩ | ⟨-, h2, -⟩
        · rw [hDX] at hDG; exact (Option.some.inj hDG).symm
        · omega
      have hcc : cmpCount A j sidesRule (dataOf sidesRule G) X =
          n + edgeCount X + cmpPhaseCount (f A j) DG (matOf X I) (stateOf X I) := by
        rw [cmpCount, hDG]
        show n + edgeCount X + cmpBranch A j X (some DG) (Naming.sides X) = _
        rw [hsx, cmpBranch_some_some, ite_eq_left hsz]
      have hmono := cmpPhaseCount_mono hFl DG (matOf X I) (stateOf X I)
      have hlen0 : es.length = edgeCount X := hes.length_eq
      -- the precondition of the phases
      have hpre : PhEntry w M t a v d vref dref n X es I DG σ₂ := by
        refine ⟨hE₂, hW, hNO.named I hsx, hok1, hf1, hNO.data, ?_, fun i hi => ?_, ?_, hsept,
          hsepa⟩
        · rcases hmode with ⟨h1, h2, -⟩ | ⟨h1, h2, hL'⟩
          · exact Or.inl ⟨h1, h2⟩
          · have e : σ₂.arr (dref + 100) = σ.arr (dref + 100) := hgr₂.arr _ (by omega)
            refine Or.inr ⟨h1, h2, by rw [e]; exact hL'.words DG hDG, by
              rw [e]; exact hL'.len (fun h => by rw [(hfG G).1 h] at hsG; simp at hsG)⟩
        · refine ⟨fun hmem => ?_, ?_⟩
          · rw [hfr₂.ext.live, List.nil_append, he₁.live, hlive₀, List.mem_append] at hmem
            rcases hmem with h | h
            · simp only [Dense.blockArrays, List.mem_cons, List.not_mem_nil, or_false] at h
              omega
            · exact (hfresh _ (by omega) (by omega)).1 h
          · rw [hfr₂.ext.arr _ (by omega), he₁.arr _ (by omega), he₀.arr _ not_false]
            exact (hfresh _ (by omega) (by omega)).2
        · rw [hfr₂.ext.used, he₁.used, hused₀]
          unfold capCells phaseCells
          omega
      refine phases_runs hC hF hB hL hes hsx hDX hrec k
        (fun c o => Q (c₀ + (13 * n + b n + 17 + (c₂ + (c + 1 + 1)))) o) σ₂
        (fun c c' o h hq => hQa _ _ _ (by omega) hq) hpre ?_ ?_
      · intro hd
        have hD : DriverV2.dataWords n (dataOf sidesRule G) ≠
            DriverV2.dataWords n (dataOf sidesRule X) := by
          intro h
          obtain ⟨i, hi, hne⟩ := hd
          exact hne ((dataWords_eq_iff X G).1 h.symm |>.2 DX DG hDX hDG i hi)
        rw [hout₂]
        refine hQa _ _ _ ?_ (hex hD)
        beta_reduce
        omega
      · intro hnd' τ hτ
        have hnD : ¬ (DriverV2.dataWords n (dataOf sidesRule G) ≠
            DriverV2.dataWords n (dataOf sidesRule X)) := by
          refine not_not.2 ((dataWords_eq_iff X G).2
            ⟨hok, fun DX' DG' h1 h2 i hi => ?_⟩).symm
          rw [hDX] at h1
          rw [hDG] at h2
          cases h1
          cases h2
          by_contra hne
          exact hnd' ⟨i, hi, hne⟩
        refine (hk hnD τ ⟨?_, fun _ => hτ.out, ⟨?_, hτ.data, fun _ => hτ.len, fun D hD => ?_⟩,
          ?_⟩).mono fun c τ' hq => hQa _ _ _ ?_ hq
        · rw [hτ.flag, ite_eq_right (fun h => by rw [(hfG X).1 h] at hsx; simp at hsx)]
        · rw [hτ.flag, ite_eq_right (fun h => by rw [(hfG X).1 h] at hsx; simp at hsx)]
        · rw [hDX] at hD
          cases hD
          exact hτ.words
        · refine (hgr₂.trans hτ.grows).mono (fun x hx => by simpa using hx)
            (fun B hB => by simpa using hB) ?_
          unfold capCells
          omega
        · beta_reduce
          omega
  · have hok0 : σ₂.var (v + 5) = 0 := by rw [hNO.ok, ite_eq_right hok]
    refine wp_ite_of_eq hok0 ?_
    have hD : DriverV2.dataWords n (dataOf sidesRule G) ≠
        DriverV2.dataWords n (dataOf sidesRule X) :=
      fun h => hok ((dataWords_eq_iff X G).1 h.symm).1
    refine wp_reject_of (Q := fun c o => Q (c₀ + (13 * n + b n + 17 + (c₂ + (c + 1)))) o) ?_
    rw [hout₂]
    refine hQa _ _ _ ?_ (hex hD)
    beta_reduce
    omega

end GraphLinear.PhasesMachine
