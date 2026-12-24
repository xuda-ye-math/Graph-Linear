import GraphLinear.Driver.Frames
import GraphLinear.KernelMachine.BranchRuns

/-!
# The pipelines of the kernel procedure with their frames

The entries of the kernel procedure of the driver are built from three chains of stages of the
kernel branch (`KernelMachine`): the stages up to the second test (`frontProg`), the branch on
the first graph (`KernelMachine.branchProg`) and the comparison mode
(`KernelMachine.branchHProg`). This module states their contracts in the form that the entries
need: the stages allocate only arrays with the offsets `1000, …, 1349`, so that another array
of the block of the procedure may be live around them, and the frames are frames `Grows` of
the driver.

* `front_runs`: the stages up to the second test decline exactly when the procedure declines;
* `branchG_runs`: the branch on the first graph, with the labelling in the array `1037` and the
  number of ambiguous vertices in the variable `1800`;
* `branchH_runs`: the comparison mode, which rejects exactly when the procedure declines or the
  number of ambiguous vertices differs from the given number, and otherwise has the same
  results.
-/

namespace GraphLinear.Driver.KernelEntry

open Finset Machine Input External Structured Structured.Incidence Decomp HEGraph Kernel
  Routines Relations Routines.Tape Pilot KernelMachine

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {es : List (Fin n × Fin n)} {ℓ U : ℕ}
  {R : KernelMachine.Procs} {W : Program} {A j cS : ℕ} {S : Program} {t a w : ℕ}

/-! ### The arrays allocated by a chain of stages -/

/-- An array allocated by a list of stages is given by one of them. -/
theorem mem_newOf {a : ℕ} : ∀ {Ss : List Shape} {B : ℕ}, B ∈ newOf a Ss →
    ∃ T ∈ Ss, ∃ i ∈ T.giveA, B = a + i
  | [], B, hB => by simp [newOf] at hB
  | T :: Ts, B, hB => by
    rw [newOf, List.mem_append] at hB
    rcases hB with h | h
    · obtain ⟨T', hT', i, hi, e⟩ := mem_newOf h
      exact ⟨T', List.mem_cons_of_mem _ hT', i, hi, e⟩
    · rw [Shape.new, List.mem_reverse, List.mem_map] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨T, List.mem_cons_self, i, hi, rfl⟩

/-- The arrays allocated by stages inside a window of arrays lie in the window. -/
theorem newOf_inRange {shapes : List Shape} {V₀ V₁ A₀ A₁ a B : ℕ}
    (hR : ∀ T ∈ shapes, T.InRange V₀ V₁ A₀ A₁) (hB : B ∈ newOf a shapes) :
    a + A₀ ≤ B ∧ B < a + A₁ := by
  obtain ⟨T, hT, i, hi, rfl⟩ := mem_newOf hB
  have := (hR T hT).2 i (List.mem_append_right _ hi)
  omega

/-! ### The windows of the stages -/

/-- The program of the stages up to the second test: `k` is run when both tests pass, `kN`
when one of them fails. -/
def frontProg (R : KernelMachine.Procs) (t a : ℕ) (k kN : Stmt) : Stmt :=
  R.decompose t a <| leavesP t a <| R.firstTest t a <| .ite (t + 1222)
    (R.balls t a <| R.seedNames t a <| R.messages t a <| R.colours t a <|
      .ite (t + 1801) k kN) kN

theorem runAll_front (k kN : Stmt) :
    runAll (frontStages G es ℓ R t a) k kN = frontProg R t a k kN := rfl

set_option maxRecDepth 100000 in
/-- The stages up to the second test form a well-formed chain. -/
theorem chainF : Chain [2, 3] [0, 1, 4, 999] frontShapes := by decide

set_option maxRecDepth 100000 in
/-- The stages up to the second test use the variables `1000, …, 1999` and the arrays
`1000, …, 1349`. -/
theorem inRangeF : ∀ T ∈ frontShapes, T.InRange 1000 2000 1000 1350 := by decide

set_option maxRecDepth 100000 in
/-- The stages of the branch use the variables `1000, …, 3600` and the arrays
`1000, …, 1349`. -/
theorem inRangeG : ∀ T ∈ frontShapes ++ backShapes, T.InRange 1000 3601 1000 1350 := by decide

set_option maxRecDepth 100000 in
/-- The stages of the comparison mode use the variables `1000, …, 3600` and the arrays
`1000, …, 1349`. -/
theorem inRangeH :
    ∀ T ∈ frontShapes ++ guardShape :: backShapes, T.InRange 1000 3601 1000 1350 := by decide

/-! ### The contracts -/

/-- The values of the variables at the start of a chain, apart from those of the incidence
lists. -/
theorem vars_start {σ : HState} {FV : List ℕ} (h8 : 998 ∈ FV → σ.var (t + 998) = U)
    (h9 : σ.var (t + 999) = ℓ) (hFV : ∀ x ∈ FV, x < 1000) :
    ∀ p ∈ VL G es ℓ U, p.1 ∈ FV → 5 ≤ p.1 → σ.var (t + p.1) = p.2 := by
  intro p hp hx h5
  have hlt := hFV _ hx
  unfold VL at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h8 hx | exact h9 | (exfalso; revert h5 hlt; norm_num)

/-- **The stages up to the second test.** From the incidence lists of an edge list of `G` and
the scale `ℓ` in the variable `999`, with the arrays `1000, …, 1349` dead, the chain runs its
first continuation when the kernel procedure accepts `G` and its second continuation when it
declines; it changes only the variables `1000, …, 1999` and allocates only arrays among
`1000, …, 1349`. -/
theorem front_runs (hC : KernelMachine.Contracts R) (hes : IsEdgeList G es)
    (hw : 4096 * (n + es.length + 1) < 2 ^ w) (hℓ : ℓ ^ 10 < 2 ^ w) :
    Structured.Runs2 w (frontProg R t a)
      (fun σ => HasRows t a n (vals es) σ ∧ σ.var (t + 999) = ℓ ∧
        (∀ i, 1000 ≤ i → i < 1350 → a + i ∉ σ.live) ∧
        σ.used + capOf (frontStages G es ℓ R t a) < 2 ^ w ∧ Quiet σ)
      (fun _ => ¬ KernelAccepts G ℓ)
      (fun σ τ => Grows (win t 1000 2000) (fun B => a + 1000 ≤ B ∧ B < a + 1350)
        (keepOf (frontStages G es ℓ R t a)) σ τ)
      (fun σ τ => Grows (win t 1000 2000) (fun B => a + 1000 ≤ B ∧ B < a + 1350)
        (keepOf (frontStages G es ℓ R t a)) σ τ)
      (fun _ => runCost (frontStages G es ℓ R t a)) := by
  have hSp : Specs w t a (FL G es ℓ fun _ _ => 1) (VL G es ℓ 0) (frontStages G es ℓ R t a) :=
    front_specs hC hes hw hℓ
  exact (pipeline_runs (frontStages G es ℓ R t a) frontShapes rfl [2, 3] [0, 1, 4, 999] chainF
    inRangeF hSp).mono
    (fun σ hp => ⟨holds_start hp.1 (vars_start (fun h => by simp at h) hp.2.1
      (by decide)), hp.2.2⟩)
    (fun _ _ => decOf_front.symm)
    (fun σ τ _ _ hτ => hτ.2.2.grows hτ.2.1 (fun B hB => newOf_inRange inRangeF hB) le_rfl)
    (fun σ τ _ _ hτ => by
      obtain ⟨h1, new, e, he, hnew, h2⟩ := hτ
      exact h2.grows h1 hnew he)
    (fun _ _ => le_rfl)

variable {κW : ℕ} {F : ∀ u, Graph u → Graph u}

/-- **The kernel branch on the first graph** (`kernel prop::completion`). As
`KernelMachine.branch_runs`, with only the arrays `1000, …, 1349` required to be dead, and with
the frames of the driver: in both cases the branch changes only the variables
`1000, …, 3600` and allocates only arrays among `1000, …, 1349`. -/
theorem branchG_runs (hC : KernelMachine.Contracts R) (hW : WiebkingSpec A j W κW F)
    (hS : ShiloachSpec cS S) (hes : IsEdgeList G es) (hw : 4096 * (n + es.length + 1) < 2 ^ w)
    (hℓ : ℓ ^ 10 < 2 ^ w) (hok : LocalOK w κW (numAmbiguous G ℓ)) :
    Structured.Runs2 w (branchProg R W cS S t a)
      (fun σ => HasRows t a n (vals es) σ ∧ σ.var (t + 999) = ℓ ∧
        (∀ i, 1000 ≤ i → i < 1350 → a + i ∉ σ.live) ∧
        σ.used + capOf (stagesG G es ℓ (locOf (hW.canonizerAt w)) R W A j cS S t a) < 2 ^ w ∧
        Quiet σ)
      (fun _ => ¬ KernelAccepts G ℓ)
      (fun σ τ => (∃ π, kernelRel (localCanonRel (hW.canonizerAt w)) ℓ G π ∧
          τ.arr (a + 1037) = permWords π) ∧
        τ.var (t + 1800) = numAmbiguous G ℓ ∧
        Grows (win t 1000 3601) (fun B => a + 1000 ≤ B ∧ B < a + 1350)
          (keepOf (stagesG G es ℓ (locOf (hW.canonizerAt w)) R W A j cS S t a)) σ τ)
      (fun σ τ => Grows (win t 1000 3601) (fun B => a + 1000 ≤ B ∧ B < a + 1350)
        (keepOf (stagesG G es ℓ (locOf (hW.canonizerAt w)) R W A j cS S t a)) σ τ)
      (fun _ => runCost (stagesG G es ℓ (locOf (hW.canonizerAt w)) R W A j cS S t a)) := by
  have hSp : Specs w t a (FL G es ℓ (locOf (hW.canonizerAt w))) (VL G es ℓ 0)
      (stagesG G es ℓ (locOf (hW.canonizerAt w)) R W A j cS S t a) :=
    Specs.append (front_specs hC hes hw hℓ) fun hd =>
      back_specs hC hW hS hes (not_not.1 fun h => hd (decOf_front.2 h)) hw hℓ hok
  exact (pipeline_runs _ _ (stagesG_shapes G es ℓ _ R W A j cS S t a) [2, 3] [0, 1, 4, 999]
    chainG inRangeG hSp).mono
    (fun σ hp => ⟨holds_start hp.1 (vars_start (fun h => by simp at h) hp.2.1
      (by decide)), hp.2.2⟩)
    (fun _ _ => decOf_stagesG.symm)
    (fun σ τ _ _ hτ => ⟨hτ.1.1 _ mem_pi
        (show 1037 ∈ [2, 3] ++ allA (frontShapes ++ backShapes) by decide),
      hτ.1.var_eq (by unfold VL; mem_tac)
        (show 1800 ∈ [0, 1, 4, 999] ++ allV (frontShapes ++ backShapes) by decide),
      hτ.2.2.grows hτ.2.1 (fun B hB => newOf_inRange inRangeG hB) le_rfl⟩)
    (fun σ τ _ _ hτ => by
      obtain ⟨h1, new, e, he, hnew, h2⟩ := hτ
      exact h2.grows h1 hnew he)
    (fun _ _ => le_rfl)

/-- **The kernel branch in the comparison mode.** As `KernelMachine.branchH_runs`, with only
the arrays `1000, …, 1349` required to be dead, the number of ambiguous vertices in the
variable `1800` and the frame of the driver. -/
theorem branchH_runs (hC : KernelMachine.Contracts R) (hW : WiebkingSpec A j W κW F)
    (hS : ShiloachSpec cS S) (hes : IsEdgeList G es) (hw : 4096 * (n + es.length + 1) < 2 ^ w)
    (hℓ : ℓ ^ 10 < 2 ^ w) (hok : LocalOK w κW (numAmbiguous G ℓ)) :
    Runs w (branchHProg R W cS S t a)
      (fun σ => HasRows t a n (vals es) σ ∧ (σ.var (t + 998) = U ∧ σ.var (t + 999) = ℓ) ∧
        (∀ i, 1000 ≤ i → i < 1350 → a + i ∉ σ.live) ∧
        σ.used + capOf (stagesH G es ℓ U (locOf (hW.canonizerAt w)) R W A j cS S t a) < 2 ^ w ∧
        Quiet σ)
      (fun _ => ¬ KernelAccepts G ℓ ∨ numAmbiguous G ℓ ≠ U)
      (fun σ τ => (∃ π, kernelRel (localCanonRel (hW.canonizerAt w)) ℓ G π ∧
          τ.arr (a + 1037) = permWords π) ∧
        τ.var (t + 1800) = numAmbiguous G ℓ ∧
        Grows (win t 1000 3601) (fun B => a + 1000 ≤ B ∧ B < a + 1350)
          (keepOf (stagesH G es ℓ U (locOf (hW.canonizerAt w)) R W A j cS S t a)) σ τ)
      (fun _ => runCost (stagesH G es ℓ U (locOf (hW.canonizerAt w)) R W A j cS S t a) + 2) := by
  have hSp : Specs w t a (FL G es ℓ (locOf (hW.canonizerAt w))) (VL G es ℓ U)
      (stagesH G es ℓ U (locOf (hW.canonizerAt w)) R W A j cS S t a) :=
    Specs.append (front_specs hC hes hw hℓ) fun hd =>
      ⟨guardStage_spec (vx := U) (vy := numAmbiguous G ℓ) (by unfold VL; mem_tac)
        (by unfold VL; mem_tac) eq_comm (by omega), fun _ =>
        back_specs hC hW hS hes (not_not.1 fun h => hd (decOf_front.2 h)) hw hℓ hok⟩
  have h := (pipeline_runs _ _ (stagesH_shapes G es ℓ U _ R W A j cS S t a) [2, 3]
    [0, 1, 4, 998, 999] chainH inRangeH hSp).mono
    (pre' := fun σ => HasRows t a n (vals es) σ ∧ (σ.var (t + 998) = U ∧ σ.var (t + 999) = ℓ) ∧
      (∀ i, 1000 ≤ i → i < 1350 → a + i ∉ σ.live) ∧
      σ.used + capOf (stagesH G es ℓ U (locOf (hW.canonizerAt w)) R W A j cS S t a) < 2 ^ w ∧
      Quiet σ)
    (dec' := fun _ => ¬ KernelAccepts G ℓ ∨ numAmbiguous G ℓ ≠ U)
    (post' := fun σ τ => (∃ π, kernelRel (localCanonRel (hW.canonizerAt w)) ℓ G π ∧
        τ.arr (a + 1037) = permWords π) ∧
      τ.var (t + 1800) = numAmbiguous G ℓ ∧
      Grows (win t 1000 3601) (fun B => a + 1000 ≤ B ∧ B < a + 1350)
        (keepOf (stagesH G es ℓ U (locOf (hW.canonizerAt w)) R W A j cS S t a)) σ τ)
    (postN' := fun σ τ => τ.out = σ.out)
    (fun σ hp => ⟨holds_start hp.1 (vars_start (fun _ => hp.2.1.1) hp.2.1.2 (by decide)),
      hp.2.2⟩)
    (fun _ _ => decOf_stagesH.symm)
    (fun σ τ _ _ hτ => ⟨hτ.1.1 _ mem_pi
        (show 1037 ∈ [2, 3] ++ allA (frontShapes ++ guardShape :: backShapes) by decide),
      hτ.1.var_eq (by unfold VL; mem_tac)
        (show 1800 ∈ [0, 1, 4, 998, 999] ++ allV (frontShapes ++ guardShape :: backShapes) by
          decide),
      hτ.2.2.grows hτ.2.1 (fun B hB => newOf_inRange inRangeH hB) le_rfl⟩)
    (fun σ τ _ _ hτ => by
      obtain ⟨-, new, e, -, -, he⟩ := hτ
      exact he.out)
    (fun _ _ => le_rfl)
  exact h.reject fun σ τ hτ => hτ

end GraphLinear.Driver.KernelEntry
