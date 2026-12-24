import GraphLinear.KernelMachine.Branch
import GraphLinear.Pilot.Code

/-!
# The kernel procedure on the machine: the contracts of the branch

`branch_runs` is the contract of the kernel branch on the first graph (`kernel
prop::completion`): from the incidence lists of an edge list of `G` and the scale `ℓ` in the
variable `999`, the branch runs its declining continuation when the kernel procedure declines
`G`, and otherwise its continuation with the words of a labelling `π` such that
`kernelRel (localCanonRel C) ℓ G π` in the array `1037`, for the canonizer `C` of the tape
program at the word length of the run. `branchH_runs` is the contract of the comparison mode on
a second graph. Both follow from the contracts of the stages (`Contracts R`), a tape program of
the Wiebking hypothesis and a routine of Shiloach's theorem; the cost is `runCost`, the costs
of the stages up to the first that declines.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input External Structured Structured.Incidence Decomp HEGraph Kernel
  Routines Relations Routines.Tape Pilot

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {es : List (Fin n × Fin n)} {ℓ U : ℕ}
  {loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k)} {R : Procs} {W : Program} {A j cS : ℕ}
  {S : Program} {t a w : ℕ}

/-- The incidence lists are the facts at the start of the branch, with the given values of the
other variables. -/
theorem holds_start {σ : HState} {FV : List ℕ} (hr : HasRows t a n (vals es) σ)
    (hV : ∀ p ∈ VL G es ℓ U, p.1 ∈ FV → 5 ≤ p.1 → σ.var (t + p.1) = p.2) :
    Holds t a (FL G es ℓ loc) (VL G es ℓ U) [2, 3] FV σ := by
  refine ⟨fun p hp hi => ?_, fun p hp hx => ?_⟩
  · rcases List.mem_append.1 hp with h0 | hK
    · simp only [FL0, List.mem_cons, List.not_mem_nil, or_false] at h0
      rcases h0 with rfl | rfl
      · exact hr.placed.2
      · exact hr.offs
    · have h1 := (by decide : ∀ x ∈ [1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009,
        1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024,
        1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037],
        x ∉ [2, 3]) p.1 (FLK_fst G es ℓ loc ▸ List.mem_map_of_mem hK)
      exact absurd hi h1
  · by_cases h5 : 5 ≤ p.1
    · exact hV p hp hx h5
    · unfold VL at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      · exact hr.var_n
      · simpa [vals] using hr.var_m2
      · exact hr.var_one
      all_goals exact absurd (by norm_num) h5

variable {κW : ℕ} {F : ∀ u, Graph u → Graph u}

/-- **The contract of the kernel branch on the first graph** (`kernel prop::completion`). From
the incidence lists of an edge list of `G` and the scale `ℓ` in the variable `999`, with the
arrays `1000, …, 1999` dead, on a blank tape: when the kernel procedure declines `G` the branch
runs its declining continuation, with the incidence lists intact and only arrays of the branch
allocated; when it accepts, the branch runs its continuation with the words of a labelling `π`
such that `kernelRel (localCanonRel C) ℓ G π` in the array `1037`, for the canonizer
`C = hW.canonizerAt w`, and the number of ambiguous vertices in the variable `1800`. It spends
at most `runCost` operations: the costs of its stages up to the first failed test. -/
theorem branch_runs (hC : Contracts R) (hW : WiebkingSpec A j W κW F) (hS : ShiloachSpec cS S)
    (hes : IsEdgeList G es) (hw : 4096 * (n + es.length + 1) < 2 ^ w) (hℓ : ℓ ^ 10 < 2 ^ w)
    (hok : LocalOK w κW (numAmbiguous G ℓ)) :
    Runs2 w (branchProg R W cS S t a)
      (fun σ => HasRows t a n (vals es) σ ∧ σ.var (t + 999) = ℓ ∧
        (∀ i, 1000 ≤ i → i < 2000 → a + i ∉ σ.live) ∧
        σ.used + capOf (stagesG G es ℓ (locOf (hW.canonizerAt w)) R W A j cS S t a) < 2 ^ w ∧
        Quiet σ)
      (fun _ => ¬ KernelAccepts G ℓ)
      (fun σ τ => (∃ π, kernelRel (localCanonRel (hW.canonizerAt w)) ℓ G π ∧
          τ.arr (a + 1037) = permWords π) ∧
        τ.var (t + 1800) = numAmbiguous G ℓ ∧ τ.inp = σ.inp ∧
        Ext (win t 1000 3601) (fun B => a + 1000 ≤ B ∧ B < a + 2000)
          (newOf a (frontShapes ++ backShapes))
          (keepOf (stagesG G es ℓ (locOf (hW.canonizerAt w)) R W A j cS S t a)) σ τ)
      (fun σ τ => τ.inp = σ.inp ∧ ∃ new e,
        e ≤ keepOf (stagesG G es ℓ (locOf (hW.canonizerAt w)) R W A j cS S t a) ∧
        (∀ B ∈ new, a + 1000 ≤ B ∧ B < a + 2000) ∧
        Ext (win t 1000 3601) (fun B => a + 1000 ≤ B ∧ B < a + 2000) new e σ τ)
      (fun _ => runCost (stagesG G es ℓ (locOf (hW.canonizerAt w)) R W A j cS S t a)) := by
  have hSp : Specs w t a (FL G es ℓ (locOf (hW.canonizerAt w))) (VL G es ℓ 0)
      (stagesG G es ℓ (locOf (hW.canonizerAt w)) R W A j cS S t a) :=
    Specs.append (front_specs hC hes hw hℓ) fun hd =>
      back_specs hC hW hS hes (not_not.1 fun h => hd (decOf_front.2 h)) hw hℓ hok
  exact (pipeline_runs _ _ (stagesG_shapes G es ℓ _ R W A j cS S t a) [2, 3] [0, 1, 4, 999]
    chainG inRangeG hSp).mono
    (fun σ hp => ⟨holds_start hp.1 fun p hp' hx h5 => by
      unfold VL at hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hp.2.1 | (exfalso; revert hx h5; norm_num), hp.2.2⟩)
    (fun _ _ => decOf_stagesG.symm)
    (fun σ τ _ _ hτ => ⟨hτ.1.1 _ mem_pi
        (show 1037 ∈ [2, 3] ++ allA (frontShapes ++ backShapes) by decide),
      hτ.1.var_eq (by unfold VL; mem_tac)
        (show 1800 ∈ [0, 1, 4, 999] ++ allV (frontShapes ++ backShapes) by decide), hτ.2⟩)
    (fun σ τ _ _ hτ => hτ) (fun _ _ => le_rfl)

/-- **The contract of the kernel branch in the comparison mode.** With the number `U` of
ambiguous vertices of the first graph in the variable `998`, the branch rejects (writes `0` and
stops) exactly when the kernel procedure declines the graph or its number of ambiguous vertices
is not `U`; otherwise it runs its continuation with the words of a labelling `π` such that
`kernelRel (localCanonRel C) ℓ G π` in the array `1037`. It spends at most `runCost + 2`
operations: the stages after the comparison, among them the local canonization, are charged
only when the comparison succeeds. -/
theorem branchH_runs (hC : Contracts R) (hW : WiebkingSpec A j W κW F) (hS : ShiloachSpec cS S)
    (hes : IsEdgeList G es) (hw : 4096 * (n + es.length + 1) < 2 ^ w) (hℓ : ℓ ^ 10 < 2 ^ w)
    (hok : LocalOK w κW (numAmbiguous G ℓ)) :
    Runs w (branchHProg R W cS S t a)
      (fun σ => HasRows t a n (vals es) σ ∧ (σ.var (t + 998) = U ∧ σ.var (t + 999) = ℓ) ∧
        (∀ i, 1000 ≤ i → i < 2000 → a + i ∉ σ.live) ∧
        σ.used + capOf (stagesH G es ℓ U (locOf (hW.canonizerAt w)) R W A j cS S t a) < 2 ^ w ∧
        Quiet σ)
      (fun _ => ¬ KernelAccepts G ℓ ∨ numAmbiguous G ℓ ≠ U)
      (fun σ τ => (∃ π, kernelRel (localCanonRel (hW.canonizerAt w)) ℓ G π ∧
          τ.arr (a + 1037) = permWords π) ∧ τ.inp = σ.inp ∧
        Ext (win t 1000 3601) (fun B => a + 1000 ≤ B ∧ B < a + 2000)
          (newOf a (frontShapes ++ guardShape :: backShapes))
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
      (∀ i, 1000 ≤ i → i < 2000 → a + i ∉ σ.live) ∧
      σ.used + capOf (stagesH G es ℓ U (locOf (hW.canonizerAt w)) R W A j cS S t a) < 2 ^ w ∧
      Quiet σ)
    (dec' := fun _ => ¬ KernelAccepts G ℓ ∨ numAmbiguous G ℓ ≠ U)
    (post' := fun σ τ => (∃ π, kernelRel (localCanonRel (hW.canonizerAt w)) ℓ G π ∧
        τ.arr (a + 1037) = permWords π) ∧ τ.inp = σ.inp ∧
      Ext (win t 1000 3601) (fun B => a + 1000 ≤ B ∧ B < a + 2000)
        (newOf a (frontShapes ++ guardShape :: backShapes))
        (keepOf (stagesH G es ℓ U (locOf (hW.canonizerAt w)) R W A j cS S t a)) σ τ)
    (fun σ hp => ⟨holds_start hp.1 fun p hp' hx h5 => by
      unfold VL at hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hp.2.1.1 | exact hp.2.1.2 | (exfalso; revert hx h5; norm_num),
      hp.2.2⟩)
    (fun _ _ => decOf_stagesH.symm)
    (fun σ τ _ _ hτ => ⟨hτ.1.1 _ mem_pi
      (show 1037 ∈ [2, 3] ++ allA (frontShapes ++ guardShape :: backShapes) by decide), hτ.2⟩)
    (fun σ τ _ _ hτ => hτ) (fun _ _ => le_rfl)
  exact h.reject fun σ τ hτ => by
    obtain ⟨-, new, e, -, -, he⟩ := hτ
    exact he.out

end GraphLinear.KernelMachine
