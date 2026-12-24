import GraphLinear.PhasesMachine.Second
import GraphLinear.BlocksMachine.Instances
import GraphLinear.Dense.EntryBounds
import GraphLinear.StatementV2
import GraphLinear.PhasesMachine.Instances
import GraphLinear.NamingMachine.Instances

/-!
# The adapter: the contracts of the driver and both main theorems

For routines of the phases that meet their contracts (`Contracts`), routines of the naming that
meet theirs (`NamingMachine.Contracts`, `NamingMachine.SendSpec`) and the facts of the phases
(`Facts`), the new second procedure `proc` with the block operations `BlocksMachine.procs` and
the local routine `Dense.Entry.loc W` of a tape program `W` meets both contracts of the driver
with the log `pLog` (`second_specV`, `secondCmp_specV`), hence `DriverV2.SecondHyp
LinearV2.secondSide A j` (`secondHyp_of_contracts`), and both main theorems of the new version
follow (`main_theorems_of_routines`, through `StatementV2.main_theorems_of_second`). The
constants: `A₂ = Dense.Entry.entryA A₀ j W`, `K₂ = 200000`, `κ₂ = max 34 (9 κW)`, `e₂ = 17`.

With the written routines of the phases (`procsImpl`, `contractsImpl`, `factsImpl`) and of the
naming by sides (`NamingMachine.procsImpl`, `NamingMachine.contractsImpl`,
`NamingMachine.sendImpl_spec`), `DriverV2.SecondHyp LinearV2.secondSide A j` holds for every
`j ≥ 1` (`secondHyp`), and both main theorems of the new version hold under the two external
hypotheses only, Wiebking's theorem and Shiloach's theorem (`main_theorems`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Phases Scales Input Pilot
open Routines.Tape Machine External
open scoped Classical

variable {n : ℕ}

/-- The free cells of the procedure with the local routine of a tape program are polynomial:
at most `(n + 2) ^ 17` (`Dense.Entry.cells_le`). -/
theorem secondCells_le {m : ℕ} (hm : m ≤ n * n) :
    secondCells n m (Dense.Entry.locCells n) ≤ (n + 2) ^ 17 := by
  have h := Dense.Entry.cells_le (n := n) hm
  have h4 : 16 ≤ (n + 2) ^ 4 :=
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have e : (n + 2) ^ 17 = (n + 2) ^ 13 * (n + 2) ^ 4 := by rw [← pow_add]
  unfold secondCells
  rw [e]
  nlinarith

/-- The routine of the driver: the procedure with the routines `Pr` of the phases, the block
operations `BlocksMachine.procs`, the naming of the routines `NP` and the local routine
`Dense.Entry.loc W` of a tape program `W`. -/
def proc (Pr : Procs) (NP : NamingMachine.Procs) (W : Program) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt :=
  second Pr BlocksMachine.procs NP.naming (Dense.Entry.loc W)

variable {Pr : Procs} {NP : NamingMachine.Procs}

/-- **The second procedure on the first graph** (`DriverV2.SecondSpecV`, from `second_runs`):
the constants `A = entryA A₀ j W`, `K = 200000`, `κ₀ = max 34 (9 κW)`, `e₀ = 17`. -/
theorem second_specV (hC : Contracts Pr) (hF : Facts) (hN : NamingMachine.Contracts NP)
    (hS : NamingMachine.SendSpec NP.send) {A₀ j κW : ℕ} {W : Program}
    {F : ∀ u, Graph u → Graph u} (hW : WiebkingSpec A₀ j W κW F) (hj : 1 ≤ j) :
    DriverV2.SecondSpecV LinearV2.secondSide (proc Pr NP W) hW.canonizerAt pLog
      (Dense.Entry.entryA A₀ j W) j 200000 (max 34 (9 * κW)) 17 := by
  intro w t a v d n X es hes hw h1 h2
  have hL := Dense.Entry.localSpec hW (κ := max 34 (9 * κW)) (by omega) (le_max_right _ _) hw
  have hWd := Dense.Entry.words_of_le (le_max_left _ _) hw
  have hm : es.length ≤ n * n := by rw [hes.length_eq]; exact edgeCount_le_sq X
  refine (second_runs hC hF procs_contracts (namingSpec_of NP hN hS) (vref := v) (dref := d)
    (G := X) hL hes hWd (Dense.Entry.compCost_le_entry A₀ hj W) (secondCells_le hm)).mono
    (fun σ hσ => ⟨hσ, h1, h2, Or.inl ⟨rfl, rfl, rfl⟩⟩) (fun _ _ => ⟨False.elim, fun h => h rfl⟩)
    (fun _ _ _ _ h => h) (fun σ _ => ?_)
  rw [cmpCount_self, LinearV2.secondSide_count]

/-- **The second procedure in the comparison mode** (`DriverV2.SecondCmpSpecV`, from
`second_runs`, `DriverV2.secondCmp_cond` and `Phases.cmpCount_le`). -/
theorem secondCmp_specV (hC : Contracts Pr) (hF : Facts) (hN : NamingMachine.Contracts NP)
    (hS : NamingMachine.SendSpec NP.send) {A₀ j κW : ℕ} {W : Program}
    {F : ∀ u, Graph u → Graph u} (hW : WiebkingSpec A₀ j W κW F) (hj : 1 ≤ j) :
    DriverV2.SecondCmpSpecV LinearV2.secondSide (proc Pr NP W) hW.canonizerAt pLog
      (Dense.Entry.entryA A₀ j W) j 200000 (max 34 (9 * κW)) 17 := by
  intro n X Y
  obtain ⟨hD1, hD2⟩ := DriverV2.secondCmp_cond X Y
  refine ⟨_, hD1, hD2, fun w t a v d vX dX es hes hmY hw h1 h2 h3 h4 => ?_⟩
  have hL := Dense.Entry.localSpec hW (κ := max 34 (9 * κW)) (by omega) (le_max_right _ _) hw
  have hWd := Dense.Entry.words_of_le (le_max_left _ _) hw
  have hm : es.length ≤ n * n := by rw [hes.length_eq]; exact edgeCount_le_sq Y
  refine (second_runs hC hF procs_contracts (namingSpec_of NP hN hS) (vref := vX) (dref := dX)
    (G := X) hL hes hWd (Dense.Entry.compCost_le_entry A₀ hj W) (secondCells_le hm)).mono
    (fun σ hσ => ⟨hσ.1, h1, h2, Or.inr ⟨by omega, by omega, hσ.2⟩⟩) (fun _ _ => Iff.rfl)
    (fun _ _ _ _ h => h) (fun σ _ => ?_)
  rw [LinearV2.secondSide_count]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (cmpCount_le _ j sidesRule hmY) 1)

/-- **`DriverV2.SecondHyp` for the new second procedure**: for every tape program of the
hypothesis on the canonization of graphs, the routine `proc Pr NP W` with the log `pLog` meets
both contracts of the driver. -/
theorem secondHyp_of_contracts (hC : Contracts Pr) (hF : Facts) (hN : NamingMachine.Contracts NP)
    (hS : NamingMachine.SendSpec NP.send) {A j : ℕ} (hj : 1 ≤ j) :
    DriverV2.SecondHyp LinearV2.secondSide A j :=
  fun W _ _ hW => ⟨proc Pr NP W, pLog, _, _, _, _, second_specV hC hF hN hS hW hj,
    secondCmp_specV hC hF hN hS hW hj, logCongr_pLog⟩

/-- **Both main theorems of the new version** from the routines of the phases and of the naming
with their contracts and the facts of the phases (`StatementV2.main_theorems_of_second`). -/
theorem main_theorems_of_routines (hC : Contracts Pr) (hF : Facts)
    (hN : NamingMachine.Contracts NP) (hS : NamingMachine.SendSpec NP.send) :
    (∀ (fmt : Format) (A j : ℕ), 3 ≤ j → WiebkingHyp A j → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧
        Bounds.WorstCaseBound fmt κ P j ∧
        (∃ K : ℝ, 0 < K ∧ Bounds.UniformBounds fmt κ P j K) ∧
        ∃ C : ℝ, Bounds.JointBounds fmt κ P C) ∧
    (∀ fmt : Format, (∃ A j, WiebkingHyp A j) → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧
        Bounds.JointBounds fmt κ P C ∧ Bounds.IndepBounds fmt κ P C D ∧
        Bounds.TemplateBounds fmt κ P C D) :=
  StatementV2.main_theorems_of_second fun _ _ hj => secondHyp_of_contracts hC hF hN hS (by omega)

/-- **`DriverV2.SecondHyp` holds**: the new second procedure with the written routines of the
phases and of the naming by sides meets both contracts of the driver, for every `j ≥ 1`. -/
theorem secondHyp (A j : ℕ) (hj : 1 ≤ j) : DriverV2.SecondHyp LinearV2.secondSide A j :=
  secondHyp_of_contracts contractsImpl factsImpl NamingMachine.contractsImpl
    NamingMachine.sendImpl_spec hj

/-- **Both main theorems of the new version**, under the two external hypotheses only
(Wiebking's theorem `WiebkingHyp` and Shiloach's theorem `ShiloachHyp`). Theorem 1
(`linear cor::joint` with `lem::exact` and `thm::uniform`): for every input grammar and
constants `A`, `j ≥ 3` of Wiebking's theorem, one exact program with the worst-case bound, the
uniform bounds and the joint bounds. Theorem 2 (`linear thm::template`): one exact program with
the joint bounds, the bounds for independent edges with probabilities in `[D/n, 1 - D/n]` and
the template bounds. -/
theorem main_theorems :
    (∀ (fmt : Format) (A j : ℕ), 3 ≤ j → WiebkingHyp A j → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧
        Bounds.WorstCaseBound fmt κ P j ∧
        (∃ K : ℝ, 0 < K ∧ Bounds.UniformBounds fmt κ P j K) ∧
        ∃ C : ℝ, Bounds.JointBounds fmt κ P C) ∧
    (∀ fmt : Format, (∃ A j, WiebkingHyp A j) → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧
        Bounds.JointBounds fmt κ P C ∧ Bounds.IndepBounds fmt κ P C D ∧
        Bounds.TemplateBounds fmt κ P C D) :=
  StatementV2.main_theorems_of_second fun A j hj => secondHyp A j (by omega)

end GraphLinear.PhasesMachine
