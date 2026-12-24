import GraphLinear.DriverV2.Machine
import GraphLinear.Driver.KernelEntry
import GraphLinear.LinearV2.Second

/-!
# Both main theorems of the new algorithm from the remaining inputs

The branch routines of the new algorithm are the three kernel entries of the combined algorithm
(`Driver.KernelEntry`, from the contracts of the stages of the kernel branch,
`KernelMachine.Contracts`) and a routine of the second procedure. `SecondHyp Sec A j` states that
for every tape program of the hypothesis on the canonization of graphs there is a routine of the
second procedure with the contracts `SecondSpecV` and `SecondCmpSpecV` and a log that depends on
its block only. `branchHypV` joins the constants of the two by maxima.

`main_theorems_of_contracts`: for given stage programs of the kernel branch that satisfy their
contracts, `SecondHyp LinearV2.secondSide` and `components thm::independent`
(`LinearV2.IndepFacts LinearV2.secondSide`) give both main theorems of the paper: Theorem 1
(`linear thm::uniform`, `lem::exact`) and Theorem 2 (independent edges with probabilities in
`[D/n, 1 - D/n]`, `linear thm::template`). `main_theorems` is the same statement from the
existence of such stage programs.
-/

namespace GraphLinear.DriverV2

open Machine Input Structured Structured.Incidence Scales Pilot Routines.Tape External
open scoped Classical

variable {Sec : LinearV2.SecondSide}

/-- **The hypothesis on the routine of the second procedure**: for every tape program of the
hypothesis on the canonization of graphs, a routine with the contracts of both modes
(`SecondSpecV`, `SecondCmpSpecV`), at some constants, and a log that depends on its block only
(`LogCongr`). -/
def SecondHyp (Sec : LinearV2.SecondSide) (A j : ℕ) : Prop :=
  ∀ (W : Program) (κW : ℕ) (F : ∀ u, Graph u → Graph u) (hW : WiebkingSpec A j W κW F),
    ∃ (second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt) (Log : Driver.LogPred)
      (A₂ K₂ κ₂ e₂ : ℕ),
      SecondSpecV Sec second hW.canonizerAt Log A₂ j K₂ κ₂ e₂ ∧
      SecondCmpSpecV Sec second hW.canonizerAt Log A₂ j K₂ κ₂ e₂ ∧ LogCongr Log

/-- **The branch routines of the new algorithm** from the contracts of the stages of the kernel
branch and the routine of the second procedure: the kernel entries of `Driver.KernelEntry`,
unchanged, and the constants joined by maxima. -/
theorem branchHypV {A j : ℕ} (hj : 1 ≤ j) {Rk : KernelMachine.Procs}
    (hC : KernelMachine.Contracts Rk) (h2 : SecondHyp Sec A j) : BranchHypV Sec A j := by
  rintro W κW F hW ⟨cS, S, hS⟩
  obtain ⟨second, Log, A₂, K₂, κ₂, e₂, s1, s2, hlog⟩ := h2 W κW F hW
  obtain ⟨k1, k2, k3⟩ := Driver.KernelEntry.kernel_contracts (A₁ := max (A * 9 ^ j + 8) A₂)
    (K := max (Driver.KernelEntry.entryConst cS S W) K₂) (κ₀ := max (max 18 (9 * κW)) κ₂)
    (e₀ := max (cS + 14) e₂) hj hC hW hS (le_max_left _ _) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    (le_max_left _ _)
  exact ⟨Driver.KernelEntry.procs Rk W cS S second, Log, _, _, _, _,
    ⟨k1, k2, k3,
      secondSpecV_mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
        (le_max_right _ _) s1,
      secondCmpSpecV_mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
        (le_max_right _ _) s2, hlog⟩⟩

/-- **Both main theorems of the new algorithm** for given stage programs `Rk` of the kernel
branch that satisfy their contracts, from the routine of the new second procedure
(`SecondHyp LinearV2.secondSide`) and `components thm::independent`
(`LinearV2.IndepFacts LinearV2.secondSide`). Theorem 1: under the two external hypotheses, for
every grammar, one program that is exact, has the worst-case bound, the bounds of
`linear thm::uniform` for a constant `K > 0` and the joint bounds for a constant `C`. Theorem 2:
one program that is exact, with the joint bounds and the bounds for independent edges with
probabilities in `[D/n, 1 - D/n]` and for the template laws, for constants `C` and `D > 0`. -/
theorem main_theorems_of_contracts {Rk : KernelMachine.Procs} (hC : KernelMachine.Contracts Rk)
    (h2 : ∀ A j : ℕ, 3 ≤ j → SecondHyp LinearV2.secondSide A j)
    (hI : ∀ j : ℕ, 3 ≤ j → LinearV2.IndepFacts LinearV2.secondSide j) :
    (∀ (fmt : Format) (A j : ℕ), 3 ≤ j → WiebkingHyp A j → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ Bounds.WorstCaseBound fmt κ P j ∧
        (∃ K : ℝ, 0 < K ∧ Bounds.UniformBounds fmt κ P j K) ∧
        ∃ C : ℝ, Bounds.JointBounds fmt κ P C) ∧
    (∀ fmt : Format, (∃ A j, WiebkingHyp A j) → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧
        Bounds.JointBounds fmt κ P C ∧ Bounds.IndepBounds fmt κ P C D ∧
        Bounds.TemplateBounds fmt κ P C D) := by
  have hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → WiebkingHyp A j → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
        LinearV2.MachineContract Linear.kernelSide LinearV2.secondSide fmt κ P A' j K₀ :=
    fun fmt A j hj hW hSh => machineContract LinearV2.secondSide fmt A j (by omega) hW hSh
      (branchHypV (by omega) hC (h2 A j hj))
  exact ⟨fun fmt A j hj hW hSh => LinearV2.theorem1_second hmachine hI fmt A j hj hW hSh,
    fun fmt hW hSh => LinearV2.theorem2_second hmachine hI fmt hW hSh⟩

/-- **Both main theorems of the new algorithm** from the remaining inputs: stage programs of the
kernel branch that satisfy their contracts, the routine of the new second procedure
(`SecondHyp LinearV2.secondSide`) and `components thm::independent`
(`LinearV2.IndepFacts LinearV2.secondSide`). The conclusions are those of
`main_theorems_of_contracts`. -/
theorem main_theorems (hK : ∃ Rk : KernelMachine.Procs, KernelMachine.Contracts Rk)
    (h2 : ∀ A j : ℕ, 3 ≤ j → SecondHyp LinearV2.secondSide A j)
    (hI : ∀ j : ℕ, 3 ≤ j → LinearV2.IndepFacts LinearV2.secondSide j) :
    (∀ (fmt : Format) (A j : ℕ), 3 ≤ j → WiebkingHyp A j → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ Bounds.WorstCaseBound fmt κ P j ∧
        (∃ K : ℝ, 0 < K ∧ Bounds.UniformBounds fmt κ P j K) ∧
        ∃ C : ℝ, Bounds.JointBounds fmt κ P C) ∧
    (∀ fmt : Format, (∃ A j, WiebkingHyp A j) → ShiloachHyp →
      ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧
        Bounds.JointBounds fmt κ P C ∧ Bounds.IndepBounds fmt κ P C D ∧
        Bounds.TemplateBounds fmt κ P C D) :=
  let ⟨_, hC⟩ := hK
  main_theorems_of_contracts hC h2 hI

end GraphLinear.DriverV2
