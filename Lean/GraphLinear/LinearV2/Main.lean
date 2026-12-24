import GraphLinear.Linear.Instances
import GraphLinear.LinearV2.Classes

/-!
# The two main theorems of the new version from the machine contract

`PaperV2 fmt j` bundles, for ONE program, exactness and the worst case (`linear lem::exact`),
`linear prop::excess` for both classes of laws with one constant `K`, and with one constant `C`
the bounds of Theorem 1 (`linear thm::uniform`, `JointBounds`) and of Theorem 2
(`linear thm::template`, `IndepBounds` and `TemplateBounds`), with one constant `D` for the
range `[D / n, 1 - D / n]`.

The statements are reduced to three inputs about the second procedure:

* an instance `Sec : SecondSide`;
* `components thm::independent` for every exponent `j ≥ 3` (`IndepFacts Sec j`);
* the machine: for every grammar and under the two external hypotheses, a program with the
  machine contract of the new algorithm for some constants.

`seeds thm::sparse` is in the library (`seedsFacts`). `paper_of_contract` is the assembly for one
program; `paperV2_of`, `theorem1_of` and `theorem2_of` take the three inputs for an arbitrary
kernel side, `paperV2_kernel`, `theorem1_kernel` and `theorem2_kernel` for the kernel procedure
of the library (`Linear.kernelSide`). The conclusion of `theorem1_of` is the statement of
Theorem 1 of the first version (`Linear.paper_of`) word for word.
-/

namespace GraphLinear.LinearV2

open Scales GraphLinear.Random Input Machine MeasureTheory Filter Topology Bounds
open Linear (KernelSide)
open scoped ENNReal

/-- **The bundled statement of the new version**: for the grammar `fmt` and the exponent `j`
there are a word length factor `κ` and ONE program `P` with

* `Exact fmt κ P` and `WorstCaseBound fmt κ P j` (`linear lem::exact`);
* a constant `D > 0` and a constant `K > 0` with `linear prop::excess` for both classes of laws:
  `UniformBounds fmt κ P j K` for `G(n, p)`, `p ∈ [0, 1]`, and `IndepExcess fmt κ P j K D` for
  independent edges with probabilities in `[D / n, 1 - D / n]`;
* ONE constant `C` with `JointBounds fmt κ P C` (Theorem 1, `linear thm::uniform`),
  `IndepBounds fmt κ P C D` and `TemplateBounds fmt κ P C D` (Theorem 2,
  `linear thm::template` in its general form and for `G_F(p)`), with the same `D`. -/
def PaperV2 (fmt : Format) (j : ℕ) : Prop :=
  ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧ ∃ D : ℝ, 0 < D ∧
    (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K ∧ IndepExcess fmt κ P j K D) ∧
    ∃ C : ℝ, JointBounds fmt κ P C ∧ IndepBounds fmt κ P C D ∧ TemplateBounds fmt κ P C D

section Contract

variable {Ker : KernelSide} {Sec : SecondSide} {fmt : Format} {κ : ℕ} {P : Program}
  {A j K₀ : ℕ}

/-- **`linear prop::excess` and `linear lem::mean` for both classes with common constants**,
from the machine contract: there are `D > 0`, `K > 0` and `C ≥ 0` such that

* `prop::excess` holds with `K` for `G(n, p)`, `p ∈ [0, 1]` (`UniformBounds`) and for
  independent edges with probabilities in `[D / n, 1 - D / n]` (`IndepExcess`);
* `lem::mean` holds with `C` for both classes: for all `n ≥ 1`, under every `G(n, p)` with
  `μ = p (n choose 2)` and under all independent edges with probabilities in
  `[D / n, 1 - D / n]` and `μ = ∑_e p_e`: `E[T(G)] ≤ C (n + μ)`,
  `Pr[T(G) > C (n + μ)] ≤ exp (-(log₂ n) ^ 4)`, and the same tail with the observed number of
  edges `m` in place of `μ`. -/
theorem excess_and_mean_of_contract (hj : 3 ≤ j) (hS : SeedsFacts j) (hI : IndepFacts Sec j)
    (hM : MachineContract Ker Sec fmt κ P A j K₀) :
    ∃ D K C : ℝ, 0 < D ∧ 0 < K ∧ 0 ≤ C ∧ UniformBounds fmt κ P j K ∧
      IndepExcess fmt κ P j K D ∧
      MeanBoundsOn gnpLaws (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) C ∧
      MeanBoundsOn (indepLaws D) (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) C := by
  have hW := worstCase_of_contract (by omega) hM
  obtain ⟨D, K, hD, hK3, hhet, hgnp⟩ := countedCost_typical Ker Sec hS hI A
  have hK0 : (0 : ℝ) ≤ K := by linarith
  obtain ⟨c₁, hc₁, N₁, hT₁⟩ := tail_gnp_of_contract hM hK0 hgnp
  obtain ⟨c₂, hc₂, N₂, hT₂⟩ := tail_indep_of_contract hM hK0 hhet
  have hK₀ : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hK : (0 : ℝ) < K * ((K₀ : ℝ) + 1) := mul_pos (by linarith) (by linarith)
  have hc₃ : 0 ≤ Real.log ((K₀ : ℝ) + 1) + ((A + Sec.slack + 2 : ℕ) : ℝ) * Real.log 2 :=
    add_nonneg (Real.log_nonneg (by linarith))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos one_lt_two).le)
  obtain ⟨C₁, hC₁0, hC₁⟩ := mean_of_tailOn gnpLaws_regular hj hW
    (tailOn_gnpLaws_iff.2 hT₁) hK.le hc₃ hc₁
  obtain ⟨C₂, hC₂0, hC₂⟩ := mean_of_tailOn (indepLaws_regular D) hj hW hT₂ hK.le hc₃ hc₂
  exact ⟨D, _, max C₁ C₂, hD, hK, hC₁0.trans (le_max_left _ _),
    Linear.uniformBounds_of_tail hK.le hc₁ hW hT₁, indepExcess_of_tailOn hc₂ hW hT₂,
    hC₁.mono gnpLaws_regular (le_max_left _ _),
    hC₂.mono (indepLaws_regular D) (le_max_right _ _)⟩

/-- **`linear lem::mean` for both classes with one constant**, from the machine contract. -/
theorem mean_of_contract (hj : 3 ≤ j) (hS : SeedsFacts j) (hI : IndepFacts Sec j)
    (hM : MachineContract Ker Sec fmt κ P A j K₀) :
    ∃ D C : ℝ, 0 < D ∧ 0 ≤ C ∧
      MeanBoundsOn gnpLaws (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) C ∧
      MeanBoundsOn (indepLaws D) (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) C := by
  obtain ⟨D, K, C, hD, -, hC, -, -, h1, h2⟩ := excess_and_mean_of_contract hj hS hI hM
  exact ⟨D, C, hD, hC, h1, h2⟩

/-- **The assembly.** A program that satisfies the machine contract of the new algorithm,
together with `seeds thm::sparse` and `components thm::independent` for the exponent `j ≥ 3`,
has all properties of the bundled statement: exactness, the worst-case bound,
`linear prop::excess` for both classes with one `K`, the two bounds of `thm::uniform` and the
two bounds of `thm::template` in both forms, with one constant `C`. -/
theorem paper_of_contract (hj : 3 ≤ j) (hS : SeedsFacts j) (hI : IndepFacts Sec j)
    (hM : MachineContract Ker Sec fmt κ P A j K₀) :
    Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧ ∃ D : ℝ, 0 < D ∧
      (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K ∧ IndepExcess fmt κ P j K D) ∧
      ∃ C : ℝ, JointBounds fmt κ P C ∧ IndepBounds fmt κ P C D ∧ TemplateBounds fmt κ P C D := by
  obtain ⟨D, K, C, hD, hK, hC, hU, hE, h1, h2⟩ := excess_and_mean_of_contract hj hS hI hM
  have hIB := indepBounds_of_meanBoundsOn h2
  exact ⟨hM.exact, ⟨_, worstCase_of_contract (by omega) hM⟩, D, hD, ⟨K, hK, hU, hE⟩, C,
    jointBounds_of_meanBoundsOn hC h1, hIB, templateBounds_of_indepBounds hIB⟩

end Contract

section Inputs

variable (Ker : KernelSide) (Sec : SecondSide)

/-- **The bundled statement of the new version from its two inputs**: the machine (for every
grammar and under the two external hypotheses, a program satisfying the contract of the new
algorithm for some constants) and `components thm::independent` for every exponent `j ≥ 3`.
`seeds thm::sparse` is in the library. -/
theorem paperV2_of
    (hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → External.WiebkingHyp A j →
      External.ShiloachHyp →
        ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ), MachineContract Ker Sec fmt κ P A' j K₀)
    (hI : ∀ j, 3 ≤ j → IndepFacts Sec j)
    (fmt : Format) (A j : ℕ) (hj : 3 ≤ j) (hW : External.WiebkingHyp A j)
    (hSh : External.ShiloachHyp) : PaperV2 fmt j := by
  obtain ⟨κ, P, A', K₀, hM⟩ := hmachine fmt A j hj hW hSh
  exact ⟨κ, P, paper_of_contract hj (seedsFacts j) (hI j hj) hM⟩

/-- **Theorem 1** (`linear thm::uniform`, with `lem::exact` and `prop::excess` for the
homogeneous law), from the two inputs: with the constants `A`, `j ≥ 3` of Wiebking's theorem and
Shiloach's theorem, for every grammar `fmt` there are a word length factor `κ` and one program
`P` that is exact, has the worst case `exp (O(b ^ j))`, satisfies `UniformBounds` with a
constant `K > 0` and `JointBounds` with a constant `C`. The conclusion is that of
`Linear.paper_of` word for word. -/
theorem theorem1_of
    (hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → External.WiebkingHyp A j →
      External.ShiloachHyp →
        ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ), MachineContract Ker Sec fmt κ P A' j K₀)
    (hI : ∀ j, 3 ≤ j → IndepFacts Sec j)
    (fmt : Format) (A j : ℕ) (hj : 3 ≤ j) (hW : External.WiebkingHyp A j)
    (hSh : External.ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧
      (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K) ∧ ∃ C : ℝ, JointBounds fmt κ P C := by
  obtain ⟨κ, P, h1, h2, D, -, ⟨K, hK, h3, -⟩, C, h4, -, -⟩ :=
    paperV2_of Ker Sec hmachine hI fmt A j hj hW hSh
  exact ⟨κ, P, h1, h2, ⟨K, hK, h3⟩, C, h4⟩

/-- **Theorem 2** (`linear thm::template`), from the two inputs: given only the raw
presentations of `G` and `H`, one program is exact, and for ONE constant `C` and a constant
`D > 0` that do not depend on `n`, `F`, `p`, `G`, `H`: for all `n ≥ 1`, under independent edges
with probabilities `p_e ∈ [D / n, 1 - D / n]` and `μ = ∑_e p_e`, and in particular under
`G_F(p)` for every graph `F` on `[n]` and `D / n ≤ p ≤ 1 - D / n` with
`μ = p |E(F)| + (1 - p) |E(F̄)|`, `E[sup_H T(G, H)] ≤ C (n + μ)` and
`Pr[sup_H T(G, H) > C (n + μ)] ≤ exp (-(log₂ n) ^ 4)`. The two external results are the only
hypotheses beside the two inputs; any constants `A`, `j` for Wiebking's theorem will do. The
same program satisfies `JointBounds` (Theorem 1) with the same constant `C`. -/
theorem theorem2_of
    (hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → External.WiebkingHyp A j →
      External.ShiloachHyp →
        ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ), MachineContract Ker Sec fmt κ P A' j K₀)
    (hI : ∀ j, 3 ≤ j → IndepFacts Sec j)
    (fmt : Format) (hW : ∃ A j, External.WiebkingHyp A j) (hSh : External.ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧ JointBounds fmt κ P C ∧
      IndepBounds fmt κ P C D ∧ TemplateBounds fmt κ P C D := by
  obtain ⟨A, j, hW⟩ := hW
  obtain ⟨κ, P, h1, -, D, hD, -, C, h4, h5, h6⟩ :=
    paperV2_of Ker Sec hmachine hI fmt A (max j 3) (le_max_right _ _)
      (hW.mono le_rfl (le_max_left _ _)) hSh
  exact ⟨κ, P, C, D, h1, hD, h4, h5, h6⟩

end Inputs

section Kernel

variable (Sec : SecondSide)

/-- **The bundled statement for the kernel procedure of the library**: with
`Linear.kernelSide` (the kernel procedure at the scale `ℓ n`) the statement is reduced to three
inputs about the new second procedure `Sec`: its interface (`SecondSide`),
`components thm::independent` (`IndepFacts`) and a program with the machine contract. -/
theorem paperV2_kernel
    (hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → External.WiebkingHyp A j →
      External.ShiloachHyp → ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
        MachineContract Linear.kernelSide Sec fmt κ P A' j K₀)
    (hI : ∀ j, 3 ≤ j → IndepFacts Sec j)
    (fmt : Format) (A j : ℕ) (hj : 3 ≤ j) (hW : External.WiebkingHyp A j)
    (hSh : External.ShiloachHyp) : PaperV2 fmt j :=
  paperV2_of Linear.kernelSide Sec hmachine hI fmt A j hj hW hSh

/-- **Theorem 1 for the kernel procedure of the library** (`theorem1_of` with
`Linear.kernelSide`). -/
theorem theorem1_kernel
    (hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → External.WiebkingHyp A j →
      External.ShiloachHyp → ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
        MachineContract Linear.kernelSide Sec fmt κ P A' j K₀)
    (hI : ∀ j, 3 ≤ j → IndepFacts Sec j)
    (fmt : Format) (A j : ℕ) (hj : 3 ≤ j) (hW : External.WiebkingHyp A j)
    (hSh : External.ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧
      (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K) ∧ ∃ C : ℝ, JointBounds fmt κ P C :=
  theorem1_of Linear.kernelSide Sec hmachine hI fmt A j hj hW hSh

/-- **Theorem 2 for the kernel procedure of the library** (`theorem2_of` with
`Linear.kernelSide`). -/
theorem theorem2_kernel
    (hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → External.WiebkingHyp A j →
      External.ShiloachHyp → ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
        MachineContract Linear.kernelSide Sec fmt κ P A' j K₀)
    (hI : ∀ j, 3 ≤ j → IndepFacts Sec j)
    (fmt : Format) (hW : ∃ A j, External.WiebkingHyp A j) (hSh : External.ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧ JointBounds fmt κ P C ∧
      IndepBounds fmt κ P C D ∧ TemplateBounds fmt κ P C D :=
  theorem2_of Linear.kernelSide Sec hmachine hI fmt hW hSh

end Kernel

end GraphLinear.LinearV2
