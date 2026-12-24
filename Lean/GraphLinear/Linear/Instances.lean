import GraphLinear.Components.Count
import GraphLinear.Kernel.Main
import GraphLinear.Linear.Main
import GraphLinear.Propagation.Main
import GraphLinear.Seeds.Main

/-!
# The two procedures and the reduction of the main theorem to the machine contract

The interface of the kernel procedure is instantiated with the kernel procedure at the scale
`ℓ n` (`kernelSide`: acceptance `Kernel.KernelAccepts`, the number `Kernel.numAmbiguous` of
ambiguous kernel vertices, the output relation `Kernel.kernelRel` with the local canonization of
a canonizer), and the interface of the second procedure with the output relation
`Propagation.SecondOutput`, the good event `Components.DenseGood` and the counted cost
`Components.denseCount` (`denseSide`). The numberings and the counted cost of the combined
algorithm are unfolded for these instances (`algRel_iff`, `countedCost_of_accepts`,
`countedCost_of_declines`).

`seedsFacts` is `seeds thm::sparse` and `denseFacts` is `components thm::dense`. With them
`paper` is the bundled statement of the paper, reduced to one hypothesis: the existence, for
every grammar and under the two external hypotheses, of a program that satisfies the machine
contract.
-/

namespace GraphLinear.Linear

open Scales GraphLinear.Random Input Machine Bounds
open scoped Classical

variable {n : ℕ}

/-! ### The kernel procedure -/

/-- The kernel procedure at the scale `ℓ n` as the top level uses it. -/
noncomputable def kernelSide : KernelSide where
  accepts := @fun n G => Kernel.KernelAccepts G (ℓ n)
  ambig := @fun n G => Kernel.numAmbiguous G (ℓ n)
  output := @fun C n G π => Kernel.kernelRel (Kernel.localCanonRel C) (ℓ n) G π
  accepts_iso := fun φ => Kernel.kernelAccepts_iso φ _
  ambig_iso := fun φ => Kernel.numAmbiguous_iso φ _
  ambig_le_cap := fun _ h => h.2
  ambig_le := fun _ => (Finset.card_le_univ _).trans
    ((Fintype.card_subtype_le _).trans (by simp))
  canonical := fun C n => (Kernel.kernelRel_localCanon_spec C (ℓ n)).1
  exists_output := fun C n G h => (Kernel.kernelRel_localCanon_spec C (ℓ n)).2 G h
  declines := fun G h => Kernel.exists_naming_of_not_kernelAccepts G h

/-- Acceptance in the interface is acceptance by the kernel procedure at the scale `ℓ n`. -/
@[simp]
theorem kernelSide_accepts (G : Graph n) :
    kernelSide.accepts G ↔ Kernel.KernelAccepts G (ℓ n) :=
  Iff.rfl

/-- The number `u` of the interface is the number of ambiguous kernel vertices. -/
@[simp]
theorem kernelSide_ambig (G : Graph n) : kernelSide.ambig G = Kernel.numAmbiguous G (ℓ n) :=
  rfl

/-- The outputs of the interface are the outputs of the kernel procedure with the local
canonization of the canonizer. -/
@[simp]
theorem kernelSide_output (C : Relations.GraphCanonizer) (G : Graph n)
    (π : Equiv.Perm (Fin n)) :
    kernelSide.output C G π ↔ Kernel.kernelRel (Kernel.localCanonRel C) (ℓ n) G π :=
  Iff.rfl

/-! ### The second procedure -/

/-- The second procedure as the top level uses it. -/
noncomputable def denseSide : DenseSide where
  output := @fun C _ G τ => Propagation.SecondOutput C G τ
  good := @fun A j _ G => Components.DenseGood A j G
  count := @fun A j _ G => Components.denseCount A j G
  canonical := fun C _ => Propagation.secondOutput_isCanonicalRel C
  exists_output := fun C _ G => Propagation.exists_secondOutput C G
  output_of_none := fun C n G τ h => by simp [Propagation.SecondOutput, h]
  count_iso := fun _ _ _ _ _ φ => (Components.denseCount_iso φ).symm
  count_of_none := fun _ _ _ _ h => Components.denseCount_of_eq_none h
  count_le_of_good := fun _ _ _ _ h => Components.denseCount_le_of_good h
  count_le_f := fun _ _ hj _ G => Components.denseCount_le_f hj G

/-- The outputs of the interface are the admissible outputs of the second procedure. -/
@[simp]
theorem denseSide_output (C : Relations.GraphCanonizer) (G : Graph n)
    (τ : Equiv.Perm (Fin n)) : denseSide.output C G τ ↔ Propagation.SecondOutput C G τ :=
  Iff.rfl

/-- The good event of the interface is the good event of `components thm::dense`. -/
@[simp]
theorem denseSide_good (A j : ℕ) (G : Graph n) :
    denseSide.good A j G ↔ Components.DenseGood A j G :=
  Iff.rfl

/-- The counted cost of the interface is the counted cost of the second procedure. -/
@[simp]
theorem denseSide_count (A j : ℕ) (G : Graph n) :
    denseSide.count A j G = Components.denseCount A j G :=
  rfl

/-! ### The combined algorithm for the two procedures -/

/-- The numberings of the combined algorithm: on the working graph `X`, an output of the kernel
procedure if it accepts `X`, an output of the second procedure if it declines `X`. -/
theorem algRel_iff (C : Relations.GraphCanonizer) (G : Graph n) (π : Equiv.Perm (Fin n)) :
    algRel kernelSide denseSide C G π ↔
      (Kernel.KernelAccepts (work G) (ℓ n) ∧
          Kernel.kernelRel (Kernel.localCanonRel C) (ℓ n) (work G) π) ∨
        (¬ Kernel.KernelAccepts (work G) (ℓ n) ∧ Propagation.SecondOutput C (work G) π) :=
  Iff.rfl

/-- The counted cost when the kernel procedure accepts the working graph:
`n + m + 1 + f A j u`. -/
theorem countedCost_of_accepts (A j : ℕ) {G : Graph n}
    (h : Kernel.KernelAccepts (work G) (ℓ n)) :
    countedCost kernelSide denseSide A j G =
      n + edgeCount G + 1 + f A j (Kernel.numAmbiguous (work G) (ℓ n)) := by
  rw [countedCost, branchCost_of_accepts kernelSide denseSide A j h]
  rfl

/-- The counted cost when the kernel procedure declines the working graph: `n + m + 1` and the
counted cost of the second procedure on the working graph. -/
theorem countedCost_of_declines (A j : ℕ) {G : Graph n}
    (h : ¬ Kernel.KernelAccepts (work G) (ℓ n)) :
    countedCost kernelSide denseSide A j G =
      n + edgeCount G + 1 + Components.denseCount A j (work G) := by
  rw [countedCost, branchCost_of_not_accepts kernelSide denseSide A j h]
  rfl

/-! ### The probability statements and the main theorem -/

/-- `seeds thm::sparse` for the top level. -/
theorem seedsFacts (j : ℕ) : SeedsFacts j :=
  ⟨Seeds.declines_negligible j D_pos⟩

/-- `components thm::dense` for the top level. -/
theorem denseFacts (j : ℕ) : DenseFacts denseSide j :=
  ⟨fun A => Components.dense Propagation.propagationSteps A j⟩

/-- **The probability half for the two procedures**: uniformly over all `p ∈ [0, 1]`, the
counted cost of the combined algorithm exceeds `7 (n + m)` only with negligible probability. -/
theorem countedCost_negligible (A j : ℕ) :
    Negligible j (fun _ p => 0 ≤ p ∧ p ≤ 1) fun n p =>
      prob n p {G : Graph n | 7 * (n + edgeCount G) < countedCost kernelSide denseSide A j G} :=
  countedCost_typical kernelSide denseSide (seedsFacts j) (denseFacts j) A

/-- **The bundled statement of the paper, reduced to the machine contract.** Assume that for
every grammar, every `A` and every `j ≥ 3`, under the two external hypotheses, some program
satisfies the machine contract of the combined algorithm for some constants `A'`, `K₀` and the
exponent `j`. Then for every grammar and under the two external hypotheses there are a word
length factor `κ` and a program `P` that is exact, has the worst-case bound
`T(G) ≤ exp (O(b ^ j))`, the three bounds of `linear thm::uniform` for a constant `K > 0` and
the two bounds of `linear cor::joint` for a constant `C`. -/
theorem paper
    (hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → External.WiebkingHyp A j →
      External.ShiloachHyp → ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
        MachineContract kernelSide denseSide fmt κ P A' j K₀)
    (fmt : Format) (A j : ℕ) (hj : 3 ≤ j) (hW : External.WiebkingHyp A j)
    (hSh : External.ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧
      (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K) ∧ ∃ C : ℝ, JointBounds fmt κ P C :=
  paper_of hmachine (fun j _ => seedsFacts j) (fun j _ => denseFacts j) fmt A j hj hW hSh

end GraphLinear.Linear
