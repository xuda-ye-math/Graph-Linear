import GraphLinear.Linear.ContractWP
import GraphLinear.LinearV2.Cost

/-!
# The machine contract of the new algorithm

`MachineContract Ker Sec fmt κ P A j K₀`: the program `P` is exact, and its running time on every
presented pair of graphs, over all numberings, presentations and initial memories, is at most
`K₀` times the counted cost of the first graph. No probability occurs. The contract follows from
the bound on every single run (`MachineContract.of_runs`, with the split by branch
`run_le_of_branches`) or from a weakest precondition of a structured program
(`MachineContract.of_wp`, with the factor `7 K`).
-/

namespace GraphLinear.LinearV2

open Scales GraphLinear.Random Input Machine
open Linear (KernelSide work)

variable {n : ℕ} (Ker : KernelSide) (Sec : SecondSide)

variable {Ker Sec} in
/-- An output through the numberings of the new algorithm is the required output for the
canonical form of the new algorithm. -/
theorem outputSpec_of_outputVia (C : ℕ → Relations.GraphCanonizer) {G H : Graph n}
    {out : List ℕ} (h : Linear.OutputVia (algRel Ker Sec (C n)) G H out) :
    OutputSpec (canonForm Ker Sec C n G) G H out :=
  h.outputSpec_of fun _ hπ => canonForm_eq Ker Sec C hπ

/-- **The machine contract of the new algorithm.** The program `P`, on words of `wordSize κ n`
bits and for the grammar `fmt`, is exact, and its running time on `G` and any second graph, over
all numberings, presentations and initial memories, is at most `K₀` times the counted cost of
`G` for the constants `A`, `j`. The bound holds for every `n` and every graph; no probability
occurs. -/
structure MachineContract (fmt : Format) (κ : ℕ) (P : Program) (A j K₀ : ℕ) : Prop where
  /-- Exactness (`linear lem::exact`, first sentence). -/
  exact : Exact fmt κ P
  /-- The running time is at most `K₀` times the counted cost. -/
  time : ∀ (n : ℕ) (G : Graph n),
    TimeSup fmt κ P G ≤ ((K₀ * countedCost Ker Sec A j G : ℕ) : ℕ∞)

/-- The time clause of the contract follows from a bound on every single run by the counted
cost of the presented first graph: the counted cost is an isomorphism invariant, so the maximum
over the numberings is covered (`linear prop::excess`, step 3: "all presentations and
targets"). -/
theorem time_of_runs {fmt : Format} {κ : ℕ} {P : Program} {A j K₀ : ℕ}
    (h : ∀ n (G H : Graph n) (x y : List ℕ), Presents fmt n G x → Presents fmt n H y →
      ∀ g : Garbage (wordSize κ n), runTime (wordSize κ n) P (init _ (x ++ y) g) ≤
        ((K₀ * countedCost Ker Sec A j G : ℕ) : ℕ∞)) (n : ℕ) (G : Graph n) :
    TimeSup fmt κ P G ≤ ((K₀ * countedCost Ker Sec A j G : ℕ) : ℕ∞) :=
  timeSup_le fun H => time_le fun G' H' hG _ x y hx hy g => by
    obtain ⟨φ⟩ := hG
    rw [← countedCost_iso Ker Sec A j φ]
    exact h n G' H' x y hx hy g

/-- The bound on a single run, split by the branch: `K₀ (n + m + 1)` when the shortcut succeeds,
`K₀ (n + m + 1 + f A j u)` when it fails and the kernel procedure accepts the working graph,
`K₀ (n + m + 1 + c)` with the counted cost `c` of the second procedure on the working graph
when both decline. -/
theorem run_le_of_branches {A j K₀ : ℕ} {G : Graph n} {t : ℕ∞}
    (h0 : Shortcut G → t ≤ ((K₀ * (n + edgeCount G + 1) : ℕ) : ℕ∞))
    (hk : ¬ Shortcut G → Ker.accepts (work G) →
      t ≤ ((K₀ * (n + edgeCount G + 1 + f A j (Ker.ambig (work G))) : ℕ) : ℕ∞))
    (hs : ¬ Shortcut G → ¬ Ker.accepts (work G) →
      t ≤ ((K₀ * (n + edgeCount G + 1 + Sec.count A j (work G)) : ℕ) : ℕ∞)) :
    t ≤ ((K₀ * countedCost Ker Sec A j G : ℕ) : ℕ∞) := by
  by_cases h : Shortcut G
  · rw [countedCost_of_shortcut Ker Sec A j h]
    exact h0 h
  · rw [countedCost_of_not_shortcut Ker Sec A j h]
    by_cases ha : Ker.accepts (work G)
    · rw [branchCost_of_accepts Ker Sec A j ha]
      exact hk h ha
    · rw [branchCost_of_not_accepts Ker Sec A j ha]
      exact hs h ha

/-- The contract from its two machine statements: exactness through the numberings of the new
algorithm, for a canonizer `C n` at each order, and the bound on every single run. -/
theorem MachineContract.of_runs {fmt : Format} {κ : ℕ} {P : Program} {A j K₀ : ℕ}
    (C : ℕ → Relations.GraphCanonizer)
    (hexact : Linear.ExactVia fmt κ P fun n => algRel Ker Sec (C n))
    (h : ∀ n (G H : Graph n) (x y : List ℕ), Presents fmt n G x → Presents fmt n H y →
      ∀ g : Garbage (wordSize κ n), runTime (wordSize κ n) P (init _ (x ++ y) g) ≤
        ((K₀ * countedCost Ker Sec A j G : ℕ) : ℕ∞)) :
    MachineContract Ker Sec fmt κ P A j K₀ :=
  ⟨Linear.exact_of_exactVia (fun n => algRel_canonical Ker Sec (C n)) hexact,
    time_of_runs Ker Sec h⟩

variable {Ker Sec} in
/-- The contract is monotone in the factor `K₀`. -/
theorem MachineContract.mono {fmt : Format} {κ : ℕ} {P : Program} {A j K₀ K₁ : ℕ}
    (h : MachineContract Ker Sec fmt κ P A j K₀) (hK : K₀ ≤ K₁) :
    MachineContract Ker Sec fmt κ P A j K₁ :=
  ⟨h.exact, fun n G => (h.time n G).trans (by exact_mod_cast Nat.mul_le_mul_right _ hK)⟩

variable {Ker Sec} in
/-- The contract is monotone in the constant `A` of the canonization bound. -/
theorem MachineContract.mono_const {fmt : Format} {κ : ℕ} {P : Program} {A A' j K₀ : ℕ}
    (h : MachineContract Ker Sec fmt κ P A j K₀) (hA : A ≤ A') :
    MachineContract Ker Sec fmt κ P A' j K₀ :=
  ⟨h.exact, fun n G => (h.time n G).trans
    (by exact_mod_cast Nat.mul_le_mul_left _ (countedCost_mono Ker Sec j hA G))⟩

variable {Ker Sec} in
/-- **The contract from a weakest precondition.** If on every presentation of every pair of
graphs the structured program `s` runs from the start state with cost at most
`K * countedCost A j G` and writes the sorted edge list of `π • G`, the numbering `π` and the
decision, for a numbering `π` allowed by the new algorithm with the canonizer `C n`, then the
compiled program satisfies the machine contract with the factor `7 K`. -/
theorem MachineContract.of_wp {fmt : Format} {κ : ℕ} {s : Structured.Stmt} {A j K : ℕ}
    (C : ℕ → Relations.GraphCanonizer)
    (h : ∀ n (G H : Graph n) x y, Presents fmt n G x → Presents fmt n H y →
      Structured.WP (wordSize κ n) s (fun c σ' => c ≤ K * countedCost Ker Sec A j G ∧
        Linear.OutputVia (algRel Ker Sec (C n)) G H σ'.out) (Structured.HState.start (x ++ y))) :
    MachineContract Ker Sec fmt κ (Structured.compile s) A j (7 * K) := by
  obtain ⟨h1, h2⟩ := Structured.exact_and_timeSup_of_wp (canonForm Ker Sec C)
    (isCanonForm_canonForm Ker Sec C) (fun n G => K * countedCost Ker Sec A j G)
    (fun n G G' ⟨φ⟩ => by rw [countedCost_iso Ker Sec A j φ])
    (fun n G H x y hx hy => (h n G H x y hx hy).mono fun _ _ h' =>
      ⟨h'.1, outputSpec_of_outputVia C h'.2⟩)
  exact ⟨h1, fun n G => by rw [Nat.mul_assoc]; exact h2 n G⟩

end GraphLinear.LinearV2
