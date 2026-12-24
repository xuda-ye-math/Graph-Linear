import GraphLinear.Linear.Contract
import GraphLinear.Structured.Runs

/-!
# The machine contract from a weakest precondition

A structured program whose run from the start state, on every presentation of every pair of
graphs, costs at most `K` times the counted cost of the presented first graph and writes an
output through the numberings of the combined algorithm, compiles to a machine program that
satisfies the machine contract with the factor `7 K` (`MachineContract.of_wp`). The canonical
copy is the canonical form of the combined algorithm, and the bound covers all numberings
because the counted cost is an isomorphism invariant.
-/

namespace GraphLinear.Linear

open Scales Input Machine Structured

variable {Ker : KernelSide} {Sec : DenseSide}

/-- **The contract from a weakest precondition.** If on every presentation of every pair of
graphs the structured program `s` runs from the start state with cost at most
`K * countedCost A j G` and writes the sorted edge list of `π • G`, the numbering `π` and the
decision, for a numbering `π` allowed by the combined algorithm with the canonizer `C n`, then
the compiled program satisfies the machine contract with the factor `7 K`. -/
theorem MachineContract.of_wp {fmt : Format} {κ : ℕ} {s : Stmt} {A j K : ℕ}
    (C : ℕ → Relations.GraphCanonizer)
    (h : ∀ n (G H : Graph n) x y, Presents fmt n G x → Presents fmt n H y →
      WP (wordSize κ n) s (fun c σ' => c ≤ K * countedCost Ker Sec A j G ∧
        OutputVia (algRel Ker Sec (C n)) G H σ'.out) (HState.start (x ++ y))) :
    MachineContract Ker Sec fmt κ (compile s) A j (7 * K) := by
  obtain ⟨h1, h2⟩ := exact_and_timeSup_of_wp (canonForm Ker Sec C)
    (isCanonForm_canonForm Ker Sec C) (fun n G => K * countedCost Ker Sec A j G)
    (fun n G G' ⟨φ⟩ => by rw [countedCost_iso Ker Sec A j φ])
    (fun n G H x y hx hy => (h n G H x y hx hy).mono fun _ _ h' => ⟨h'.1, h'.2.outputSpec C⟩)
  exact ⟨h1, fun n G => by rw [Nat.mul_assoc]; exact h2 n G⟩

end GraphLinear.Linear
