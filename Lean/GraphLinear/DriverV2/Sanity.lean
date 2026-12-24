import GraphLinear.DriverV2.Main

/-!
# The contracts of the second procedure are satisfiable

For the second side `LinearV2.SecondSide.whole` (the naming always declines and the whole
working graph is canonized) the routine that only clears the flag of the naming (`declineProc`)
meets both contracts `SecondSpecV` and `SecondCmpSpecV` (`whole_secondHyp`). With it, the
machine contract of the new driver follows from the contracts of the stages of the kernel branch
alone (`machineContract_whole`): the composition of the driver is not vacuous.
-/

namespace GraphLinear.DriverV2

open Machine Input Structured Structured.Incidence Scales Pilot Routines.Tape External
open scoped Classical

section Sanity

variable {w : ℕ}

/-- The routine of the second procedure that declines at once: the flag `0` in `v + 4`. -/
def declineProc : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt := fun _ _ v _ _ _ k =>
  .seq (.const (v + 4) 0) k

/-- The log of `declineProc`: the flag `0` in `v + 4`. -/
def declineLog : Driver.LogPred := fun _ v _ _ _ σ => σ.var (v + 4) = 0

/-- `declineProc` runs its continuation at cost `1` in a state described by `SecondPostV` for
the second side that always declines. -/
theorem declineProc_runs {C : Relations.GraphCanonizer} (t a v d vX dX : ℕ) {n : ℕ}
    (X : Graph n) (c : ℕ) :
    Runs w (declineProc t a v d vX dX) (fun _ => True) (fun _ => False)
      (SecondPostV LinearV2.SecondSide.whole C declineLog w v d X c) (fun _ => 1) := by
  rintro k Q σ hQ - - hk
  rw [declineProc, wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, (hk not_false (σ.setVar (v + 4) 0) ⟨?_, fun h => absurd trivial h,
    by simp [declineLog], ⟨fun x hx => ?_, fun _ _ => rfl, fun _ _ h => h, by simp, rfl, rfl,
      rfl, rfl⟩⟩).mono fun c τ h => h⟩
  · simp [LinearV2.SecondSide.whole]
  · simp only [win] at hx
    simp [show x ≠ v + 4 by omega]

/-- **The contracts of the second procedure are satisfiable**: `declineProc` meets both for the
second side `LinearV2.SecondSide.whole`, with `K = 1`, `κ₀ = 0`, `e₀ = 0`. -/
theorem whole_secondHyp (A j : ℕ) : SecondHyp LinearV2.SecondSide.whole A j := by
  intro W κW F hW
  refine ⟨declineProc, declineLog, A, 1, 0, 0, ?_, ?_, ?_⟩
  · intro w t a v d n X es _ _ _ _
    exact (declineProc_runs t a v d v d X _).mono (fun _ _ => trivial) (fun _ _ => Iff.rfl)
      (fun _ _ _ _ h => h) fun _ _ => by omega
  · intro n X Y
    refine ⟨False, fun h => h.elim, fun _ => Iff.rfl, ?_⟩
    intro w t a v d vX dX es _ _ _ _ _ _ _
    exact (declineProc_runs t a v d vX dX Y _).mono (fun _ _ => trivial) (fun _ _ => Iff.rfl)
      (fun _ _ _ _ h => h) fun _ _ => by omega
  · intro w v d n X σ τ h hv _
    exact (hv (v + 4) (by omega) (by omega)).trans h

/-- With the second side that always declines, the machine contract of the new driver follows
from the contracts of the stages of the kernel branch alone. -/
theorem machineContract_whole {Rk : KernelMachine.Procs} (hC : KernelMachine.Contracts Rk)
    (fmt : Format) (A j : ℕ) (hj : 1 ≤ j) (hW : WiebkingHyp A j) (hSh : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
      LinearV2.MachineContract Linear.kernelSide LinearV2.SecondSide.whole fmt κ P A' j K₀ :=
  machineContract _ fmt A j hj hW hSh (branchHypV hj hC (whole_secondHyp A j))

end Sanity

end GraphLinear.DriverV2
