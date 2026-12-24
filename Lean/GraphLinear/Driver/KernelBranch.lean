import GraphLinear.Driver.KernelEntry
import GraphLinear.Driver.Main

/-!
# The hypothesis on the routines of the two branches from the kernel branch

`branchHyp` reduces the hypothesis `BranchHyp A j` of the driver to the contracts of the stages
of the kernel branch (`KernelMachine.Contracts R`) and the two contracts of a second procedure,
for `j ≥ 1`: the entries of the kernel procedure are those of `KernelEntry`, and the constants
of the two branches are joined by maxima. The contracts of the second procedure only weaken
when their constants grow (`secondSpec_mono`, `secondCmpSpec_mono`).
-/

namespace GraphLinear.Driver.KernelEntry

open Machine Input External Structured Structured.Incidence Scales Pilot Routines.Tape
open scoped Classical

/-- The contract of the second procedure on the first graph only weakens when its constants
grow. -/
theorem secondSpec_mono {second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt}
    {C : ℕ → Relations.GraphCanonizer} {Log : LogPred} {A A' j K K' κ₀ κ₀' e₀ e₀' : ℕ}
    (hA : A ≤ A') (hK : K ≤ K') (hκ : κ₀ ≤ κ₀') (he : e₀ ≤ e₀')
    (h : SecondSpec second C Log A j K κ₀ e₀) : SecondSpec second C Log A' j K' κ₀' e₀' := by
  intro w t a v d n X es hes hw hv hd
  have hpow : (n + 2) ^ e₀ ≤ (n + 2) ^ e₀' := Nat.pow_le_pow_right (by omega) he
  refine (h w t a v d n X es hes ((Nat.mul_le_mul_right _ hκ).trans hw) hv hd).mono
    (fun σ hp => ⟨hp.rows, hp.fresh, by have := hp.cap; omega, hp.tape, hp.head⟩)
    (fun _ _ => Iff.rfl)
    (fun σ τ _ _ hτ => ⟨hτ.flag, hτ.out, hτ.log,
      hτ.grows.mono (fun _ h => h) (fun _ h => h) hpow⟩)
    (fun σ _ => Nat.mul_le_mul hK (Nat.add_le_add_right (denseCount_mono j hA X) 1))

/-- The contract of the second procedure in the comparison mode only weakens when its
constants grow. -/
theorem secondCmpSpec_mono {second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt}
    {C : ℕ → Relations.GraphCanonizer} {Log : LogPred} {A A' j K K' κ₀ κ₀' e₀ e₀' : ℕ}
    (hA : A ≤ A') (hK : K ≤ K') (hκ : κ₀ ≤ κ₀') (he : e₀ ≤ e₀')
    (h : SecondCmpSpec second C Log A j K κ₀ e₀) :
    SecondCmpSpec second C Log A' j K' κ₀' e₀' := by
  intro n X Y
  obtain ⟨D, h1, h2, h3⟩ := h n X Y
  refine ⟨D, h1, h2, fun w t a v d vX dX es hes hm hw hv hd hvX hdX => ?_⟩
  have hpow : (n + 2) ^ e₀ ≤ (n + 2) ^ e₀' := Nat.pow_le_pow_right (by omega) he
  refine (h3 w t a v d vX dX es hes hm ((Nat.mul_le_mul_right _ hκ).trans hw) hv hd hvX
    hdX).mono
    (fun σ hp => ⟨⟨hp.1.rows, hp.1.fresh, by have := hp.1.cap; omega, hp.1.tape, hp.1.head⟩,
      hp.2⟩)
    (fun _ _ => Iff.rfl)
    (fun σ τ _ _ hτ => ⟨hτ.flag, hτ.out, hτ.log,
      hτ.grows.mono (fun _ h => h) (fun _ h => h) hpow⟩)
    (fun σ _ => Nat.mul_le_mul hK (Nat.add_le_add_right (denseCount_mono j hA X) 1))

/-- **The hypothesis on the routines of the two branches** (`BranchHyp`) from the contracts of
the stages of the kernel branch and, for every tape program of the Wiebking hypothesis, a
second procedure that meets its two contracts with some constants. -/
theorem branchHyp {A j : ℕ} (hj : 1 ≤ j) {R : KernelMachine.Procs}
    (hC : KernelMachine.Contracts R)
    (h2 : ∀ (W : Program) (κW : ℕ) (F : ∀ u, Graph u → Graph u)
      (hW : WiebkingSpec A j W κW F),
      ∃ (second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt) (Log : LogPred) (A₂ K₂ κ₂ e₂ : ℕ),
        SecondSpec second hW.canonizerAt Log A₂ j K₂ κ₂ e₂ ∧
        SecondCmpSpec second hW.canonizerAt Log A₂ j K₂ κ₂ e₂ ∧
        ∀ (w v d n : ℕ) (X : Graph n) (σ τ : HState), Log w v d n X σ →
          (∀ x, v ≤ x → x < v + 200 → τ.var x = σ.var x) →
          (∀ B, d ≤ B → B < d + 100 → τ.arr B = σ.arr B) → Log w v d n X τ) :
    BranchHyp A j := by
  rintro W κW F hW ⟨cS, S, hS⟩
  obtain ⟨second, Log, A₂, K₂, κ₂, e₂, s1, s2, hlog⟩ := h2 W κW F hW
  exact ⟨procs R W cS S second, Log, max (A * 9 ^ j + 8) A₂, max (entryConst cS S W) K₂,
    max (max 18 (9 * κW)) κ₂, max (cS + 14) e₂,
    contracts hj hC hW hS (le_max_left _ _) (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
      (le_max_left _ _)
      (secondSpec_mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
        (le_max_right _ _) s1)
      (secondCmpSpec_mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
        (le_max_right _ _) s2) hlog⟩

end GraphLinear.Driver.KernelEntry
