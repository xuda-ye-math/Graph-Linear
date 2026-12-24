import GraphLinear.Driver.KernelBounds
import GraphLinear.Driver.KernelPrep
import GraphLinear.Driver.KernelRuns

/-!
# The kernel procedure as routines of the driver

The three entries of the kernel procedure of the driver, built from the kernel branch of
`KernelMachine` for stage programs `R`, a tape program `W` of the Wiebking hypothesis and a
routine `S` of Shiloach's theorem with the constant `cS`:

* `kernel R W cS S t a k kN`, the procedure on the first graph: the preparation, the branch
  `KernelMachine.branchProg`, and at both ends the restoration of the variables;
* `kernelCmp R W cS S t a k`, the comparison mode `KernelMachine.branchHProg`;
* `kernelTest R t a k`, the stages up to the second test, rejecting when both tests pass.

From the contracts `KernelMachine.Contracts R` of the stages they meet the contracts
`KernelSpec`, `KernelCmpSpec` and `KernelTestSpec` of the driver (`kernel_spec`,
`kernelCmp_spec`, `kernelTest_spec`), for the canonizer `hW.canonizerAt`, with the constant
`A 9^j + 8` of the canonization bound, the cost factor `entryConst cS S W`, the word length
factor `max 18 (9 κW)` and the exponent `cS + 14` of the cells, or any larger constants.
`contracts` fills the record `Contracts` of the driver from these and the contracts of a second
procedure.
-/

namespace GraphLinear.Driver.KernelEntry

open Machine Input External Structured Structured.Incidence Scales Pilot Routines.Tape
  KernelMachine
open scoped Classical

variable {R : KernelMachine.Procs} {W : Program} {A j cS κW : ℕ} {S : Program}
  {F : ∀ u, Graph u → Graph u}

/-- **The kernel procedure on the first graph**: `k` is run when the procedure accepts, with
the labelling in the array `1037` and the number of ambiguous vertices in the variable `1500`;
`kN` is run when it declines. -/
def kernel (R : KernelMachine.Procs) (W : Program) (cS : ℕ) (S : Program) (t a : ℕ)
    (k kN : Stmt) : Stmt :=
  prep t a <| branchProg R W cS S t a
    (unprep t a (.seq (.alu .mul (t + 1500) (t + 1800) (t + 4)) k)) (unprep t a kN)

/-- **The kernel procedure in the comparison mode**, with the number of ambiguous vertices of
the first graph in the variable `998`. -/
def kernelCmp (R : KernelMachine.Procs) (W : Program) (cS : ℕ) (S : Program) (t a : ℕ)
    (k : Stmt) : Stmt :=
  prep t a <| branchHProg R W cS S t a
    (unprep t a (.seq (.alu .mul (t + 1500) (t + 1800) (t + 4)) k))

/-- **The tests of the kernel procedure**: reject when both tests pass, and run `k`
otherwise. -/
def kernelTest (R : KernelMachine.Procs) (t a : ℕ) (k : Stmt) : Stmt :=
  prep t a <| frontProg R t a (reject (t + 1000)) k

/-- **The contract of the kernel procedure on the first graph** (`kernel prop::completion`):
from the contracts of the stages, a tape program of the Wiebking hypothesis with the constants
`A`, `j ≥ 1` and a routine of Shiloach's theorem, the routine `kernel R W cS S` meets the
contract `KernelSpec` of the driver for the canonizer of the tape program, with any constants
`A₁ ≥ A 9^j + 8`, `K ≥ entryConst cS S W`, `κ₀ ≥ max 18 (9 κW)` and `e₀ ≥ cS + 14`. -/
theorem kernel_spec {A₁ K κ₀ e₀ : ℕ} (hj : 1 ≤ j) (hC : KernelMachine.Contracts R)
    (hW : WiebkingSpec A j W κW F) (hS : ShiloachSpec cS S) (hA : A * 9 ^ j + 8 ≤ A₁)
    (hK : entryConst cS S W ≤ K) (hκ : 18 ≤ κ₀) (hκW : 9 * κW ≤ κ₀) (he : cS + 14 ≤ e₀) :
    KernelSpec (kernel R W cS S) hW.canonizerAt A₁ j K κ₀ e₀ := by
  intro w t a n X es hes hw k kN Q σ hQ hp hN hk
  have hw1 := word_linear (by omega) hw hes
  have hw2 : ℓ n ^ 10 < 2 ^ w := word_scale (by omega) hw
  have hun := KernelMachine.numAmbiguous_le X (ℓ n)
  have hok := localOK_of_le hun hκ hκW hw
  have hcell := cells_stagesG (ℓ' := ℓ n) (loc := locOf (hW.canonizerAt w)) (R := R) (W := W)
    (A := A) (j := j) (S := S) (t := t) (a := a) hes he
  have hcap := hp.cap
  have hkeep := keepOf_le_capOf
    (stagesG X es (ℓ n) (locOf (hW.canonizerAt w)) R W A j cS S t a)
  refine prep_runs _ Q σ hQ ⟨hp.rows, (hp.fresh _ (by omega)).1, by omega, by omega⟩
    (fun h => h.elim) fun _ σ₁ h₁ => ?_
  refine KernelEntry.branchG_runs hC hW hS hes hw1 hw2 hok _ _
    (fun c o => Q (20 * (b n + 1) + 1806 + c) o) σ₁ (hQ.shift _)
    ⟨h₁.rows, h₁.scale, fun i h1 h2 => ?_, by rw [h₁.used]; omega, h₁.tape.trans hp.tape,
      h₁.head.trans hp.head⟩ (fun hd τ g => ?_) fun hacc τ ⟨hπ, hu, g⟩ => ?_
  · rw [h₁.live, List.mem_cons]
    rintro (h | h)
    · omega
    · exact (hp.fresh _ ⟨by omega, by omega⟩).1 h
  · have hd' : ¬ Kernel.KernelAccepts X (ℓ n) := hd
    have hkw : kernelWork A₁ j X = 0 := by simp [kernelWork, hd']
    have hcost := cost_decline (es := es) (loc := locOf (hW.canonizerAt w)) (R := R) (W := W)
      (A := A) (j := j) (cS := cS) (S := S) (t := t) (a := a)
      (c := 20 * (b n + 1) + 3008) hK (by omega) hd'
    refine decline_wp (c' := (n + 2) ^ e₀) h₁ g (by omega) (by omega) fun ρ gρ _ _ => ?_
    refine (hN hd ρ gρ).mono fun c τ' hq => hQ _ _ _ ?_ hq
    beta_reduce
    simp only [hkw, Nat.add_zero]
    omega
  · have hacc' : Kernel.KernelAccepts X (ℓ n) := not_not.1 hacc
    have hkw : kernelWork A₁ j X = f A₁ j (Kernel.numAmbiguous X (ℓ n)) := by
      simp [kernelWork, hacc']
    have hcost := cost_accept (G := X) (es := es) (loc := locOf (hW.canonizerAt w)) (R := R)
      (W := W) (A := A) (cS := cS) (S := S) (t := t) (a := a) (A₁ := A₁)
      (c := 20 * (b n + 1) + 3009) hj hK hA le_rfl
    refine accept_wp (c' := (n + 2) ^ e₀) h₁ hp.rows.var_one hπ hu g (by omega) (by omega)
      (by omega) fun ρ pρ => ?_
    refine (hk hacc ρ pρ).mono fun c τ' hq => hQ _ _ _ ?_ hq
    beta_reduce
    rw [hkw]
    omega

/-- **The contract of the kernel procedure in the comparison mode**: the routine
`kernelCmp R W cS S` meets the contract `KernelCmpSpec` of the driver, with the same
constants as `kernel_spec`. -/
theorem kernelCmp_spec {A₁ K κ₀ e₀ : ℕ} (hj : 1 ≤ j) (hC : KernelMachine.Contracts R)
    (hW : WiebkingSpec A j W κW F) (hS : ShiloachSpec cS S) (hA : A * 9 ^ j + 8 ≤ A₁)
    (hK : entryConst cS S W ≤ K) (hκ : 18 ≤ κ₀) (hκW : 9 * κW ≤ κ₀) (he : cS + 14 ≤ e₀) :
    KernelCmpSpec (kernelCmp R W cS S) hW.canonizerAt A₁ j K κ₀ e₀ := by
  rintro w t a n X es U hes hw k Q σ hQ ⟨hp, hU⟩ hex hk
  have hw1 := word_linear (by omega) hw hes
  have hw2 : ℓ n ^ 10 < 2 ^ w := word_scale (by omega) hw
  have hun := KernelMachine.numAmbiguous_le X (ℓ n)
  have hok := localOK_of_le hun hκ hκW hw
  have hcell := cells_stagesH (ℓ' := ℓ n) (U := U) (loc := locOf (hW.canonizerAt w)) (R := R)
    (W := W) (A := A) (j := j) (S := S) (t := t) (a := a) hes he
  have hcap := hp.cap
  have hkeep := keepOf_le_capOf
    (stagesH X es (ℓ n) U (locOf (hW.canonizerAt w)) R W A j cS S t a)
  have hcost := cost_cmp (G := X) (es := es) (U := U) (loc := locOf (hW.canonizerAt w))
    (R := R) (W := W) (A := A) (cS := cS) (S := S) (t := t) (a := a) (A₁ := A₁)
    (c := 20 * (b n + 1) + 3009) hj hK hA le_rfl
  refine prep_runs _ Q σ hQ ⟨hp.rows, (hp.fresh _ (by omega)).1, by omega, by omega⟩
    (fun h => h.elim) fun _ σ₁ h₁ => ?_
  refine KernelEntry.branchH_runs hC hW hS hes hw1 hw2 hok _
    (fun c o => Q (20 * (b n + 1) + 1806 + c) o) σ₁ (hQ.shift _)
    ⟨h₁.rows, ⟨h₁.var998.trans hU, h₁.scale⟩, fun i h1 h2 => ?_, by rw [h₁.used]; omega,
      h₁.tape.trans hp.tape, h₁.head.trans hp.head⟩ (fun hx => ?_)
    fun hnx τ ⟨hπ, hu, g⟩ => ?_
  · rw [h₁.live, List.mem_cons]
    rintro (h | h)
    · omega
    · exact (hp.fresh _ ⟨by omega, by omega⟩).1 h
  · rw [h₁.out]
    exact hQ _ _ _ (by beta_reduce; omega) (hex hx)
  · refine accept_wp (c' := (n + 2) ^ e₀) h₁ hp.rows.var_one hπ hu g (by omega) (by omega)
      (by omega) fun ρ pρ => ?_
    refine (hk hnx ρ pρ).mono fun c τ' hq => hQ _ _ _ ?_ hq
    beta_reduce
    omega

/-- **The contract of the tests of the kernel procedure**: the routine `kernelTest R` meets
the contract `KernelTestSpec` of the driver, with any constants `K ≥ 43400`, `κ₀ ≥ 14` and
`e₀ ≥ 14`. -/
theorem kernelTest_spec {K κ₀ e₀ : ℕ} (hC : KernelMachine.Contracts R) (hK : 43400 ≤ K)
    (hκ : 14 ≤ κ₀) (he : 14 ≤ e₀) : KernelTestSpec (kernelTest R) K κ₀ e₀ := by
  intro w t a n X es hes hw k Q σ hQ hp hex hk
  have hw1 := word_linear hκ hw hes
  have hw2 : ℓ n ^ 10 < 2 ^ w := word_scale (by omega) hw
  have hcell := cells_front (ℓ' := ℓ n) (R := R) (t := t) (a := a) hes he
  have hcap := hp.cap
  have hkeep := keepOf_le_capOf (frontStages X es (ℓ n) R t a)
  have hcost := cost_test (G := X) (es := es) (R := R) (t := t) (a := a)
    (c := 20 * (b n + 1) + 1806) hK (by omega)
  refine prep_runs _ Q σ hQ ⟨hp.rows, (hp.fresh _ (by omega)).1, by omega, by omega⟩
    (fun h => h.elim) fun _ σ₁ h₁ => ?_
  refine front_runs hC hes hw1 hw2 (reject (t + 1000)) k
    (fun c o => Q (20 * (b n + 1) + 1806 + c) o) σ₁ (hQ.shift _)
    ⟨h₁.rows, h₁.scale, fun i h1 h2 => ?_, by rw [h₁.used]; omega, h₁.tape.trans hp.tape,
      h₁.head.trans hp.head⟩ (fun hd τ g => ?_) fun hacc τ g => ?_
  · rw [h₁.live, List.mem_cons]
    rintro (h | h)
    · omega
    · exact (hp.fresh _ ⟨by omega, by omega⟩).1 h
  · have g₀ := h₁.grows (c' := (n + 2) ^ e₀) g (by norm_num) (by omega)
    refine (hk hd τ (g₀.mono (fun x hx => by simp only [win] at hx ⊢; omega)
      (fun _ h => h) le_rfl)).mono fun c τ' hq => hQ _ _ _ ?_ hq
    beta_reduce
    omega
  · refine wp_reject_of
      (Q := fun c o => Q (20 * (b n + 1) + 1806 + (runCost (frontStages X es (ℓ n) R t a) + c)) o)
      ?_
    rw [g.out, h₁.out]
    exact hQ _ _ _ (by beta_reduce; omega) (hex (not_not.1 hacc))

/-- **The kernel fields of the contracts of the driver**: the three entries of the kernel
procedure meet their contracts with common constants. -/
theorem kernel_contracts {A₁ K κ₀ e₀ : ℕ} (hj : 1 ≤ j) (hC : KernelMachine.Contracts R)
    (hW : WiebkingSpec A j W κW F) (hS : ShiloachSpec cS S) (hA : A * 9 ^ j + 8 ≤ A₁)
    (hK : entryConst cS S W ≤ K) (hκ : 18 ≤ κ₀) (hκW : 9 * κW ≤ κ₀) (he : cS + 14 ≤ e₀) :
    KernelSpec (kernel R W cS S) hW.canonizerAt A₁ j K κ₀ e₀ ∧
      KernelCmpSpec (kernelCmp R W cS S) hW.canonizerAt A₁ j K κ₀ e₀ ∧
      KernelTestSpec (kernelTest R) K κ₀ e₀ :=
  ⟨kernel_spec hj hC hW hS hA hK hκ hκW he, kernelCmp_spec hj hC hW hS hA hK hκ hκW he,
    kernelTest_spec hC ((le_entryConst cS S W).trans hK) (by omega) (by omega)⟩

/-- The routines of the two branches: the entries of the kernel procedure and a given second
procedure. -/
def procs (R : KernelMachine.Procs) (W : Program) (cS : ℕ) (S : Program)
    (second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt) : Procs :=
  ⟨kernel R W cS S, kernelCmp R W cS S, kernelTest R, second⟩

/-- **The contracts of the routines of the two branches** from the contracts of the stages of
the kernel branch and the contracts of a second procedure at the same constants. -/
theorem contracts {A₁ K κ₀ e₀ : ℕ} {second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt}
    {Log : LogPred} (hj : 1 ≤ j) (hC : KernelMachine.Contracts R)
    (hW : WiebkingSpec A j W κW F) (hS : ShiloachSpec cS S) (hA : A * 9 ^ j + 8 ≤ A₁)
    (hK : entryConst cS S W ≤ K) (hκ : 18 ≤ κ₀) (hκW : 9 * κW ≤ κ₀) (he : cS + 14 ≤ e₀)
    (h2 : SecondSpec second hW.canonizerAt Log A₁ j K κ₀ e₀)
    (h2c : SecondCmpSpec second hW.canonizerAt Log A₁ j K κ₀ e₀)
    (hlog : ∀ (w v d n : ℕ) (X : Graph n) (σ τ : HState), Log w v d n X σ →
      (∀ x, v ≤ x → x < v + 200 → τ.var x = σ.var x) →
      (∀ B, d ≤ B → B < d + 100 → τ.arr B = σ.arr B) → Log w v d n X τ) :
    Contracts (procs R W cS S second) hW.canonizerAt Log A₁ j K κ₀ e₀ where
  kernel := kernel_spec hj hC hW hS hA hK hκ hκW he
  kernelCmp := kernelCmp_spec hj hC hW hS hA hK hκ hκW he
  kernelTest := kernelTest_spec hC ((le_entryConst cS S W).trans hK) (by omega) (by omega)
  second := h2
  secondCmp := h2c
  log_congr := hlog

end GraphLinear.Driver.KernelEntry
