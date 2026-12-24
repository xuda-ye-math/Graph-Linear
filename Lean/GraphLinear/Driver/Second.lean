import GraphLinear.Dense.EntryBounds
import GraphLinear.Dense.Main
import GraphLinear.Driver.Cost

/-!
# The second procedure as a branch routine of the driver

The driver of the combined algorithm takes the second procedure as a routine
`second t a v d vref dref k` with the contracts `SecondSpec` (recording mode) and
`SecondCmpSpec` (comparison mode) and a predicate `Log` on states that describes the recorded
data. This module supplies them from the dense branch on the word RAM:

* `Second.proc Pr W`: the dense branch `Pr.dense` with the local canonization routine
  `Dense.Entry.loc W` of the tape program `W`;
* `Second.Log C`: the result `Dense.BranchOut` of the branch, for the canonizer `C w` of the
  word length; it depends on the block only (`Second.log_congr`);
* `Second.second_spec`: the recording mode, from `Dense.denseG_runs`;
* `Second.secondCmp_spec`: the comparison mode, from `Dense.denseH_runs`; the run on the second
  graph `Y` rejects exactly when it differs from the data of the first graph `X`
  (`Dense.Differ Y (Dense.refOf X)`), and its cost is bounded in terms of `X`;
* `Second.contracts`: the contracts of the branch routines of the driver from the contracts of
  the three kernel routines.

The constants are explicit: the contracts hold for every `A ≥ Dense.Entry.entryA A₀ j W`,
`K ≥ 32000`, `κ₀ ≥ 34` with `κ₀ ≥ 9 κW`, and `e₀ ≥ 13`, where `A₀`, `κW` are the constants of
the Wiebking hypothesis for `W` and `j ≥ 1`.
-/

namespace GraphLinear.Driver.Second

open Machine Input Structured Structured.Incidence Scales Pilot Routines.Tape
open scoped Classical

variable {n w t a v d e₀ M : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} {σ τ : HState}

/-- **The second procedure on the word RAM**: the dense branch with the stage routines `Pr` and
the local canonization routine of the tape program `W`. -/
def proc (Pr : Dense.Procs) (W : Program) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt :=
  Pr.dense (Dense.Entry.loc W)

/-- **The recorded data of the second procedure**: the block `v`, `d` holds the result of the
dense branch on `X`, for the canonizer `C w` of the word length `w`: the success flag of the
selection and, on success, the labelling, the sizes of the active sets and the table of the
histogram of the residual components. -/
def Log (C : ℕ → Relations.GraphCanonizer) : LogPred :=
  fun w v d _ X σ => Dense.BranchOut v d (C w) X σ

/-- The recorded data depend on the block of the procedure only. -/
theorem log_congr (C : ℕ → Relations.GraphCanonizer) (w v d n : ℕ) (X : Graph n)
    (σ τ : HState) (h : Log C w v d n X σ)
    (hv : ∀ x, v ≤ x → x < v + 200 → τ.var x = σ.var x)
    (ha : ∀ B, d ≤ B → B < d + 100 → τ.arr B = σ.arr B) : Log C w v d n X τ := by
  have h4 := hv (v + 4) (by omega) (by omega)
  have h7 := ha (d + 7) (by omega) (by omega)
  have h8 := ha (d + 8) (by omega) (by omega)
  have h9 := ha (d + 9) (by omega) (by omega)
  exact ⟨h4.trans h.flag, fun c hc => by rw [h7, h8, h9]; exact h.out c hc⟩

/-- The precondition of the driver gives the precondition of the dense branch: a budget of
`(n + 2) ^ e₀` cells with `e₀ ≥ 13` covers the cells of the stages, the adjacency table of a
residual component and its local call. -/
theorem densePre (hes : IsEdgeList X es) (he : 13 ≤ e₀) (h1 : t + 5 ≤ v ∨ v + 200 ≤ t)
    (h2 : a + 4 ≤ d ∨ d + 100 ≤ a)
    (hR : Ready w t a n (vals es) (fun B => d ≤ B ∧ B < d + 100) ((n + 2) ^ e₀) σ) :
    Dense.DensePre w (Dense.Entry.locCells n) t a v d es σ := by
  have hm : es.length ≤ n * n := by rw [hes.length_eq]; exact edgeCount_le_sq X
  have hc := Dense.Entry.cells_le hm
  have hp : (n + 2) ^ 13 ≤ (n + 2) ^ e₀ := Nat.pow_le_pow_right (by omega) he
  have hcap := hR.cap
  exact ⟨hR.rows, ⟨h1, h2⟩, fun i hi => hR.fresh (d + i) ⟨by omega, by omega⟩, hR.tape,
    hR.head, by omega⟩

/-- The state in which the dense branch runs its continuation is a state after the second
procedure, as the driver asks: the flag, the labelling on success, the recorded data and the
frame of the block. -/
theorem secondPost {C : ℕ → Relations.GraphCanonizer} (he : 13 ≤ e₀)
    (h : Dense.DensePost w M t a v d (C w) X es σ τ) :
    SecondPost (C w) (Log C) w v d X ((n + 2) ^ e₀) σ τ := by
  obtain ⟨hB, -, hi, hext⟩ := h
  refine ⟨hB.flag, fun hs => ?_, hB, hext.grows hi (fun B hB' => ?_)
    ((Dense.Entry.block_le n).trans (Nat.pow_le_pow_right (by omega) he))⟩
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
    exact hB.secondOutput hc
  · simp only [Dense.blockArrays, List.mem_cons, List.not_mem_nil, or_false] at hB'
    omega

section Specs

variable {A₀ j κW : ℕ} {F : ∀ u, Graph u → Graph u} {W : Program} {Pr : Dense.Procs}
  {A K κ₀ : ℕ}

/-- **The second procedure in recording mode.** With the contracts of the stage routines and a
tape program `W` of the Wiebking hypothesis, the routine `proc Pr W` satisfies the contract
`SecondSpec` of the driver for the canonizers `hW.canonizerAt`, with the recorded data
`Log hW.canonizerAt`, for every `A ≥ entryA A₀ j W`, `K ≥ 32000`, `κ₀ ≥ 34`, `κ₀ ≥ 9 κW` and
`e₀ ≥ 13`. It never rejects, and its cost `K (denseCount A j X + 1)` also covers a failed
selection. -/
theorem second_spec (hC : Dense.Contracts Pr) (hW : WiebkingSpec A₀ j W κW F) (hj : 1 ≤ j)
    (hA : Dense.Entry.entryA A₀ j W ≤ A) (hK : 32000 ≤ K) (hκ : 34 ≤ κ₀) (hκW : 9 * κW ≤ κ₀)
    (he : 13 ≤ e₀) :
    SecondSpec (proc Pr W) hW.canonizerAt (Log hW.canonizerAt) A j K κ₀ e₀ := by
  intro w t a v d n X es hes hw h1 h2
  have hL := Dense.Entry.localSpec hW (by omega) hκW hw
  refine (Dense.denseG_runs hC hL hes (Dense.Entry.words_of_le hκ hw)).mono
    (fun σ hσ => densePre hes he h1 h2 hσ) (fun _ _ => Iff.rfl)
    (fun σ τ _ _ h => secondPost he h) (fun σ _ => ?_)
  rw [hes.length_eq]
  exact (Dense.Entry.refCost_le_entry A₀ hj W X).trans
    (Nat.mul_le_mul hK (Nat.succ_le_succ (denseCount_mono j hA X)))

/-- **The second procedure in comparison mode.** The run on the second graph `Y` against the
recorded data of the first graph `X` rejects exactly when `Dense.Differ Y (Dense.refOf X)`, a
condition on the two graphs only that excludes an isomorphism and, when it fails, makes the
selection succeed on both graphs or on none. Otherwise the continuation runs after the second
procedure on `Y`. The cost is bounded by the counted cost of the first graph. -/
theorem secondCmp_spec (hC : Dense.Contracts Pr) (hW : WiebkingSpec A₀ j W κW F) (hj : 1 ≤ j)
    (hA : Dense.Entry.entryA A₀ j W ≤ A) (hK : 32000 ≤ K) (hκ : 34 ≤ κ₀) (hκW : 9 * κW ≤ κ₀)
    (he : 13 ≤ e₀) :
    SecondCmpSpec (proc Pr W) hW.canonizerAt (Log hW.canonizerAt) A j K κ₀ e₀ := by
  intro n X Y
  refine ⟨Dense.Differ Y (Dense.refOf X), Dense.not_iso_of_differ, fun hD => ?_, ?_⟩
  · have h : (Refine.selection Y).isSome = (Refine.selection X).isSome := by
      by_contra h
      exact hD (Or.inl h)
    rw [h]
  · intro w t a v d vX dX es hes hm hw h1 h2 h3 h4
    have hL := Dense.Entry.localSpec hW (by omega) hκW hw
    refine (Dense.denseH_runs hC hL hes (Dense.Entry.words_of_le hκ hw)
      (hes.length_eq.trans hm) h3 h4).mono
      (fun σ hσ => ⟨densePre hes he h1 h2 hσ.1, hσ.2⟩) (fun _ _ => Iff.rfl)
      (fun σ τ _ _ h => secondPost he h) (fun σ _ => ?_)
    exact (Dense.Entry.refCost_le_entry A₀ hj W X).trans
      (Nat.mul_le_mul hK (Nat.succ_le_succ (denseCount_mono j hA X)))

/-- **The contracts of the branch routines of the driver** from the contracts of the three
kernel routines, the contracts of the stage routines of the dense branch and a tape program of
the Wiebking hypothesis. -/
theorem contracts (hC : Dense.Contracts Pr) (hW : WiebkingSpec A₀ j W κW F) (hj : 1 ≤ j)
    {kernel : ℕ → ℕ → Stmt → Stmt → Stmt} {kernelCmp kernelTest : ℕ → ℕ → Stmt → Stmt}
    (hk : KernelSpec kernel hW.canonizerAt A j K κ₀ e₀)
    (hkc : KernelCmpSpec kernelCmp hW.canonizerAt A j K κ₀ e₀)
    (hkt : KernelTestSpec kernelTest K κ₀ e₀)
    (hA : Dense.Entry.entryA A₀ j W ≤ A) (hK : 32000 ≤ K) (hκ : 34 ≤ κ₀) (hκW : 9 * κW ≤ κ₀)
    (he : 13 ≤ e₀) :
    Contracts ⟨kernel, kernelCmp, kernelTest, proc Pr W⟩ hW.canonizerAt (Log hW.canonizerAt)
      A j K κ₀ e₀ where
  kernel := hk
  kernelCmp := hkc
  kernelTest := hkt
  second := second_spec hC hW hj hA hK hκ hκW he
  secondCmp := secondCmp_spec hC hW hj hA hK hκ hκW he
  log_congr := log_congr hW.canonizerAt

end Specs

end GraphLinear.Driver.Second
