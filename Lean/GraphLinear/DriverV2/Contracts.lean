import GraphLinear.LinearV2.DriverCost
import GraphLinear.Pilot.Decision

/-!
# The driver of the new algorithm: the functional layer and the contracts of the branches

The driver of the new algorithm (`linear def::algorithm`) runs the two-round shortcut on the
original graph with the routines of the pilot program, then the orientation, the kernel
procedure, the second procedure and, on a failed naming, the canonization of the whole working
graph. This module holds

* the functional facts the driver uses: the discreteness bit of the pilot is the test of the
  shortcut (`discBit_eq_one_iff`), equal check logs give the same outcome of the test
  (`shortcut_iff_of_cellLog`), and the decision from the canonical edge words of two graphs
  numbered by the new algorithm (`decision_of_algRel`);
* the contracts of the routine of the second procedure for an abstract second side: the block
  of the procedure is `6000` variables `v, …, v + 5999` and `2000` arrays `d, …, d + 1999`
  (`SecondPostV`, `SecondSpecV`, `SecondCmpSpecV`), and the recorded data depend on that block
  only (`LogCongr`); the contracts of `LinearV2.SecondSpec` and `LinearV2.SecondCmpSpec`, with
  the narrower block, imply them;
* `ContractsV`, the contracts of the four branch routines: the three kernel entries of the
  combined algorithm and the second procedure.
-/

namespace GraphLinear.DriverV2

open Machine Input Structured Structured.Incidence Scales Pilot
open scoped Classical

/-! ### The functional layer -/

section Functional

variable {n : ℕ}

/-- The discreteness bit of the pilot is `1` exactly when the shortcut succeeds. -/
theorem discBit_eq_one_iff (G : Graph n) : discBit G = 1 ↔ LinearV2.Shortcut G := by
  unfold discBit LinearV2.Shortcut
  split_ifs with h <;> simp [h]

/-- The discreteness bit of the pilot is `0` exactly when the shortcut fails. -/
theorem discBit_eq_zero_iff (G : Graph n) : discBit G = 0 ↔ ¬ LinearV2.Shortcut G := by
  unfold discBit LinearV2.Shortcut
  split_ifs with h <;> simp [h]

/-- On the shortcut the colours after two rounds are the words of the numbering by colour. -/
theorem shortcutLabel_words {G : Graph n} (h : LinearV2.Shortcut G) :
    permWords (LinearV2.shortcutLabel G) = List.ofFn (mrounds G 2) :=
  (numbers_of_isDiscrete (fun _ G => G) h).2

/-- Equal check logs give the same outcome of the shortcut test. -/
theorem shortcut_iff_of_cellLog {G H : Graph n} (h : cellLog G = cellLog H) :
    LinearV2.Shortcut H ↔ LinearV2.Shortcut G :=
  (isDiscrete_iff_of_discBit (discBit_eq_of_cellLog h)).symm

variable (Ker : Linear.KernelSide) (Sec : LinearV2.SecondSide)

/-- When the shortcut fails the branch is not the shortcut. -/
theorem branch_ne_shortcut {G : Graph n} (h : ¬ LinearV2.Shortcut G) :
    LinearV2.branch Ker Sec G ≠ .shortcut := fun h' =>
  h ((LinearV2.branch_eq_shortcut_iff Ker Sec G).1 h')

/-- The branch of the second procedure is taken exactly when the shortcut fails, the kernel
procedure declines the working graph and the naming succeeds. -/
theorem branch_eq_second_iff (G : Graph n) :
    LinearV2.branch Ker Sec G = .second ↔
      ¬ LinearV2.Shortcut G ∧ ¬ Ker.accepts (Linear.work G) ∧ ¬ Sec.fails (Linear.work G) := by
  unfold LinearV2.branch
  by_cases h : LinearV2.Shortcut G
  · simp [h]
  · by_cases h1 : Ker.accepts (Linear.work G) <;> by_cases h2 : Sec.fails (Linear.work G) <;>
      simp [h, h1, h2]

/-- The decision from the canonical edge words of two graphs numbered by the new algorithm
(`model lem::exact_comparison`): equal words give the induced isomorphism, different words
refute isomorphism. -/
theorem decision_of_algRel (C : Relations.GraphCanonizer) {G H : Graph n}
    {πG πH : Equiv.Perm (Fin n)} (hG : LinearV2.algRel Ker Sec C G πG)
    (hH : LinearV2.algRel Ker Sec C H πH) {LG LH : List ℕ}
    (hLG : LG ++ [n] = edgeWords (πG • G)) (hLH : LH ++ [n] = edgeWords (πH • H)) :
    Decision G H (if LG = LH then 1 :: permWords (Compare.witness πG πH) else [0]) := by
  split_ifs with hL
  · have hK : πG • G = πH • H := edgeWords_inj (by rw [← hLG, ← hLH, hL])
    exact Or.inr ⟨isoOfSmulEq (Compare.witness_smul hK), rfl⟩
  · refine decision_reject fun hiso => hL ?_
    have hK := (LinearV2.algRel_smul_eq_iff Ker Sec C hG hH).2 hiso
    rw [hK, ← hLH] at hLG
    exact List.append_cancel_right hLG

end Functional

/-! ### The contracts of the branch routines -/

section Contracts

variable {n : ℕ} (Sec : LinearV2.SecondSide)

/-- The recorded data of the second procedure depend only on its block of `6000` variables and
`2000` arrays. -/
def LogCongr (Log : Driver.LogPred) : Prop :=
  ∀ (w v d n : ℕ) (X : Graph n) (σ τ : HState), Log w v d n X σ →
    (∀ x, v ≤ x → x < v + 6000 → τ.var x = σ.var x) →
    (∀ B, d ≤ B → B < d + 2000 → τ.arr B = σ.arr B) → Log w v d n X τ

/-- The state in which the second procedure runs its continuation: the flag of the naming in
`v + 4`, an admissible output in `d + 9` on success, the recorded data, and the frame of the
block of `6000` variables and `2000` arrays. -/
structure SecondPostV (C : Relations.GraphCanonizer) (Log : Driver.LogPred) (w v d : ℕ)
    (X : Graph n) (c : ℕ) (σ τ : HState) : Prop where
  /-- The flag of the naming: `0` exactly when it fails. -/
  flag : τ.var (v + 4) = if Sec.fails X then 0 else 1
  /-- On success, the words of an admissible output. -/
  out : ¬ Sec.fails X → ∃ π : Equiv.Perm (Fin n),
    Sec.output C X π ∧ τ.arr (d + 9) = permWords π
  /-- The recorded data of the run. -/
  log : Log w v d n X τ
  /-- The frame of the procedure. -/
  grows : Driver.Grows (win v 0 6000) (fun B => d ≤ B ∧ B < d + 2000) c σ τ

/-- **The second procedure on the first graph**: from the incidence lists of an edge list of the
working graph `X` and a block of `6000` variables and `2000` arrays separated from them, the
routine runs its continuation in a state described by `SecondPostV`; it does not reject. The
cost is at most `K (c + 1)` for the counted cost `c = Sec.count A j X`. -/
def SecondSpecV (second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt)
    (C : ℕ → Relations.GraphCanonizer) (Log : Driver.LogPred) (A j K κ₀ e₀ : ℕ) : Prop :=
  ∀ (w t a v d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)), IsEdgeList X es →
    κ₀ * b n ≤ w → (t + 5 ≤ v ∨ v + 6000 ≤ t) → (a + 4 ≤ d ∨ d + 2000 ≤ a) →
    Runs w (second t a v d v d)
      (Driver.Ready w t a n (vals es) (fun B => d ≤ B ∧ B < d + 2000) ((n + 2) ^ e₀))
      (fun _ => False)
      (SecondPostV Sec (C w) Log w v d X ((n + 2) ^ e₀))
      (fun _ => K * (Sec.count A j X + 1))

/-- **The second procedure in the comparison mode**, on a graph `Y` with as many edges as the
first graph `X`, whose recorded data are in the block `vX`, `dX`. There is a condition `D` on
the two graphs, fixed before the word length, which fails for isomorphic graphs, such that the
routine rejects exactly when it holds; when it does not hold the naming fails on `Y` exactly
when it fails on `X`, and the continuation runs in a state described by `SecondPostV`. The cost
is at most `K (c + 1)` for the counted cost `c` of the first graph, whatever `Y` is. -/
def SecondCmpSpecV (second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt)
    (C : ℕ → Relations.GraphCanonizer) (Log : Driver.LogPred) (A j K κ₀ e₀ : ℕ) : Prop :=
  ∀ (n : ℕ) (X Y : Graph n), ∃ D : Prop, (D → ¬ Nonempty (X ≃g Y)) ∧
    (¬ D → (Sec.fails Y ↔ Sec.fails X)) ∧
    ∀ (w t a v d vX dX : ℕ) (es : List (Fin n × Fin n)), IsEdgeList Y es →
      edgeCount Y = edgeCount X → κ₀ * b n ≤ w → (t + 5 ≤ v ∨ v + 6000 ≤ t) →
      (a + 4 ≤ d ∨ d + 2000 ≤ a) → (vX + 6000 ≤ v ∨ v + 6000 ≤ vX) →
      (dX + 2000 ≤ d ∨ d + 2000 ≤ dX) →
      Runs w (second t a v d vX dX)
        (fun σ => Driver.Ready w t a n (vals es) (fun B => d ≤ B ∧ B < d + 2000)
          ((n + 2) ^ e₀) σ ∧ Log w vX dX n X σ)
        (fun _ => D)
        (SecondPostV Sec (C w) Log w v d Y ((n + 2) ^ e₀))
        (fun _ => K * (Sec.count A j X + 1))

/-- **The contracts of the branch routines of the new algorithm**: the three kernel entries of
the combined algorithm and the second procedure of the abstract second side `Sec`, for the
canonizer `C w` of the local instances, the recorded data `Log`, the constants `A`, `j` of the
canonization bound, the cost factor `K`, the word length factor `κ₀` and the exponent `e₀` of
the cells. -/
structure ContractsV (R : Driver.Procs) (C : ℕ → Relations.GraphCanonizer) (Log : Driver.LogPred)
    (A j K κ₀ e₀ : ℕ) : Prop where
  /-- The kernel procedure on the first graph. -/
  kernel : Driver.KernelSpec R.kernel C A j K κ₀ e₀
  /-- The kernel procedure in the comparison mode. -/
  kernelCmp : Driver.KernelCmpSpec R.kernelCmp C A j K κ₀ e₀
  /-- The tests of the kernel procedure after a declined first graph. -/
  kernelTest : Driver.KernelTestSpec R.kernelTest K κ₀ e₀
  /-- The second procedure on the first graph. -/
  second : SecondSpecV Sec R.second C Log A j K κ₀ e₀
  /-- The second procedure in the comparison mode. -/
  secondCmp : SecondCmpSpecV Sec R.second C Log A j K κ₀ e₀
  /-- The recorded data depend on the block only. -/
  log_congr : LogCongr Log

variable {Sec}

/-- A precondition of the wider block gives the precondition of the narrower one. -/
private theorem ready_narrow {w t a n d c : ℕ} {es : List (ℕ × ℕ)} {σ : HState}
    (h : Driver.Ready w t a n es (fun B => d ≤ B ∧ B < d + 2000) c σ) :
    Driver.Ready w t a n es (fun B => d ≤ B ∧ B < d + 100) c σ :=
  ⟨h.rows, fun B hB => h.fresh B ⟨hB.1, by omega⟩, h.cap, h.tape, h.head⟩

/-- The post of the narrower block gives the post of the wider one. -/
theorem secondPostV_of_secondPost {C : Relations.GraphCanonizer} {Log : Driver.LogPred}
    {w v d c : ℕ} {X : Graph n} {σ τ : HState}
    (h : LinearV2.SecondPost Sec C Log w v d X c σ τ) : SecondPostV Sec C Log w v d X c σ τ :=
  ⟨h.flag, h.out, h.log, h.grows.mono (fun x hx => by simp only [win] at hx ⊢; omega)
    (fun B hB => ⟨hB.1, by omega⟩) le_rfl⟩

/-- The contract with the wider block is weaker than `LinearV2.SecondSpec`. -/
theorem secondSpecV_of_secondSpec {second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt}
    {C : ℕ → Relations.GraphCanonizer} {Log : Driver.LogPred} {A j K κ₀ e₀ : ℕ}
    (h : LinearV2.SecondSpec Sec second C Log A j K κ₀ e₀) :
    SecondSpecV Sec second C Log A j K κ₀ e₀ := by
  intro w t a v d n X es hes hw hv hd
  exact (h w t a v d n X es hes hw (by omega) (by omega)).mono (fun σ hp => ready_narrow hp)
    (fun _ _ => Iff.rfl) (fun σ τ _ _ hτ => secondPostV_of_secondPost hτ) fun _ _ => le_rfl

/-- The contract of the comparison mode with the wider block is weaker than
`LinearV2.SecondCmpSpec`. -/
theorem secondCmpSpecV_of_secondCmpSpec {second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt}
    {C : ℕ → Relations.GraphCanonizer} {Log : Driver.LogPred} {A j K κ₀ e₀ : ℕ}
    (h : LinearV2.SecondCmpSpec Sec second C Log A j K κ₀ e₀) :
    SecondCmpSpecV Sec second C Log A j K κ₀ e₀ := by
  intro n X Y
  obtain ⟨D, h1, h2, h3⟩ := h n X Y
  refine ⟨D, h1, h2, fun w t a v d vX dX es hes hm hw hv hd hvX hdX => ?_⟩
  exact (h3 w t a v d vX dX es hes hm hw (by omega) (by omega) (by omega) (by omega)).mono
    (fun σ hp => ⟨ready_narrow hp.1, hp.2⟩) (fun _ _ => Iff.rfl)
    (fun σ τ _ _ hτ => secondPostV_of_secondPost hτ) fun _ _ => le_rfl

/-- The contract of the second procedure on the first graph only weakens when its constants
grow. -/
theorem secondSpecV_mono {second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt}
    {C : ℕ → Relations.GraphCanonizer} {Log : Driver.LogPred} {A A' j K K' κ₀ κ₀' e₀ e₀' : ℕ}
    (hA : A ≤ A') (hK : K ≤ K') (hκ : κ₀ ≤ κ₀') (he : e₀ ≤ e₀')
    (h : SecondSpecV Sec second C Log A j K κ₀ e₀) :
    SecondSpecV Sec second C Log A' j K' κ₀' e₀' := by
  intro w t a v d n X es hes hw hv hd
  have hpow : (n + 2) ^ e₀ ≤ (n + 2) ^ e₀' := Nat.pow_le_pow_right (by omega) he
  refine (h w t a v d n X es hes ((Nat.mul_le_mul_right _ hκ).trans hw) hv hd).mono
    (fun σ hp => ⟨hp.rows, hp.fresh, by have := hp.cap; omega, hp.tape, hp.head⟩)
    (fun _ _ => Iff.rfl)
    (fun σ τ _ _ hτ => ⟨hτ.flag, hτ.out, hτ.log,
      hτ.grows.mono (fun _ h => h) (fun _ h => h) hpow⟩)
    (fun σ _ => Nat.mul_le_mul hK (Nat.add_le_add_right (Sec.count_mono j hA X) 1))

/-- The contract of the comparison mode only weakens when its constants grow. -/
theorem secondCmpSpecV_mono {second : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt → Stmt}
    {C : ℕ → Relations.GraphCanonizer} {Log : Driver.LogPred} {A A' j K K' κ₀ κ₀' e₀ e₀' : ℕ}
    (hA : A ≤ A') (hK : K ≤ K') (hκ : κ₀ ≤ κ₀') (he : e₀ ≤ e₀')
    (h : SecondCmpSpecV Sec second C Log A j K κ₀ e₀) :
    SecondCmpSpecV Sec second C Log A' j K' κ₀' e₀' := by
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
    (fun σ _ => Nat.mul_le_mul hK (Nat.add_le_add_right (Sec.count_mono j hA X) 1))

end Contracts

end GraphLinear.DriverV2
