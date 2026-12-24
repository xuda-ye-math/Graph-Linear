import GraphLinear.Driver.Contracts
import GraphLinear.Linear.Instances

/-!
# The cost of the labelling phase in the counted cost

The labelling phase of the driver runs the kernel procedure and, when it declines, the second
procedure, followed by the canonization of the whole working graph when the selection fails.
Its cost is bounded, in each of the three cases, by `labelCost K A' j G`, a multiple of the
counted cost of the combined algorithm for a constant `A'` that is at least the constant `A` of
the routines and absorbs the canonization of the whole graph (`cost_kernel`, `cost_second`,
`cost_whole`). The counted cost of the second procedure is monotone in the constant
(`denseCount_mono`).
-/

namespace GraphLinear.Driver

open Scales Input Linear
open scoped Classical

variable {n : ℕ}

/-- The counted cost of the second procedure is monotone in the constant of the canonization
bound. -/
theorem denseCount_mono {A A' : ℕ} (j : ℕ) (h : A ≤ A') (X : Graph n) :
    Components.denseCount A j X ≤ Components.denseCount A' j X := by
  unfold Components.denseCount
  refine Nat.add_le_add_left ?_ _
  rcases Refine.selection X with _ | c
  · exact f_mono_A j n h
  · show Propagation.activeSum X c + Propagation.componentCostOf (f A j) X c ≤
      Propagation.activeSum X c + Propagation.componentCostOf (f A' j) X c
    unfold Propagation.componentCostOf Residual.componentCost
    exact Nat.add_le_add_left (Finset.sum_le_sum fun T _ => f_mono_A j _ h) _

theorem kernelWork_of_accepts (A j : ℕ) {X : Graph n} (h : Kernel.KernelAccepts X (ℓ n)) :
    kernelWork A j X = f A j (Kernel.numAmbiguous X (ℓ n)) := by
  simp [kernelWork, h]

theorem kernelWork_of_declines (A j : ℕ) {X : Graph n} (h : ¬ Kernel.KernelAccepts X (ℓ n)) :
    kernelWork A j X = 0 := by
  simp [kernelWork, h]

/-- The bound of the cost of the labelling phase: `2 K + 20` times the counted cost of the
combined algorithm. -/
noncomputable def labelCost (K A j : ℕ) (G : Graph n) : ℕ :=
  (2 * K + 20) * countedCost kernelSide denseSide A j G

variable {A A' A₀ j K : ℕ} {G : Graph n}

/-- The labelling phase when the kernel procedure accepts. -/
theorem cost_kernel (hA : A ≤ A') (hacc : Kernel.KernelAccepts (work G) (ℓ n)) :
    K * (n + edgeCount (work G) + 1 + f A j (Kernel.numAmbiguous (work G) (ℓ n))) + 6 * n + 8 ≤
      labelCost K A' j G := by
  have hm := edgeCount_work_le G
  have h1 := f_mono_A j (Kernel.numAmbiguous (work G) (ℓ n)) hA
  rw [labelCost, countedCost_of_accepts A' j hacc]
  set s := n + edgeCount G + 1 + f A' j (Kernel.numAmbiguous (work G) (ℓ n)) with hs
  have h2 := Nat.mul_le_mul_left K
    (show n + edgeCount (work G) + 1 + f A j (Kernel.numAmbiguous (work G) (ℓ n)) ≤ s by omega)
  have e : (2 * K + 20) * s = 2 * (K * s) + 20 * s := by ring
  rw [e]
  omega

/-- The labelling phase when the kernel procedure declines and the selection succeeds. -/
theorem cost_second (hA : A ≤ A') (hd : ¬ Kernel.KernelAccepts (work G) (ℓ n)) :
    K * (n + edgeCount (work G) + 1) + K * (Components.denseCount A j (work G) + 1) + 6 * n +
      8 ≤ labelCost K A' j G := by
  have hm := edgeCount_work_le G
  have h1 := denseCount_mono j hA (work G)
  rw [labelCost, countedCost_of_declines A' j hd]
  set s := n + edgeCount G + 1 + Components.denseCount A' j (work G) with hs
  have h2 := Nat.mul_le_mul_left K (show n + edgeCount (work G) + 1 ≤ s by omega)
  have h3 := Nat.mul_le_mul_left K (show Components.denseCount A j (work G) + 1 ≤ s by omega)
  have e : (2 * K + 20) * s = 2 * (K * s) + 20 * s := by ring
  rw [e]
  omega

/-- The labelling phase when the kernel procedure declines and the selection fails: the
canonization of the whole working graph, of cost `T + R + 21 n² + 29 n + 10 m + 26` with
`T ≤ f A₀ j n`, is absorbed by the term `f A' j n` of the counted cost. -/
theorem cost_whole (hA : A ≤ A') {R : ℕ}
    (hfb : ∀ u, 50 * (u + 1) ^ 2 + f A₀ j u + R ≤ f A' j u)
    (hd : ¬ Kernel.KernelAccepts (work G) (ℓ n))
    (hnone : ¬ (Refine.selection (work G)).isSome) {T : ℕ} (hT : T ≤ f A₀ j n) :
    K * (n + edgeCount (work G) + 1) + K * (Components.denseCount A j (work G) + 1) +
        (T + R + 21 * n * n + 29 * n + 10 * edgeCount (work G) + 26) + 6 * n + 10 ≤
      labelCost K A' j G := by
  have hm := edgeCount_work_le G
  have h1 := denseCount_mono j hA (work G)
  have hsel : Refine.selection (work G) = none := by
    rcases h : Refine.selection (work G) with _ | c
    · rfl
    · simp [h] at hnone
  have h4 : f A' j n ≤ Components.denseCount A' j (work G) := by
    rw [Components.denseCount_of_eq_none hsel]
    omega
  have h5 := hfb n
  have e5 : 50 * (n + 1) ^ 2 = 50 * (n * n) + 100 * n + 50 := by ring
  have e6 : 21 * n * n = 21 * (n * n) := by ring
  rw [labelCost, countedCost_of_declines A' j hd]
  set s := n + edgeCount G + 1 + Components.denseCount A' j (work G) with hs
  have h2 := Nat.mul_le_mul_left K (show n + edgeCount (work G) + 1 ≤ s by omega)
  have h3 := Nat.mul_le_mul_left K (show Components.denseCount A j (work G) + 1 ≤ s by omega)
  have e : (2 * K + 20) * s = 2 * (K * s) + 20 * s := by ring
  have h6 := one_le_f A' j n
  rw [e]
  omega

/-- The linear part of the driver is paid by the counted cost. -/
theorem linear_le_labelCost (K A j : ℕ) (G : Graph n) :
    20 * (n + edgeCount G + 1) ≤ labelCost K A j G := by
  have h := le_countedCost kernelSide denseSide A j G
  unfold labelCost
  nlinarith

end GraphLinear.Driver
