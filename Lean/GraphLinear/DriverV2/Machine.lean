import GraphLinear.DriverV2.PhaseH
import GraphLinear.Driver.Main
import GraphLinear.LinearV2.Contract

/-!
# The driver of the new algorithm and its machine contract

`driver fmt R W` is the program of the new algorithm (`linear def::algorithm`) for the branch
routines `R` and the tape program `W` of the hypothesis on the canonization of graphs: the
driver on the first graph in the block of `10000` variables and `10000` arrays with the bases
`0`, `0`, followed by the comparison on the second graph in the block with the bases `10000`,
`10000`.

Layout of a block with the bases `t`, `a`: the variables `t, …, t + 119` and the arrays
`a, …, a + 10`, `a + 20, …, a + 79` for the shortcut stage (`t + 9` the discreteness bit,
`a + 9` the colours after two rounds, `a + 10` the check log); `a + 4` the numbering, `a + 11`
the canonical edge words, `a + 12` the inverse numbering of the decision, `a + 80, …, a + 99`
the sorting of the edges; `t + 180, …, t + 230` and `a + 13`, `a + 100, …, a + 106` the working
graph and its canonization as a whole; `t + 1190, …, t + 3199` and `a + 1100, …, a + 2099` the
kernel procedure; `t + 4000, …, t + 9999` and `a + 3000, …, a + 4999` the second procedure.

* `driver_wp`: on every presentation of every pair of graphs the program writes the sorted edge
  list of `π • G`, a numbering `π` admissible for the new algorithm and the decision, and costs
  at most `300 LinearV2.labelCost K A' j G`, a multiple of the counted cost of `G`;
* `machineContract_of_contracts`: for branch routines that satisfy `ContractsV`, the compiled
  driver satisfies `LinearV2.MachineContract Linear.kernelSide Sec`;
* `machineContract`: the same under the hypothesis `BranchHypV` that such routines exist for
  every tape program of the hypothesis on the canonization of graphs.
-/

namespace GraphLinear.DriverV2

open Machine Input Structured Structured.Incidence Scales Pilot Routines.Tape External
open scoped Classical

/-- **The driver of the new algorithm**: the run on the first graph in the block with the bases
`0`, `0`, then the run on the second graph, for the branch taken, in the block with the bases
`10000`, `10000`. -/
def driver (fmt : Format) (R : Driver.Procs) (W : Program) : Stmt :=
  phaseG fmt R W 0 0 fun br => phaseH fmt R W 0 0 10000 10000 br

section Machine

variable {Sec : LinearV2.SecondSide} {R : Driver.Procs} {Log : Driver.LogPred}
  {A A' A₀ j K κ₀ e₀ κW : ℕ} {W : Program} {F : ∀ u, Graph u → Graph u}

set_option maxRecDepth 20000 in
/-- **The whole program in the structured layer.** On every presentation of every pair of
graphs, the output is the sorted edge list of `π • G`, a numbering `π` admissible for the new
algorithm and the decision, and the cost is at most `300 labelCost K A' j G`. -/
theorem driver_wp (hW : WiebkingSpec A₀ j W κW F)
    (hR : ContractsV Sec R hW.canonizerAt Log A j K κ₀ e₀) (hA : A ≤ A')
    (hfb : ∀ u, 50 * (u + 1) ^ 2 + f A₀ j u + Program.regBound W ≤ f A' j u)
    (fmt : Format) {w n : ℕ} {G H : Graph n} {x y : List ℕ} (hx : Presents fmt n G x)
    (hy : Presents fmt n H y) (hκ : κ₀ * b n ≤ w) (hκW : κW * b n ≤ w)
    (hcap : 4 * (n + 2) ^ e₀ + 8192 * (n * n + n + 1) < 2 ^ w) :
    WP w (driver fmt R W)
      (fun c σ' => c ≤ 300 * LinearV2.labelCost Linear.kernelSide Sec K A' j G ∧
        Linear.OutputVia (LinearV2.algRel Linear.kernelSide Sec (hW.canonizerAt w)) G H σ'.out)
      (HState.start (x ++ y)) := by
  have hlc := LinearV2.linear_le_labelCost Linear.kernelSide Sec K A' j G
  have h20 : 20 * (n + edgeCount G + 1) ≤ LinearV2.labelCost Linear.kernelSide Sec K A' j G :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hlc
  refine phaseG_wp hW hR hA hfb fmt hx y hκ hκW hcap _
    (fun c o => c ≤ 300 * LinearV2.labelCost Linear.kernelSide Sec K A' j G ∧
      Linear.OutputVia (LinearV2.algRel Linear.kernelSide Sec (hW.canonizerAt w)) G H o)
    (fun c c' o h hq => ⟨h.trans hq.1, hq.2⟩) fun br τ πG hinp hτ => ?_
  refine (phaseH_wp hW hR hA hfb fmt hy hκ hκW (by norm_num) (by norm_num) hτ hinp
    (by omega)).mono fun c τ' ⟨hc, d, hd, hout⟩ => ⟨?_, ?_⟩
  · omega
  · rw [hout, hτ.out]
    exact Linear.OutputVia.of_numbering hτ.rel hd


variable (Sec) in
/-- **The machine contract of the new algorithm from the contracts of the branch routines.**
For branch routines `R` that satisfy `ContractsV` with the canonizers of the tape program `W`,
the compiled driver satisfies the machine contract, with the word length factor
`max (max (e₀ + 3) 16) (max κ₀ κW)`, the constant `max A Afb` of the canonization bound (`Afb`
absorbs the bookkeeping of the tape program) and the factor `7 · 300 (3 K + 20)`. -/
theorem machineContract_of_contracts (fmt : Format) (hj : 1 ≤ j)
    (hW : WiebkingSpec A₀ j W κW F) (hR : ContractsV Sec R hW.canonizerAt Log A j K κ₀ e₀) :
    ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
      LinearV2.MachineContract Linear.kernelSide Sec fmt κ P A' j K₀ := by
  obtain ⟨Afb, hfb⟩ := Linear.exists_f_absorb A₀ hj 1 1 50 2 (Program.regBound W)
  have hfb' : ∀ u, 50 * (u + 1) ^ 2 + f A₀ j u + Program.regBound W ≤ f (max A Afb) j u :=
    fun u => by
      have h1 := hfb u
      have h2 : f A₀ j u ≤ f A₀ j (1 * (u + 1) ^ 1) := f_mono A₀ j (by simp)
      have h3 := f_mono_A j u (le_max_right A Afb)
      omega
  refine ⟨max (max (e₀ + 3) 16) (max κ₀ κW), compile (driver fmt R W), max A Afb,
    7 * (300 * (3 * K + 20)), ?_⟩
  refine LinearV2.MachineContract.of_wp (K := 300 * (3 * K + 20))
    (fun n => hW.canonizerAt (wordSize (max (max (e₀ + 3) 16) (max κ₀ κW)) n))
    fun n G H x y hx hy => ?_
  refine (driver_wp hW hR (le_max_left _ _) hfb' fmt hx hy
    (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _)))
    (Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _)))
    ((Nat.add_comm _ _).trans_lt (Driver.word_cap (le_max_left _ _) n))).mono
    fun c σ' ⟨hc, hout⟩ => ⟨?_, hout⟩
  rw [LinearV2.labelCost, ← Nat.mul_assoc] at hc
  exact hc

/-- **The hypothesis on the branch routines of the new algorithm**, for the constants `A`, `j`
of the hypothesis on the canonization of graphs: for every tape program that witnesses that
hypothesis, and under the hypothesis on least rotations, there are branch routines that satisfy
`ContractsV` with the canonizers of the tape program. -/
def BranchHypV (Sec : LinearV2.SecondSide) (A j : ℕ) : Prop :=
  ∀ (W : Program) (κW : ℕ) (F : ∀ u, Graph u → Graph u) (hW : WiebkingSpec A j W κW F),
    ShiloachHyp → ∃ (R : Driver.Procs) (Log : Driver.LogPred) (A₁ K κ₀ e₀ : ℕ),
      ContractsV Sec R hW.canonizerAt Log A₁ j K κ₀ e₀

variable (Sec) in
/-- **The machine contract of the new algorithm**, for every grammar, from the two external
hypotheses and the branch routines. -/
theorem machineContract (fmt : Format) (A j : ℕ) (hj : 1 ≤ j) (hW : WiebkingHyp A j)
    (hSh : ShiloachHyp) (hB : BranchHypV Sec A j) :
    ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
      LinearV2.MachineContract Linear.kernelSide Sec fmt κ P A' j K₀ := by
  obtain ⟨W, κW, F, hS⟩ := wiebkingHyp_iff.1 hW
  obtain ⟨R, Log, A₁, K, κ₀, e₀, hR⟩ := hB W κW F hS hSh
  exact machineContract_of_contracts Sec fmt hj hS hR

end Machine

end GraphLinear.DriverV2
