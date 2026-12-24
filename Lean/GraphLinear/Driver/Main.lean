import GraphLinear.Driver.PhaseH
import GraphLinear.Linear.Absorb
import GraphLinear.Linear.ContractWP

/-!
# The driver of the combined algorithm and its machine contract

`driver fmt R W` is the program of the combined algorithm (`linear def::algorithm`) for the
routines `R` of the two branches and the tape program `W` of the hypothesis on the
canonization of graphs: the driver on the first graph in the block of variables and arrays with
the bases `0`, `0`, followed by the comparison on the second graph in the block with the bases
`4000`, `4000`.

* `driver_wp`: on every presentation of every pair of graphs the program writes the sorted edge
  list of `π • G`, a numbering `π` admissible for the combined algorithm and the decision, and
  costs at most `48 labelCost K A' j G`, a multiple of the counted cost of `G`;
* `word_cap`: the word conditions of the driver hold on words of `wordSize κ n` bits for
  `κ ≥ max (e₀ + 3) 16`;
* `machineContract_of_contracts`: for routines that satisfy their contracts, the compiled
  driver satisfies the machine contract of the combined algorithm;
* `machineContract` and `paper_of_branches`: under the hypothesis `BranchHyp` that such routines
  exist for every tape program of the hypothesis on the canonization of graphs, the machine
  contract holds for every grammar, and hence so does the bundled statement of the paper.
-/

namespace GraphLinear.Driver

open Machine Input Structured Scales Pilot Linear Routines.Tape External Bounds
open scoped Classical

variable {R : Procs} {Log : LogPred} {A A' A₀ j K κ₀ e₀ κW : ℕ} {W : Program}
  {F : ∀ u, Graph u → Graph u}

/-- **The driver of the combined algorithm.** -/
def driver (fmt : Format) (R : Procs) (W : Program) : Stmt :=
  phaseG fmt R W 0 0 fun br => phaseH fmt R W 0 0 4000 4000 br

set_option maxRecDepth 4096 in
/-- **The whole program in the structured layer.** On every presentation of every pair of
graphs, the output is the sorted edge list of `π • G`, the numbering `π` and the decision, for a
numbering `π` admissible for the combined algorithm, and the cost is at most
`48 labelCost K A' j G`. -/
theorem driver_wp (hW : WiebkingSpec A₀ j W κW F)
    (hR : Contracts R hW.canonizerAt Log A j K κ₀ e₀) (hA : A ≤ A')
    (hfb : ∀ u, 50 * (u + 1) ^ 2 + f A₀ j u + Program.regBound W ≤ f A' j u)
    (fmt : Format) {w n : ℕ} {G H : Graph n} {x y : List ℕ} (hx : Presents fmt n G x)
    (hy : Presents fmt n H y) (hκ : κ₀ * b n ≤ w) (hκW : κW * b n ≤ w)
    (hcap : 8192 * (n * n + n + 1) + 4 * (n + 2) ^ e₀ < 2 ^ w) :
    WP w (driver fmt R W)
      (fun c σ' => c ≤ 48 * labelCost K A' j G ∧
        OutputVia (algRel kernelSide denseSide (hW.canonizerAt w)) G H σ'.out)
      (HState.start (x ++ y)) := by
  refine phaseG_wp hW hR hA hfb fmt hx y hκ hκW (by omega) _
    (fun c o => c ≤ 48 * labelCost K A' j G ∧
      OutputVia (algRel kernelSide denseSide (hW.canonizerAt w)) G H o)
    (fun c c' o h hq => ⟨h.trans hq.1, hq.2⟩) fun br τ πG hinp hτ => ?_
  refine (phaseH_wp hW hR hA hfb fmt hy hκ hκW (by norm_num) (by norm_num) hτ hinp
    (by omega)).mono fun c τ' ⟨hc, d, hd, hout⟩ => ⟨?_, ?_⟩
  · have := linear_le_labelCost K A' j G
    omega
  · rw [hout, hτ.out]
    exact OutputVia.of_numbering hτ.rel hd

/-- The word conditions of the driver on words of `wordSize κ n` bits. -/
theorem word_cap {κ e₀ : ℕ} (hκ : max (e₀ + 3) 16 ≤ κ) (n : ℕ) :
    8192 * (n * n + n + 1) + 4 * (n + 2) ^ e₀ < 2 ^ wordSize κ n := by
  refine lt_two_pow_wordSize_of_lt_pow ?_
  have hN : 2 ≤ n + 2 := by omega
  have h1 : 4 * (n + 2) ^ e₀ ≤ (n + 2) ^ (κ - 1) :=
    calc 4 * (n + 2) ^ e₀ ≤ (n + 2) ^ 2 * (n + 2) ^ e₀ :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = (n + 2) ^ (2 + e₀) := (pow_add _ _ _).symm
      _ ≤ (n + 2) ^ (κ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 8192 * (n * n + n + 1) < (n + 2) ^ (κ - 1) :=
    calc 8192 * (n * n + n + 1) < 2 ^ 13 * (n + 2) ^ 2 := by nlinarith
      _ ≤ (n + 2) ^ 13 * (n + 2) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN 13)
      _ = (n + 2) ^ 15 := (pow_add _ _ _).symm
      _ ≤ (n + 2) ^ (κ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 8192 * (n * n + n + 1) + 4 * (n + 2) ^ e₀ < 2 * (n + 2) ^ (κ - 1) := by omega
    _ ≤ (n + 2) * (n + 2) ^ (κ - 1) := Nat.mul_le_mul_right _ hN
    _ = (n + 2) ^ κ := by
        rw [← pow_succ']
        congr 1
        omega

/-- **The machine contract from the contracts of the two branches.** For routines `R` of the
two branches that satisfy their contracts with the canonizers of the tape program `W`, the
compiled driver satisfies the machine contract of the combined algorithm, for a word length
factor and constants that depend only on the constants of the contracts and of the
hypothesis. -/
theorem machineContract_of_contracts (fmt : Format) (hj : 1 ≤ j)
    (hW : WiebkingSpec A₀ j W κW F) (hR : Contracts R hW.canonizerAt Log A j K κ₀ e₀) :
    ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
      MachineContract kernelSide denseSide fmt κ P A' j K₀ := by
  obtain ⟨Afb, hfb⟩ := exists_f_absorb A₀ hj 1 1 50 2 (Program.regBound W)
  have hfb' : ∀ u, 50 * (u + 1) ^ 2 + f A₀ j u + Program.regBound W ≤ f (max A Afb) j u :=
    fun u => by
      have h1 := hfb u
      have h2 : f A₀ j u ≤ f A₀ j (1 * (u + 1) ^ 1) := f_mono A₀ j (by simp)
      have h3 := f_mono_A j u (le_max_right A Afb)
      omega
  refine ⟨max (max (e₀ + 3) 16) (max κ₀ κW), compile (driver fmt R W), max A Afb,
    7 * (48 * (2 * K + 20)), ?_⟩
  refine MachineContract.of_wp (K := 48 * (2 * K + 20))
    (fun n => hW.canonizerAt (wordSize (max (max (e₀ + 3) 16) (max κ₀ κW)) n))
    fun n G H x y hx hy => ?_
  refine (driver_wp hW hR (le_max_left _ _) hfb' fmt hx hy
    (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _)))
    (Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _)))
    (word_cap (le_max_left _ _) n)).mono fun c σ' ⟨hc, hout⟩ => ⟨?_, hout⟩
  rw [labelCost, ← Nat.mul_assoc] at hc
  exact hc

/-- **The hypothesis on the routines of the two branches**, for the constants `A`, `j` of the
hypothesis on the canonization of graphs: for every tape program that witnesses that
hypothesis, and under the hypothesis on least rotations, there are routines of the kernel
procedure and of the second procedure that satisfy their contracts with the canonizers of the
tape program. -/
def BranchHyp (A j : ℕ) : Prop :=
  ∀ (W : Program) (κW : ℕ) (F : ∀ u, Graph u → Graph u) (hW : WiebkingSpec A j W κW F),
    ShiloachHyp → ∃ (R : Procs) (Log : LogPred) (A₁ K κ₀ e₀ : ℕ),
      Contracts R hW.canonizerAt Log A₁ j K κ₀ e₀

/-- **The machine contract of the combined algorithm**, for every grammar, from the two
external hypotheses and the routines of the two branches. -/
theorem machineContract (fmt : Format) (A j : ℕ) (hj : 1 ≤ j) (hW : WiebkingHyp A j)
    (hSh : ShiloachHyp) (hB : BranchHyp A j) :
    ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ),
      MachineContract kernelSide denseSide fmt κ P A' j K₀ := by
  obtain ⟨W, κW, F, hS⟩ := wiebkingHyp_iff.1 hW
  obtain ⟨R, Log, A₁, K, κ₀, e₀, hR⟩ := hB W κW F hS hSh
  exact machineContract_of_contracts fmt hj hS hR

/-- **The bundled statement of the paper from the routines of the two branches.** If for all
`A` and `j ≥ 3` the routines of the kernel procedure and of the second procedure exist
(`BranchHyp`), then for every grammar and under the two external hypotheses there are a word
length factor `κ` and a program `P` that is exact, has the worst-case bound
`T(G) ≤ exp (O(b ^ j))`, the three bounds of `linear thm::uniform` for a constant `K > 0` and
the two bounds of `linear cor::joint` for a constant `C`. -/
theorem paper_of_branches (hB : ∀ A j : ℕ, 3 ≤ j → BranchHyp A j) (fmt : Format) (A j : ℕ)
    (hj : 3 ≤ j) (hW : WiebkingHyp A j) (hSh : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧
      (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K) ∧ ∃ C : ℝ, JointBounds fmt κ P C :=
  Linear.paper (fun fmt A j hj hW hSh =>
    machineContract fmt A j (by omega) hW hSh (hB A j hj)) fmt A j hj hW hSh

end GraphLinear.Driver
