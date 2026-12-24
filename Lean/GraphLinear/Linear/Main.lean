import GraphLinear.External.Hypotheses
import GraphLinear.Linear.Contract
import GraphLinear.Linear.Moments
import GraphLinear.Linear.Typical
import GraphLinear.Probability.Bounds

/-!
# The main results from the machine contract

A program that satisfies the machine contract has the worst-case bound of `linear lem::exact`
(`worstCase_of_contract`: `T(G) ≤ K₀ 2 ^ ((A + 6) b ^ j)`) and, with `seeds thm::sparse` and
`components thm::dense`, the tail bound of `linear thm::uniform` with the constant
`K = 7 (K₀ + 1)` (`tail_of_contract`). The analytic part then gives the three clauses of
`thm::uniform` and the two bounds of `cor::joint` (`paper_of_contract`).

`paper_of` is the bundled statement of the paper from its three inputs: for every grammar and
under the two external hypotheses a program satisfying the contract for some constants, and the
two probability statements for every exponent `j ≥ 3`. The constants `K` and `C` of the
conclusion depend on the constants of the contract, hence on the grammar and on the programs of
the two hypotheses, and not on `n`, `p` or the graphs.
-/

namespace GraphLinear.Linear

open Scales GraphLinear.Random Input Machine MeasureTheory Filter Topology Bounds
open Real (exp)
open scoped ENNReal

variable {n : ℕ} {Ker : KernelSide} {Sec : DenseSide}
  {fmt : Format} {κ : ℕ} {P : Program} {A j K₀ : ℕ}

/-- Under the contract, the running time as an extended real is at most `K₀` times the counted
cost. -/
theorem MachineContract.timeSup_le (hM : MachineContract Ker Sec fmt κ P A j K₀)
    (G : Graph n) :
    (TimeSup fmt κ P G : ℝ≥0∞) ≤ ((K₀ * countedCost Ker Sec A j G : ℕ) : ℝ≥0∞) := by
  have h := ENat.toENNReal_mono (hM.time n G)
  rwa [ENat.toENNReal_coe] at h

/-- `linear lem::exact`, the worst case: under the contract
`T(G) ≤ K₀ 2 ^ ((A + 6) b ^ j) ≤ exp ((ln (K₀ + 1) + (A + 6) ln 2) b ^ j)` for every graph. -/
theorem worstCase_of_contract (hj : 1 ≤ j) (hM : MachineContract Ker Sec fmt κ P A j K₀) :
    WorstCase (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) j
      (Real.log ((K₀ : ℝ) + 1) + ((A : ℝ) + 6) * Real.log 2) := by
  intro n G
  refine (hM.timeSup_le G).trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcc : (countedCost Ker Sec A j G : ℝ) ≤ f (A + 6) j n := by
    exact_mod_cast countedCost_le_f Ker Sec A hj G
  have hb : (1 : ℝ) ≤ (b n : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast one_le_b n)
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log ((K₀ : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hf : (f (A + 6) j n : ℝ) = exp (((A + 6) * b n ^ j : ℕ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos, f, Nat.cast_pow, Nat.cast_ofNat]
  calc ((K₀ * countedCost Ker Sec A j G : ℕ) : ℝ)
      ≤ ((K₀ : ℝ) + 1) * (f (A + 6) j n : ℝ) := by
        push_cast
        have h0 : (0 : ℝ) ≤ countedCost Ker Sec A j G := Nat.cast_nonneg _
        nlinarith
    _ = exp (Real.log ((K₀ : ℝ) + 1) + ((A + 6) * b n ^ j : ℕ) * Real.log 2) := by
        rw [Real.exp_add, Real.exp_log (by linarith), hf]
    _ ≤ exp ((Real.log ((K₀ : ℝ) + 1) + ((A : ℝ) + 6) * Real.log 2) * (b n : ℝ) ^ j) := by
        rw [Real.exp_le_exp]
        push_cast
        nlinarith [mul_nonneg hlog (sub_nonneg.2 hb)]

/-- `linear thm::uniform`, the tail: under the contract, `T(G) > 7 (K₀ + 1) (n + m)` forces a
counted cost above `7 (n + m)`, which is negligible uniformly in `p` (`countedCost_typical`). -/
theorem tail_of_contract (hS : SeedsFacts j) (hD : DenseFacts Sec j)
    (hM : MachineContract Ker Sec fmt κ P A j K₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      Tail (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) j (7 * ((K₀ : ℝ) + 1)) c N₀ := by
  obtain ⟨c, hc, N₀, hN⟩ := countedCost_typical Ker Sec hS hD A
  refine ⟨c, hc, N₀, fun n hn p => ?_⟩
  have hsub : {G : Graph n | ENNReal.ofReal (7 * ((K₀ : ℝ) + 1) * (n + edgeCount G)) <
      (TimeSup fmt κ P G : ℝ≥0∞)} ⊆
        {G | 7 * (n + edgeCount G) < countedCost Ker Sec A j G} := by
    intro G hG
    by_contra hle
    have hle' : countedCost Ker Sec A j G ≤ 7 * (n + edgeCount G) := not_lt.1 hle
    refine not_le.2 hG ((hM.timeSup_le G).trans ?_)
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ((K₀ * countedCost Ker Sec A j G : ℕ) : ℝ) ≤
        ((K₀ * (7 * (n + edgeCount G)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left K₀ hle'
    refine h1.trans ?_
    push_cast
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ edgeCount G := Nat.cast_nonneg _
    nlinarith
  have h : prob n (p : ℝ) {G : Graph n | 7 * (n + edgeCount G) < countedCost Ker Sec A j G} ≤
      exp (-c * (b n : ℝ) ^ (j + 2)) := hN n hn p ⟨p.2.1, p.2.2⟩
  rw [neg_mul] at h
  calc gnp n p {G : Graph n | ENNReal.ofReal (7 * ((K₀ : ℝ) + 1) * (n + edgeCount G)) <
        (TimeSup fmt κ P G : ℝ≥0∞)}
      ≤ gnp n p {G : Graph n | 7 * (n + edgeCount G) < countedCost Ker Sec A j G} :=
        measure_mono hsub
    _ = ENNReal.ofReal (prob n (p : ℝ)
          {G : Graph n | 7 * (n + edgeCount G) < countedCost Ker Sec A j G}) := gnp_apply _
    _ ≤ ENNReal.ofReal (exp (-(c * (b n : ℝ) ^ (j + 2)))) := ENNReal.ofReal_le_ofReal h

variable {c₃ K c : ℝ} {N₀ : ℕ}

/-- `linear thm::uniform` from the worst case and the tail. -/
theorem uniformBounds_of_tail (hK : 0 ≤ K) (hc : 0 < c)
    (hW : WorstCase (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) j c₃)
    (hT : Tail (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) j K c N₀) :
    UniformBounds fmt κ P j K :=
  ⟨⟨c, hc, eventually_atTop.2 ⟨N₀, hT⟩⟩, fun _ ha => tendsto_excess hW hT hc ha,
    errTerm j c₃ c N₀, tendsto_errTerm j c₃ hc N₀, fun n p => lintegral_le_errTerm hW hT hK n p⟩

/-- `linear cor::joint` from the worst case and the tail. -/
theorem jointBounds_of_tail (hj : 3 ≤ j) (hK : 0 ≤ K) (hc₃ : 0 ≤ c₃) (hc : 0 < c)
    (hW : WorstCase (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) j c₃)
    (hT : Tail (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) j K c N₀) :
    ∃ C : ℝ, JointBounds fmt κ P C :=
  joint_of_tail hj hW hT hK hc₃ hc

/-- **The assembly.** A program that satisfies the machine contract, together with
`seeds thm::sparse` and `components thm::dense` for the exponent `j ≥ 3`, has all four
properties of the bundled statement of the paper: exactness, the worst-case bound, the three
clauses of `thm::uniform` with `K = 7 (K₀ + 1)`, and the two bounds of `cor::joint`. -/
theorem paper_of_contract (hj : 3 ≤ j) (hS : SeedsFacts j) (hD : DenseFacts Sec j)
    (hM : MachineContract Ker Sec fmt κ P A j K₀) :
    Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧
      (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K) ∧ ∃ C : ℝ, JointBounds fmt κ P C := by
  have hW := worstCase_of_contract (by omega) hM
  obtain ⟨c, hc, N₀, hT⟩ := tail_of_contract hS hD hM
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hK : (0 : ℝ) < 7 * ((K₀ : ℝ) + 1) := by positivity
  have hc₃ : 0 ≤ Real.log ((K₀ : ℝ) + 1) + ((A : ℝ) + 6) * Real.log 2 :=
    add_nonneg (Real.log_nonneg (by linarith))
      (mul_nonneg (by positivity) (Real.log_pos one_lt_two).le)
  exact ⟨hM.exact, ⟨_, hW⟩, ⟨_, hK, uniformBounds_of_tail hK.le hc hW hT⟩,
    jointBounds_of_tail hj hK.le hc₃ hc hW hT⟩

/-- **The bundled statement of the paper** from its three inputs: the machine (for every
grammar and under the two external hypotheses, a program satisfying the contract for some
constants), `seeds thm::sparse` and `components thm::dense` for every exponent `j ≥ 3`. -/
theorem paper_of
    (hmachine : ∀ (fmt : Format) (A j : ℕ), 3 ≤ j → External.WiebkingHyp A j →
      External.ShiloachHyp →
        ∃ (κ : ℕ) (P : Program) (A' K₀ : ℕ), MachineContract Ker Sec fmt κ P A' j K₀)
    (hS : ∀ j, 3 ≤ j → SeedsFacts j) (hD : ∀ j, 3 ≤ j → DenseFacts Sec j)
    (fmt : Format) (A j : ℕ) (hj : 3 ≤ j) (hW : External.WiebkingHyp A j)
    (hSh : External.ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ WorstCaseBound fmt κ P j ∧
      (∃ K : ℝ, 0 < K ∧ UniformBounds fmt κ P j K) ∧ ∃ C : ℝ, JointBounds fmt κ P C := by
  obtain ⟨κ, P, A', K₀, hM⟩ := hmachine fmt A j hj hW hSh
  exact ⟨κ, P, paper_of_contract hj (hS j hj) (hD j hj) hM⟩

end GraphLinear.Linear
