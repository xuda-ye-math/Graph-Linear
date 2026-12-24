import GraphLinear.LinearV2.Contract
import GraphLinear.LinearV2.Moments
import GraphLinear.LinearV2.Typical

/-!
# The two classes of laws and the bounds of the two theorems

The first class of `linear prop::excess` is `G(n, p)` for all `p ∈ [0, 1]` with
`μ = p (n choose 2)` (`gnpLaws`); the second is independent edges with probabilities in
`[D / n, 1 - D / n]` with `μ = ∑_e p_e` (`indepLaws D`). Both are regular (`gnpLaws_regular`,
`indepLaws_regular`). The bounds of `lem::mean` for the first class give Theorem 1
(`jointBounds_of_meanBoundsOn`), for the second the general form of Theorem 2
(`indepBounds_of_meanBoundsOn`).

Under the machine contract the running time has the worst case of `lem::exact`
(`worstCase_of_contract`), and a negligible bound for the counted cost above `K (n + m)` gives
the tail bound of the running time beyond `K (K₀ + 1) (n + m)` for each class
(`tail_gnp_of_contract`, `tail_indep_of_contract`).
-/

namespace GraphLinear.LinearV2

open Scales GraphLinear.Random Input Machine MeasureTheory Filter Topology Bounds
open Linear (KernelSide)
open Real (exp)
open scoped ENNReal

variable {n j : ℕ} {c₃ K c : ℝ} {N₀ : ℕ}

/-! ### The first class: the homogeneous law -/

/-- The first class of `prop::excess`: `G(n, p)` for all `p ∈ [0, 1]`, with
`μ = p (n choose 2)`. -/
noncomputable def gnpLaws : LawClass where
  Param := fun _ => unitInterval
  law := fun n p => gnp n p
  mem := fun _ _ => True
  mean := fun n p => (p : ℝ) * n.choose 2

/-- `lem::mean` for the first class: `E m = p (n choose 2)`. -/
theorem lintegral_edges_gnp (n : ℕ) (p : unitInterval) :
    ∫⁻ G, ENNReal.ofReal (edgeCount G) ∂gnp n p ≤ ENNReal.ofReal ((p : ℝ) * n.choose 2) := by
  have h := lintegral_ofReal_gnp (n := n) (p := p) (f := fun G => (G.edgeSet.ncard : ℝ))
    fun G => Nat.cast_nonneg _
  rw [expect_ncard] at h
  exact h.le

/-- `lem::mean` for the first class: `Pr[m > n + 2 μ] ≤ 2^{-n}` with `μ = p (n choose 2)`
(`E 2^m = (1 + p)^N ≤ e^μ` and `2 ln 2 ≥ 1`). -/
theorem edges_tail_gnp (n : ℕ) (p : unitInterval) :
    gnp n p {G : Graph n | (n : ℝ) + 2 * ((p : ℝ) * n.choose 2) < edgeCount G} ≤
      ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  rw [gnp_apply]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsub : {G : Graph n | (n : ℝ) + 2 * ((p : ℝ) * n.choose 2) < edgeCount G} ⊆
      {G | (n : ℝ) + 2 * ((p : ℝ) * n.choose 2) ≤ (G.edgeSet.ncard : ℝ)} := fun G hG => by
    have h : (n : ℝ) + 2 * ((p : ℝ) * n.choose 2) < (G.edgeSet.ncard : ℝ) := hG
    exact h.le
  refine (prob_mono hp0 hp1 hsub).trans ((prob_le_ncard_le hp0 hp1 _).trans ?_)
  have hl := half_lt_log_two
  have h2 : ((2 : ℝ) ^ n)⁻¹ = Real.exp (-(n * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos]
  rw [h2, Real.exp_le_exp]
  have hpN : 0 ≤ (p : ℝ) * (n.choose 2 : ℕ) := mul_nonneg hp0 (Nat.cast_nonneg _)
  nlinarith

/-- The first class has the properties that `lem::mean` uses. -/
theorem gnpLaws_regular : gnpLaws.Regular :=
  ⟨fun n (p : unitInterval) _ => (inferInstance : IsProbabilityMeasure (gnp n p)),
    fun _ (p : unitInterval) _ => mul_nonneg p.2.1 (Nat.cast_nonneg _),
    fun n p _ => lintegral_edges_gnp n p, fun n p _ => edges_tail_gnp n p⟩

/-- The tail bound over the first class is the tail bound `Linear.Tail` for `G(n, p)`. -/
theorem tailOn_gnpLaws_iff {T : ∀ n : ℕ, Graph n → ℝ≥0∞} {K c : ℝ} {N₀ : ℕ} :
    TailOn gnpLaws T j K c N₀ ↔ Linear.Tail T j K c N₀ :=
  ⟨fun h n hn p => h n hn p trivial, fun h n hn p _ => h n hn p⟩

/-- `thm::uniform` from `lem::mean` for the first class (`μ = p (n choose 2) ≤ p n²`). -/
theorem jointBounds_of_meanBoundsOn {fmt : Format} {κ : ℕ} {P : Program} {C : ℝ} (hC : 0 ≤ C)
    (h : MeanBoundsOn gnpLaws (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) C) :
    JointBounds fmt κ P C := by
  intro n hn p
  obtain ⟨h1, h2, -⟩ := h n hn p trivial
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hle : C * (n + (p : ℝ) * (n.choose 2 : ℕ)) ≤ C * (n + (p : ℝ) * (n : ℝ) ^ 2) := by
    have h3 := choose_two_le_sq_div_two (n := n)
    have h4 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [mul_le_mul_of_nonneg_left h3 hp0, mul_nonneg hp0 h4]) hC
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal hle), (measure_mono fun G hG => ?_).trans h2⟩
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hle) hG

/-! ### The second class: independent edges -/

/-- The second class of `prop::excess` with the constant `D`: independent edges with every
probability in `[D / n, 1 - D / n]`, with `μ = ∑_e p_e`. The class is empty for
`2 ≤ n < 2 D` and contains the constant `1 / 2` once `n ≥ max 1 (2 D)` (`Bounds.InRange.half`). -/
noncomputable def indepLaws (D : ℝ) : LawClass where
  Param := fun n => Sym2 (Fin n) → unitInterval
  law := fun n pe => indep n pe
  mem := fun n pe => InRange D n pe
  mean := fun n pe => meanEdges n pe

/-- The mean number of edges is nonnegative. -/
theorem meanEdges_nonneg (n : ℕ) (pe : Sym2 (Fin n) → unitInterval) : 0 ≤ meanEdges n pe :=
  Finset.sum_nonneg fun e _ => (pe e).2.1

/-- The second class has the properties that `lem::mean` uses. -/
theorem indepLaws_regular (D : ℝ) : (indepLaws D).Regular :=
  ⟨fun n (pe : Sym2 (Fin n) → unitInterval) _ =>
      (inferInstance : IsProbabilityMeasure (indep n pe)),
    fun n (pe : Sym2 (Fin n) → unitInterval) _ => meanEdges_nonneg n pe,
    fun _ pe _ => (lintegral_edgeCount_indep pe).le, fun _ pe _ => indep_edgeCount_gt_le pe⟩

variable {fmt : Format} {κ : ℕ} {P : Program} {A K₀ : ℕ} {Ker : KernelSide} {Sec : SecondSide}

/-- `thm::template`, general form, from `lem::mean` for the second class. -/
theorem indepBounds_of_meanBoundsOn {C D : ℝ}
    (h : MeanBoundsOn (indepLaws D) (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) C) :
    IndepBounds fmt κ P C D :=
  fun n hn pe hpe => ⟨(h n hn pe hpe).1, (h n hn pe hpe).2.1⟩

/-- `prop::excess` for the second class from the worst case and the tail. -/
theorem indepExcess_of_tailOn {D : ℝ} (hc : 0 < c)
    (hW : Linear.WorstCase (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) j c₃)
    (hT : TailOn (indepLaws D) (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) j K c N₀) :
    IndepExcess fmt κ P j K D :=
  ⟨⟨c, hc, eventually_atTop.2 ⟨N₀, fun n hn pe hpe => hT n hn pe hpe⟩⟩,
    fun _ ha => tendsto_excess hW hT hc ha⟩

/-! ### From the machine contract to the worst case and the two tails -/


/-- Under the contract, the running time as an extended real is at most `K₀` times the counted
cost. -/
theorem MachineContract.timeSup_le (hM : MachineContract Ker Sec fmt κ P A j K₀)
    (G : Graph n) :
    (TimeSup fmt κ P G : ℝ≥0∞) ≤ ((K₀ * countedCost Ker Sec A j G : ℕ) : ℝ≥0∞) := by
  have h := ENat.toENNReal_mono (hM.time n G)
  rwa [ENat.toENNReal_coe] at h

/-- `linear lem::exact`, the worst case: under the contract
`T(G) ≤ K₀ 2 ^ ((A + slack + 2) b ^ j) ≤ exp ((ln (K₀ + 1) + (A + slack + 2) ln 2) b ^ j)` for
every graph. -/
theorem worstCase_of_contract (hj : 1 ≤ j) (hM : MachineContract Ker Sec fmt κ P A j K₀) :
    Linear.WorstCase (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) j
      (Real.log ((K₀ : ℝ) + 1) + ((A + Sec.slack + 2 : ℕ) : ℝ) * Real.log 2) := by
  intro n G
  refine (hM.timeSup_le G).trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  set A' := A + Sec.slack + 2 with hA'
  have hcc : (countedCost Ker Sec A j G : ℝ) ≤ f A' j n := by
    exact_mod_cast countedCost_le_f Ker Sec A hj G
  have hb : (1 : ℝ) ≤ (b n : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast one_le_b n)
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log ((K₀ : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hf : (f A' j n : ℝ) = exp ((A' * b n ^ j : ℕ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos, f, Nat.cast_pow, Nat.cast_ofNat]
  calc ((K₀ * countedCost Ker Sec A j G : ℕ) : ℝ)
      ≤ ((K₀ : ℝ) + 1) * (f A' j n : ℝ) := by
        push_cast
        have h0 : (0 : ℝ) ≤ countedCost Ker Sec A j G := Nat.cast_nonneg _
        nlinarith
    _ = exp (Real.log ((K₀ : ℝ) + 1) + (A' * b n ^ j : ℕ) * Real.log 2) := by
        rw [Real.exp_add, Real.exp_log (by linarith), hf]
    _ ≤ exp ((Real.log ((K₀ : ℝ) + 1) + (A' : ℝ) * Real.log 2) * (b n : ℝ) ^ j) := by
        rw [Real.exp_le_exp]
        push_cast
        nlinarith [mul_nonneg hlog (sub_nonneg.2 hb)]

/-- Under the contract, `T(G) > K (K₀ + 1) (n + m)` forces a counted cost above `K (n + m)`. -/
theorem timeAbove_subset (hM : MachineContract Ker Sec fmt κ P A j K₀) {K : ℝ} (hK : 0 ≤ K)
    (n : ℕ) :
    {G : Graph n | ENNReal.ofReal (K * ((K₀ : ℝ) + 1) * (n + edgeCount G)) <
      (TimeSup fmt κ P G : ℝ≥0∞)} ⊆ CostAbove Ker Sec A j K n := by
  intro G hG
  by_contra hle
  have hle' : (countedCost Ker Sec A j G : ℝ) ≤ K * (n + edgeCount G) := not_lt.1 hle
  refine not_le.2 hG ((hM.timeSup_le G).trans ?_)
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have h2 : (0 : ℝ) ≤ K * (n + edgeCount G) :=
    mul_nonneg hK (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have h3 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hle' h3]

/-- `prop::excess`, the tail for the first class: under the contract, a negligible bound for
the counted cost above `K (n + m)` gives the tail bound of the running time beyond
`K (K₀ + 1) (n + m)`, uniformly in `p`. -/
theorem tail_gnp_of_contract (hM : MachineContract Ker Sec fmt κ P A j K₀) {K : ℝ} (hK : 0 ≤ K)
    (h : Negligible j (fun _ p => 0 ≤ p ∧ p ≤ 1) fun n p =>
      prob n p (CostAbove Ker Sec A j K n)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      Linear.Tail (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) j (K * ((K₀ : ℝ) + 1)) c N₀ := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  refine ⟨c, hc, N₀, fun n hn p => ?_⟩
  have h' := hN n hn p ⟨p.2.1, p.2.2⟩
  rw [neg_mul] at h'
  calc gnp n p {G : Graph n | ENNReal.ofReal (K * ((K₀ : ℝ) + 1) * (n + edgeCount G)) <
        (TimeSup fmt κ P G : ℝ≥0∞)}
      ≤ gnp n p (CostAbove Ker Sec A j K n) := measure_mono (timeAbove_subset hM hK n)
    _ = ENNReal.ofReal (prob n (p : ℝ) (CostAbove Ker Sec A j K n)) := gnp_apply _
    _ ≤ ENNReal.ofReal (exp (-(c * (b n : ℝ) ^ (j + 2)))) := ENNReal.ofReal_le_ofReal h'

/-- `prop::excess`, the tail for the second class: under the contract, a negligible bound for
the counted cost above `K (n + m)` gives the tail bound of the running time beyond
`K (K₀ + 1) (n + m)`, uniformly over the independent edge probabilities in
`[D / n, 1 - D / n]`. -/
theorem tail_indep_of_contract (hM : MachineContract Ker Sec fmt κ P A j K₀) {K D : ℝ}
    (hK : 0 ≤ K)
    (h : Negligible j (IndepRange D) fun n pe => hetProb (pe n) (CostAbove Ker Sec A j K n)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, TailOn (indepLaws D)
      (fun _ G => (TimeSup fmt κ P G : ℝ≥0∞)) j (K * ((K₀ : ℝ) + 1)) c N₀ := by
  obtain ⟨c, hc, N₀, hN⟩ := indep_le_of_negligible h
  refine ⟨c, hc, N₀, fun n hn pe hpe => ?_⟩
  have h' := hN n hn pe hpe
  rw [neg_mul] at h'
  exact (measure_mono (timeAbove_subset hM hK n)).trans h'

end GraphLinear.LinearV2
