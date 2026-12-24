import GraphLinear.HEGraph.DisjointCycles
import GraphLinear.Pairing.Arith
import GraphLinear.Pairing.Estimate
import GraphLinear.Pairing.MaxDegree

/-!
# Few centres near cycles

`pairing prop::balls`: throughout the sparse range `0 ≤ n p ≤ D ℓ` (in particular in its middle
part), outside a negligible event at most `exp (C₁ ℓ⁹)` branch vertices have a ball of radius
`4R` in the kernel that is not a tree ball.

Outside the event `Δ(G) > L` of `pairing lem::small` (2), decompose by the core degrees `d` and
apply `pairing lem::uniform` to each: if the core has at most `L⁴` branch vertices the claim is
immediate; otherwise `M > 3 L⁴` and the uniform estimate bounds the probability that the kernel
has `t = ⌈exp (C₀ ℓ⁹)⌉` disjoint cycles of length at most `q = 8R + 1`. Without them, the covering
bound gives at most `(t - 1) q (1 + L)^(4R)` bad centres (`ballsArith` gives the explicit
estimates). The counting steps of `pairing lem::simple` and `pairing lem::cycles` are collected in
`PairingSteps`.
-/

namespace GraphLinear.Pairing

open Finset Real Scales GraphLinear.Random Decomp HEGraph Kernel

variable {n : ℕ}

open scoped Classical in
/-- The branch vertices are the vertices of core degree at least three. -/
theorem card_branchSet (G : Graph n) :
    #(branchSet G) = #(univ.filter fun v => 3 ≤ coreDeg G v) := by
  congr 1
  ext v
  simp only [branchSet, mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨mem_core_of_coreDeg_ne_zero G (by omega), h⟩⟩

open scoped Classical in
/-- At most all kernel vertices, that is the branch vertices, are bad centres. -/
theorem badCount_kernel_le (G : Graph n) (a : ℕ) : (kernel G).badCount a ≤ #(branchSet G) := by
  unfold badCount
  refine (card_filter_le _ _).trans ?_
  rw [card_univ, Fintype.card_subtype]
  exact card_le_card fun v hv => (kept_iff_mem_branchSet G v).mp (mem_filter.mp hv).2

/-- The open steps of `pairing lem::simple` and `pairing lem::cycles`, taken as hypotheses by
`balls`. -/
structure PairingSteps : Prop where
  /-- The counting steps of `pairing lem::simple`. -/
  simple : SimpleSteps
  /-- The steps of `pairing lem::cycles`. -/
  cycles : CycleSteps

open scoped Classical in
/-- The averaging step of `pairing prop::balls`: if the uniform realizations of every degree
sequence bounded by `L` with more than `L⁴` entries at least three have property `F` with
probability at most `ε`, and a graph whose core degrees are at most `L` has at most `B` bad
centres unless its core graph has property `F` (or it has at most `L⁴` branch vertices), then
`P(more than B bad centres) ≤ P(Δ(G) > L) + ε`. Decompose by the core degrees `d` (the events
`coreDeg = d` are disjoint) and apply `lem::uniform` to each. -/
theorem balls_average {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) {B ε : ℝ} (hε : 0 ≤ ε)
    (F : Graph n → Prop) (bad : Graph n → ℝ)
    (hF : ∀ d : Fin n → ℕ, (∀ v, d v ≤ L) → L ^ 4 < #(univ.filter fun v => 3 ≤ d v) →
      (#((realizations d).filter F) : ℝ) ≤ ε * #(realizations d))
    (hbad : ∀ G : Graph n, (∀ v, coreDeg G v ≤ L) → ¬ F (coreGraph G) → bad G ≤ B)
    (hsmall : ∀ G : Graph n, #(branchSet G) ≤ L ^ 4 → bad G ≤ B) :
    prob n p {G | B < bad G} ≤ prob n p {G | ∃ v, L < (G.neighborSet v).ncard} + ε := by
  set T : Finset (Fin n → ℕ) := (Fintype.piFinset fun _ => range (L + 1)).filter
    fun d => L ^ 4 < #(univ.filter fun v => 3 ≤ d v) with hT
  set Ev : (Fin n → ℕ) → Set (Graph n) :=
    fun d => {G | (∀ v, coreDeg G v = d v) ∧ coreGraph G ∈ {H | F H}} with hEv
  have hsub : {G | B < bad G} ⊆
      {G | ∃ v, L < (G.neighborSet v).ncard} ∪ ⋃ d ∈ T, Ev d := by
    intro G hG
    by_cases hdeg : ∃ v, L < (G.neighborSet v).ncard
    · exact Or.inl hdeg
    · right
      push Not at hdeg
      have hcd : ∀ v, coreDeg G v ≤ L := fun v =>
        (coreDeg_le_degree G v).trans (by rw [degree_eq_ncard]; exact hdeg v)
      have hF : F (coreGraph G) := by
        by_contra h
        exact absurd (hbad G hcd h) (not_le.mpr hG)
      have hbr : L ^ 4 < #(branchSet G) := by
        by_contra h
        exact absurd (hsmall G (not_lt.mp h)) (not_le.mpr hG)
      simp only [Set.mem_iUnion]
      refine ⟨coreDeg G, ?_, ⟨fun v => rfl, hF⟩⟩
      simp only [hT, mem_filter, Fintype.mem_piFinset, mem_range]
      exact ⟨fun v => Nat.lt_succ_of_le (hcd v), by rwa [← card_branchSet]⟩
  -- each degree sequence contributes at most `ε` times its probability
  have hEv_le : ∀ d ∈ T, prob n p (Ev d) ≤ ε * prob n p {G | ∀ v, coreDeg G v = d v} := by
    intro d hd
    have hd' := mem_filter.mp hd
    have hdL : ∀ v, d v ≤ L := fun v => by
      have := Fintype.mem_piFinset.mp hd'.1 v
      rw [mem_range] at this
      omega
    have hu := uniform_set p d {H | F H}
    have hc : #((realizations d).filter (· ∈ {H | F H})) = #((realizations d).filter F) := by
      congr 1
    rw [hc] at hu
    have hFd := hF d hdL hd'.2
    rcases Nat.eq_zero_or_pos #(realizations d) with h0 | hpos
    · have hempty : {G : Graph n | ∀ v, coreDeg G v = d v} = ∅ :=
        Set.eq_empty_of_forall_notMem fun G hG => by
          have := coreGraph_mem_realizations hG
          rw [Finset.card_eq_zero.mp h0] at this
          exact Finset.notMem_empty _ this
      have hsub' : Ev d ⊆ {G : Graph n | ∀ v, coreDeg G v = d v} := fun G hG => hG.1
      have := prob_mono hp0 hp1 hsub'
      rw [hempty, prob_empty] at this ⊢
      simpa using this
    · have hpos' : (0 : ℝ) < #(realizations d) := by exact_mod_cast hpos
      have hP := prob_nonneg hp0 hp1 {G : Graph n | ∀ v, coreDeg G v = d v}
      refine le_of_mul_le_mul_right ?_ hpos'
      calc prob n p (Ev d) * #(realizations d)
          = prob n p {G | ∀ v, coreDeg G v = d v} * #((realizations d).filter F) := hu
        _ ≤ prob n p {G | ∀ v, coreDeg G v = d v} * (ε * #(realizations d)) := by gcongr
        _ = ε * prob n p {G | ∀ v, coreDeg G v = d v} * #(realizations d) := by ring
  -- the events `coreDeg = d` are disjoint
  have hsum : ∑ d ∈ T, prob n p {G : Graph n | ∀ v, coreDeg G v = d v} ≤ 1 := by
    simp only [prob_setOf_eq_expect]
    rw [← expect_sum]
    refine expect_le_of_le hp0 hp1 fun G => ?_
    rw [Finset.sum_boole]
    have : #(T.filter fun d => ∀ v, coreDeg G v = d v) ≤ 1 := by
      refine Finset.card_le_one.mpr fun d₁ h₁ d₂ h₂ => ?_
      have e₁ := (mem_filter.mp h₁).2
      have e₂ := (mem_filter.mp h₂).2
      exact funext fun v => (e₁ v).symm.trans (e₂ v)
    exact_mod_cast this
  calc prob n p {G | B < bad G}
      ≤ prob n p ({G | ∃ v, L < (G.neighborSet v).ncard} ∪ ⋃ d ∈ T, Ev d) :=
        prob_mono hp0 hp1 hsub
    _ ≤ prob n p {G | ∃ v, L < (G.neighborSet v).ncard} + prob n p (⋃ d ∈ T, Ev d) :=
        prob_union_le hp0 hp1 _ _
    _ ≤ prob n p {G | ∃ v, L < (G.neighborSet v).ncard} +
          ∑ d ∈ T, ε * prob n p {G | ∀ v, coreDeg G v = d v} := by
        gcongr
        exact (prob_biUnion_le hp0 hp1 _ _).trans (Finset.sum_le_sum hEv_le)
    _ ≤ prob n p {G | ∃ v, L < (G.neighborSet v).ncard} + ε := by
        rw [← Finset.mul_sum]
        gcongr
        exact (mul_le_mul_of_nonneg_left hsum hε).trans (by simp)

open scoped Classical in
/-- **`pairing prop::balls`.** Throughout the sparse range (in particular in its middle part),
outside a negligible event at most `exp (C₁ ℓ⁹)` branch vertices have a radius-`4R` ball in the
kernel that is not a tree ball. -/
theorem balls (hP : PairingSteps) (j : ℕ) (D : ℝ) : ∃ C₁ : ℝ, 0 < C₁ ∧
    Negligible j (SparseRange D) fun n p =>
      prob n p {G | exp (C₁ * (ℓ n : ℝ) ^ 9) < (kernel G).badCount (4 * messageRadius (ℓ n))} := by
  obtain ⟨C₀, C₁, hC₁, N₁, hN₁⟩ := ballsArith j
  refine ⟨C₁, hC₁, ?_⟩
  have hconst : Negligible j (SparseRange D) fun n (_ : ℝ) => exp (-1 * (b n : ℝ) ^ (j + 2)) :=
    ⟨1, one_pos, 0, fun _ _ _ _ => le_rfl⟩
  refine ((small_maxDegree j D).add hconst).mono N₁ fun n hn p hp => ?_
  show prob n p _ ≤ prob n p _ + _
  obtain ⟨hL3, hεle, hB, hB'⟩ := hN₁ n hn
  have hqa : cycleLen (ℓ n) = 2 * (4 * messageRadius (ℓ n)) + 1 := by unfold cycleLen; ring
  set q := cycleLen (ℓ n) with hq
  set t := cycleCount C₀ (ℓ n) with ht
  set a := 4 * messageRadius (ℓ n) with ha
  have hF : ∀ d : Fin n → ℕ, (∀ v, d v ≤ L j n) →
      L j n ^ 4 < #(univ.filter fun v => 3 ≤ d v) →
      (#((realizations d).filter fun H => (kernelOf H).HasDisjointShortCycles q t) : ℝ) ≤
        ((q : ℝ) * (3 * L j n : ℝ) ^ q) ^ t / t.factorial * simpleCost (L j n) (n * L j n) *
          #(realizations d) := by
    intro d hd hbr
    have hM : 3 * L j n ^ 4 < ∑ v, d v :=
      ((Nat.mul_lt_mul_left (by norm_num)).mpr hbr).trans_le (three_mul_card_le_sum d)
    have hMle : ∑ v, d v ≤ n * L j n := by simpa using sum_le_card_mul hd
    refine (card_hasDisjointShortCycles_le hP.simple hP.cycles hL3 hd hM q t).trans ?_
    gcongr
    exact_mod_cast simpleCost_mono hMle
  have hbad : ∀ G : Graph n, (∀ v, coreDeg G v ≤ L j n) →
      ¬ (fun H : Graph n => (kernelOf H).HasDisjointShortCycles q t) (coreGraph G) →
      ((kernel G).badCount a : ℝ) ≤ exp (C₁ * (ℓ n : ℝ) ^ 9) := by
    intro G hdeg hF
    have hmax : (kernel G).maxDegree ≤ L j n :=
      maxDegree_le _ fun x => by rw [kernel_degree]; exact hdeg x.1
    have hF' : ¬ (kernel G).HasDisjointShortCycles (2 * a + 1) t := by
      rw [← hqa]
      intro hK
      rw [kernel_eq_kernelOf G] at hK
      have key : ∀ i : DecidableRel (coreGraph G).Adj,
          (@kernelOf _ _ _ (coreGraph G) i).HasDisjointShortCycles q t := fun i => by
        obtain ⟨φ⟩ := @nonempty_iso_kernelOf _ _ _ (coreGraph G) (coreGraph G)
          (instDecidableRelAdjCoreGraph G) i rfl
        exact (φ.hasDisjointShortCycles_iff q t).mpr hK
      exact hF (key _)
    have h1 := badCount_le (kernel G) hmax hF'
    rw [← hqa] at h1
    calc ((kernel G).badCount a : ℝ) ≤ (((t - 1) * q * (1 + L j n) ^ a : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ _ := hB
  have hsmall : ∀ G : Graph n, #(branchSet G) ≤ L j n ^ 4 →
      ((kernel G).badCount a : ℝ) ≤ exp (C₁ * (ℓ n : ℝ) ^ 9) := by
    intro G hbr
    calc ((kernel G).badCount a : ℝ) ≤ (#(branchSet G) : ℝ) := by
          exact_mod_cast badCount_kernel_le G a
      _ ≤ ((L j n ^ 4 : ℕ) : ℝ) := by exact_mod_cast hbr
      _ ≤ _ := hB'
  have key := balls_average (n := n) hp.1 hp.2.1 (L j n) (B := exp (C₁ * (ℓ n : ℝ) ^ 9))
    (ε := ((q : ℝ) * (3 * L j n : ℝ) ^ q) ^ t / t.factorial * simpleCost (L j n) (n * L j n))
    (by positivity) (fun H : Graph n => (kernelOf H).HasDisjointShortCycles q t)
    (fun G : Graph n => ((kernel G).badCount a : ℝ)) hF hbad hsmall
  linarith

open scoped Classical in
/-- **`pairing prop::balls`** on the middle part of the sparse range. -/
theorem balls_middle (hP : PairingSteps) (j : ℕ) (D : ℝ) : ∃ C₁ : ℝ, 0 < C₁ ∧
    Negligible j (Middle D) fun n p =>
      prob n p {G | exp (C₁ * (ℓ n : ℝ) ^ 9) < (kernel G).badCount (4 * messageRadius (ℓ n))} := by
  obtain ⟨C₁, hC₁, h⟩ := balls hP j D
  exact ⟨C₁, hC₁, h.mono_range fun _ _ hp => hp.2⟩

end GraphLinear.Pairing
