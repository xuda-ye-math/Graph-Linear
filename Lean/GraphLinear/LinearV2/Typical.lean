import GraphLinear.Linear.Typical
import GraphLinear.LinearV2.Cost

/-!
# The counted cost is linear outside a negligible event, for both classes of laws

The probability half of `linear prop::excess` (steps 1 and 2) for the new algorithm.

* Step 1, independent edges with probabilities in `[D / n, 1 - D / n]` (`countedCost_het`): for
  `n ≥ 1` and `f A j U* ≤ n` the counted cost is at most `(K + 3) (n + m)` unless the counted
  cost of the second procedure, started on the graph or on its complement, exceeds `K` times
  `n` plus the edge count of that graph (`countedCost_le_of_good`, `costAbove_subset_union`).
  The complement has independent edges with probabilities `1 - p_e` in the same range, so
  `components thm::independent` (`IndepFacts`) applies to both; there is no conditioning on a
  kernel decline, and the shortcut is not used.
* Step 2, the homogeneous law `G(n, p)`, `p ∈ [0, 1]` (`countedCost_typical`): split at
  `n p ≤ D` and `n (1 - p) ≤ D` (`three_ranges`). At the sparse end the kernel procedure accepts
  the graph outside a negligible event (`seeds thm::sparse` at the constant `D / 2`) and the
  complement is taken with probability at most `exp (-n² / 44)` once `4 D ≤ n`
  (`costAbove_low`); the dense end is symmetric (`costAbove_high`); the middle range is a member
  of the second class (`Random.gnp_mid_of_indep`).
-/

namespace GraphLinear.LinearV2

open Scales GraphLinear.Random Input
open Linear (KernelSide Flips work)

variable {n : ℕ} (Ker : KernelSide) (Sec : SecondSide) {j : ℕ}

/-- The event that the counted cost of the new algorithm exceeds `K (n + m)`. -/
def CostAbove (A j : ℕ) (K : ℝ) (n : ℕ) : Set (Graph n) :=
  {G | K * (n + edgeCount G) < countedCost Ker Sec A j G}

/-- The event that the counted cost of the second procedure, started on the graph itself,
exceeds `K (n + m)` (the event of `components thm::independent`). -/
def SecondAbove (A j : ℕ) (K : ℝ) (n : ℕ) : Set (Graph n) :=
  {X | K * (n + edgeCount X) < Sec.count A j X}

/-- `linear prop::excess`, step 1, the deterministic part: for `n ≥ 1` and `f A j U* ≤ n`, if
the shortcut succeeds, or the kernel procedure accepts the working graph, or the counted cost
of the second procedure on the working graph is at most `K (n + e)` in the edge count `e` of the
working graph, then the counted cost is at most `(K + 3) (n + m)`. The working graph has at most
`m` edges; the local call of the kernel branch costs at most `f A j U* ≤ n`. (The factor `K + 2`
would be false at `K = 0`, `m = 0`.) -/
theorem countedCost_le_of_good {A : ℕ} (hn : 1 ≤ n)
    (hcap : f A j (Kernel.ambiguityCap (ℓ n)) ≤ n) {G : Graph n} {K : ℝ} (hK : 0 ≤ K)
    (h : Shortcut G ∨ Ker.accepts (work G) ∨
      (Sec.count A j (work G) : ℝ) ≤ K * (n + edgeCount (work G))) :
    (countedCost Ker Sec A j G : ℝ) ≤ (K + 3) * (n + edgeCount G) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ edgeCount G := Nat.cast_nonneg _
  have hKm : 0 ≤ K * (n + edgeCount G) := mul_nonneg hK (by positivity)
  by_cases hs : Shortcut G
  · rw [countedCost_of_shortcut Ker Sec A j hs]
    push_cast
    nlinarith
  · rw [countedCost_of_not_shortcut Ker Sec A j hs]
    have hb : (branchCost Ker Sec A j (work G) : ℝ) ≤ n + K * (n + edgeCount G) := by
      by_cases ha : Ker.accepts (work G)
      · rw [branchCost_of_accepts Ker Sec A j ha]
        have h1 : (f A j (Ker.ambig (work G)) : ℝ) ≤ n := by
          exact_mod_cast (f_mono A j (Ker.ambig_le_cap _ ha)).trans hcap
        linarith
      · rw [branchCost_of_not_accepts Ker Sec A j ha]
        have h3 := (h.resolve_left hs).resolve_left ha
        have hw : (edgeCount (work G) : ℝ) ≤ edgeCount G := by
          exact_mod_cast Linear.edgeCount_work_le G
        have h4 : K * (n + edgeCount (work G)) ≤ K * (n + edgeCount G) :=
          mul_le_mul_of_nonneg_left (by linarith) hK
        linarith
    push_cast
    nlinarith

/-- `linear prop::excess`, step 1 ("a union bound covers the actual choice even though it
depends on `m`"): a large counted cost forces a large counted cost of the second procedure on
the graph or on its complement. -/
theorem costAbove_subset_union {A : ℕ} (hn : 1 ≤ n)
    (hcap : f A j (Kernel.ambiguityCap (ℓ n)) ≤ n) {K : ℝ} (hK : 0 ≤ K) :
    CostAbove Ker Sec A j (K + 3) n ⊆
      SecondAbove Sec A j K n ∪ {G | Gᶜ ∈ SecondAbove Sec A j K n} := by
  intro G hG
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  refine not_le.2 hG (countedCost_le_of_good Ker Sec hn hcap hK (Or.inr (Or.inr ?_)))
  by_cases hf : Flips G
  · rw [Linear.work_of_flips hf]
    exact not_lt.1 hno.2
  · rw [Linear.work_of_not_flips hf]
    exact not_lt.1 hno.1

/-- `linear prop::excess`, step 2, the sparse end: a large counted cost forces that the
complement is taken or that the kernel procedure declines the graph. -/
theorem costAbove_subset_low {A : ℕ} (hn : 1 ≤ n)
    (hcap : f A j (Kernel.ambiguityCap (ℓ n)) ≤ n) {K : ℝ} (hK : 0 ≤ K) :
    CostAbove Ker Sec A j (K + 3) n ⊆ {G | Flips G} ∪ Seeds.Declines n := by
  intro G hG
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  refine not_le.2 hG (countedCost_le_of_good Ker Sec hn hcap hK (Or.inr (Or.inl ?_)))
  rw [Linear.work_of_not_flips hno.1]
  by_contra ha
  exact hno.2 (Ker.declines G ha)

/-- `linear prop::excess`, step 2, the dense end: a large counted cost forces that the graph is
kept or that the kernel procedure declines the complement. -/
theorem costAbove_subset_high {A : ℕ} (hn : 1 ≤ n)
    (hcap : f A j (Kernel.ambiguityCap (ℓ n)) ≤ n) {K : ℝ} (hK : 0 ≤ K) :
    CostAbove Ker Sec A j (K + 3) n ⊆ {G | ¬ Flips G} ∪ {G | Gᶜ ∈ Seeds.Declines n} := by
  intro G hG
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  have hf : Flips G := not_not.1 hno.1
  refine not_le.2 hG (countedCost_le_of_good Ker Sec hn hcap hK (Or.inr (Or.inl ?_)))
  rw [Linear.work_of_flips hf]
  by_contra ha
  exact hno.2 (Ker.declines Gᶜ ha)

/-- A range that is eventually inside another range inherits negligibility. -/
private theorem negligible_of_eventually_range {P : Type*} {R R' : ℕ → P → Prop}
    {q : ℕ → P → ℝ} (h : Negligible j R q) (N₁ : ℕ) (hR : ∀ n ≥ N₁, ∀ p, R' n p → R n p) :
    Negligible j R' q := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  exact ⟨c, hc, max N₀ N₁, fun n hn p hp =>
    hN n (le_of_max_le_left hn) p (hR n (le_of_max_le_right hn) p hp)⟩

/-- **The probability half, second class** (`linear prop::excess`, step 1): there are `D > 0`
and `K ≥ 0` such that, uniformly over all laws with independent edges of probabilities in
`[D / n, 1 - D / n]`, the counted cost exceeds `(K + 3) (n + m)` only with negligible
probability. The second procedure is analysed unconditionally in both orientations: the bad
event lies in the union of the event of `components thm::independent` for the graph and for its
complement, whose law is in the same class. -/
theorem countedCost_het (hI : IndepFacts Sec j) (A : ℕ) : ∃ D K : ℝ, 0 < D ∧ 0 ≤ K ∧
    Negligible j (IndepRange D) fun n pe =>
      hetProb (pe n) (CostAbove Ker Sec A j (K + 3) n) := by
  obtain ⟨D, K, hD, h⟩ := hI.indep A
  refine ⟨D, max K 0, hD, le_max_right _ _, ?_⟩
  have h₁ : Negligible j (IndepRange D) fun n pe =>
      hetProb (pe n) (SecondAbove Sec A j (max K 0) n) :=
    h.mono 0 fun n _ pe hpe => hetProb_mono (HetRange.isProbs hpe hD.le) fun X hX =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left K 0)
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hX
  have h₂ : Negligible j (IndepRange D) fun n pe =>
      hetProb (pe n) {G | Gᶜ ∈ SecondAbove Sec A j (max K 0) n} :=
    negligible_compl_het h₁
  obtain ⟨N, hN⟩ := Linear.exists_f_cap_le A j
  refine (h₁.add h₂).mono (max N 1) fun n hn pe hpe => ?_
  have hp : IsProbs (pe n) := HetRange.isProbs hpe hD.le
  exact (hetProb_mono hp (costAbove_subset_union Ker Sec (le_of_max_le_right hn)
    (hN n (le_of_max_le_left hn)) (le_max_right K 0))).trans (hetProb_union_le hp _ _)

/-- `linear prop::excess`, step 2, the sparse end `n p ≤ D`: the kernel procedure accepts the
graph outside a negligible event (`seeds thm::sparse` at the constant `D / 2`), and the
complement is taken with probability at most `exp (-n² / 44)` once `D / n ≤ 1 / 4`. -/
theorem costAbove_low (hS : SeedsFacts j) (A : ℕ) {D K : ℝ} (hD : 0 < D) (hK : 0 ≤ K) :
    Negligible j (fun n p => 0 ≤ p ∧ p ≤ 1 ∧ (n : ℝ) * p ≤ D) fun n p =>
      prob n p (CostAbove Ker Sec A j (K + 3) n) := by
  have h₁ : Negligible j (fun n p => 0 ≤ p ∧ p ≤ 1 ∧ (n : ℝ) * p ≤ D) fun n p =>
      prob n p (Seeds.Declines n) :=
    (hS.sparse (D / 2) (by positivity)).mono_range fun n p hp =>
      sparseRange_of_le hp.1 hp.2.1 hp.2.2
  have h₂ : Negligible j (fun n p => 0 ≤ p ∧ p ≤ 1 ∧ (n : ℝ) * p ≤ D) fun n p =>
      prob n p {G : Graph n | Flips G} := by
    refine negligible_of_eventually_range (Linear.flips_low j) (max ⌈4 * D⌉₊ 1)
      fun n hn p hp => ⟨hp.1, ?_⟩
    have h4 : 4 * D ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_left hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    by_contra hlt
    nlinarith [hp.2.2]
  obtain ⟨N, hN⟩ := Linear.exists_f_cap_le A j
  refine (h₂.add h₁).mono (max N 1) fun n hn p hp => ?_
  exact (prob_mono hp.1 hp.2.1 (costAbove_subset_low Ker Sec (le_of_max_le_right hn)
    (hN n (le_of_max_le_left hn)) hK)).trans (prob_union_le hp.1 hp.2.1 _ _)

/-- `linear prop::excess`, step 2, the dense end `n (1 - p) ≤ D`: the complement has the law
`G(n, 1 - p)`, so the kernel procedure accepts the complement outside a negligible event, and
the graph is kept with probability at most `exp (-n² / 44)` once `D / n ≤ 1 / 4`. -/
theorem costAbove_high (hS : SeedsFacts j) (A : ℕ) {D K : ℝ} (hD : 0 < D) (hK : 0 ≤ K) :
    Negligible j (fun n p => 0 ≤ p ∧ p ≤ 1 ∧ (n : ℝ) * (1 - p) ≤ D) fun n p =>
      prob n p (CostAbove Ker Sec A j (K + 3) n) := by
  have h₁ : Negligible j (fun n p => 0 ≤ p ∧ p ≤ 1 ∧ (n : ℝ) * (1 - p) ≤ D) fun n p =>
      prob n p {G : Graph n | Gᶜ ∈ Seeds.Declines n} :=
    ((Negligible.comap (hS.sparse (D / 2) (by positivity)) fun p : ℝ => 1 - p).mono_range
      fun n p hp => sparseRange_of_le (by linarith [hp.2.1]) (by linarith [hp.1]) hp.2.2).mono 0
        fun n _ p _ => (prob_one_sub p _).ge
  have h₂ : Negligible j (fun n p => 0 ≤ p ∧ p ≤ 1 ∧ (n : ℝ) * (1 - p) ≤ D) fun n p =>
      prob n p {G : Graph n | ¬ Flips G} := by
    refine negligible_of_eventually_range (Linear.not_flips_high j) (max ⌈4 * D⌉₊ 1)
      fun n hn p hp => ⟨?_, hp.2.1⟩
    have h4 : 4 * D ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_left hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    by_contra hlt
    nlinarith [hp.2.2]
  obtain ⟨N, hN⟩ := Linear.exists_f_cap_le A j
  refine (h₂.add h₁).mono (max N 1) fun n hn p hp => ?_
  exact (prob_mono hp.1 hp.2.1 (costAbove_subset_high Ker Sec (le_of_max_le_right hn)
    (hN n (le_of_max_le_left hn)) hK)).trans (prob_union_le hp.1 hp.2.1 _ _)

/-- `linear prop::excess`, step 2: for `D > 0` the three ranges `n p ≤ D`,
`D / n ≤ p ≤ 1 - D / n` and `n (1 - p) ≤ D` cover `[0, 1]`, for every `n`. -/
theorem three_ranges {D : ℝ} (hD : 0 < D) (n : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ((0 ≤ p ∧ p ≤ 1 ∧ (n : ℝ) * p ≤ D) ∨ (D / n ≤ p ∧ p ≤ 1 - D / n)) ∨
      (0 ≤ p ∧ p ≤ 1 ∧ (n : ℝ) * (1 - p) ≤ D) := by
  rcases le_or_gt ((n : ℝ) * p) D with h | h
  · exact Or.inl (Or.inl ⟨h0, h1, h⟩)
  · rcases le_or_gt ((n : ℝ) * (1 - p)) D with h' | h'
    · exact Or.inr ⟨h0, h1, h'⟩
    · have hn : (0 : ℝ) < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp at h
          linarith
        · exact_mod_cast hpos
      refine Or.inl (Or.inr ⟨?_, ?_⟩)
      · rw [div_le_iff₀ hn]
        linarith
      · have : D / n ≤ 1 - p := by
          rw [div_le_iff₀ hn]
          linarith
        linarith

/-- **The probability half, both classes** (`linear prop::excess`, steps 1 and 2): there are
`D > 0` and `K ≥ 3` such that the counted cost of the new algorithm exceeds `K (n + m)` only
with negligible probability, uniformly over all laws with independent edges of probabilities
in `[D / n, 1 - D / n]`, and uniformly over all `G(n, p)`, `p ∈ [0, 1]`. -/
theorem countedCost_typical (hS : SeedsFacts j) (hI : IndepFacts Sec j) (A : ℕ) :
    ∃ D K : ℝ, 0 < D ∧ 3 ≤ K ∧
      (Negligible j (IndepRange D) fun n pe => hetProb (pe n) (CostAbove Ker Sec A j K n)) ∧
      Negligible j (fun _ p => 0 ≤ p ∧ p ≤ 1) fun n p =>
        prob n p (CostAbove Ker Sec A j K n) := by
  obtain ⟨D, K, hD, hK, h⟩ := countedCost_het Ker Sec hI A
  refine ⟨D, K + 3, hD, by linarith, h, ?_⟩
  exact (((costAbove_low Ker Sec hS A hD hK).or (gnp_mid_of_indep h)).or
    (costAbove_high Ker Sec hS A hD hK)).mono_range fun n p hp => three_ranges hD n hp.1 hp.2

end GraphLinear.LinearV2
