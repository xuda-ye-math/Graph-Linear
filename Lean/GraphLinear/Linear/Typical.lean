import GraphLinear.Budget
import GraphLinear.Linear.Cost
import GraphLinear.Random.Complement
import GraphLinear.Random.Edges
import GraphLinear.Random.NegligibleOr

/-!
# The counted cost is linear outside a negligible event

The probability half of `linear thm::uniform` (proof steps 1 and 2): uniformly over all edge
probabilities `p ∈ [0, 1]`, the counted cost of the combined algorithm exceeds `7 (n + m)` only
with negligible probability (`countedCost_typical`).

The good event `WorkGood` of a working graph is that the kernel procedure accepts or the good
event of `components thm::dense` holds; it does not depend on `p`. For a fixed orientation and
`q ∈ [0, 3/4]` it fails with negligible probability, by `seeds thm::sparse` on the sparse range
and `components thm::dense` on the dense range (`workGood_typical`). The orientation is treated
without conditioning: for `p ≤ 1/4` the complement is taken with probability at most
`exp (-n² / 44)`, for `p ≥ 3/4` the graph is kept with at most this probability, and for
`1/4 ≤ p ≤ 3/4` a union bound over the graph and its complement covers the actual choice
(`work_typical`). On the good event the counted cost is at most `7 (n + m)` once
`f A j U* ≤ n`, which holds for large `n` (`exists_f_cap_le`, `countedCost_le_of_workGood`).
-/

namespace GraphLinear.Linear

open Scales GraphLinear.Random Input
open Real (exp)

variable {n : ℕ} (Ker : KernelSide) (Sec : DenseSide)

/-- The sparse range and the dense range cover `[0, 3/4]`, for every `n` (`thm::uniform`,
step 1). -/
theorem sparse_or_dense {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 3 / 4) :
    SparseRange D n q ∨ Propagation.DenseRange n q := by
  rcases le_total ((n : ℝ) * q) (D * ℓ n) with h | h
  · exact Or.inl ⟨h0, by linarith, h⟩
  · exact Or.inr ⟨h, h1⟩

variable {j : ℕ}

/-- The good event of the working graph `X`: the kernel procedure accepts, or the good event of
`components thm::dense` holds. It does not depend on `p`. -/
def WorkGood (A j : ℕ) (X : Graph n) : Prop := Ker.accepts X ∨ Sec.good A j X

/-- `linear thm::uniform`, step 1 (a fixed orientation): uniformly over the edge probabilities
`q ∈ [0, 3/4]`, the good event fails only with negligible probability. On the sparse range a
graph outside the good event is declined (`seeds thm::sparse`); on the dense range it is
outside the good event of `components thm::dense`. -/
theorem workGood_typical (hS : SeedsFacts j) (hD : DenseFacts Sec j) (A : ℕ) :
    Negligible j (fun _ q => 0 ≤ q ∧ q ≤ 3 / 4) fun n q =>
      prob n q {X : Graph n | ¬ WorkGood Ker Sec A j X} := by
  have h1 : Negligible j (SparseRange D) fun n q =>
      prob n q {X : Graph n | ¬ WorkGood Ker Sec A j X} :=
    hS.sparse.mono 0 fun n _ q hq => prob_mono hq.1 hq.2.1 fun X hX =>
      Ker.declines X fun ha => hX (Or.inl ha)
  have h2 : Negligible j Propagation.DenseRange fun n q =>
      prob n q {X : Graph n | ¬ WorkGood Ker Sec A j X} :=
    (hD.dense A).mono 0 fun n _ q hq =>
      prob_mono hq.nonneg hq.le_one fun X hX hg => hX (Or.inr hg)
  exact (h1.or h2).mono_range fun n q hq => sparse_or_dense hq.1 hq.2

/-- The same for the complement: for `p ∈ [1/4, 1]` the complement has the law `G(n, 1 - p)`
with `1 - p ∈ [0, 3/4]`. -/
theorem workGood_compl_typical (hS : SeedsFacts j) (hD : DenseFacts Sec j) (A : ℕ) :
    Negligible j (fun _ p => 1 / 4 ≤ p ∧ p ≤ 1) fun n p =>
      prob n p {G : Graph n | ¬ WorkGood Ker Sec A j Gᶜ} := by
  obtain ⟨c, hc, N₀, hN⟩ := workGood_typical Ker Sec hS hD A
  refine ⟨c, hc, N₀, fun n hn p hp => ?_⟩
  have h : prob n (1 - p) {X : Graph n | ¬ WorkGood Ker Sec A j X} ≤
      exp (-c * (b n : ℝ) ^ (j + 2)) :=
    hN n hn (1 - p) ⟨by linarith [hp.2], by linarith [hp.1]⟩
  rw [prob_one_sub] at h
  exact h

/-- `exp (-n² / 44)` is negligible. -/
theorem negligible_exp_neg_sq {P : Type*} (j : ℕ) (R : ℕ → P → Prop) :
    Negligible j R fun n _ => exp (-(n : ℝ) ^ 2 / 44) := by
  refine (negligible_exp_neg_mul j R (c := 1 / 44) (by norm_num)).mono 1 fun n hn _ _ => ?_
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine Real.exp_le_exp.mpr ?_
  nlinarith

/-- `linear thm::uniform`, step 2: for `p ≤ 1/4` the algorithm takes the complement only with
probability at most `exp (-n² / 44)`: `E[2^m] ≤ exp (N / 4)` and Markov's inequality at
`N / 2`. -/
theorem flips_low (j : ℕ) :
    Negligible j (fun _ p => 0 ≤ p ∧ p ≤ 1 / 4) fun n p => prob n p {G : Graph n | Flips G} := by
  refine (negligible_exp_neg_sq j _).mono 2 fun n hn p hp => ?_
  refine (prob_mono hp.1 (by linarith [hp.2]) fun G hG => ?_).trans
    (prob_half_le_ncard_sq hn hp.1 hp.2)
  exact (show n.choose 2 < 2 * G.edgeSet.ncard from hG).le

/-- `linear thm::uniform`, step 2: for `p ≥ 3/4` the algorithm keeps the graph only with
probability at most `exp (-n² / 44)`, equality of the two counts included. -/
theorem not_flips_high (j : ℕ) :
    Negligible j (fun _ p => 3 / 4 ≤ p ∧ p ≤ 1) fun n p =>
      prob n p {G : Graph n | ¬ Flips G} := by
  refine (negligible_exp_neg_sq j _).mono 2 fun n hn p hp => ?_
  refine (prob_mono (by linarith [hp.1]) hp.2 fun G hG => ?_).trans
    (prob_ncard_le_half_sq hn hp.1 hp.2)
  exact not_lt.1 (show ¬ n.choose 2 < 2 * G.edgeSet.ncard from hG)

/-- `linear thm::uniform`, step 2, for `p ≤ 1/4`: the working graph is outside the good event
only if the graph is, or if the complement is taken. -/
theorem work_low (hS : SeedsFacts j) (hD : DenseFacts Sec j) (A : ℕ) :
    Negligible j (fun _ p => 0 ≤ p ∧ p ≤ 1 / 4) fun n p =>
      prob n p {G : Graph n | ¬ WorkGood Ker Sec A j (work G)} := by
  refine (((workGood_typical Ker Sec hS hD A).mono_range fun n p hp =>
    ⟨hp.1, by linarith [hp.2]⟩).add (flips_low j)).mono 0 fun n _ p hp => ?_
  have hp1 : p ≤ 1 := by linarith [hp.2]
  refine (prob_mono hp.1 hp1 fun G hG => ?_).trans (prob_union_le hp.1 hp1 _ _)
  by_cases hf : Flips G
  · exact Or.inr hf
  · rw [Set.mem_ofPred_eq, work_of_not_flips hf] at hG
    exact Or.inl hG

/-- `linear thm::uniform`, step 2, for `p ≥ 3/4`: the working graph is outside the good event
only if the complement is, or if the graph is kept. -/
theorem work_high (hS : SeedsFacts j) (hD : DenseFacts Sec j) (A : ℕ) :
    Negligible j (fun _ p => 3 / 4 ≤ p ∧ p ≤ 1) fun n p =>
      prob n p {G : Graph n | ¬ WorkGood Ker Sec A j (work G)} := by
  refine (((workGood_compl_typical Ker Sec hS hD A).mono_range fun n p hp =>
    ⟨by linarith [hp.1], hp.2⟩).add (not_flips_high j)).mono 0 fun n _ p hp => ?_
  have hp0 : 0 ≤ p := by linarith [hp.1]
  refine (prob_mono hp0 hp.2 fun G hG => ?_).trans (prob_union_le hp0 hp.2 _ _)
  by_cases hf : Flips G
  · rw [Set.mem_ofPred_eq, work_of_flips hf] at hG
    exact Or.inl hG
  · exact Or.inr hf

/-- `linear thm::uniform`, step 2, for `1/4 ≤ p ≤ 3/4`: a union bound over the graph and its
complement, both homogeneous with parameters in `[1/4, 3/4]`, covers the actual choice. -/
theorem work_mid (hS : SeedsFacts j) (hD : DenseFacts Sec j) (A : ℕ) :
    Negligible j (fun _ p => 1 / 4 ≤ p ∧ p ≤ 3 / 4) fun n p =>
      prob n p {G : Graph n | ¬ WorkGood Ker Sec A j (work G)} := by
  refine (((workGood_typical Ker Sec hS hD A).mono_range fun n p hp =>
    ⟨by linarith [hp.1], hp.2⟩).add ((workGood_compl_typical Ker Sec hS hD A).mono_range
      fun n p hp => ⟨hp.1, by linarith [hp.2]⟩)).mono 0 fun n _ p hp => ?_
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have hp1 : p ≤ 1 := by linarith [hp.2]
  refine (prob_mono hp0 hp1 fun G hG => ?_).trans (prob_union_le hp0 hp1 _ _)
  by_cases hf : Flips G
  · rw [Set.mem_ofPred_eq, work_of_flips hf] at hG
    exact Or.inr hG
  · rw [Set.mem_ofPred_eq, work_of_not_flips hf] at hG
    exact Or.inl hG

/-- `linear thm::uniform`, steps 1 and 2: uniformly over all `p ∈ [0, 1]`, the working graph is
outside the good event only with negligible probability. -/
theorem work_typical (hS : SeedsFacts j) (hD : DenseFacts Sec j) (A : ℕ) :
    Negligible j (fun _ p => 0 ≤ p ∧ p ≤ 1) fun n p =>
      prob n p {G : Graph n | ¬ WorkGood Ker Sec A j (work G)} := by
  refine ((work_low Ker Sec hS hD A).or
    ((work_mid Ker Sec hS hD A).or (work_high Ker Sec hS hD A))).mono_range fun n p hp => ?_
  rcases le_total p (1 / 4) with h | h
  · exact Or.inl ⟨hp.1, h⟩
  · rcases le_total p (3 / 4) with h' | h'
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h', hp.2⟩)

/-- The budget of the kernel branch (`model lem::budget`): `f A j U* ≤ n` for large `n`, where
`U* = 2 ^ ℓ ^ 10`. -/
theorem exists_f_cap_le (A j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, f A j (Kernel.ambiguityCap (ℓ n)) ≤ n := by
  obtain ⟨N, hN⟩ := (subpoly_f A j 1 10).mul_le_self (C := 1) zero_le_one
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [one_mul, one_mul] at h
  unfold Kernel.ambiguityCap
  exact_mod_cast h

/-- On the good event of the working graph the counted cost is at most `7 (n + m)`, once
`n ≥ 1` and `f A j U* ≤ n`: the local call of the kernel branch costs at most `f A j U* ≤ n`,
the second procedure at most `5 (n + m)`, and the working graph has at most `m` edges. -/
theorem countedCost_le_of_workGood {A : ℕ} (hn : 1 ≤ n)
    (hcap : f A j (Kernel.ambiguityCap (ℓ n)) ≤ n) {G : Graph n}
    (h : WorkGood Ker Sec A j (work G)) :
    countedCost Ker Sec A j G ≤ 7 * (n + edgeCount G) := by
  have hm := edgeCount_work_le G
  have hb : branchCost Ker Sec A j (work G) ≤ 5 * (n + edgeCount G) := by
    by_cases ha : Ker.accepts (work G)
    · rw [branchCost_of_accepts Ker Sec A j ha]
      have := (f_mono A j (Ker.ambig_le_cap _ ha)).trans hcap
      omega
    · rw [branchCost_of_not_accepts Ker Sec A j ha]
      have := Sec.count_le_of_good A j _ (h.resolve_left ha)
      omega
  unfold countedCost
  omega

/-- **The probability half** (`linear thm::uniform`, steps 1 and 2): uniformly over all
`p ∈ [0, 1]`, the counted cost exceeds `7 (n + m)` only with negligible probability. -/
theorem countedCost_typical (hS : SeedsFacts j) (hD : DenseFacts Sec j) (A : ℕ) :
    Negligible j (fun _ p => 0 ≤ p ∧ p ≤ 1) fun n p =>
      prob n p {G : Graph n | 7 * (n + edgeCount G) < countedCost Ker Sec A j G} := by
  obtain ⟨N, hN⟩ := exists_f_cap_le A j
  refine (work_typical Ker Sec hS hD A).mono (max N 1) fun n hn p hp => ?_
  refine prob_mono hp.1 hp.2 fun G hG hgood => ?_
  exact absurd (countedCost_le_of_workGood Ker Sec (le_of_max_le_right hn)
    (hN n (le_of_max_le_left hn)) hgood) (not_le.2 hG)
end GraphLinear.Linear
