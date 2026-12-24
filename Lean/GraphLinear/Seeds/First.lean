import GraphLinear.Random.BinomialTail
import GraphLinear.Seeds.Attach
import GraphLinear.Seeds.Occupancy

/-!
# Few candidates and the work of inspecting them (`seeds lem::first`)

If `Δ(G) ≤ L` and `N* (1 + L)^(3r+2) ≤ n`, the first test passes; then the radius-`3r` balls of
all candidates together with the arcs leaving their vertices have at most `n` elements in total
(the work of inspecting candidates, a counting statement). Given revealed data with many possible
leaves, the candidate indicators are compared with independent bits of probability
`ρ ≤ e^(-2ℓ⁵)`; more than `n/K` of them, `K = (1 + L)^(3r+2)`, has probability at most
`(eρK)^(n/K)` by the binomial upper tail, which is negligible. The maximum degree enters only
through `pairing lem::small` (2), a hypothesis of `first`.

The explicit asymptotics are the open step of `FirstSteps`.
-/

namespace GraphLinear.Seeds

open Finset Real Scales GraphLinear.Random Decomp Kernel HEGraph
open scoped Classical

variable {n : ℕ}

/-- `seeds lem::first`, step 1 (deterministic): if `Δ(G) ≤ L` and `N* (1 + L)^(3r+2) ≤ n`, the
first test passes (`Δ(J) ≤ Δ(G)`, `kernelMaxDegree_le`). -/
theorem firstTest_of_le {G : Graph n} {ℓ' Lc : ℕ} (hΔ : G.maxDegree ≤ Lc)
    (hN : numCandidates G ℓ' * (1 + Lc) ^ (3 * seedRadius ℓ' + 2) ≤ n) : FirstTest G ℓ' := by
  rw [firstTest_iff, Fintype.card_fin]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)) hN
  have := kernelMaxDegree_le G
  omega

/-- `seeds lem::first`, the work for inspecting candidates (counting, no running time): when the
first test passes, the radius-`3r` balls of all candidates together with the arcs whose tail lies
in them (boundary incidences included) have at most `n` elements in total (`card_ball_le`,
`card_filter_vtx_mem_le`: `|ball| + |arcs| ≤ (1 + Δ)^(3r+1) ≤ (1 + Δ)^(3r+2)`). -/
theorem inspect_work_le {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H]
    (X : HEGraph V H) (d : V → ℕ) (m ℓ' : ℕ) (h : X.FirstTestOf d m ℓ') :
    ∑ c ∈ candidatesOf d ℓ', (#(X.ball c (3 * seedRadius ℓ')) +
      #(univ.filter fun a => X.vtx a ∈ X.ball c (3 * seedRadius ℓ'))) ≤ m := by
  unfold FirstTestOf at h
  refine le_trans ?_ h
  refine le_trans (sum_le_sum (g := fun _ => (1 + X.maxDegree) ^ (3 * seedRadius ℓ' + 2))
    fun c _ => ?_) (by rw [sum_const, smul_eq_mul])
  have h1 := X.card_ball_le c (3 * seedRadius ℓ')
  have h2 := X.card_filter_vtx_mem_le (X.ball c (3 * seedRadius ℓ'))
  calc #(X.ball c (3 * seedRadius ℓ')) +
        #(univ.filter fun a => X.vtx a ∈ X.ball c (3 * seedRadius ℓ'))
      ≤ #(X.ball c (3 * seedRadius ℓ')) * (1 + X.maxDegree) := by rw [mul_add, mul_one]; omega
    _ ≤ (1 + X.maxDegree) ^ (3 * seedRadius ℓ') * (1 + X.maxDegree) := Nat.mul_le_mul_right _ h1
    _ = (1 + X.maxDegree) ^ (3 * seedRadius ℓ' + 1) := (pow_succ _ _).symm
    _ ≤ (1 + X.maxDegree) ^ (3 * seedRadius ℓ' + 2) := Nat.pow_le_pow_right (by omega) (by omega)

/-- `seeds lem::first`, step 3 (the experiment): with independent candidate bits of probability
`θ ≤ 1/K` on at most `n` vertices, more than `n/K` candidates have probability at most
`(eθK)^(n/K)` (`bernProd_card_filter_eq`, binomial upper tail `binomial_upper_tail` with mean
`n θ ≤ n/K`). -/
theorem first_experiment {B : Type*} [Fintype B] [DecidableEq B] (hB : Fintype.card B ≤ n)
    (hn : 0 < n) {θ K : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hK : 1 ≤ K) (hθK : θ * K ≤ 1) :
    bernProd θ {σ : B → Bool | (n : ℝ) < #(univ.filter fun x => σ x = true) * K} ≤
      (exp 1 * θ * K) ^ ((n : ℝ) / K) := by
  set a := Fintype.card B with ha
  have hK0 : 0 < K := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set s := (range (a + 1)).filter fun k : ℕ => (n : ℝ) / K ≤ (k : ℝ) with hs
  have hsub : {σ : B → Bool | (n : ℝ) < #(univ.filter fun x => σ x = true) * K} ⊆
      ⋃ k ∈ s, {σ : B → Bool | #(univ.filter fun x => σ x = true) = k} := by
    intro σ hσ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    have hle : #(univ.filter fun x => σ x = true) ≤ a := (card_filter_le _ _).trans (by simp [a])
    refine ⟨_, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), ?_⟩, rfl⟩
    rw [div_le_iff₀ hK0]
    exact le_of_lt hσ
  have haθ : (a : ℝ) * θ ≤ n * θ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hB) h0
  have hμt : (n : ℝ) * θ ≤ n / K := by
    rw [le_div_iff₀ hK0]
    nlinarith
  calc bernProd θ {σ : B → Bool | (n : ℝ) < #(univ.filter fun x => σ x = true) * K}
      ≤ bernProd θ (⋃ k ∈ s, {σ : B → Bool | #(univ.filter fun x => σ x = true) = k}) :=
        bernProd_mono h0 h1 hsub
    _ ≤ ∑ k ∈ s, bernProd θ {σ : B → Bool | #(univ.filter fun x => σ x = true) = k} :=
        bernProd_biUnion_le h0 h1 _ _
    _ = ∑ k ∈ s, Atom.binomWeight a θ k := by
        refine sum_congr rfl fun k _ => ?_
        rw [bernProd_card_filter_eq, card_univ]
    _ ≤ (exp 1 * (n * θ) / (n / K)) ^ ((n : ℝ) / K) :=
        Atom.binomial_upper_tail a h0 h1 haθ hμt (by positivity)
    _ = (exp 1 * θ * K) ^ ((n : ℝ) / K) := by
        congr 1
        field_simp

/-- The open step of `seeds lem::first`. -/
structure FirstSteps : Prop where
  /-- `seeds lem::first`, step 4 (asymptotics): with `K = (1 + L)^(3ℓ²+2) ≤ e^(ℓ⁵)` and
  `θ ≤ e^(-2ℓ⁵)`: `θ K ≤ 1` and `eθK ≤ e^(1-ℓ⁵) ≤ e^(-1)`, so
  `e √(n+1) (eθK)^(n/K) ≤ e √(n+1) e^(-n e^(-ℓ⁵)) ≤ exp(-b^(j+2))` for large `n`
  (`(1 + L)^(3ℓ²+2) ≤ e^((3ℓ²+2)(j+4)ℓ)`, `exists_pow_mul_exp_le`). -/
  first_asymptotics : ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ θ : ℝ, 0 ≤ θ →
    θ ≤ exp (-2 * (ℓ n : ℝ) ^ 5) →
      θ * ((1 + L j n : ℕ) : ℝ) ^ (3 * seedRadius (ℓ n) + 2) ≤ 1 ∧
      exp 1 * √((n : ℝ) + 1) *
          (exp 1 * θ * ((1 + L j n : ℕ) : ℝ) ^ (3 * seedRadius (ℓ n) + 2)) ^
            ((n : ℝ) / ((1 + L j n : ℕ) : ℝ) ^ (3 * seedRadius (ℓ n) + 2)) ≤
        exp (-(b n : ℝ) ^ (j + 2))

/-- `seeds lem::first`, the conditional step: for large `n` in the middle range and revealed data
with many possible leaves, `N* (1 + L)^(3r+2) > n` has conditional probability at most
`exp(-b^(j+2))` (`numCandidates_attach`, `occupancy_compare` with `t = s`, `first_experiment`,
`occupancy_bounds`, `first_asymptotics`). -/
theorem FirstSteps.first_cond (hF : FirstSteps) (hO : OccupancySteps) (j : ℕ) {D : ℝ}
    (hD : 0 < D) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, Middle D n p → ∀ r : Graph n, IsRevealed r → ManyIsolated D r →
      condProb p r {f | attach r f ∈ ManyCandidates j n} ≤ exp (-(b n : ℝ) ^ (j + 2)) := by
  obtain ⟨N₁, h₁⟩ := hO.occupancy_bounds hD
  obtain ⟨N₂, h₂⟩ := hF.first_asymptotics j
  obtain ⟨N₃, h₃⟩ := exists_le_half D
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun n hn p hp r hr hg => ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn₃ : N₃ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn₄ : 1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  have hp0 : 0 ≤ p := hp.2.1
  have hp1 : p < 1 := by linarith [h₃ n hn₃ p hp.2]
  obtain ⟨-, -, -, hθhi⟩ := h₁ n hn₁ p hp r hg
  have hθI := poissonTail_mem_Icc (leafMean_nonneg (r := r) hp0 hp1) (leafThreshold (ℓ n))
  obtain ⟨hθK, hfin⟩ := h₂ n hn₂ _ hθI.1 hθhi
  have hK1 : (1 : ℝ) ≤ ((1 + L j n : ℕ) : ℝ) ^ (3 * seedRadius (ℓ n) + 2) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ 1 + L j n by omega))
  have hcongr : condProb p r {f | attach r f ∈ ManyCandidates j n} =
      condProb p r {f | (fun x : KVert r => bitsOf (leafThreshold (ℓ n)) (countsOf f) x.1) ∈
        {σ : KVert r → Bool | (n : ℝ) < #(univ.filter fun x => σ x = true) *
          ((1 + L j n : ℕ) : ℝ) ^ (3 * seedRadius (ℓ n) + 2)}} := by
    refine condProb_congr fun f hf => ?_
    show n < numCandidates (attach r f) (ℓ n) * (1 + L j n) ^ (3 * seedRadius (ℓ n) + 2) ↔
      (n : ℝ) < #(univ.filter fun x : KVert r =>
        bitsOf (leafThreshold (ℓ n)) (countsOf f) x.1 = true) *
          ((1 + L j n : ℕ) : ℝ) ^ (3 * seedRadius (ℓ n) + 2)
    rw [numCandidates_attach hr hf]
    constructor <;> intro h <;> exact_mod_cast h
  have hI : ((#(isoSet r) : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (card_le_univ (isoSet r)).trans (by simp)
  have hsq : √(((#(isoSet r) : ℕ) : ℝ) + 1) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hbe := first_experiment (B := KVert r) (card_kernel_le r).1 (by omega) hθI.1 hθI.2 hK1 hθK
  have hbe0 := bernProd_nonneg hθI.1 hθI.2 {σ : KVert r → Bool | (n : ℝ) <
    #(univ.filter fun x => σ x = true) * ((1 + L j n : ℕ) : ℝ) ^ (3 * seedRadius (ℓ n) + 2)}
  rw [hcongr]
  calc _ ≤ exp 1 * √(((#(isoSet r) : ℕ) : ℝ) + 1) * bernProd _ _ :=
        hO.occupancy_compare r hp0 hp1 _ _
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hsq (exp_pos 1).le) hbe hbe0 (by positivity)
    _ ≤ _ := hfin

/-- `seeds lem::first`: on the middle range the first test fails with negligible probability.
The maximum degree enters only through `pairing lem::small` (2) (the hypothesis `hdeg`, in the
form of `Pairing.small_maxDegree`). -/
theorem FirstSteps.first (hF : FirstSteps) (hE : ExposureSteps) (hI : IsolatedSteps)
    (hO : OccupancySteps) (j : ℕ) {D : ℝ} (hD : 0 < D)
    (hdeg : Negligible j (SparseRange D) fun n p =>
      prob n p {G | ∃ v, L j n < (G.neighborSet v).ncard}) :
    Negligible j (Middle D) fun n p => prob n p (FirstFails n) := by
  have hN : Negligible j (Middle D) fun n p => prob n p (ManyCandidates j n) :=
    negligible_of_condProb hE hI j _ _ (hF.first_cond hO j hD)
      ⟨0, fun _ _ => ⟨(exp_pos _).le, le_rfl⟩⟩
  refine ((hdeg.mono_range fun n p hp => hp.2).add hN).mono 0 fun n _ p hp => ?_
  refine (prob_mono hp.2.1 hp.2.2.1 fun G hG => ?_).trans (prob_union_le hp.2.1 hp.2.2.1 _ _)
  by_contra hc
  simp only [Set.mem_union, not_or] at hc
  have h1 : G.maxDegree ≤ L j n := by
    refine G.maxDegree_le_of_forall_degree_le _ fun v => ?_
    rw [degree_eq_ncard]
    exact not_lt.mp fun h => hc.1 ⟨v, h⟩
  have h2 : numCandidates G (ℓ n) * (1 + L j n) ^ (3 * seedRadius (ℓ n) + 2) ≤ n :=
    not_lt.mp hc.2
  exact hG (firstTest_of_le h1 h2)

end GraphLinear.Seeds
