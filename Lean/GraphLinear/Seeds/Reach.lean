import GraphLinear.Seeds.Attach
import GraphLinear.Seeds.Occupancy

/-!
# Candidates in every branch (`seeds lem::reach`, probability part)

On the middle range, outside a negligible event every branch of every kernel vertex with a tree
ball of radius `4R` has a candidate at distance exactly `R`. In a tree ball of radius `4R` with
minimum degree three a branch has at least `2^(R-1)` distinct vertices at distance `R`; with
independent candidate bits of probability `ρ`, some branch of some centre has no candidate there
with probability at most `|H| (1 - ρ)^(2^(R-1))`, and `ρ 2^(R-1) ≥ e^(7ℓ)` makes this negligible.

The geometry of the ends and the explicit asymptotics are the open steps of `ReachSteps`.
-/

namespace GraphLinear.Seeds

open Finset Real Scales GraphLinear.Random Decomp Kernel HEGraph

/-- The open steps of `seeds lem::reach` (probability part). -/
structure ReachSteps : Prop where
  /-- `seeds lem::reach`, step 1 (geometry): in a tree ball of radius `4R ≥ R` with minimum degree
  three, a branch has at least `2^(R-1)` distinct vertices at distance `R`: there are at least
  `2^(R-1)` nonbacktracking walks of length `R` starting with the arc of the branch
  (`two_pow_le_levelCount`), and their ends are distinct (`IsTreeBall.walk_unique`). -/
  exists_ends : ∀ {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (X : HEGraph V H), (∀ v, 3 ≤ X.degree v) → ∀ {R : ℕ}, 1 ≤ R → ∀ {v : V},
    X.IsTreeBall v (4 * R) → ∀ {a : H}, X.vtx a = v →
      ∃ T : Finset V, 2 ^ (R - 1) ≤ #T ∧ ∀ x ∈ T, ∃ w : List H, w.length = R ∧
        w.head? = some a ∧ X.IsNonbacktracking w ∧ X.WalkFromTo v w x
  /-- `seeds lem::reach`, step 4 (asymptotics), `R = ℓ⁸`: for `θ ≥ e^(-(2D+2)ℓ⁶)`,
  `θ 2^(R-1) ≥ exp(ℓ⁸ ln 2 - ln 2 - (2D+2)ℓ⁶) ≥ exp(ℓ⁷)` and
  `e √(n+1) n² (1-θ)^(2^(R-1)) ≤ e √(n+1) n² exp(-θ 2^(R-1)) ≤ exp(-b^(j+2))` for large `n`. -/
  reach_asymptotics : ∀ (j : ℕ) (D : ℝ), ∃ N : ℕ, ∀ n ≥ N, 1 ≤ messageRadius (ℓ n) ∧ ∀ θ : ℝ,
    exp (-(2 * D + 2) * (ℓ n : ℝ) ^ 6) ≤ θ → θ ≤ 1 →
      exp 1 * √((n : ℝ) + 1) * ((n : ℝ) ^ 2 * (1 - θ) ^ (2 ^ (messageRadius (ℓ n) - 1))) ≤
        exp (-(b n : ℝ) ^ (j + 2))

namespace ReachSteps

variable (hRs : ReachSteps)
include hRs

/-- `seeds lem::reach`, step 2 (the experiment): some branch of some centre has no `true` bit at
distance `R` with probability at most `|H| (1 - θ)^(2^(R-1))` (union over the arcs,
`bernProd_all_false`). -/
theorem reach_experiment {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (X : HEGraph V H) (hdeg : ∀ v, 3 ≤ X.degree v) {R : ℕ} (hR : 1 ≤ R) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) :
    bernProd θ {σ | ¬ ReachBits X σ R} ≤ Fintype.card H * (1 - θ) ^ (2 ^ (R - 1)) := by
  classical
  have hT : ∀ a : H, ∃ T : Finset V, X.IsTreeBall (X.vtx a) (4 * R) → 2 ^ (R - 1) ≤ #T ∧
      ∀ x ∈ T, ∃ w : List H, w.length = R ∧ w.head? = some a ∧ X.IsNonbacktracking w ∧
        X.WalkFromTo (X.vtx a) w x := by
    intro a
    by_cases ha : X.IsTreeBall (X.vtx a) (4 * R)
    · obtain ⟨T, hT⟩ := hRs.exists_ends X hdeg hR ha rfl
      exact ⟨T, fun _ => hT⟩
    · exact ⟨∅, fun h => absurd h ha⟩
  choose T hT using hT
  set A := univ.filter fun a : H => X.IsTreeBall (X.vtx a) (4 * R)
  have hsub : {σ | ¬ ReachBits X σ R} ⊆ ⋃ a ∈ A, {σ | ∀ x ∈ T a, σ x = false} := by
    intro σ hσ
    simp only [ReachBits, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hσ
    obtain ⟨v, hv, a, ha, hno⟩ := hσ
    subst ha
    refine Set.mem_biUnion (x := a) (by simp [A, hv]) ?_
    intro x hx
    obtain ⟨w, hlen, hhead, hnb, hw⟩ := (hT a hv).2 x hx
    simpa using hno w x hlen hhead hnb hw
  have hone : 0 ≤ 1 - θ := by linarith
  calc bernProd θ {σ | ¬ ReachBits X σ R}
      ≤ bernProd θ (⋃ a ∈ A, {σ | ∀ x ∈ T a, σ x = false}) := bernProd_mono h0 h1 hsub
    _ ≤ ∑ a ∈ A, bernProd θ {σ | ∀ x ∈ T a, σ x = false} := bernProd_biUnion_le h0 h1 _ _
    _ = ∑ a ∈ A, (1 - θ) ^ #(T a) := sum_congr rfl fun a _ => bernProd_all_false θ (T a)
    _ ≤ ∑ _a ∈ A, (1 - θ) ^ (2 ^ (R - 1)) := by
        refine sum_le_sum fun a ha => ?_
        exact pow_le_pow_of_le_one hone (by linarith) ((hT a (mem_filter.mp ha).2).1)
    _ ≤ Fintype.card H * (1 - θ) ^ (2 ^ (R - 1)) := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hone _)
        exact_mod_cast card_le_univ A

open scoped Classical in
/-- `seeds lem::reach`, the conditional step. -/
theorem reach_cond (hO : OccupancySteps) (j : ℕ) {D : ℝ} (hD : 0 < D) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, Middle D n p → ∀ r : Graph n, IsRevealed r → ManyIsolated D r →
      condProb p r {f | attach r f ∈ NamesMissing n} ≤ exp (-(b n : ℝ) ^ (j + 2)) := by
  obtain ⟨N₁, h₁⟩ := hO.occupancy_bounds hD
  obtain ⟨N₂, h₂⟩ := hRs.reach_asymptotics j D
  obtain ⟨N₃, h₃⟩ := exists_le_half D
  refine ⟨max (max N₁ N₂) N₃, fun n hn p hp r hr hg => ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn₃ : N₃ ≤ n := le_of_max_le_right hn
  have hp0 : 0 ≤ p := hp.2.1
  have hp1 : p < 1 := by linarith [h₃ n hn₃ p hp.2]
  obtain ⟨-, -, hρlo, -⟩ := h₁ n hn₁ p hp r hg
  obtain ⟨hR1, hfin⟩ := h₂ n hn₂
  have hρI := poissonTail_mem_Icc (leafMean_nonneg (r := r) hp0 hp1) (leafThreshold (ℓ n))
  have hcongr : condProb p r {f | attach r f ∈ NamesMissing n} =
      condProb p r {f | (fun x : KVert r => bitsOf (leafThreshold (ℓ n)) (countsOf f) x.1) ∈
        {σ | ¬ ReachBits (kernel r) σ (messageRadius (ℓ n))}} := by
    refine condProb_congr fun f hf => ?_
    show ¬ ReachBits (kernel (attach r f))
        (fun x => bitsOf (leafThreshold (ℓ n)) (kLeafCount (attach r f)) x) _ ↔
      ¬ ReachBits (kernel r) (fun x => bitsOf (leafThreshold (ℓ n)) (countsOf f) x.1) _
    rw [reachBits_attach hr hf]
  have hexp := hRs.reach_experiment (kernel r) (three_le_kernel_degree r) hR1 hρI.1 hρI.2
  have hH : ((Fintype.card (KHalf r) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (card_kernel_le r).2
  have hpow : 0 ≤ (1 - poissonTail (leafMean p r) (leafThreshold (ℓ n))) ^
      (2 ^ (messageRadius (ℓ n) - 1)) := pow_nonneg (by linarith [hρI.2]) _
  have hI : ((#(isoSet r) : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (card_le_univ (isoSet r)).trans (by simp)
  have hsq : √(((#(isoSet r) : ℕ) : ℝ) + 1) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hbe0 := bernProd_nonneg hρI.1 hρI.2
    {σ : KVert r → Bool | ¬ ReachBits (kernel r) σ (messageRadius (ℓ n))}
  rw [hcongr]
  calc _ ≤ exp 1 * √(((#(isoSet r) : ℕ) : ℝ) + 1) * bernProd _ _ :=
        hO.occupancy_compare r hp0 hp1 _ _
    _ ≤ exp 1 * √((n : ℝ) + 1) * ((n : ℝ) ^ 2 *
          (1 - poissonTail (leafMean p r) (leafThreshold (ℓ n))) ^
            (2 ^ (messageRadius (ℓ n) - 1))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq (exp_pos 1).le)
          (hexp.trans (mul_le_mul_of_nonneg_right hH hpow)) hbe0 (by positivity)
    _ ≤ _ := hfin _ hρlo hρI.2

/-- `seeds lem::reach`, probability part (finding names): on the middle range, outside a negligible
event every branch of every centre of a tree ball of radius `4R` has a candidate at distance
`R`. -/
theorem reach_prob (hE : ExposureSteps) (hI : IsolatedSteps) (hO : OccupancySteps) (j : ℕ)
    {D : ℝ} (hD : 0 < D) : Negligible j (Middle D) fun n p => prob n p (NamesMissing n) :=
  negligible_of_condProb hE hI j _ _ (hRs.reach_cond hO j hD)
    ⟨0, fun _ _ => ⟨(exp_pos _).le, le_rfl⟩⟩

end ReachSteps

end GraphLinear.Seeds
