import GraphLinear.Seeds.Attach
import GraphLinear.Seeds.Occupancy
import GraphLinear.Seeds.Types

/-!
# All retained candidates are seeds (`seeds lem::distinct`)

On the middle range, outside a negligible event the marked radius-`r` balls of ALL kernel vertices
with tree balls of radius `3r` are pairwise non-isomorphic; in particular all retained candidates
are seeds. On a fixed kernel with independent marks: two far centres (`v` not within `2r` of `u`)
have disjoint radius-`r` balls, so equal root codes have probability at most `typeBound (r - h₀)`
(`seeds lem::type` at the second centre, the first ball exposed); two near centres with a marked
ball isomorphism have a branch at `u` pointing away from `v` and a branch at `v` pointing away from
`u` with equal codes of height `r - 1` on disjoint subtrees, which has probability at most
`typeBound (r - 1 - h₀)`. The union bound over centre pairs and arc pairs gives
`(|V|² + |H|²) typeBound (r - 1 - h₀)`.

The geometry of near centres and the explicit asymptotics are the open steps of `DistinctSteps`.
-/

namespace GraphLinear.Seeds

open Finset Real Scales GraphLinear.Random Decomp Kernel HEGraph

section Experiment

variable {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]

omit [Fintype V] [DecidableEq H] in
/-- `seeds lem::distinct`, step 1 (far centres): if `v` is not within `2r` of `u`, the radius-`r`
balls are disjoint (triangle inequality `mem_ball_trans`, `mem_ball_comm`). -/
theorem disjoint_ball_of_not_mem (X : HEGraph V H) {u v : V} {r : ℕ}
    (h : v ∉ X.ball u (2 * r)) : Disjoint (X.ball u r) (X.ball v r) := by
  rw [Finset.disjoint_left]
  intro x hu hv
  exact h (by rw [two_mul]; exact X.mem_ball_trans hu (X.mem_ball_comm.mp hv))

end Experiment

/-- The open steps of `seeds lem::distinct`. -/
structure DistinctSteps : Prop where
  /-- `seeds lem::distinct`, step 2 (near centres): if `u ≠ v` lie within `2r` and the ball of
  radius `3r` at `u` is a tree ball, a marked isomorphism of the radius-`r` balls matches a branch
  at `u` pointing away from `v` with a branch at `v` pointing away from `u`. Proof: equal root
  codes give equal multisets of child codes (`MarkedBallIso.rootCode_eq`,
  `rootCode_succ_eq_iff`); if the code bijection sends the arc `x₀` from `u` towards `v` to the
  arc `y₀` from `v` towards `u`, any other arc gives an away-away match, otherwise a third arc
  (degree at least three) maps to an arc other than `y₀`. The two subtrees of height `r - 1` lie
  in the tree ball of radius `3r` at `u` (witnesses `(u, 3r, 0)` and `(u, 3r, 2r)`), and they are
  disjoint by `IsTreeBall.walk_unique` (the path from `u` to `v` followed by a walk below `y` is
  nonbacktracking). -/
  exists_away_arcs : ∀ {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (X : HEGraph V H), (∀ v, 3 ≤ X.degree v) → ∀ {σ : V → Bool} {u v : V} {r : ℕ}, 1 ≤ r →
    u ≠ v → v ∈ X.ball u (2 * r) → X.IsTreeBall u (3 * r) → X.MarkedBallIso σ u v r →
    ∃ x y : H, X.vtx x = u ∧ X.vtx y = v ∧ X.arcCode σ (r - 1) x = X.arcCode σ (r - 1) y ∧
      InTreeRegion X x (r - 1) ∧ InTreeRegion X y (r - 1) ∧
      Disjoint (subtreeVerts X (r - 1) x) (subtreeVerts X (r - 1) y)
  /-- `seeds lem::distinct`, step 5 (asymptotics), with `r = ℓ²`, `h₀ = ⌊r/2⌋`:
  `2^h₀ e^(-(2D+2)ℓ) ≥ 50` and `e √(n+1) (n² + n⁴) ½ (4/5)^(2^(r-1-h₀)) ≤ exp(-b^(j+2))` for large
  `n`, since `2^(r-1-h₀) ≥ 2^(ℓ²/2-1)` while `b^(j+2) ≤ 2^((j+2)ℓ)` and `ln n ≤ 2^ℓ`. For
  `D = 10¹⁵` the first condition needs `ℓ ≥ 5.8·10¹⁵`. -/
  distinct_asymptotics : ∀ (j : ℕ) (D : ℝ), ∃ N : ℕ, ∀ n ≥ N,
    50 ≤ (2 : ℝ) ^ (seedRadius (ℓ n) / 2) * exp (-(2 * D + 2) * ℓ n) ∧
    seedRadius (ℓ n) / 2 + 1 ≤ seedRadius (ℓ n) ∧
    exp 1 * √((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) ^ 4) *
        typeBound (seedRadius (ℓ n) - 1 - seedRadius (ℓ n) / 2) ≤
      exp (-(b n : ℝ) ^ (j + 2))

section Pairs

variable (hT : TypeSteps) {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
  (X : HEGraph V H)
include hT

/-- `seeds lem::distinct`, far pairs: two centres with disjoint balls of radius `h₀ + k + 1`, the
first a tree ball, have equal root codes with probability at most `typeBound (k + 1)` (expose the
ball at `v`; `rootType` at `u`; `bernProd_eq_le_of_disjoint`, `rootCode_congr`). -/
theorem far_pair_le (hdeg : ∀ v, 3 ≤ X.degree v) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {h₀ : ℕ}
    (hbase : 50 ≤ (2 : ℝ) ^ h₀ * min θ (1 - θ)) (k : ℕ) {u v : V}
    (hu : X.IsTreeBall u (h₀ + k + 1))
    (hdis : Disjoint (X.ball u (h₀ + k + 1)) (X.ball v (h₀ + k + 1))) :
    bernProd θ {σ | X.rootCode σ (h₀ + k + 1) u = X.rootCode σ (h₀ + k + 1) v} ≤
      typeBound (k + 1) :=
  bernProd_eq_le_of_disjoint h0.le h1.le (fun σ => X.rootCode σ (h₀ + k + 1) u)
    (fun σ => X.rootCode σ (h₀ + k + 1) v) _ _ hdis
    (fun _ _ h => rootCode_congr X h) (fun _ _ h => rootCode_congr X h)
    (hT.rootType X hdeg h0 h1 hbase k hu)

/-- `seeds lem::distinct`, near pairs: two arcs in tree regions of depth `h₀ + k` with disjoint
continuation trees have equal codes with probability at most `typeBound k` (`arcType`,
`arcCode_congr`, `bernProd_eq_le_of_disjoint`). -/
theorem near_pair_le (hdeg : ∀ v, 3 ≤ X.degree v) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {h₀ : ℕ}
    (hbase : 50 ≤ (2 : ℝ) ^ h₀ * min θ (1 - θ)) (k : ℕ) {x y : H}
    (hx : InTreeRegion X x (h₀ + k))
    (hdis : Disjoint (subtreeVerts X (h₀ + k) x) (subtreeVerts X (h₀ + k) y)) :
    bernProd θ {σ | X.arcCode σ (h₀ + k) x = X.arcCode σ (h₀ + k) y} ≤ typeBound k :=
  bernProd_eq_le_of_disjoint h0.le h1.le (fun σ => X.arcCode σ (h₀ + k) x)
    (fun σ => X.arcCode σ (h₀ + k) y) _ _ hdis
    (fun _ _ h => arcCode_congr X h) (fun _ _ h => arcCode_congr X h)
    (hT.arcType X hdeg h0 h1 hbase k hx)

/-- `seeds lem::distinct`, step 3 (the experiment on a fixed kernel): with minimum degree three,
`1 ≤ h₀ + 1 ≤ r` and `2^h₀ min(θ, 1-θ) ≥ 50`, two centres with tree balls of radius `3r` have
isomorphic marked radius-`r` balls with probability at most `(|V|² + |H|²) ½ (4/5)^(2^(r-1-h₀))`:
the union of `far_pair_le` over the far centre pairs and `near_pair_le` over the arc pairs given
by `exists_away_arcs`. -/
theorem distinct_experiment (hDs : DistinctSteps) (hdeg : ∀ v, 3 ≤ X.degree v) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) {h₀ r : ℕ} (hr : h₀ + 1 ≤ r)
    (hbase : 50 ≤ (2 : ℝ) ^ h₀ * min θ (1 - θ)) :
    bernProd θ {σ | ¬ TypesDistinct X σ r (3 * r)} ≤
      ((Fintype.card V : ℝ) ^ 2 + (Fintype.card H : ℝ) ^ 2) * typeBound (r - 1 - h₀) := by
  classical
  set Far := (univ : Finset (V × V)).filter fun q =>
    q.2 ∉ X.ball q.1 (2 * r) ∧ X.IsTreeBall q.1 (3 * r) with hFar
  set Near := (univ : Finset (H × H)).filter fun q =>
    InTreeRegion X q.1 (r - 1) ∧
      Disjoint (subtreeVerts X (r - 1) q.1) (subtreeVerts X (r - 1) q.2) with hNear
  have hsub : {σ | ¬ TypesDistinct X σ r (3 * r)} ⊆
      (⋃ q ∈ Far, {σ | X.rootCode σ r q.1 = X.rootCode σ r q.2}) ∪
        ⋃ q ∈ Near, {σ | X.arcCode σ (r - 1) q.1 = X.arcCode σ (r - 1) q.2} := by
    intro σ hσ
    simp only [TypesDistinct, Set.mem_ofPred_eq, not_forall, not_not] at hσ
    obtain ⟨u, v, huv, hu, hv, hiso⟩ := hσ
    by_cases hfar : v ∈ X.ball u (2 * r)
    · obtain ⟨x, y, -, -, hxy, hx, -, hdis⟩ :=
        hDs.exists_away_arcs X hdeg (by omega) huv hfar hu hiso
      refine Or.inr (Set.mem_biUnion (x := (x, y)) ?_ hxy)
      simp only [Near, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨hx, hdis⟩
    · refine Or.inl (Set.mem_biUnion (x := (u, v)) ?_ (MarkedBallIso.rootCode_eq X hiso).symm)
      simp only [Far, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨hfar, hu⟩
  have hk : h₀ + (r - 1 - h₀) + 1 = r := by omega
  have hk' : h₀ + (r - 1 - h₀) = r - 1 := by omega
  have hfar_le : ∀ q ∈ Far, bernProd θ {σ | X.rootCode σ r q.1 = X.rootCode σ r q.2} ≤
      typeBound (r - 1 - h₀) := by
    intro q hq
    simp only [Far, mem_filter, mem_univ, true_and] at hq
    have hdis := disjoint_ball_of_not_mem X (r := r) hq.1
    have htree : X.IsTreeBall q.1 r := hq.2.mono X (by omega)
    rw [← hk] at hdis htree
    have key := far_pair_le hT X hdeg h0 h1 hbase (r - 1 - h₀) htree hdis
    rw [hk] at key
    exact key.trans (typeBound_succ_le _)
  have hnear_le : ∀ q ∈ Near, bernProd θ {σ | X.arcCode σ (r - 1) q.1 = X.arcCode σ (r - 1) q.2} ≤
      typeBound (r - 1 - h₀) := by
    intro q hq
    simp only [Near, mem_filter, mem_univ, true_and] at hq
    obtain ⟨hx, hdis⟩ := hq
    rw [← hk'] at hx hdis
    have key := near_pair_le hT X hdeg h0 h1 hbase (r - 1 - h₀) hx hdis
    rw [hk'] at key
    exact key
  have hcardF : ((#Far : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have : #Far ≤ Fintype.card V ^ 2 :=
      (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_prod, sq])
    exact_mod_cast this
  have hcardN : ((#Near : ℕ) : ℝ) ≤ (Fintype.card H : ℝ) ^ 2 := by
    have : #Near ≤ Fintype.card H ^ 2 :=
      (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_prod, sq])
    exact_mod_cast this
  have htb := typeBound_nonneg (r - 1 - h₀)
  calc bernProd θ {σ | ¬ TypesDistinct X σ r (3 * r)}
      ≤ bernProd θ ((⋃ q ∈ Far, {σ | X.rootCode σ r q.1 = X.rootCode σ r q.2}) ∪
          ⋃ q ∈ Near, {σ | X.arcCode σ (r - 1) q.1 = X.arcCode σ (r - 1) q.2}) :=
        bernProd_mono h0.le h1.le hsub
    _ ≤ bernProd θ (⋃ q ∈ Far, {σ | X.rootCode σ r q.1 = X.rootCode σ r q.2}) +
          bernProd θ (⋃ q ∈ Near, {σ | X.arcCode σ (r - 1) q.1 = X.arcCode σ (r - 1) q.2}) :=
        bernProd_union_le h0.le h1.le _ _
    _ ≤ ∑ q ∈ Far, typeBound (r - 1 - h₀) + ∑ q ∈ Near, typeBound (r - 1 - h₀) := by
        gcongr
        · exact (bernProd_biUnion_le h0.le h1.le _ _).trans (sum_le_sum hfar_le)
        · exact (bernProd_biUnion_le h0.le h1.le _ _).trans (sum_le_sum hnear_le)
    _ ≤ ((Fintype.card V : ℝ) ^ 2 + (Fintype.card H : ℝ) ^ 2) * typeBound (r - 1 - h₀) := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        nlinarith

end Pairs

open scoped Classical

/-- `seeds lem::distinct`, the conditional step: for large `n` in the middle range and revealed
data with many possible leaves, repeated types have conditional probability at most
`exp(-b^(j+2))` (`typesDistinct_attach`, `occupancy_compare` with `t = 1`, `distinct_experiment`,
`card_kernel_le`, `occupancy_bounds`, `distinct_asymptotics`). -/
theorem DistinctSteps.distinct_cond (hDs : DistinctSteps) (hT : TypeSteps) (hO : OccupancySteps)
    (j : ℕ) {D : ℝ} (hD : 0 < D) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, Middle D n p → ∀ r : Graph n, IsRevealed r → ManyIsolated D r →
      condProb p r {f | attach r f ∈ TypesRepeat n} ≤ exp (-(b n : ℝ) ^ (j + 2)) := by
  obtain ⟨N₁, h₁⟩ := hO.occupancy_bounds hD
  obtain ⟨N₂, h₂⟩ := hDs.distinct_asymptotics j D
  obtain ⟨N₃, h₃⟩ := exists_le_half D
  refine ⟨max (max N₁ N₂) N₃, fun n hn p hp r hr hg => ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn₃ : N₃ ≤ n := le_of_max_le_right hn
  have hp0 : 0 ≤ p := hp.2.1
  have hp1 : p < 1 := by linarith [h₃ n hn₃ p hp.2]
  obtain ⟨hπlo, hπ'lo, -, -⟩ := h₁ n hn₁ p hp r hg
  obtain ⟨hbase, hr', hfin⟩ := h₂ n hn₂
  have hπ0 : 0 < poissonTail (leafMean p r) 1 := lt_of_lt_of_le (exp_pos _) hπlo
  have hπ1 : poissonTail (leafMean p r) 1 < 1 := by
    linarith [exp_pos (-(2 * D + 2) * (ℓ n : ℝ))]
  have hmin : 50 ≤ (2 : ℝ) ^ (seedRadius (ℓ n) / 2) *
      min (poissonTail (leafMean p r) 1) (1 - poissonTail (leafMean p r) 1) :=
    hbase.trans (mul_le_mul_of_nonneg_left (le_min hπlo hπ'lo) (by positivity))
  have hcongr : condProb p r {f | attach r f ∈ TypesRepeat n} =
      condProb p r {f | (fun x : KVert r => bitsOf 1 (countsOf f) x.1) ∈
        {σ | ¬ TypesDistinct (kernel r) σ (seedRadius (ℓ n)) (3 * seedRadius (ℓ n))}} := by
    refine condProb_congr fun f hf => ?_
    show ¬ TypesDistinct (kernel (attach r f)) (mark (attach r f)) _ _ ↔
      ¬ TypesDistinct (kernel r) (fun x => bitsOf 1 (countsOf f) x.1) _ _
    rw [typesDistinct_attach hr hf]
  have hexp := distinct_experiment hT (kernel r) hDs (three_le_kernel_degree r) hπ0 hπ1 hr' hmin
  have hcard := card_kernel_le r
  have hV : ((Fintype.card (KVert r) : ℕ) : ℝ) ^ 2 + ((Fintype.card (KHalf r) : ℕ) : ℝ) ^ 2 ≤
      (n : ℝ) ^ 2 + (n : ℝ) ^ 4 := by
    have h1 : ((Fintype.card (KVert r) : ℕ) : ℝ) ≤ n := by exact_mod_cast hcard.1
    have h2 : ((Fintype.card (KHalf r) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hcard.2
    have h1' := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    have h2' := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
    have h4 : ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 := by ring
    linarith
  have htb := typeBound_nonneg (seedRadius (ℓ n) - 1 - seedRadius (ℓ n) / 2)
  have hI : ((#(isoSet r) : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (card_le_univ (isoSet r)).trans (by simp)
  have hsq : √(((#(isoSet r) : ℕ) : ℝ) + 1) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hbe0 := bernProd_nonneg hπ0.le hπ1.le
    {σ : KVert r → Bool | ¬ TypesDistinct (kernel r) σ (seedRadius (ℓ n)) (3 * seedRadius (ℓ n))}
  rw [hcongr]
  calc _ ≤ exp 1 * √(((#(isoSet r) : ℕ) : ℝ) + 1) * bernProd _ _ :=
        hO.occupancy_compare r hp0 hp1 _ _
    _ ≤ exp 1 * √((n : ℝ) + 1) * (((n : ℝ) ^ 2 + (n : ℝ) ^ 4) *
          typeBound (seedRadius (ℓ n) - 1 - seedRadius (ℓ n) / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq (exp_pos 1).le)
          (hexp.trans (mul_le_mul_of_nonneg_right hV htb)) hbe0 (by positivity)
    _ = exp 1 * √((n : ℝ) + 1) * ((n : ℝ) ^ 2 + (n : ℝ) ^ 4) *
          typeBound (seedRadius (ℓ n) - 1 - seedRadius (ℓ n) / 2) := by ring
    _ ≤ _ := hfin

/-- `seeds lem::distinct`: on the middle range, outside a negligible event the marked radius-`r`
balls of ALL kernel vertices with tree balls of radius `3r` are pairwise non-isomorphic; in
particular all retained candidates are seeds (`seedsOf_eq_of_typesDistinct`). The event does not
involve the candidates. -/
theorem DistinctSteps.distinct (hDs : DistinctSteps) (hT : TypeSteps) (hE : ExposureSteps)
    (hI : IsolatedSteps) (hO : OccupancySteps) (j : ℕ) {D : ℝ} (hD : 0 < D) :
    Negligible j (Middle D) fun n p => prob n p (TypesRepeat n) :=
  negligible_of_condProb hE hI j _ _ (hDs.distinct_cond hT hO j hD)
    ⟨0, fun _ _ => ⟨(exp_pos _).le, le_rfl⟩⟩

end GraphLinear.Seeds
