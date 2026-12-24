import GraphLinear.Components.Aggregate
import GraphLinear.Propagation.Half

/-!
# The cost of the residual components

components lem::residual (the paper's Lemma `lem:residual`): for every `ε > 0`, uniformly on the
intermediate range, outside a negligible event a successful selection leaves a set `S = S_b`
whose components `T` of `G[S]` satisfy `∑_T f(|T|) ≤ ε n` (the outline's `o(n)`); these are the
components of the residual completion.

The deterministic part (`sum_comps_le`): let `U` be the exterior of the auxiliary core. The
components of `G[S]` inside `U` cost at most `∑_J |J| f(|J|)` over the components `J` of `G[U]`
(`sum_inside_le`). If `|S \ U| ≤ M`, every degree is at most `M` and every component of `G[U]`
has at most `M` vertices, then at most `M` components of `G[S]` meet `S \ U`, each with at most
`M + M³` vertices (`meeting_bounds`). With `M = L` this gives
`∑_T f(|T|) ≤ ∑_J |J| f(|J|) + L f(L + L³)` (the outline's `(L + L³) f(L + L³)` for the second
term is weaker). The probability part combines propagation lem::half (`|S \ U| ≤ L`),
propagation lem::outside (degrees at most `L`) and lem::aggregate.
-/

namespace GraphLinear.Components

open Finset Real Scales GraphLinear.Random GraphLinear.Refine GraphLinear.Propagation
open scoped Classical

variable {n : ℕ}

/-- lem::residual, step 1 (deterministic): the components of `G[S]` inside `U` cost at most
`∑_J |J| f(|J|)` over the components `J` of `G[U]`. Each lies inside a component `J` of `G[U]`;
inside one `J` there are at most `|J|` of them (disjoint and nonempty), each costing at most
`f(|J|)` (`f` nondecreasing). -/
theorem sum_inside_le {f : ℕ → ℕ} (hf : Monotone f) (G : Graph n) (S U : Finset (Fin n)) :
    ∑ T ∈ (comps G S).filter (· ⊆ U), f #T ≤ ∑ J ∈ comps G U, #J * f #J := by
  set A := (comps G S).filter (· ⊆ U) with hA
  have hcov : ∀ T ∈ A, f #T ≤ ∑ J ∈ (comps G U).filter (T ⊆ ·), f #T := by
    intro T hT
    obtain ⟨J, hJ, hTJ⟩ := exists_comp_superset (mem_filter.1 hT).1 (mem_filter.1 hT).2
    exact single_le_sum (f := fun _ => f #T) (fun _ _ => Nat.zero_le _)
      (mem_filter.2 ⟨hJ, hTJ⟩)
  have hfib : ∀ J ∈ comps G U, ∑ T ∈ A.filter (· ⊆ J), f #T ≤ #J * f #J := by
    intro J hJ
    have hdisj : ((A.filter (· ⊆ J) : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))).PairwiseDisjoint id := fun T hT T' hT' hne =>
      disjoint_of_mem_comps (mem_filter.1 (mem_filter.1 (mem_coe.1 hT)).1).1
        (mem_filter.1 (mem_filter.1 (mem_coe.1 hT')).1).1 hne
    have hcard : #(A.filter (· ⊆ J)) ≤ #J := by
      calc #(A.filter (· ⊆ J)) = ∑ _T ∈ A.filter (· ⊆ J), 1 := card_eq_sum_ones _
        _ ≤ ∑ T ∈ A.filter (· ⊆ J), #(id T) := sum_le_sum fun T hT =>
            one_le_card.2 (connectedOn_of_mem_comps (mem_filter.1 (mem_filter.1 hT).1).1).1
        _ = #((A.filter (· ⊆ J)).biUnion id) := (card_biUnion hdisj).symm
        _ ≤ #J := card_le_card (biUnion_subset.2 fun T hT => (mem_filter.1 hT).2)
    calc ∑ T ∈ A.filter (· ⊆ J), f #T ≤ ∑ _T ∈ A.filter (· ⊆ J), f #J :=
          sum_le_sum fun T hT => hf (card_le_card (mem_filter.1 hT).2)
      _ = #(A.filter (· ⊆ J)) * f #J := by rw [sum_const, smul_eq_mul]
      _ ≤ #J * f #J := Nat.mul_le_mul_right _ hcard
  have hswap : ∀ T J, T ∈ A ∧ J ∈ (comps G U).filter (T ⊆ ·) ↔
      T ∈ A.filter (· ⊆ J) ∧ J ∈ comps G U := by
    intro T J
    simp only [mem_filter]
    tauto
  calc ∑ T ∈ A, f #T ≤ ∑ T ∈ A, ∑ J ∈ (comps G U).filter (T ⊆ ·), f #T := sum_le_sum hcov
    _ = ∑ J ∈ comps G U, ∑ T ∈ A.filter (· ⊆ J), f #T := sum_comm' hswap
    _ ≤ ∑ J ∈ comps G U, #J * f #J := sum_le_sum hfib

/-- lem::residual, step 2 (the path argument): let `T` be a component of `G[S]` and `x₀ ∈ T`
outside `U`. A vertex `u ∈ T ∩ U` joined to `x₀` by a walk of `G[S]` lies in the component of
`G[U]` of a neighbour `z ∈ U` of a vertex `x ∈ T \ U`: take for `x` the first vertex of the
walk outside `U` and for `z` its predecessor. -/
theorem exists_meeting_of_walk {G : Graph n} {S U T : Finset (Fin n)} (hT : T ∈ comps G S)
    {x₀ : Fin n} (hx₀ : x₀ ∉ U) :
    ∀ {u : Fin n} (_ : (inducedOn G S).Walk u x₀), u ∈ T → u ∈ U →
      ∃ x ∈ T \ U, ∃ z ∈ (nbrs G x).filter (· ∈ U), u ∈ compAt G U z := by
  intro u q
  induction q with
  | nil => exact fun _ hu => absurd hu hx₀
  | @cons a c d h q ih =>
    intro ha haU
    have hadj := (inducedOn_adj G S a c).1 h
    have hc : c ∈ T := mem_of_adj_of_mem_comps hT ha hadj.2.2 hadj.1
    by_cases hcU : c ∈ U
    · obtain ⟨x, hx, z, hz, hcz⟩ := ih hx₀ hc hcU
      refine ⟨x, hx, z, hz, mem_compAt_iff.2 ((mem_compAt_iff.1 hcz).trans ?_)⟩
      exact ((inducedOn_adj G U c a).2 ⟨hadj.1.symm, hcU, haU⟩).reachable
    · refine ⟨c, mem_sdiff.2 ⟨hc, hcU⟩, a, ?_, mem_compAt_self G U a⟩
      exact mem_filter.2 ⟨mem_nbrs.2 hadj.1.symm, haU⟩

/-- lem::residual, step 2 (deterministic): if at most `M` vertices of `S` lie outside `U`, every
degree is at most `M` and every component of `G[U]` has at most `M` vertices, then the
components of `G[S]` meeting `S \ U` are at most `M` in number (each contains a vertex of
`S \ U`) and each has at most `M + M³` vertices: a vertex of such a component `T` outside
`S \ U` lies in the component of `G[U]` of a neighbour of a vertex of `T \ U`
(`exists_meeting_of_walk`), at most `M · M · M` vertices. -/
theorem meeting_bounds {G : Graph n} {S U : Finset (Fin n)} {M : ℕ} (hSU : #(S \ U) ≤ M)
    (hdeg : ∀ v, deg G v ≤ M) (hU : ∀ J ∈ comps G U, #J ≤ M) :
    #((comps G S).filter fun T => ¬ T ⊆ U) ≤ M ∧
      ∀ T ∈ (comps G S).filter (fun T => ¬ T ⊆ U), #T ≤ M + M ^ 3 := by
  set A := (comps G S).filter fun T => ¬ T ⊆ U with hA
  have hne : ∀ T ∈ A, (T \ U).Nonempty := by
    intro T hT
    obtain ⟨x, hxT, hxU⟩ := not_subset.1 (mem_filter.1 hT).2
    exact ⟨x, mem_sdiff.2 ⟨hxT, hxU⟩⟩
  have hsub : ∀ T ∈ A, T \ U ⊆ S \ U := fun T hT =>
    sdiff_subset_sdiff (subset_of_mem_comps (mem_filter.1 hT).1) le_rfl
  refine ⟨?_, fun T hT => ?_⟩
  · have hdisj : (A : Set (Finset (Fin n))).PairwiseDisjoint fun T => T \ U :=
      fun T hT T' hT' hne' => Disjoint.mono sdiff_subset sdiff_subset
        (disjoint_of_mem_comps (mem_filter.1 (mem_coe.1 hT)).1
          (mem_filter.1 (mem_coe.1 hT')).1 hne')
    calc #A = ∑ _T ∈ A, 1 := card_eq_sum_ones _
      _ ≤ ∑ T ∈ A, #(T \ U) := sum_le_sum fun T hT => card_pos.2 (hne T hT)
      _ = #(A.biUnion fun T => T \ U) := (card_biUnion hdisj).symm
      _ ≤ #(S \ U) := card_le_card (biUnion_subset.2 hsub)
      _ ≤ M := hSU
  · have hTc := (mem_filter.1 hT).1
    obtain ⟨x₀, hx₀⟩ := hne T hT
    have hx₀T := (mem_sdiff.1 hx₀).1
    have hx₀U := (mem_sdiff.1 hx₀).2
    have hcover : T ⊆ (T \ U) ∪ (T \ U).biUnion fun x =>
        ((nbrs G x).filter (· ∈ U)).biUnion (compAt G U) := by
      intro y hy
      by_cases hyU : y ∈ U
      · have hr : (inducedOn G S).Reachable y x₀ := by
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hTc
          exact (mem_compAt_iff.1 hy).symm.trans (mem_compAt_iff.1 hx₀T)
        obtain ⟨q⟩ := hr
        obtain ⟨x, hx, z, hz, hyz⟩ := exists_meeting_of_walk hTc hx₀U q hy hyU
        exact mem_union_right _ (mem_biUnion.2 ⟨x, hx, mem_biUnion.2 ⟨z, hz, hyz⟩⟩)
      · exact mem_union_left _ (mem_sdiff.2 ⟨hy, hyU⟩)
    have hTU : #(T \ U) ≤ M := (card_le_card (hsub T hT)).trans hSU
    have hinner : ∀ x ∈ T \ U,
        #(((nbrs G x).filter (· ∈ U)).biUnion (compAt G U)) ≤ M * M := by
      intro x _
      calc #(((nbrs G x).filter (· ∈ U)).biUnion (compAt G U))
          ≤ ∑ z ∈ (nbrs G x).filter (· ∈ U), #(compAt G U z) := card_biUnion_le
        _ ≤ ∑ _z ∈ (nbrs G x).filter (· ∈ U), M := sum_le_sum fun z hz =>
            hU _ (compAt_mem_comps G (mem_filter.1 hz).2)
        _ = #((nbrs G x).filter (· ∈ U)) * M := by rw [sum_const, smul_eq_mul]
        _ ≤ M * M := Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans (hdeg x))
    calc #T ≤ #((T \ U) ∪ (T \ U).biUnion fun x =>
          ((nbrs G x).filter (· ∈ U)).biUnion (compAt G U)) := card_le_card hcover
      _ ≤ #(T \ U) + #((T \ U).biUnion fun x =>
          ((nbrs G x).filter (· ∈ U)).biUnion (compAt G U)) := card_union_le _ _
      _ ≤ M + ∑ x ∈ T \ U, #(((nbrs G x).filter (· ∈ U)).biUnion (compAt G U)) :=
          add_le_add hTU card_biUnion_le
      _ ≤ M + ∑ _x ∈ T \ U, M * M := add_le_add le_rfl (sum_le_sum hinner)
      _ = M + #(T \ U) * (M * M) := by rw [sum_const, smul_eq_mul]
      _ ≤ M + M * (M * M) := add_le_add le_rfl (Nat.mul_le_mul_right _ hTU)
      _ = M + M ^ 3 := by ring

/-- lem::residual, the deterministic part: under the hypotheses of `meeting_bounds`,
`∑_{T comp of G[S]} f(|T|) ≤ ∑_J |J| f(|J|) + M f(M + M³)`. -/
theorem sum_comps_le {f : ℕ → ℕ} (hf : Monotone f) {G : Graph n} {S U : Finset (Fin n)}
    {M : ℕ} (hSU : #(S \ U) ≤ M) (hdeg : ∀ v, deg G v ≤ M) (hU : ∀ J ∈ comps G U, #J ≤ M) :
    ∑ T ∈ comps G S, f #T ≤ ∑ J ∈ comps G U, #J * f #J + M * f (M + M ^ 3) := by
  obtain ⟨hcard, hsize⟩ := meeting_bounds hSU hdeg hU
  rw [← sum_filter_add_sum_filter_not (comps G S) (· ⊆ U)]
  refine add_le_add (sum_inside_le hf G S U) ?_
  calc ∑ T ∈ (comps G S).filter (fun T => ¬ T ⊆ U), f #T
      ≤ ∑ _T ∈ (comps G S).filter (fun T => ¬ T ⊆ U), f (M + M ^ 3) :=
        sum_le_sum fun T hT => hf (hsize T hT)
    _ = #((comps G S).filter fun T => ¬ T ⊆ U) * f (M + M ^ 3) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ M * f (M + M ^ 3) := Nat.mul_le_mul_right _ hcard

/-- components lem::residual (the paper's Lemma `lem:residual`): for every `ε > 0`, uniformly on
the intermediate range, outside a negligible event a successful selection leaves components `T`
of `G[S]` with `∑_T f(|T|) ≤ ε n` (the outline's `o(n)`); these are the components of the
completion (`components_eq_comps`, `rest_residualInput`). It combines propagation lem::half
(`|S \ U| ≤ L`), propagation lem::outside (degrees at most `L`), lem::aggregate at `ε / 2`,
`sum_comps_le` with `M = L` and `budget_residual`. -/
theorem residual (hI : InternalSteps) (hF : HalfSteps) (A j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Negligible j MidRange fun n p => prob n p {G : Graph n | ∃ c, selection G = some c ∧
      ε * n < (componentCostOf (f A j) G c : ℝ)} := by
  obtain ⟨N, hN⟩ := budget_residual A j (half_pos hε)
  refine (((half hI hF j).add (outside j)).add (aggregate A j (half_pos hε))).mono N
    fun n hn p hp => ?_
  have hp0 : 0 ≤ p := hp.1.nonneg
  have hp1 : p ≤ 1 := hp.1.le_one
  refine (prob_mono hp0 hp1 ?_).trans
    (prob_union_le_of_le hp0 hp1 (prob_union_le_of_le hp0 hp1 le_rfl le_rfl) le_rfl)
  rintro G ⟨c, hc, hcost⟩
  by_cases h1 : #(finalSet G c \ exterior G p) ≤ L j n ∧ activeSum G c ≤ 4 * n
  · by_cases h2 : (n : ℝ) / (b n : ℝ) ^ 4 < #(exterior G p) ∨ ∃ v, L j n < deg G v
    · exact Or.inl (Or.inr h2)
    · by_cases h3 : ExtGood A j (ε / 2) n p G
      · exfalso
        push Not at h2
        have hsum := sum_comps_le (f_mono A j) h1.1 h2.2 h3.1
        have hsum' : (componentCostOf (f A j) G c : ℝ) ≤
            (extCost (f A j) G p : ℝ) + L j n * f A j (L j n + L j n ^ 3) := by
          rw [componentCostOf, componentCost_eq, rest_residualInput]
          exact_mod_cast hsum
        linarith [h3.2, hN n hn]
      · exact Or.inr h3
  · exact Or.inl (Or.inl ⟨c, hc, h1⟩)

end GraphLinear.Components
