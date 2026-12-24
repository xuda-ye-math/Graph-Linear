import GraphLinear.Core.Exterior
import GraphLinear.Pairing.Small
import GraphLinear.Random.Condition

/-!
# The conditional law of the core

`pairing lem::uniform`: conditional on the exact vertex set `C` of the `2`-core and the degrees
inside `C`, the core graph is uniform over the realizations of that degree sequence. The
condition is expressed through the core degree function `d : Fin n → ℕ`, whose support is then
the core (`coreDeg_eq_iff`): the core degrees are `d` exactly when `d` vanishes or is at least two
at each vertex, the restriction of `G` to the pairs inside the support realizes `d`, and the
exterior condition of `core_eq_iff` holds. The exterior condition depends only on the pairs with
an endpoint outside the support, and all realizations have the same number of edges, so the
weights factor (`uniform`, an identity of finite sums for every real `p`).
-/

namespace GraphLinear

open Finset Real Scales GraphLinear.Random Decomp

section Realizations

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The realizations of a degree sequence `d`: the simple graphs on `V` in which every vertex `v`
has exactly `d v` neighbours. -/
noncomputable def realizations (d : V → ℕ) : Finset (SimpleGraph V) :=
  univ.filter fun H => ∀ v, (H.neighborSet v).ncard = d v

/-- Membership in the realizations of `d`. -/
theorem mem_realizations {d : V → ℕ} {H : SimpleGraph V} :
    H ∈ realizations d ↔ ∀ v, (H.neighborSet v).ncard = d v := by
  unfold realizations
  simp

end Realizations

namespace Pairing

variable {n : ℕ}

/-- The vertices with a nonzero prescribed degree. -/
def degSupport (d : Fin n → ℕ) : Finset (Fin n) := univ.filter fun v => d v ≠ 0

open scoped Classical in
/-- The exterior condition of the converse characterization of the core (`core_eq_iff`): outside
`C` the graph is a forest, and each of its components has at most one edge to `C`. It depends
only on the pairs with an endpoint outside `C`. -/
def ExtCond (C : Finset (Fin n)) (G : Graph n) : Prop :=
  (outGraph G C).IsAcyclic ∧ ∀ x y c c' : Fin n, x ∉ C → y ∉ C → c ∈ C → c' ∈ C →
    (outGraph G C).Reachable x y → G.Adj x c → G.Adj y c' → x = y ∧ c = c'

open scoped Classical in
/-- A core degree is the number of neighbours in the core graph. -/
theorem coreDeg_eq_ncard (G : Graph n) (v : Fin n) :
    coreDeg G v = ((coreGraph G).neighborSet v).ncard := by
  rw [coreDeg, ← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card',
    Set.toFinset_card]

open scoped Classical in
/-- Inside a vertex set `C`, the number of neighbours in the restriction of `G` to the pairs inside
`C` is the number of neighbours in `C`. -/
theorem ncard_neighborSet_inf_cliqueOn (G : Graph n) {C : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ C) : ((G ⊓ cliqueOn C).neighborSet v).ncard = degIn G C v := by
  rw [degIn, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [SimpleGraph.mem_neighborSet, coe_inter, Set.mem_inter_iff, mem_coe,
    SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1, h.1.ne, hv, h.2⟩⟩

open scoped Classical in
/-- The core degrees of `G` are `d` exactly when `d` vanishes or is at least two at each vertex,
the restriction of `G` to the pairs inside the support `C` of `d` realizes `d`, and the exterior
condition holds for `C` (then `C` is the core, by `core_eq_iff`). -/
theorem coreDeg_eq_iff (G : Graph n) (d : Fin n → ℕ) :
    (∀ v, coreDeg G v = d v) ↔ (∀ v, d v ≠ 0 → 2 ≤ d v) ∧
      G ⊓ cliqueOn (degSupport d) ∈ realizations d ∧ ExtCond (degSupport d) G := by
  constructor
  · intro h
    have hC : core G = degSupport d := by
      ext v
      simp only [degSupport, mem_filter, mem_univ, true_and, ← h v]
      exact ⟨fun hv => by have := two_le_coreDeg G hv; omega, mem_core_of_coreDeg_ne_zero G⟩
    refine ⟨fun v hv => ?_, ?_, ?_⟩
    · rw [← h v] at hv ⊢
      exact two_le_coreDeg G (mem_core_of_coreDeg_ne_zero G hv)
    · refine mem_realizations.mpr fun v => ?_
      rw [← hC, ← coreGraph_eq_inf_core, ← coreDeg_eq_ncard, h v]
    · have := ((core_eq_iff (G := G) (core G)).mp rfl).2
      rw [hC] at this
      exact this
  · rintro ⟨h2, hR, hE⟩
    have hdense : IsDense G 2 (degSupport d) := fun v hv => by
      rw [← ncard_neighborSet_inf_cliqueOn G hv, mem_realizations.mp hR v]
      exact h2 v (mem_filter.mp hv).2
    have hcore : core G = degSupport d := (core_eq_iff G _).mpr ⟨hdense, hE.1, hE.2⟩
    intro v
    rw [coreDeg_eq_ncard, coreGraph_eq_inf_core, hcore, mem_realizations.mp hR v]

/-- The exterior condition for `C` does not depend on the pairs inside `C`. -/
theorem determinedBy_extCond (C : Finset (Fin n)) : DeterminedBy (cliqueOn C)ᶜ (ExtCond C) := by
  classical
  refine determinedBy_of_adj fun G H hGH => ?_
  have hadj : ∀ a b, a ∉ C → (G.Adj a b ↔ H.Adj a b) := fun a b ha => by
    by_cases hab : a = b
    · subst hab
      simp
    exact hGH a b ((SimpleGraph.compl_adj _ a b).mpr ⟨hab, fun h => ha h.2.1⟩)
  have hout : outGraph G C = outGraph H C := by
    ext u v
    show (G.Adj u v ∧ u ∉ C ∧ v ∉ C) ↔ (H.Adj u v ∧ u ∉ C ∧ v ∉ C)
    exact ⟨fun h => ⟨(hadj u v h.2.1).mp h.1, h.2⟩, fun h => ⟨(hadj u v h.2.1).mpr h.1, h.2⟩⟩
  unfold ExtCond
  rw [hout]
  apply propext
  refine and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun y => forall_congr' fun c =>
    forall_congr' fun c' => ?_)
  exact ⟨fun h hx hy hc hc' hr hxc hyc =>
      h hx hy hc hc' hr ((hadj x c hx).mpr hxc) ((hadj y c' hy).mpr hyc),
    fun h hx hy hc hc' hr hxc hyc =>
      h hx hy hc hc' hr ((hadj x c hx).mp hxc) ((hadj y c' hy).mp hyc)⟩

open scoped Classical in
/-- When the core degrees are `d`, the core graph is the restriction of `G` to the pairs inside
the support of `d`. -/
theorem coreGraph_eq_inf {G : Graph n} {d : Fin n → ℕ} (h : ∀ v, coreDeg G v = d v) :
    coreGraph G = G ⊓ cliqueOn (degSupport d) := by
  have hC : ∀ v, v ∈ core G ↔ v ∈ degSupport d := fun v => by
    simp only [degSupport, mem_filter, mem_univ, true_and, ← h v]
    exact ⟨fun hv => by have := two_le_coreDeg G hv; omega, mem_core_of_coreDeg_ne_zero G⟩
  ext u v
  show (G.Adj u v ∧ u ∈ core G ∧ v ∈ core G) ↔
    G.Adj u v ∧ (u ≠ v ∧ u ∈ degSupport d ∧ v ∈ degSupport d)
  rw [hC, hC]
  exact ⟨fun h => ⟨h.1, h.1.ne, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- Every realization of `d` has `(∑ d) / 2` edges (the handshake lemma). -/
theorem two_mul_ncard_edgeSet {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {H : SimpleGraph V} (hH : H ∈ realizations d) : 2 * H.edgeSet.ncard = ∑ v, d v := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun v _ => ?_
  rw [← mem_realizations.mp hH v, ← SimpleGraph.card_neighborSet_eq_degree,
    Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- The realizations of `d` have all their edges inside the support of `d`. -/
theorem le_cliqueOn {d : Fin n → ℕ} {H : Graph n} (hH : H ∈ realizations d) :
    H ≤ cliqueOn (degSupport d) := by
  intro u v huv
  have hH' := mem_realizations.mp hH
  refine ⟨huv.ne, ?_, ?_⟩ <;> simp only [degSupport, mem_filter, mem_univ, true_and]
  · rw [← hH' u]
    exact ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v, huv⟩).ne'
  · rw [← hH' v]
    exact ((Set.ncard_pos (Set.toFinite _)).mpr ⟨u, huv.symm⟩).ne'

open scoped Classical in
/-- **`pairing lem::uniform`.** Conditional on the degrees inside the core (equivalently on the
exact vertex set `C` of the `2`-core, which is the support of `d`, and the degrees inside `C`),
the core graph `G[C]` is uniform over the realizations of `d`: for every `f`,
`E[f(G[C]); coreDeg = d] · |Real(d)| = P(coreDeg = d) · ∑_{H ∈ Real(d)} f H`. Every `p` is
allowed: the weights factor over the pairs inside `C` and the others, the exterior condition
depends only on the latter, and all realizations have the same number of edges. -/
theorem uniform (p : ℝ) (d : Fin n → ℕ) (f : Graph n → ℝ) :
    expect n p (fun G => if ∀ v, coreDeg G v = d v then f (coreGraph G) else 0) *
        #(realizations d) =
      prob n p {G | ∀ v, coreDeg G v = d v} * ∑ H ∈ realizations d, f H := by
  set C := degSupport d with hC
  set K := cliqueOn C with hK
  by_cases hd2 : ∀ v, d v ≠ 0 → 2 ≤ d v
  · have hiff : ∀ G : Graph n,
        (∀ v, coreDeg G v = d v) ↔ G ⊓ K ∈ realizations d ∧ ExtCond C G :=
      fun G => (coreDeg_eq_iff G d).trans ⟨fun h => h.2, fun h => ⟨hd2, h⟩⟩
    set χ : Graph n → ℝ := (fun P : Prop => if P then (1 : ℝ) else 0) ∘ ExtCond C with hχ
    have hχd : DeterminedBy Kᶜ χ := (determinedBy_extCond C).comp _
    -- the weight of a realization in the block `K` does not depend on the realization
    set w : ℝ := p ^ ((∑ v, d v) / 2) * (1 - p) ^ (K.edgeSet.ncard - (∑ v, d v) / 2) with hw
    have hwA : ∀ A ∈ realizations d, weightOn p K A = w := fun A hA => by
      have h2 := two_mul_ncard_edgeSet hA
      have : A.edgeSet.ncard = (∑ v, d v) / 2 := by omega
      rw [weightOn, this]
    have key : ∀ g : Graph n → ℝ,
        expect n p (fun G => if ∀ v, coreDeg G v = d v then g (coreGraph G) else 0) =
          (∑ A ∈ realizations d, weightOn p K A * g A) * expect n p χ := by
      intro g
      set φ : Graph n → ℝ := fun A => if A ∈ realizations d then g A else 0 with hφ
      have h1 : ∀ G, (if ∀ v, coreDeg G v = d v then g (coreGraph G) else 0) =
          φ (G ⊓ K) * χ G := by
        intro G
        by_cases hG : ∀ v, coreDeg G v = d v
        · have h := (hiff G).mp hG
          have hcg : coreGraph G = G ⊓ K := coreGraph_eq_inf hG
          simp [hG, hcg, φ, χ, h.1, h.2]
        · simp only [hG, ↓reduceIte]
          by_cases hA : G ⊓ K ∈ realizations d
          · have hE : ¬ ExtCond C G := fun hE => hG ((hiff G).mpr ⟨hA, hE⟩)
            simp [φ, χ, hA, hE]
          · simp [φ, hA]
      rw [expect_congr h1, expect_mul_of_disjoint disjoint_compl_right
        (determinedBy_comp_inf K φ) hχd, expect_comp_inf]
      congr 1
      refine (Finset.sum_subset (fun A hA => mem_subgraphs.mpr (le_cliqueOn hA))
        fun A _ hA => by simp [φ, hA]).symm.trans (Finset.sum_congr rfl fun A hA => ?_)
      simp [φ, hA]
    rw [key f, prob_setOf_eq_expect, key (fun _ => 1)]
    have e1 : ∑ A ∈ realizations d, weightOn p K A * f A = w * ∑ A ∈ realizations d, f A := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A hA => by rw [hwA A hA]
    have e2 : ∑ A ∈ realizations d, weightOn p K A * 1 = w * #(realizations d) := by
      rw [Finset.sum_congr rfl fun A hA => by rw [hwA A hA], Finset.sum_const, nsmul_eq_mul]
      ring
    rw [e1, e2]
    ring
  · have hne : ∀ G : Graph n, ¬ ∀ v, coreDeg G v = d v := fun G h =>
      hd2 ((coreDeg_eq_iff G d).mp h).1
    have h0 : {G : Graph n | ∀ v, coreDeg G v = d v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun G hG => hne G hG
    rw [h0, prob_empty, zero_mul]
    simp [hne]

open scoped Classical in
/-- **`pairing lem::uniform`**, event form: `P(coreDeg = d, G[C] ∈ S) |Real(d)| =
P(coreDeg = d) |Real(d) ∩ S|`. -/
theorem uniform_set (p : ℝ) (d : Fin n → ℕ) (S : Set (Graph n)) :
    prob n p {G | (∀ v, coreDeg G v = d v) ∧ coreGraph G ∈ S} * #(realizations d) =
      prob n p {G | ∀ v, coreDeg G v = d v} * #((realizations d).filter (· ∈ S)) := by
  have h := uniform p d fun H => if H ∈ S then 1 else 0
  rw [Finset.sum_boole] at h
  rw [← h, prob_setOf_eq_expect]
  congr 1
  refine expect_congr fun G => ?_
  by_cases hG : ∀ v, coreDeg G v = d v <;> by_cases hS : coreGraph G ∈ S <;> simp [hG, hS]

open scoped Classical in
/-- The core graph realizes the core degrees. -/
theorem coreGraph_mem_realizations {G : Graph n} {d : Fin n → ℕ} (h : ∀ v, coreDeg G v = d v) :
    coreGraph G ∈ realizations d := by
  rw [coreGraph_eq_inf h]
  exact ((coreDeg_eq_iff G d).mp h).2.1

end Pairing

end GraphLinear
