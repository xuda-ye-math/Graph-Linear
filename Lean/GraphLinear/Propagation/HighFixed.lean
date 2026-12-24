import GraphLinear.Propagation.High

/-!
# The exact probability of one record of lem::high

For a set `I` and vertex-disjoint pairs inside `I`, the rows of every pair agree outside `I`
with probability exactly `(1 - 2p(1-p))^{t (n - |I|)}`, where `t` is the number of pairs
(propagation lem::high, the independent experiment). One test `x w ∈ G ↔ y w ∈ G` is
determined by the two-edge block `{x w, y w}` and holds with probability
`p² + (1-p)² = 1 - 2p(1-p)`; the blocks of the tests for the pairs `(x, y)` and the vertices
`w ∉ I` are pairwise disjoint, since the pairs are vertex-disjoint and lie inside `I`.
-/

namespace GraphLinear.Refine

variable {n : ℕ}

/-! ### Pairings by membership -/

/-- The vertex lists of two different pairs of a pairing are disjoint. -/
theorem IsPairing.pairwise_disjoint {prs : List (Fin n × Fin n)} (h : IsPairing prs) :
    prs.Pairwise (fun a b => List.Disjoint [a.1, a.2] [b.1, b.2]) :=
  (List.nodup_flatMap.1 h).2

/-- A pairing has no repeated pair. -/
theorem IsPairing.nodup {prs : List (Fin n × Fin n)} (h : IsPairing prs) : prs.Nodup :=
  h.pairwise_disjoint.imp fun {a b} hab heq => by
    subst heq
    exact hab (List.mem_cons_self) (List.mem_cons_self)

/-- The two vertices of a pair of a pairing are distinct. -/
theorem IsPairing.fst_ne_snd {prs : List (Fin n × Fin n)} (h : IsPairing prs)
    {xy : Fin n × Fin n} (hxy : xy ∈ prs) : xy.1 ≠ xy.2 := by
  simpa using (List.nodup_flatMap.1 h).1 xy hxy

/-- Two pairs of a pairing with a common vertex are equal. -/
theorem IsPairing.eq_of_common {prs : List (Fin n × Fin n)} (h : IsPairing prs)
    {xy xy' : Fin n × Fin n} (hxy : xy ∈ prs) (hxy' : xy' ∈ prs) {v : Fin n}
    (hv : v = xy.1 ∨ v = xy.2) (hv' : v = xy'.1 ∨ v = xy'.2) : xy = xy' := by
  by_contra hne
  have : Std.Symm (fun a b : Fin n × Fin n => List.Disjoint [a.1, a.2] [b.1, b.2]) :=
    ⟨fun _ _ hab => hab.symm⟩
  have hd := h.pairwise_disjoint.forall hxy hxy' hne
  exact hd (show v ∈ [xy.1, xy.2] by simpa using hv) (show v ∈ [xy'.1, xy'.2] by simpa using hv')

end GraphLinear.Refine

namespace GraphLinear.Propagation

open Finset GraphLinear.Random GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-! ### The two-edge test -/

/-- The block of the two pairs `{x, w}` and `{y, w}`. -/
def twoBlock (x y w : Fin n) : Graph n := SimpleGraph.fromEdgeSet {s(x, w), s(y, w)}

/-- Whether `x` and `y` agree at `w` is determined by the two-edge block `{x w, y w}`. -/
theorem determinedBy_adj_iff (x y w : Fin n) :
    DeterminedBy (twoBlock x y w) (fun G : Graph n => G.Adj x w ↔ G.Adj y w) := by
  intro G H h
  rw [inf_eq_inf_iff] at h
  have key : ∀ u, (u = x ∨ u = y) → (G.Adj u w ↔ H.Adj u w) := by
    intro u hu
    by_cases huw : u = w
    · subst huw
      simp
    · refine h u w ?_
      rw [twoBlock, SimpleGraph.fromEdgeSet_adj]
      rcases hu with rfl | rfl <;> simp [huw]
  show (G.Adj x w ↔ G.Adj y w) = (H.Adj x w ↔ H.Adj y w)
  rw [key x (Or.inl rfl), key y (Or.inr rfl)]

/-- For distinct `x, y` different from `w`, the vertices `x` and `y` agree at `w` with
probability `p² + (1-p)² = 1 - 2p(1-p)`. -/
theorem prob_adj_iff_adj {p : ℝ} {x y w : Fin n} (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
    prob n p {G : Graph n | G.Adj x w ↔ G.Adj y w} = 1 - 2 * p * (1 - p) := by
  set F : Finset (Sym2 (Fin n)) := {s(x, w), s(y, w)} with hFdef
  have hne : s(x, w) ≠ s(y, w) := by
    rw [Ne, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact hxy h1
    · exact hxw h1
  have hF : ∀ e ∈ F, ¬ e.IsDiag := by
    intro e he
    rw [hFdef, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · simpa using hxw
    · simpa using hyw
  have hset : {G : Graph n | G.Adj x w ↔ G.Adj y w} =
      {G | ∀ e ∈ F, (e ∈ G.edgeSet ↔ e ∈ F)} ∪
        {G | ∀ e ∈ F, (e ∈ G.edgeSet ↔ e ∈ (∅ : Finset _))} := by
    ext G
    simp only [hFdef, Set.mem_ofPred_eq, Set.mem_union, mem_insert, mem_singleton,
      forall_eq_or_imp, forall_eq, SimpleGraph.mem_edgeSet, notMem_empty, iff_false, true_or,
      or_true, iff_true]
    tauto
  have hdisj : Disjoint {G : Graph n | ∀ e ∈ F, (e ∈ G.edgeSet ↔ e ∈ F)}
      {G | ∀ e ∈ F, (e ∈ G.edgeSet ↔ e ∈ (∅ : Finset _))} := by
    rw [Set.disjoint_left]
    intro G h1 h2
    have hm : s(x, w) ∈ F := by simp [hFdef]
    exact notMem_empty _ ((h2 _ hm).1 ((h1 _ hm).2 hm))
  rw [hset, prob_union hdisj, prob_edges_eq F hF F, prob_edges_eq F hF ∅, hFdef,
    prod_pair hne, prod_pair hne]
  simp only [mem_insert, mem_singleton, true_or, or_true, ite_true, notMem_empty, ite_false]
  ring

/-! ### Disjointness of the blocks -/

/-- Two pairs `{u, w}` and `{u', w'}`, with `u, u'` vertices of pairs `xy, xy'` of a pairing
inside `I` and `w' ∉ I`, coincide only if `xy = xy'` and `w = w'`. -/
theorem eq_of_sym2_eq {I : Finset (Fin n)} {prs : List (Fin n × Fin n)} (hprs : IsPairing prs)
    (hI : ∀ xy ∈ prs, xy.1 ∈ I ∧ xy.2 ∈ I) {xy xy' : Fin n × Fin n} (hxy : xy ∈ prs)
    (hxy' : xy' ∈ prs) {w w' : Fin n} (hw' : w' ∉ I) {u u' : Fin n}
    (hu : u = xy.1 ∨ u = xy.2) (hu' : u' = xy'.1 ∨ u' = xy'.2) (h : s(u, w) = s(u', w')) :
    xy = xy' ∧ w = w' := by
  have huI : u ∈ I := by
    rcases hu with rfl | rfl
    exacts [(hI xy hxy).1, (hI xy hxy).2]
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · subst h1
    exact ⟨hprs.eq_of_common hxy hxy' hu hu', h2⟩
  · exact absurd (h1 ▸ huI) hw'

/-- The two-edge blocks of the tests for the pairs of a pairing inside `I` and the vertices
outside `I` are pairwise disjoint. -/
theorem pairwiseDisjoint_twoBlock {I : Finset (Fin n)} {prs : List (Fin n × Fin n)}
    (hprs : IsPairing prs) (hI : ∀ xy ∈ prs, xy.1 ∈ I ∧ xy.2 ∈ I) :
    Set.PairwiseDisjoint (↑(prs.toFinset ×ˢ Iᶜ) : Set ((Fin n × Fin n) × Fin n))
      (fun t => twoBlock t.1.1 t.1.2 t.2) := by
  rintro ⟨xy, w⟩ ht ⟨xy', w'⟩ ht' hne
  simp only [coe_product, Set.mem_prod, mem_coe, List.mem_toFinset, mem_compl] at ht ht'
  simp only [Function.onFun]
  rw [twoBlock, twoBlock, ← SimpleGraph.disjoint_edgeSet, SimpleGraph.edgeSet_fromEdgeSet,
    SimpleGraph.edgeSet_fromEdgeSet]
  refine Disjoint.mono Set.sdiff_subset Set.sdiff_subset ?_
  rw [Set.disjoint_left]
  intro e he he'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
  apply hne
  have key : ∀ u u', (u = xy.1 ∨ u = xy.2) → (u' = xy'.1 ∨ u' = xy'.2) →
      e = s(u, w) → e = s(u', w') → (xy, w) = (xy', w') := by
    intro u u' hu hu' h1 h2
    obtain ⟨h3, h4⟩ := eq_of_sym2_eq hprs hI ht.1 ht'.1 ht'.2 hu hu' (h1.symm.trans h2)
    rw [h3, h4]
  rcases he with h1 | h1 <;> rcases he' with h2 | h2
  · exact key _ _ (Or.inl rfl) (Or.inl rfl) h1 h2
  · exact key _ _ (Or.inl rfl) (Or.inr rfl) h1 h2
  · exact key _ _ (Or.inr rfl) (Or.inl rfl) h1 h2
  · exact key _ _ (Or.inr rfl) (Or.inr rfl) h1 h2

/-! ### One record -/

/-- propagation lem::high, step 2: for a set `I` and vertex-disjoint pairs inside `I`, the rows
of every pair agree outside `I` with probability exactly `(1 - 2p(1-p))^{t (n - |I|)}`, where
`t` is the number of pairs. -/
theorem prob_agreeOutside {p : ℝ} (I : Finset (Fin n)) {prs : List (Fin n × Fin n)}
    (hprs : IsPairing prs) (hI : ∀ xy ∈ prs, xy.1 ∈ I ∧ xy.2 ∈ I) :
    prob n p {G : Graph n | AgreeOutside G I prs} =
      (1 - 2 * p * (1 - p)) ^ (prs.length * (n - #I)) := by
  set T : Finset ((Fin n × Fin n) × Fin n) := prs.toFinset ×ˢ Iᶜ with hT
  have hset : {G : Graph n | AgreeOutside G I prs} =
      ⋂ t ∈ T, {G : Graph n | G.Adj t.1.1 t.2 ↔ G.Adj t.1.2 t.2} := by
    ext G
    simp only [AgreeOutside, hT, Set.mem_ofPred_eq, Set.mem_iInter, mem_product,
      List.mem_toFinset, mem_compl]
    exact ⟨fun h t ht => h t.1 ht.1 t.2 ht.2, fun h xy hxy w hw => h (xy, w) ⟨hxy, hw⟩⟩
  rw [hset, prob_biInter_of_disjoint T (fun t => twoBlock t.1.1 t.1.2 t.2)
    (pairwiseDisjoint_twoBlock hprs hI) _ fun t _ => determinedBy_adj_iff _ _ _]
  have hfac : ∀ t ∈ T, prob n p {G : Graph n | G.Adj t.1.1 t.2 ↔ G.Adj t.1.2 t.2} =
      1 - 2 * p * (1 - p) := by
    intro t ht
    rw [hT, mem_product, List.mem_toFinset, mem_compl] at ht
    refine prob_adj_iff_adj (hprs.fst_ne_snd ht.1) ?_ ?_
    · rintro h
      exact ht.2 (h ▸ (hI _ ht.1).1)
    · rintro h
      exact ht.2 (h ▸ (hI _ ht.1).2)
  rw [prod_congr rfl hfac, prod_const, hT, card_product, List.toFinset_card_of_nodup hprs.nodup,
    card_compl, Fintype.card_fin]

/-- propagation lem::high, step 2 (`HighSteps.fixed`): the exact probability of one record. -/
theorem high_fixed {n : ℕ} {p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (I : Finset (Fin n))
    {prs : List (Fin n × Fin n)} (hprs : IsPairing prs) (hI : ∀ xy ∈ prs, xy.1 ∈ I ∧ xy.2 ∈ I) :
    prob n p {G : Graph n | AgreeOutside G I prs} =
      (1 - 2 * p * (1 - p)) ^ (prs.length * (n - #I)) :=
  prob_agreeOutside I hprs hI

end GraphLinear.Propagation
