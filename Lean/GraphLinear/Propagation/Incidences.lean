import GraphLinear.Propagation.Active
import GraphLinear.Propagation.Half

/-!
# Many common neighbours of the pairs

propagation lem::half, step 2 (deterministic, on the good event of lem::internal). Let `B` be
the auxiliary core, `a = |B ∩ S_{i+1}| > L` with `|B ∩ S_i| < 2a`, and let `t` vertex-disjoint
pairs `(x, y)` of the same colour in `S_{i+1}` with `x ∈ B` and `a ≤ 3t ≤ 3a` be given. Put
`I = B ∩ S_i` and `P = I ∪ endpoints`. Then `|P| ≤ |I| + t < 3a` and `a ≤ δ n`, so `P` spans
`e < k a / 24` edges. Each `x` has at least `k` neighbours in `B`; those outside `P` lie outside
`S_i` and are therefore common neighbours of `x` and `y` (`rows_agree_step`), and those inside
`P` number in total at most `2 e` (the handshake identity inside `P`). Hence the pairs have at
least `t k - 2 e ≥ k a / 4` common neighbours outside `P`, counted with multiplicity.
-/

namespace GraphLinear.Propagation

open Finset Scales GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- Adjacency in the graph of the edges of `G` inside `X`. -/
theorem adj_inf_crossBlock_self {G : Graph n} {X : Finset (Fin n)} {u w : Fin n} :
    (G ⊓ crossBlock X X).Adj u w ↔ G.Adj u w ∧ u ∈ X ∧ w ∈ X := by
  rw [SimpleGraph.inf_adj, crossBlock, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨h, ⟨a, ha, c, hc, he⟩, -⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h, ha, hc⟩
    · exact ⟨h, hc, ha⟩
  · rintro ⟨h, hu, hw⟩
    exact ⟨h, ⟨u, hu, w, hw, rfl⟩, h.ne⟩

/-- The handshake identity inside `X`: the numbers of neighbours inside `X` of the vertices of
`X` sum to twice the number of edges inside `X`. -/
theorem sum_degIn_self (G : Graph n) (X : Finset (Fin n)) :
    ∑ v ∈ X, Decomp.degIn G X v = 2 * spanCount G X := by
  have hdeg : ∀ v, (G ⊓ crossBlock X X).degree v = if v ∈ X then Decomp.degIn G X v else 0 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hv
    · unfold Decomp.degIn
      congr 1
      ext w
      simp only [SimpleGraph.mem_neighborFinset, mem_inter, adj_inf_crossBlock_self, hv,
        true_and]
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, adj_inf_crossBlock_self] at hw
      exact hv hw.2.1
  have h1 : ∑ v ∈ X, Decomp.degIn G X v = ∑ v, (G ⊓ crossBlock X X).degree v := by
    simp_rw [hdeg]
    rw [sum_ite_mem, univ_inter]
  rw [h1, (G ⊓ crossBlock X X).sum_degrees_eq_twice_card_edges, spanCount,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  congr
  exact Subsingleton.elim _ _

/-- One pair: if every neighbour of `x` in `B` outside `P` is a neighbour of `y`, then the number
of neighbours of `x` in `B` is at most the number of neighbours of `x` in `P` plus the number of
common neighbours of `x` and `y` outside `P`. -/
theorem degIn_le_add_common (G : Graph n) {B P : Finset (Fin n)} {x y : Fin n}
    (h : ∀ z ∈ B, z ∉ P → G.Adj x z → G.Adj y z) :
    Decomp.degIn G B x ≤
      Decomp.degIn G P x + #((univ \ P).filter fun z => G.Adj x z ∧ G.Adj y z) := by
  unfold Decomp.degIn
  refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
  rw [mem_inter, SimpleGraph.mem_neighborFinset] at hz
  by_cases hzP : z ∈ P
  · exact mem_union_left _ (mem_inter.2 ⟨(G.mem_neighborFinset _ _).2 hz.1, hzP⟩)
  · exact mem_union_right _
      (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hzP⟩, hz.1, h z hz.2 hzP hz.1⟩)

/-- The first ends of a list of pairs form a sublist of its flattening. -/
theorem map_fst_sublist (prs : List (Fin n × Fin n)) :
    (prs.map Prod.fst).Sublist (prs.flatMap fun xy => [xy.1, xy.2]) := by
  induction prs with
  | nil => simp
  | cons xy prs ih =>
    rw [List.map_cons, List.flatMap_cons]
    exact (ih.cons xy.2).cons_cons xy.1

/-- A sum over the first ends of a pairing whose first ends lie in `P` is at most the sum over
`P`. -/
theorem sum_map_fst_le {prs : List (Fin n × Fin n)} (h : IsPairing prs) {P : Finset (Fin n)}
    (hP : ∀ xy ∈ prs, xy.1 ∈ P) (f : Fin n → ℕ) :
    (prs.map fun xy => f xy.1).sum ≤ ∑ v ∈ P, f v := by
  have hnd : (prs.map Prod.fst).Nodup := h.sublist (map_fst_sublist prs)
  have h1 : (prs.map fun xy => f xy.1) = (prs.map Prod.fst).map f := by
    rw [List.map_map]
    rfl
  rw [h1, ← List.sum_toFinset f hnd]
  refine sum_le_sum_of_subset fun v hv => ?_
  rw [List.mem_toFinset, List.mem_map] at hv
  obtain ⟨xy, hxy, rfl⟩ := hv
  exact hP xy hxy

/-- If every entry `xy` of a list has `k ≤ f xy + g xy`, then the length times `k` is at most the
sum of the two sums. -/
theorem length_mul_le_sum_add_sum {prs : List (Fin n × Fin n)} {k : ℕ}
    {f g : Fin n × Fin n → ℕ} (h : ∀ xy ∈ prs, k ≤ f xy + g xy) :
    prs.length * k ≤ (prs.map f).sum + (prs.map g).sum := by
  induction prs with
  | nil => simp
  | cons xy prs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := h xy (List.mem_cons.2 (Or.inl rfl))
    have h2 := ih fun xy' hxy' => h xy' (List.mem_cons_of_mem _ hxy')
    rw [Nat.add_mul, one_mul]
    omega

/-- lem::half, step 2 (`HalfSteps.incidences`): on the good event of lem::internal, the pairs of
step 1 have at least `k a / 4` common neighbours outside `P = (B ∩ S_i) ∪ endpoints`, counted
with multiplicity. -/
theorem half_incidences {n : ℕ} {G : Graph n} {c : Fin n → ℕ} {j : ℕ} {p : ℝ}
    (hc : selection G = some c) {i : ℕ} {prs : List (Fin n × Fin n)} (hprs : IsPairing prs)
    (hmem : ∀ xy ∈ prs, xy.1 ∈ auxCore G p ∩ Sset G c (i + 2) ∧ xy.2 ∈ Sset G c (i + 2) ∧
      colAt G c (i + 1) xy.1 = colAt G c (i + 1) xy.2)
    (h3 : #(auxCore G p ∩ Sset G c (i + 2)) ≤ 3 * prs.length)
    (hlen : prs.length ≤ #(auxCore G p ∩ Sset G c (i + 2)))
    (hlt : #(auxCore G p ∩ Sset G c (i + 1)) < 2 * #(auxCore G p ∩ Sset G c (i + 2)))
    (hL : L j n < #(auxCore G p ∩ Sset G c (i + 2))) (hgood : G ∉ InternalBad j n p) :
    kOf n p * #(auxCore G p ∩ Sset G c (i + 2)) ≤
      4 * commonCount G prs (auxCore G p ∩ Sset G c (i + 1) ∪ endpoints prs) := by
  set B := auxCore G p with hB
  set a := #(B ∩ Sset G c (i + 2)) with ha
  set I := B ∩ Sset G c (i + 1) with hI
  set P := I ∪ endpoints prs with hP
  set k := kOf n p with hk
  -- the first ends lie in `I`
  have hfst : ∀ xy ∈ prs, xy.1 ∈ I := fun xy hxy => by
    have h := (hmem xy hxy).1
    rw [mem_inter] at h ⊢
    exact ⟨h.1, Sset_succ_subset G c (i + 1) h.2⟩
  -- `|P| ≤ 3a`
  have hPcard : #P ≤ 3 * a := by
    have hsub : P ⊆ I ∪ (prs.map Prod.snd).toFinset := by
      intro v hv
      rcases mem_union.1 hv with hv | hv
      · exact mem_union_left _ hv
      · simp only [endpoints, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false] at hv
        obtain ⟨xy, hxy, rfl | rfl⟩ := hv
        · exact mem_union_left _ (hfst xy hxy)
        · exact mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨xy, hxy, rfl⟩))
    have h1 := card_le_card hsub
    have h2 := card_union_le I (prs.map Prod.snd).toFinset
    have h4 := List.toFinset_card_le (prs.map Prod.snd)
    rw [List.length_map] at h4
    omega
  -- `a ≤ δ n`
  have hδ : 10 ^ 10 * a ≤ n := by
    have h1 := card_Sset_le hc (k := i + 2) (by omega)
    have h2 : a ≤ #(Sset G c (i + 2)) := card_le_card inter_subset_right
    omega
  -- few edges inside `P`
  have he : 24 * spanCount G P < k * a := by
    by_contra hne
    exact hgood ⟨a, hL, hδ, P, hPcard, not_lt.1 hne⟩
  -- each pair
  have hpair : ∀ xy ∈ prs, k ≤ Decomp.degIn G P xy.1 +
      #((univ \ P).filter fun z => G.Adj xy.1 z ∧ G.Adj xy.2 z) := by
    intro xy hxy
    obtain ⟨hx, hy, hcol⟩ := hmem xy hxy
    refine (le_degIn_auxCore G p (mem_inter.1 hx).1).trans
      (degIn_le_add_common G fun z hzB hzP hxz => ?_)
    have hz : z ∉ Sset G c (i + 1) := fun hz => hzP (mem_union_left _ (mem_inter.2 ⟨hzB, hz⟩))
    exact (rows_agree_step G c i (mem_inter.1 hx).2 hy hcol z hz).1 hxz
  have hsum : prs.length * k ≤
      (prs.map fun xy => Decomp.degIn G P xy.1).sum + commonCount G prs P :=
    length_mul_le_sum_add_sum hpair
  have hdeg := sum_map_fst_le (P := P) hprs (fun xy hxy => mem_union_left _ (hfst xy hxy))
    (Decomp.degIn G P)
  have hhs := sum_degIn_self G P
  have hka : k * a ≤ 3 * (prs.length * k) :=
    calc k * a ≤ k * (3 * prs.length) := Nat.mul_le_mul_left k h3
      _ = 3 * (prs.length * k) := by ring
  omega

end GraphLinear.Propagation
