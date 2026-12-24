import GraphLinear.Propagation.Half

/-!
# The tests of a fixed record of lem::half

propagation lem::half, step 3. Let `prs` be a pairing whose endpoints lie in `P`. A test is a
pair `(xy, z)` with `xy` a pair of `prs` and `z ∉ P`; its block is the graph with the two
potential edges `xz` and `yz`, and it holds in `G` when both are edges of `G`. The
common-neighbour count `commonCount G prs P` is the number of tests that hold
(`commonCount_eq_card_filter`). The blocks are pairwise disjoint and have two potential edges
each, and there are at most `t n` tests for `t` pairs, so the first moment of disjoint tests
gives `Pr(commonCount ≥ s) ≤ (e t n p² / s)^s` (`half_fixed`).
-/

namespace GraphLinear.Propagation

open Finset Real GraphLinear.Random GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-! ### Pairings -/

/-- The two vertices of a pair of a pairing are distinct. -/
theorem pairing_fst_ne_snd {prs : List (Fin n × Fin n)} (h : IsPairing prs)
    {xy : Fin n × Fin n} (hxy : xy ∈ prs) : xy.1 ≠ xy.2 := by
  simpa using (List.nodup_flatMap.1 h).1 xy hxy

/-- Two pairs of a pairing with a common vertex are equal. -/
theorem pairing_eq_of_common {prs : List (Fin n × Fin n)} (h : IsPairing prs)
    {xy xy' : Fin n × Fin n} (hxy : xy ∈ prs) (hxy' : xy' ∈ prs) {u : Fin n}
    (hu : u = xy.1 ∨ u = xy.2) (hu' : u = xy'.1 ∨ u = xy'.2) : xy = xy' := by
  by_contra hne
  have : Std.Symm (Function.onFun List.Disjoint fun xy : Fin n × Fin n => [xy.1, xy.2]) :=
    ⟨fun _ _ hd => List.Disjoint.symm hd⟩
  have hd : List.Disjoint [xy.1, xy.2] [xy'.1, xy'.2] :=
    (List.nodup_flatMap.1 h).2.forall hxy hxy' hne
  exact hd (by simpa using hu) (by simpa using hu')

/-- The pairs of a pairing are distinct. -/
theorem pairing_nodup {prs : List (Fin n × Fin n)} (h : IsPairing prs) : prs.Nodup :=
  (List.nodup_flatMap.1 h).2.imp fun {a b} hd hab => hd (a := a.1) (by simp) (by simp [hab])

/-! ### The tests -/

/-- The block of the test `(xy, z)`: the graph with the two potential edges `xz` and `yz`. -/
def commonBlock (i : (Fin n × Fin n) × Fin n) : Graph n :=
  SimpleGraph.fromEdgeSet {s(i.1.1, i.2), s(i.1.2, i.2)}

/-- The tests of a record: a pair of `prs` and a vertex outside `P`. -/
def commonTests (prs : List (Fin n × Fin n)) (P : Finset (Fin n)) :
    Finset ((Fin n × Fin n) × Fin n) :=
  prs.toFinset ×ˢ (univ \ P)

/-- The block of a test is contained in `G` exactly when both potential edges are edges of
`G`, provided `z` differs from both ends of the pair. -/
theorem commonBlock_le_iff {G : Graph n} {i : (Fin n × Fin n) × Fin n} (h1 : i.1.1 ≠ i.2)
    (h2 : i.1.2 ≠ i.2) : commonBlock i ≤ G ↔ G.Adj i.1.1 i.2 ∧ G.Adj i.1.2 i.2 := by
  rw [commonBlock, SimpleGraph.fromEdgeSet_le]
  constructor
  · intro h
    refine ⟨(G.mem_edgeSet).1 (h ⟨Or.inl rfl, ?_⟩), (G.mem_edgeSet).1 (h ⟨Or.inr rfl, ?_⟩)⟩
    · simpa using h1
    · simpa using h2
  · rintro ⟨ha1, ha2⟩ e ⟨he, -⟩
    rcases he with rfl | rfl
    · exact ha1
    · exact ha2

/-- The common-neighbour count is the number of tests whose block is contained in `G`. -/
theorem commonCount_eq_card_filter (G : Graph n) {prs : List (Fin n × Fin n)}
    (hprs : IsPairing prs) {P : Finset (Fin n)} (hP : ∀ xy ∈ prs, xy.1 ∈ P ∧ xy.2 ∈ P) :
    commonCount G prs P = #((commonTests prs P).filter fun i => commonBlock i ≤ G) := by
  rw [commonCount, ← List.sum_toFinset _ (pairing_nodup hprs), commonTests, card_filter,
    sum_product]
  refine sum_congr rfl fun xy hxy => ?_
  rw [card_filter]
  refine sum_congr rfl fun z hz => ?_
  have hzP : z ∉ P := (mem_sdiff.1 hz).2
  have hP' := hP xy (List.mem_toFinset.1 hxy)
  have h1 : xy.1 ≠ z := fun h => hzP (h ▸ hP'.1)
  have h2 : xy.2 ≠ z := fun h => hzP (h ▸ hP'.2)
  exact if_congr (commonBlock_le_iff (i := (xy, z)) h1 h2).symm rfl rfl

/-- The block of a test has two potential edges. -/
theorem ncard_commonBlock {i : (Fin n × Fin n) × Fin n} (h12 : i.1.1 ≠ i.1.2)
    (h1 : i.1.1 ≠ i.2) (h2 : i.1.2 ≠ i.2) : (commonBlock i).edgeSet.ncard = 2 := by
  rw [commonBlock, SimpleGraph.edgeSet_fromEdgeSet]
  have hd : ({s(i.1.1, i.2), s(i.1.2, i.2)} : Set (Sym2 (Fin n))) \ Sym2.diagSet =
      {s(i.1.1, i.2), s(i.1.2, i.2)} := by
    refine Set.ext fun e => ⟨fun he => he.1, fun he => ⟨he, ?_⟩⟩
    rcases he with rfl | rfl
    · simpa using h1
    · simpa using h2
  rw [hd, Set.ncard_pair]
  intro h
  rcases Sym2.eq_iff.1 h with ⟨h', -⟩ | ⟨h', -⟩
  · exact h12 h'
  · exact h1 h'

/-- An edge of the block of a test joins `z` to an end of the pair. -/
theorem mem_edgeSet_commonBlock {i : (Fin n × Fin n) × Fin n} {e : Sym2 (Fin n)}
    (he : e ∈ (commonBlock i).edgeSet) :
    ∃ u, (u = i.1.1 ∨ u = i.1.2) ∧ e = s(u, i.2) := by
  rw [commonBlock, SimpleGraph.edgeSet_fromEdgeSet] at he
  rcases he.1 with rfl | rfl
  · exact ⟨_, Or.inl rfl, rfl⟩
  · exact ⟨_, Or.inr rfl, rfl⟩

/-- The blocks of the tests of a record are pairwise disjoint. -/
theorem pairwiseDisjoint_commonBlock {prs : List (Fin n × Fin n)} (hprs : IsPairing prs)
    {P : Finset (Fin n)} (hP : ∀ xy ∈ prs, xy.1 ∈ P ∧ xy.2 ∈ P) :
    ((commonTests prs P : Finset _) : Set ((Fin n × Fin n) × Fin n)).PairwiseDisjoint
      commonBlock := by
  intro i hi j hj hij
  simp only [commonTests, mem_coe, mem_product, List.mem_toFinset, mem_sdiff, mem_univ,
    true_and] at hi hj
  rw [Function.onFun, ← SimpleGraph.disjoint_edgeSet, Set.disjoint_left]
  intro e he he'
  obtain ⟨u, hu, rfl⟩ := mem_edgeSet_commonBlock he
  obtain ⟨u', hu', he'⟩ := mem_edgeSet_commonBlock he'
  have huP : u ∈ P := by rcases hu with rfl | rfl <;> simp [hP _ hi.1]
  have huP' : u' ∈ P := by rcases hu' with rfl | rfl <;> simp [hP _ hj.1]
  rcases Sym2.eq_iff.1 he' with ⟨rfl, hz⟩ | ⟨h, -⟩
  · exact hij (Prod.ext (pairing_eq_of_common hprs hi.1 hj.1 hu hu') hz)
  · exact hj.2 (h ▸ huP)

/-- There are at most `t n` tests for `t` pairs. -/
theorem card_commonTests_le (prs : List (Fin n × Fin n)) (P : Finset (Fin n)) :
    #(commonTests prs P) ≤ prs.length * n := by
  rw [commonTests, card_product]
  refine Nat.mul_le_mul (List.toFinset_card_le prs) ?_
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

/-! ### The probability of a fixed record -/

/-- propagation lem::half, step 3: for a pairing `prs` of `t` pairs with its endpoints in `P`,
the probability that the pairs have at least `s` common neighbours outside `P`, counted with
multiplicity, is at most `(e t n p² / s)^s`. -/
theorem half_fixed {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Finset (Fin n))
    {prs : List (Fin n × Fin n)} (hprs : IsPairing prs) (hP : ∀ xy ∈ prs, xy.1 ∈ P ∧ xy.2 ∈ P)
    (s : ℕ) :
    prob n p {G : Graph n | s ≤ commonCount G prs P} ≤
      (exp 1 * ((prs.length * n : ℕ) : ℝ) * p ^ 2 / s) ^ s := by
  have hset : {G : Graph n | s ≤ commonCount G prs P} =
      {G | s ≤ #((commonTests prs P).filter fun i => commonBlock i ≤ G)} := by
    ext G
    show s ≤ _ ↔ s ≤ _
    rw [commonCount_eq_card_filter G hprs hP]
  have hr : ∀ i ∈ commonTests prs P, (commonBlock i).edgeSet.ncard = 2 := by
    intro i hi
    obtain ⟨hxy, hz⟩ := mem_product.1 hi
    have hxy' := List.mem_toFinset.1 hxy
    have hzP : i.2 ∉ P := (mem_sdiff.1 hz).2
    have hP' := hP _ hxy'
    exact ncard_commonBlock (pairing_fst_ne_snd hprs hxy') (fun h => hzP (h ▸ hP'.1))
      (fun h => hzP (h ▸ hP'.2))
  rw [hset]
  refine (prob_le_card_tests_exp hp0 hp1 _ _ (pairwiseDisjoint_commonBlock hprs hP) hr s).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ s
  have hT : ((#(commonTests prs P) : ℕ) : ℝ) ≤ ((prs.length * n : ℕ) : ℝ) :=
    Nat.cast_le.2 (card_commonTests_le prs P)
  gcongr

end GraphLinear.Propagation
