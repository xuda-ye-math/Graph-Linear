import GraphLinear.Trials.Product
import GraphLinear.Random.Indep
import GraphLinear.Random.Blocks
import GraphLinear.Random.Signed

/-!
# The bridge between graphs and bit vectors

The graphs on `[n]` are the outcomes of the trials indexed by the pairs of distinct vertices
(`Random.Pair n`, `Random.bitsEquiv`), and `hetProb pe` is `Trials.prob` with the rates `pe`
(`hetProb_eq_prob`). Every tool for trials therefore applies to independent edges with
individual probabilities, and with one rate to `G(n, p)` and to the flip laws. A function of
the graph determined by a block of pairs is a function of the trials of the block
(`determinedBy_iff_detBy`); hence events determined by pairwise disjoint blocks are independent
(`hetProb_biInter_of_disjoint`), and the edges are mutually independent under `indep`
(`indep_iIndepFun`, a sanity theorem of the law).
-/

namespace GraphLinear

open Finset

namespace Random

open MeasureTheory unitInterval
open scoped ENNReal

variable {n : ℕ}

/-- The pairs of distinct vertices as an index type. -/
abbrev Pair (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

open Classical in
/-- The bit vector of a graph. -/
noncomputable def toBits (G : Graph n) : Pair n → Bool := fun e => decide (e.1 ∈ G.edgeSet)

/-- The graph of a bit vector. -/
def ofBits (x : Pair n → Bool) : Graph n :=
  SimpleGraph.fromEdgeSet {e | ∃ h : ¬ e.IsDiag, x ⟨e, h⟩ = true}

theorem mem_edgeSet_ofBits (x : Pair n → Bool) (e : Pair n) :
    e.1 ∈ (ofBits x).edgeSet ↔ x e = true := by
  rw [ofBits, SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · rintro ⟨⟨h, hx⟩, -⟩
    exact hx
  · intro hx
    exact ⟨⟨e.2, hx⟩, e.2⟩

theorem toBits_ofBits (x : Pair n → Bool) : toBits (ofBits x) = x := by
  funext e
  simp [toBits, mem_edgeSet_ofBits]

theorem ofBits_toBits (G : Graph n) : ofBits (toBits G) = G := by
  ext a b
  constructor
  · intro h
    have hab : a ≠ b := (ofBits (toBits G)).ne_of_adj h
    have := (mem_edgeSet_ofBits (toBits G) ⟨s(a, b), by simpa using hab⟩).1 h
    simpa [toBits] using this
  · intro h
    have hab : a ≠ b := G.ne_of_adj h
    exact (mem_edgeSet_ofBits (toBits G) ⟨s(a, b), by simpa using hab⟩).2
      (by simpa [toBits] using h)

/-- Graphs on `[n]` and bit vectors on the pairs of distinct vertices. -/
noncomputable def bitsEquiv : Graph n ≃ (Pair n → Bool) :=
  ⟨toBits, ofBits, ofBits_toBits, toBits_ofBits⟩

/-- The weight of a graph under independent edges is the weight of its bit vector. -/
theorem hetWeight_eq_weight (pe : Sym2 (Fin n) → ℝ) (G : Graph n) :
    hetWeight pe G = Trials.weight (fun e : Pair n => pe e.1) (toBits G) := by
  classical
  unfold hetWeight Trials.weight
  rw [Finset.prod_subtype (vertexPairs n) (p := fun e => ¬ e.IsDiag)
    (fun e => by simp [vertexPairs])]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp [toBits]

/-- `hetProb` is the probability of the trials indexed by the pairs. -/
theorem hetProb_eq_prob (pe : Sym2 (Fin n) → ℝ) (S : Set (Graph n)) :
    hetProb pe S = Trials.prob (fun e : Pair n => pe e.1) {x | ofBits x ∈ S} := by
  unfold hetProb Trials.prob wprob
  refine Fintype.sum_equiv bitsEquiv _ _ fun G => ?_
  rw [hetWeight_eq_weight]
  have h : ofBits (bitsEquiv G) = G := ofBits_toBits G
  have h2 : (bitsEquiv G : Pair n → Bool) = toBits G := rfl
  rw [h2]
  by_cases hG : G ∈ S <;> simp [hG, ofBits_toBits]

/-- `hetExpect` is the expectation of the trials indexed by the pairs. -/
theorem hetExpect_eq_expect (pe : Sym2 (Fin n) → ℝ) (g : Graph n → ℝ) :
    hetExpect pe g = Trials.expect (fun e : Pair n => pe e.1) (fun x => g (ofBits x)) := by
  unfold hetExpect Trials.expect wexpect
  refine Fintype.sum_equiv bitsEquiv _ _ fun G => ?_
  rw [hetWeight_eq_weight]
  have h2 : (bitsEquiv G : Pair n → Bool) = toBits G := rfl
  rw [h2]
  simp only [ofBits_toBits]

theorem isRates_of_isProbs {pe : Sym2 (Fin n) → ℝ} (h : IsProbs pe) :
    Trials.IsRates (fun e : Pair n => pe e.1) := fun e => h e.1 e.2

/-- The trials of a block of pairs. -/
def blockBits (K : Graph n) : Set (Pair n) := {e | e.1 ∈ K.edgeSet}

/-- A function of the graph is determined by a block of pairs iff, as a function of the bit
vector, it depends only on the trials of the block. -/
theorem determinedBy_iff_detBy {β : Type*} (K : Graph n) (f : Graph n → β) :
    DeterminedBy K f ↔ Trials.DetBy (blockBits K) (fun x => f (ofBits x)) := by
  classical
  constructor
  · intro hf x y hxy
    refine hf _ _ ?_
    ext a b
    simp only [SimpleGraph.inf_adj]
    refine and_congr_left fun hK => ?_
    have hab : a ≠ b := K.ne_of_adj hK
    have hd : ¬ (s(a, b) : Sym2 (Fin n)).IsDiag := by simpa using hab
    have h1 : (ofBits x).Adj a b ↔ x ⟨s(a, b), hd⟩ = true := mem_edgeSet_ofBits x ⟨s(a, b), hd⟩
    have h2 : (ofBits y).Adj a b ↔ y ⟨s(a, b), hd⟩ = true := mem_edgeSet_ofBits y ⟨s(a, b), hd⟩
    have h3 : x ⟨s(a, b), hd⟩ = y ⟨s(a, b), hd⟩ :=
      hxy _ (show s(a, b) ∈ K.edgeSet from hK)
    rw [h1, h2, h3]
  · intro hd G H hGH
    have hagree : ∀ e ∈ blockBits K, toBits G e = toBits H e := by
      intro e he
      have he' : e.1 ∈ K.edgeSet := he
      have h1 : e.1 ∈ (G ⊓ K).edgeSet ↔ e.1 ∈ (H ⊓ K).edgeSet := by rw [hGH]
      rw [SimpleGraph.edgeSet_inf, SimpleGraph.edgeSet_inf] at h1
      have h2 : e.1 ∈ G.edgeSet ↔ e.1 ∈ H.edgeSet :=
        ⟨fun hG => (h1.1 ⟨hG, he'⟩).1, fun hH => (h1.2 ⟨hH, he'⟩).1⟩
      unfold toBits
      exact decide_eq_decide.2 h2
    have h := hd (toBits G) (toBits H) hagree
    simpa only [ofBits_toBits] using h

/-- The product formula for blocks: events determined by pairwise disjoint blocks of pairs
are independent under independent edges. Extends `prob_biInter_of_disjoint`
(`Random/Blocks.lean`) to individual probabilities; proved from the product formula for trials
(`Trials.prob_biInter_of_disjoint`) through the bridge. -/
theorem hetProb_biInter_of_disjoint {ι : Type*} (pe : Sym2 (Fin n) → ℝ) (s : Finset ι)
    (Q : ι → Graph n) (hQ : (s : Set ι).Pairwise fun i j => Disjoint (Q i) (Q j))
    (S : ι → Set (Graph n)) (hS : ∀ i ∈ s, DeterminedBy (Q i) (· ∈ S i)) :
    hetProb pe (⋂ i ∈ s, S i) = ∏ i ∈ s, hetProb pe (S i) := by
  have hB : (s : Set ι).PairwiseDisjoint fun i => blockBits (Q i) := by
    intro i hi j hj hij
    have hd := hQ hi hj hij
    show Disjoint (blockBits (Q i)) (blockBits (Q j))
    rw [Set.disjoint_left]
    intro e h1 h2
    exact Set.disjoint_left.1 (SimpleGraph.disjoint_edgeSet.2 hd) h1 h2
  have h := Trials.prob_biInter_of_disjoint (fun e : Pair n => pe e.1) s (fun i => blockBits (Q i))
    hB (fun i => {x | ofBits x ∈ S i})
    (fun i hi => (determinedBy_iff_detBy (Q i) (· ∈ S i)).1 (hS i hi))
  have e1 : {x : Pair n → Bool | ofBits x ∈ ⋂ i ∈ s, S i} = ⋂ i ∈ s, {x | ofBits x ∈ S i} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hetProb_eq_prob, e1, h]
  exact Finset.prod_congr rfl fun i _ => (hetProb_eq_prob pe (S i)).symm

/-- Sanity: functions of the graph determined by pairwise disjoint blocks of pairs are
independent under `indep`. With this the tails of `Random/Chernoff.lean` (`lower_tail_count`,
`upper_tail_count`) apply to `indep n pe` as they do to `gnp n p`. -/
theorem indep_iIndepFun_of_determinedBy (pe : Sym2 (Fin n) → I) {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (Q : ι → Graph n)
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j)) (f : ∀ i, Graph n → β i)
    (hf : ∀ i, DeterminedBy (Q i) (f i)) : ProbabilityTheory.iIndepFun f (indep n pe) := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  rw [indep_apply, hetProb_biInter_of_disjoint _ S Q (hQ.set_pairwise _)
    (fun i => f i ⁻¹' sets i) (fun i _ G H h => by simp only [Set.mem_preimage, hf i G H h]),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hetProb_nonneg (isProbs_unit pe) _)]
  exact Finset.prod_congr rfl fun i _ => (indep_apply _ _).symm

/-- Sanity: the edge indicators are mutually independent under `indep`. -/
theorem indep_iIndepFun (pe : Sym2 (Fin n) → I) :
    ProbabilityTheory.iIndepFun (fun (e : Sym2 (Fin n)) (G : Graph n) => e ∈ G.edgeSet)
      (indep n pe) :=
  indep_iIndepFun_of_determinedBy pe (fun e => SimpleGraph.fromEdgeSet {e})
    (fun _ _ h => disjoint_fromEdgeSet_singleton h) _ determinedBy_mem_edgeSet

open Classical in
/-- The signed count of a block after flips: `T ∆ F` has the signed count of `T` plus the
signed count of `F` with the signs reversed on the edges of `T`. (The general form of
`Refine.nbrCount_symmDiff`.) -/
theorem blockSum_symmDiff (K T F : Graph n) (s : Sym2 (Fin n) → ℤ) :
    blockSum K s (symmDiff T F) =
      blockSum K s T + blockSum K (fun e => if e ∈ T.edgeSet then -s e else s e) F := by
  unfold blockSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h3 := mem_edgeSet_symmDiff T F e
  by_cases h1 : e ∈ T.edgeSet <;> by_cases h2 : e ∈ F.edgeSet <;> simp_all

end Random

end GraphLinear
