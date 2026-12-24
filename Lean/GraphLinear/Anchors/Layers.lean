import GraphLinear.Naming.SidesFacts
import GraphLinear.Random.FlipLayers
import GraphLinear.Random.IndepRange
import GraphLinear.Trials.FibreRules

/-!
# The representation by layers of bits (`anchors lem::tree`, part 1)

The elementary outcome is a family of bits on `Layer × Pair n`: auxiliary bits `ξ` of rate `α`,
a mask `μ` of rate `β`, fair bits `φ`, remaining bits `υ` of the rates
`(pe - q) / (1 - 2 q)`, `q = α + β/2 - α β`. The graph is `ξ xor (μ and φ) xor υ`. With
`α = d' / s`, `β = a / s`, `n ≤ 4 s` and `4 (d' + a) ≤ D` one has `q ≤ D / n`
(`layerBase_le`), so the rates are probabilities for every family in the range
(`isRates_rates`), and the graph has the law of independent edges with the probabilities `pe`
(`hetProb_eq_prob_rates`, an identity). The mask alone is a graph `G(n, β)` (`prob_mask`).
Adjacency in the graph of an outcome is read off the four bits of the pair
(`graphOf_adj_congr`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- The elementary outcomes: one bit for every layer and every pair of distinct vertices. -/
abbrev Bits (n : ℕ) := Layer × Pair n → Bool

/-- The graph of one layer of bits. -/
def layerGraph (l : Layer) (y : Bits n) : Graph n := ofBits fun e => y (l, e)

/-- The graph `ξ xor (μ and φ) xor υ` of an elementary outcome. -/
def graphOf (y : Bits n) : Graph n := ofBits (combine y)

/-- The rates of the layers for the edge probabilities `pe`: `α` (auxiliary), `β` (mask), `1/2`
(fair) and `(pe - q) / (1 - 2 q)` with `q = α + β/2 - α β` (remaining bits). -/
noncomputable def rates (α β : ℝ) (pe : Sym2 (Fin n) → ℝ) : Layer × Pair n → ℝ :=
  layerRates α β fun e : Pair n => templateRate (layerBase α β) pe e.1

/-- The positions of the layer `l` on the pairs of the block `K`. -/
noncomputable def layerPos (l : Layer) (K : Graph n) : Finset (Layer × Pair n) :=
  univ.filter fun z => z.1 = l ∧ z.2.1 ∈ K.edgeSet

theorem mem_layerPos {l : Layer} {K : Graph n} {z : Layer × Pair n} :
    z ∈ layerPos l K ↔ z.1 = l ∧ z.2.1 ∈ K.edgeSet := by
  simp [layerPos]

@[simp] theorem rates_aux (α β : ℝ) (pe : Sym2 (Fin n) → ℝ) (e : Pair n) :
    rates α β pe (Layer.aux, e) = α := rfl

@[simp] theorem rates_mask (α β : ℝ) (pe : Sym2 (Fin n) → ℝ) (e : Pair n) :
    rates α β pe (Layer.mask, e) = β := rfl

@[simp] theorem rates_fair (α β : ℝ) (pe : Sym2 (Fin n) → ℝ) (e : Pair n) :
    rates α β pe (Layer.fair, e) = 1 / 2 := rfl

/-- **`lem::tree` part 1, the rates are probabilities**: for a family in the range
`[D / n, 1 - D / n]`, layer rates `α, β ∈ [0, 1]` and `q = α + β/2 - α β ≤ D / n`, `q < 1/2`. -/
theorem isRates_rates {D α β : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe)
    (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1) (hq : layerBase α β ≤ D / n)
    (hq2 : layerBase α β < 1 / 2) : IsRates (rates α β pe) :=
  isRates_layerRates hα hβ fun e => templateRate_mem_Icc hq2 (h.flip hq e.1 e.2)

/-- `lem::tree` part 1, "`q ≤ (d' + a) / s ≤ D / n`": the rate of `ξ xor (μ and φ)` for
`α = d' / s`, `β = a / s`, `n ≤ 4 s` and `4 (d' + a) ≤ D`. -/
theorem layerBase_le {D d' a s : ℝ} (hd : 0 ≤ d') (ha : 0 ≤ a) (hs : 0 < s) (h0 : 1 ≤ n)
    (hn : (n : ℝ) ≤ 4 * s) (hD : 4 * (d' + a) ≤ D) : layerBase (d' / s) (a / s) ≤ D / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h0
  have h1 : layerBase (d' / s) (a / s) ≤ (d' + a) / s := by
    unfold layerBase
    have h2 : 0 ≤ d' / s * (a / s) := mul_nonneg (div_nonneg hd hs.le) (div_nonneg ha hs.le)
    have h3 : a / s / 2 ≤ a / s := by linarith [div_nonneg ha hs.le]
    rw [add_div]
    linarith
  refine h1.trans ?_
  rw [div_le_div_iff₀ hs hn0]
  have h4 : 0 ≤ d' + a := add_nonneg hd ha
  nlinarith

/-- **The representation by layers** (`lem::tree` part 1; the library's
`Random.hetProb_eq_layers`): the graph of the elementary outcome has the law of independent
edges with the probabilities `pe`. An identity; every term of a union bound may use its own
`α`, `β`. -/
theorem hetProb_eq_prob_rates {α β : ℝ} (hq : 2 * layerBase α β ≠ 1) (pe : Sym2 (Fin n) → ℝ)
    (S : Set (Graph n)) :
    hetProb pe S = Trials.prob (rates α β pe) {y | graphOf y ∈ S} :=
  hetProb_eq_layers hq pe S

/-- The mask is a layer of independent bits of rate `β`: the marginal of the layers on the
mask. -/
theorem prob_mask_bits {ι : Type*} [Fintype ι] [DecidableEq ι] (α β : ℝ) (u : ι → ℝ)
    (T : Set (ι → Bool)) :
    Trials.prob (layerRates α β u) {y | (fun i => y (Layer.mask, i)) ∈ T} =
      Trials.prob (fun _ => β) T := by
  unfold Trials.prob wprob
  rw [Fintype.sum_equiv Layer.splitEquiv _ (fun t => weight (fun _ => α) t.2.1 *
      weight (fun _ => β) t.2.2.1 * weight (fun _ => (1 : ℝ) / 2) t.2.2.2 * weight u t.1 *
        T.indicator 1 t.2.2.1) ?_]
  · simp only [Fintype.sum_prod_type]
    have e : ∀ (r a m f : ι → Bool), weight (fun _ => α) a * weight (fun _ => β) m *
        weight (fun _ => (1 : ℝ) / 2) f * weight u r * T.indicator 1 m =
          weight u r * (weight (fun _ => α) a * ((weight (fun _ => β) m * T.indicator 1 m) *
            weight (fun _ => (1 : ℝ) / 2) f)) := by
      intro r a m f
      ring
    simp_rw [e, ← Finset.mul_sum, Trials.sum_weight, mul_one, ← Finset.sum_mul,
      Trials.sum_weight, one_mul]
  · intro y
    rw [Layer.weight_rates,
      indicator_preimage (fun y : Layer × ι → Bool => fun i => y (Layer.mask, i)) T]
    rfl

/-- The mask of the elementary outcome is a graph `G(n, β)`. -/
theorem prob_mask (α β : ℝ) (pe : Sym2 (Fin n) → ℝ) (M : Set (Graph n)) :
    Trials.prob (rates α β pe) {y | layerGraph Layer.mask y ∈ M} = hetProb (fun _ => β) M := by
  rw [hetProb_eq_prob]
  exact prob_mask_bits α β _ {x | ofBits x ∈ M}

/-- Adjacency in the block of the pairs between `T` and `S`. -/
theorem crossBlock_adj_iff {T S : Finset (Fin n)} {u w : Fin n} :
    (crossBlock T S).Adj u w ↔ ((u ∈ T ∧ w ∈ S) ∨ (w ∈ T ∧ u ∈ S)) ∧ u ≠ w := by
  rw [crossBlock, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨a, ha, c, hc, he⟩, hne⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl ⟨ha, hc⟩, hne⟩
    · exact ⟨Or.inr ⟨ha, hc⟩, hne⟩
  · rintro ⟨⟨hu, hw⟩ | ⟨hw, hu⟩, hne⟩
    · exact ⟨⟨u, hu, w, hw, rfl⟩, hne⟩
    · exact ⟨⟨w, hw, u, hu, Sym2.eq_swap⟩, hne⟩

/-- The ends of a pair inside `W` lie in `W`. -/
theorem mem_of_mem_crossBlock_self {W : Finset (Fin n)} {e : Sym2 (Fin n)}
    (h : e ∈ (crossBlock W W).edgeSet) : ∀ u ∈ e, u ∈ W := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, crossBlock_adj_iff] at h
    intro u hu
    rcases Sym2.mem_iff.1 hu with rfl | rfl
    · rcases h.1 with h1 | h1
      · exact h1.1
      · exact h1.2
    · rcases h.1 with h1 | h1
      · exact h1.2
      · exact h1.1

/-- A pair between `T` and `X` has an end in `X`. -/
theorem exists_mem_of_mem_crossBlock {T X : Finset (Fin n)} {e : Sym2 (Fin n)}
    (h : e ∈ (crossBlock T X).edgeSet) : ∃ u ∈ e, u ∈ X := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, crossBlock_adj_iff] at h
    rcases h.1 with h1 | h1
    · exact ⟨b, Sym2.mem_mk_right a b, h1.2⟩
    · exact ⟨a, Sym2.mem_mk_left a b, h1.2⟩

/-- The number of neighbours in `S` is read off the adjacencies to `S`. -/
theorem nbrCount_congr_adj {G G' : Graph n} {S : Finset (Fin n)} {v : Fin n}
    (h : ∀ u ∈ S, (G.Adj v u ↔ G'.Adj v u)) : nbrCount G S v = nbrCount G' S v := by
  unfold nbrCount
  congr 1
  exact Finset.filter_congr h

/-- The adjacency of two vertices in the graph of an outcome is read off the four bits of
their pair. -/
theorem graphOf_adj_congr {y y' : Bits n} {u v : Fin n}
    (h : ∀ (l : Layer) (e : Pair n), e.1 = s(u, v) → y (l, e) = y' (l, e)) :
    (graphOf y).Adj u v ↔ (graphOf y').Adj u v := by
  by_cases huv : u = v
  · subst huv
    simp
  · have hd : ¬ (s(u, v)).IsDiag := by simpa using huv
    have e : combine y ⟨s(u, v), hd⟩ = combine y' ⟨s(u, v), hd⟩ := by
      simp only [combine]
      rw [h Layer.aux ⟨s(u, v), hd⟩ rfl, h Layer.mask ⟨s(u, v), hd⟩ rfl,
        h Layer.fair ⟨s(u, v), hd⟩ rfl, h Layer.rest ⟨s(u, v), hd⟩ rfl]
    have h1 := mem_edgeSet_ofBits (combine y) ⟨s(u, v), hd⟩
    have h2 := mem_edgeSet_ofBits (combine y') ⟨s(u, v), hd⟩
    rw [e] at h1
    exact h1.trans h2.symm

/-- Two graphs with the same pairs in a block have the same adjacency on the block. -/
theorem adj_iff_of_inf_eq {G H L : Graph n} (h : G ⊓ L = H ⊓ L) {u w : Fin n}
    (hL : L.Adj u w) : G.Adj u w ↔ H.Adj u w := by
  constructor
  · intro hG
    have h1 : (G ⊓ L).Adj u w := ⟨hG, hL⟩
    rw [h] at h1
    exact h1.1
  · intro hH
    have h1 : (H ⊓ L).Adj u w := ⟨hH, hL⟩
    rw [← h] at h1
    exact h1.1

/-- The degree is the number of neighbours in a set plus the number in its complement. -/
theorem nbrCount_add_compl (G : Graph n) (X : Finset (Fin n)) (v : Fin n) :
    nbrCount G X v + nbrCount G Xᶜ v = deg G v := by
  unfold nbrCount
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right),
    ← Finset.filter_union, Finset.union_compl]
  rfl

end Anchors

end GraphLinear
