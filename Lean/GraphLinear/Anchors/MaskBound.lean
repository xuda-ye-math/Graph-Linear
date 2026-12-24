import GraphLinear.Anchors.Mask
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Two counting facts of the mask (`anchors lem::tree`, `lem::parities`)

The pairs between two disjoint sets are all unmasked with probability `(1 - β)^(|X| |Y|)`, for
every real `β` (`prob_no_pair`; `lem::tree` part 1, step T1a). At most `exp (s H(α))` subsets of
a set of `s` elements have at most `α s` elements, for `0 < α ≤ 1/2`
(`card_small_subsets_le`; `lem::parities`, step P3): the binomial masses at the parameter `α`
sum to `1`, and each subset with at most `α s` elements has mass at least `exp (-s H(α))`.
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random

variable {n : ℕ}

namespace MaskBound

/-- The trial of the pair `s(a, b)`, as a set of trial indices (empty on the diagonal). -/
def pairSet (k : Fin n × Fin n) : Set (Pair n) := {e | e.1 = s(k.1, k.2)}

/-- The event that the trial of the pair `s(a, b)` fails. -/
def offEv (k : Fin n × Fin n) : Set (Pair n → Bool) :=
  {z | ∀ e : Pair n, e.1 = s(k.1, k.2) → z e = false}

theorem offEv_detBy (k : Fin n × Fin n) : DetBy (pairSet k) (· ∈ offEv k) := by
  intro x y hxy
  apply propext
  constructor
  · intro hx e he
    rw [← hxy e he]
    exact hx e he
  · intro hy e he
    rw [hxy e he]
    exact hy e he

/-- The pair of two distinct vertices fails with probability `1 - β`. -/
theorem prob_offEv (β : ℝ) {k : Fin n × Fin n} (hk : k.1 ≠ k.2) :
    Trials.prob (fun _ : Pair n => β) (offEv k) = 1 - β := by
  let e₀ : Pair n := ⟨s(k.1, k.2), by simpa using hk⟩
  have h : offEv k = {z | z e₀ = true}ᶜ := by
    ext z
    simp only [offEv, Set.mem_ofPred_eq, Set.mem_compl_iff, Bool.not_eq_true]
    constructor
    · intro hz
      exact hz e₀ rfl
    · intro hz e he
      have : e = e₀ := Subtype.ext he
      rw [this]
      exact hz
  rw [h, Trials.prob_compl, Trials.prob_coord]

/-- The pairs `s(x, y)`, `x ∈ X`, `y ∈ Y`, are pairwise distinct for disjoint `X` and `Y`. -/
theorem pairwiseDisjoint_pairSet {X Y : Finset (Fin n)} (hXY : Disjoint X Y) :
    ((X ×ˢ Y : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)).PairwiseDisjoint pairSet := by
  intro k hk k' hk' hne
  rw [Function.onFun, Set.disjoint_left]
  intro e he he'
  simp only [pairSet, Set.mem_ofPred_eq] at he he'
  rw [he] at he'
  simp only [coe_product, Set.mem_prod, mem_coe] at hk hk'
  rcases Sym2.eq_iff.1 he' with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact hne (Prod.ext h1 h2)
  · exact Finset.disjoint_left.1 hXY hk.1 (by rw [h1]; exact hk'.2)

end MaskBound

open MaskBound in
/-- `lem::tree` part 1, step T1a: the pairs between two disjoint sets are all unmasked with
probability `(1 - β)^(|X| |Y|)`. -/
theorem prob_no_pair (β : ℝ) {X Y : Finset (Fin n)} (hXY : Disjoint X Y) :
    hetProb (fun _ : Sym2 (Fin n) => β) {M | ∀ x ∈ X, ∀ y ∈ Y, ¬ M.Adj x y} =
      (1 - β) ^ (#X * #Y) := by
  rw [hetProb_eq_prob]
  have hset : {z : Pair n → Bool | ofBits z ∈ {M : Graph n | ∀ x ∈ X, ∀ y ∈ Y, ¬ M.Adj x y}} =
      ⋂ k ∈ X ×ˢ Y, offEv k := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_product]
    constructor
    · intro hz k hk e he
      have hadj : ¬ (ofBits z).Adj k.1 k.2 := hz k.1 hk.1 k.2 hk.2
      rw [← SimpleGraph.mem_edgeSet, ← he, mem_edgeSet_ofBits] at hadj
      simpa using hadj
    · intro hz x hx y hy hadj
      have hne : x ≠ y := (ofBits z).ne_of_adj hadj
      let e : Pair n := ⟨s(x, y), by simpa using hne⟩
      have h1 : z e = true := by
        rw [← mem_edgeSet_ofBits]
        exact hadj
      have h2 : z e = false := hz (x, y) ⟨hx, hy⟩ e rfl
      rw [h1] at h2
      exact Bool.noConfusion h2
  rw [hset, prob_biInter_of_disjoint _ (X ×ˢ Y) pairSet (pairwiseDisjoint_pairSet hXY) offEv
    fun k _ => offEv_detBy k]
  rw [Finset.prod_congr rfl fun k hk => prob_offEv β (k := k) fun h =>
    Finset.disjoint_left.1 hXY (mem_product.1 hk).1 (h ▸ (mem_product.1 hk).2)]
  rw [prod_const, card_product]

namespace MaskBound

/-- The binomial mass of a subset with at most `α s` elements is at least `exp (-s H(α))`. -/
theorem exp_neg_le_mass {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1 / 2) {s j : ℕ}
    (hj : (j : ℝ) ≤ α * s) (hjs : j ≤ s) :
    Real.exp (-(s * Real.binEntropy α)) ≤ α ^ j * (1 - α) ^ (s - j) := by
  have hb : 0 < 1 - α := by linarith
  have hlog : Real.log α ≤ Real.log (1 - α) := Real.log_le_log h0 (by linarith)
  have e : α ^ j * (1 - α) ^ (s - j) =
      Real.exp (j * Real.log α + ((s : ℝ) - j) * Real.log (1 - α)) := by
    rw [Real.exp_add, ← Nat.cast_sub hjs, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log h0,
      Real.exp_log hb]
  rw [e, Real.exp_le_exp, Real.binEntropy, Real.log_inv, Real.log_inv]
  have hd : (j : ℝ) * (Real.log α - Real.log (1 - α)) ≥
      α * s * (Real.log α - Real.log (1 - α)) :=
    mul_le_mul_of_nonpos_right hj (by linarith)
  nlinarith [hd]

end MaskBound

open MaskBound in
/-- **`lem::parities`, step P3 (entropy count)**: for `0 < α ≤ 1/2` at most `exp (s H(α))`
subsets of a set of `s` elements have at most `α s` elements ("summing the binomial masses at
parameter `α`"). -/
theorem card_small_subsets_le {κ : Type*} [DecidableEq κ] (X : Finset κ) {α : ℝ} (h0 : 0 < α)
    (h1 : α ≤ 1 / 2) :
    (#(X.powerset.filter fun U => (#U : ℝ) ≤ α * #X) : ℝ) ≤
      Real.exp (#X * Real.binEntropy α) := by
  have hb : 0 ≤ 1 - α := by linarith
  set F := X.powerset.filter fun U => (#U : ℝ) ≤ α * #X
  have hsum : ∑ U ∈ X.powerset, α ^ #U * (1 - α) ^ (#X - #U) = 1 := by
    rw [Finset.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]
  have hF : (#F : ℝ) * Real.exp (-(#X * Real.binEntropy α)) ≤ 1 := by
    rw [← hsum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun U hU => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun U _ _ => by positivity)
    rw [mem_filter, mem_powerset] at hU
    exact exp_neg_le_mass h0 h1 hU.2 (card_le_card hU.1)
  have hpos := Real.exp_pos (#X * Real.binEntropy α)
  rw [Real.exp_neg] at hF
  rw [mul_inv_le_iff₀ hpos, one_mul] at hF
  exact hF

end Anchors

end GraphLinear
