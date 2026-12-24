import GraphLinear.Anchors.Cuts
import GraphLinear.Trials.ParityCount

/-!
# The probability of a parity vector (`anchors lem::parities`, step P2)

For independent trials with rates `θ` and finite sets of positions `inc v`, the numbers of
successes `count (inc v)`, `v ∈ X`, have a prescribed parity vector with probability at most
`2^(-|X|) ∑_{U ⊆ X} ∏_{i ∈ cut U} |1 - 2 θ_i|` (`prob_parity_le`), by the character expansion
of the indicator; the bound holds given the trials outside a block that contains every
`inc v` (`prob_parity_inter_le`). For a graph with independent edges and the parities of the
numbers of neighbours `nbrCount G (Y v) v` this is `hetProb_parity_inter_le`.
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- The product over `U` of `(-1)` to the numbers of successes among the trials of `inc v` is
`(-1)` to the number of successes in the cut of `U`. -/
theorem prod_neg_one_pow_count {ι κ : Type*} [Fintype ι] [DecidableEq ι] (inc : κ → Finset ι)
    (U : Finset κ) (x : ι → Bool) :
    ∏ v ∈ U, (-1 : ℝ) ^ Trials.count (inc v) x = (-1 : ℝ) ^ Trials.count (cutPos inc U) x := by
  simp_rw [neg_one_pow_count]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hx : x i = true
  · simp only [hx, ite_true]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hmem : i ∈ cutPos inc U ↔ Odd #(U.filter fun v => i ∈ inc v) := by
      unfold cutPos
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => by convert h, fun h => by convert h⟩
    by_cases ho : Odd #(U.filter fun v => i ∈ inc v)
    · rw [ite_eq_left (hmem.2 ho), ho.neg_one_pow]
    · rw [ite_eq_right fun h => ho (hmem.1 h), (Nat.not_odd_iff_even.1 ho).neg_one_pow]
  · simp [hx]

/-- The character expansion of a prescribed parity vector: with the signs `s_v = -1` for an
odd and `s_v = 1` for an even prescribed parity, the indicator is
`2^(-|X|) ∑_{U ⊆ X} (∏_{v ∈ U} s_v) (-1)^(count (cut U))`. -/
theorem indicator_parity_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] (X : Finset κ)
    (inc : κ → Finset ι) (t : κ → Bool) (x : ι → Bool) :
    ({x | ∀ v ∈ X, (Odd (Trials.count (inc v) x) ↔ t v = true)} : Set (ι → Bool)).indicator 1 x
      = (1 / 2 : ℝ) ^ #X * ∑ U ∈ X.powerset, (∏ v ∈ U, (if t v = true then (-1 : ℝ) else 1)) *
        (-1 : ℝ) ^ Trials.count (cutPos inc U) x := by
  have hf : ∀ v, (1 + (if t v = true then (-1 : ℝ) else 1) * (-1 : ℝ) ^ Trials.count (inc v) x)
      / 2 = if (Odd (Trials.count (inc v) x) ↔ t v = true) then 1 else 0 := by
    intro v
    rcases Nat.even_or_odd (Trials.count (inc v) x) with h | h
    · have h' : ¬ Odd (Trials.count (inc v) x) := Nat.not_odd_iff_even.2 h
      cases t v <;> simp [h.neg_one_pow, h']
    · cases t v <;> simp [h.neg_one_pow, h]
  have hprod : ({x | ∀ v ∈ X, (Odd (Trials.count (inc v) x) ↔ t v = true)} :
      Set (ι → Bool)).indicator 1 x = ∏ v ∈ X,
        (1 + (if t v = true then (-1 : ℝ) else 1) * (-1 : ℝ) ^ Trials.count (inc v) x) / 2 := by
    by_cases hx : ∀ v ∈ X, (Odd (Trials.count (inc v) x) ↔ t v = true)
    · rw [Set.indicator_of_mem (show x ∈ {x | ∀ v ∈ X,
        (Odd (Trials.count (inc v) x) ↔ t v = true)} from hx)]
      refine (Finset.prod_eq_one fun v hv => ?_).symm
      rw [hf, ite_eq_left (hx v hv)]
    · rw [Set.indicator_of_notMem (show x ∉ {x | ∀ v ∈ X,
        (Odd (Trials.count (inc v) x) ↔ t v = true)} from hx)]
      simp only [not_forall] at hx
      obtain ⟨v, hv, hv'⟩ := hx
      refine (Finset.prod_eq_zero hv ?_).symm
      rw [hf, ite_eq_right_iff]
      exact fun h => absurd h hv'
  rw [hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_one_add, div_eq_mul_inv,
    mul_comm, ← inv_pow, one_div]
  congr 1
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.prod_mul_distrib, prod_neg_one_pow_count]

/-- **`lem::parities`, step P2 (character expansion)**: the indicator of a prescribed parity
vector is `∏_v (1 ± (-1)^(count v)) / 2`; in the term of `U` only the positions of the cut of
`U` contribute, each with the factor `1 - 2 θ_i`. -/
theorem prob_parity_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] {θ : ι → ℝ}
    (hθ : IsRates θ) (X : Finset κ) (inc : κ → Finset ι) (t : κ → Bool) :
    Trials.prob θ {x | ∀ v ∈ X, (Odd (Trials.count (inc v) x) ↔ t v = true)} ≤
      (1 / 2) ^ #X * ∑ U ∈ X.powerset, ∏ i ∈ cutPos inc U, |1 - 2 * θ i| := by
  have _ : IsRates θ := hθ
  have hE : Trials.prob θ {x | ∀ v ∈ X, (Odd (Trials.count (inc v) x) ↔ t v = true)} =
      (1 / 2 : ℝ) ^ #X * ∑ U ∈ X.powerset, (∏ v ∈ U, (if t v = true then (-1 : ℝ) else 1)) *
        ∏ i ∈ cutPos inc U, (1 - 2 * θ i) := by
    rw [prob_eq_expect_indicator]
    simp_rw [← expect_neg_one_pow_count θ]
    unfold Trials.expect wexpect
    simp_rw [indicator_parity_eq X inc t, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hE]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun U _ => ?_) (by positivity)
  refine (le_abs_self _).trans_eq ?_
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod,
    Finset.prod_eq_one (fun v _ => by split_ifs <;> simp), one_mul]

/-- Step P2 given the other bits (`lem::parities`: "given the two induced graphs, the
probability of realizing that split is bounded by the bipartite estimate"): the prescribed
parities may depend on the bits outside `s`, and the bound holds inside every event that does
not depend on the bits of `s`. -/
theorem prob_parity_inter_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] {θ : ι → ℝ}
    (hθ : IsRates θ) (s : Finset ι) (X : Finset κ) (inc : κ → Finset ι)
    (hinc : ∀ v ∈ X, inc v ⊆ s) (t : (ι → Bool) → κ → Bool) (ht : DetBy (↑s : Set ι)ᶜ t)
    {A : Set (ι → Bool)} (hA : DetBy (↑s : Set ι)ᶜ (· ∈ A)) :
    Trials.prob θ ({x | ∀ v ∈ X, (Odd (Trials.count (inc v) x) ↔ t x v = true)} ∩ A) ≤
      ((1 / 2) ^ #X * ∑ U ∈ X.powerset, ∏ i ∈ cutPos inc U, |1 - 2 * θ i|) *
        Trials.prob θ A := by
  refine prob_inter_le_of_condExpect hθ s hA fun x _ => ?_
  have h1 : condExpect θ s
      (({x | ∀ v ∈ X, (Odd (Trials.count (inc v) x) ↔ t x v = true)} :
        Set (ι → Bool)).indicator 1) x =
      condExpect θ s (({y | ∀ v ∈ X, (Odd (Trials.count (inc v) y) ↔ t x v = true)} :
        Set (ι → Bool)).indicator 1) x := by
    refine condExpect_congr θ s x fun y hy => ?_
    have hty : t y = t x := ht y x fun i hi => hy i (by simpa using hi)
    have hset : (y ∈ ({x | ∀ v ∈ X, (Odd (Trials.count (inc v) x) ↔ t x v = true)} :
        Set (ι → Bool))) ↔
        y ∈ ({y | ∀ v ∈ X, (Odd (Trials.count (inc v) y) ↔ t x v = true)} :
          Set (ι → Bool)) := by
      show (∀ v ∈ X, (Odd (Trials.count (inc v) y) ↔ t y v = true)) ↔
        ∀ v ∈ X, (Odd (Trials.count (inc v) y) ↔ t x v = true)
      rw [hty]
    by_cases hm : y ∈ ({y | ∀ v ∈ X, (Odd (Trials.count (inc v) y) ↔ t x v = true)} :
        Set (ι → Bool))
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hset.2 hm)]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem fun h' => hm (hset.1 h')]
  have h2 : DetBy (↑s : Set ι)
      (({y | ∀ v ∈ X, (Odd (Trials.count (inc v) y) ↔ t x v = true)} :
        Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ)) := by
    intro y y' hyy
    have hset : (y ∈ ({y | ∀ v ∈ X, (Odd (Trials.count (inc v) y) ↔ t x v = true)} :
        Set (ι → Bool))) ↔
        y' ∈ ({y | ∀ v ∈ X, (Odd (Trials.count (inc v) y) ↔ t x v = true)} :
          Set (ι → Bool)) := by
      show (∀ v ∈ X, (Odd (Trials.count (inc v) y) ↔ t x v = true)) ↔
        ∀ v ∈ X, (Odd (Trials.count (inc v) y') ↔ t x v = true)
      refine forall₂_congr fun v hv => ?_
      rw [count_detBy (hinc v hv) y y' hyy]
    by_cases hm : y' ∈ ({y | ∀ v ∈ X, (Odd (Trials.count (inc v) y) ↔ t x v = true)} :
        Set (ι → Bool))
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hset.2 hm)]
      rfl
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem fun h' => hm (hset.1 h')]
  rw [h1, condExpect_eq_expect θ s h2 x]
  exact prob_parity_le hθ X inc (t x)

/-! ### Graphs with independent edges -/

/-- The positions of the pairs `{v, u}`, `u ∈ Y v`. -/
noncomputable def nbrPos (Y : Fin n → Finset (Fin n)) (v : Fin n) : Finset (Pair n) :=
  univ.filter fun e => ∃ u ∈ Y v, e.1 = s(v, u)

/-- The cut of `U` for the positions `nbrPos Y` is `cutPairs Y U`. -/
theorem cutPos_nbrPos (Y : Fin n → Finset (Fin n)) (U : Finset (Fin n)) :
    cutPos (nbrPos Y) U = cutPairs Y U := by
  ext e
  simp only [cutPos, cutPairs, nbrPos, mem_filter, mem_univ, true_and]

/-- For `v ∉ Y v` the number of successes among the positions `nbrPos Y v` is the number of
neighbours of `v` in `Y v` in the graph of the bits. -/
theorem count_nbrPos {Y : Fin n → Finset (Fin n)} {v : Fin n} (hv : v ∉ Y v)
    (x : Pair n → Bool) : Trials.count (nbrPos Y v) x = nbrCount (ofBits x) (Y v) v := by
  have hd : ∀ u ∈ Y v, ¬ (s(v, u) : Sym2 (Fin n)).IsDiag := by
    intro u hu h
    rw [Sym2.mk_isDiag_iff] at h
    exact hv (h ▸ hu)
  unfold Trials.count nbrCount
  symm
  refine Finset.card_bij (fun u hu => ⟨s(v, u), hd u (mem_filter.1 hu).1⟩) ?_ ?_ ?_
  · intro u hu
    rw [mem_filter] at hu
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, u, hu.1, rfl⟩, ?_⟩
    exact (mem_edgeSet_ofBits x ⟨s(v, u), hd u hu.1⟩).1 hu.2
  · intro a _ b _ hab
    exact Sym2.congr_right.1 (congrArg Subtype.val hab)
  · intro e he
    rw [mem_filter, nbrPos, mem_filter] at he
    obtain ⟨⟨-, u, hu, heu⟩, hx⟩ := he
    have he' : e = ⟨s(v, u), hd u hu⟩ := Subtype.ext heu
    subst he'
    exact ⟨u, mem_filter.2 ⟨hu, (mem_edgeSet_ofBits x _).2 hx⟩, rfl⟩

/-- **Step P2 for graphs with independent edges**: the parities of the numbers of neighbours
`nbrCount G (Y v) v`, `v ∈ X`, are prescribed by a vector that may depend on the pairs outside
the block `K` of the pairs `{v, u}`, `u ∈ Y v`; inside every event that does not depend on `K`
the prescribed vector has conditional probability at most
`2^(-|X|) ∑_{U ⊆ X} ∏_{e ∈ cut U} |1 - 2 p_e|`. -/
theorem hetProb_parity_inter_le {pe : Sym2 (Fin n) → ℝ} (hpe : IsProbs pe)
    (X : Finset (Fin n)) (Y : Fin n → Finset (Fin n)) (hY : ∀ v ∈ X, v ∉ Y v) (K : Graph n)
    (hK : ∀ v ∈ X, ∀ u ∈ Y v, K.Adj v u) (t : Graph n → Fin n → Bool)
    (ht : DeterminedBy Kᶜ t) {A : Set (Graph n)} (hA : DeterminedBy Kᶜ (· ∈ A)) :
    hetProb pe ({G | ∀ v ∈ X, (Odd (nbrCount G (Y v) v) ↔ t G v = true)} ∩ A) ≤
      ((1 / 2) ^ #X * ∑ U ∈ X.powerset, ∏ e ∈ cutPairs Y U, |1 - 2 * pe e.1|) *
        hetProb pe A := by
  have hθ := isRates_of_isProbs hpe
  let s : Finset (Pair n) := univ.filter fun e => e.1 ∈ K.edgeSet
  have hinc : ∀ v ∈ X, nbrPos Y v ⊆ s := by
    intro v hv e he
    rw [nbrPos, mem_filter] at he
    obtain ⟨-, u, hu, heu⟩ := he
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [heu]
    exact hK v hv u hu
  have hcomp : blockBits Kᶜ ⊆ (↑s : Set (Pair n))ᶜ := by
    rintro ⟨e, hd⟩ he hes
    have h1 : e ∈ K.edgeSet := (mem_filter.1 (Finset.mem_coe.1 hes)).2
    have h2 : e ∈ Kᶜ.edgeSet := he
    induction e using Sym2.ind with
    | h a b => exact ((SimpleGraph.compl_adj _ _ _).1 h2).2 h1
  have ht' : DetBy (↑s : Set (Pair n))ᶜ (fun x => t (ofBits x)) :=
    ((determinedBy_iff_detBy _ _).1 ht).mono hcomp
  have hA' : DetBy (↑s : Set (Pair n))ᶜ (· ∈ {x : Pair n → Bool | ofBits x ∈ A}) :=
    ((determinedBy_iff_detBy _ _).1 hA).mono hcomp
  have key := prob_parity_inter_le hθ s X (nbrPos Y) hinc (fun x => t (ofBits x)) ht' hA'
  have hset : {x : Pair n → Bool |
      ofBits x ∈ {G | ∀ v ∈ X, (Odd (nbrCount G (Y v) v) ↔ t G v = true)} ∩ A} =
      {x | ∀ v ∈ X, (Odd (Trials.count (nbrPos Y v) x) ↔ t (ofBits x) v = true)} ∩
        {x | ofBits x ∈ A} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine and_congr_left fun _ => forall₂_congr fun v hv => ?_
    rw [count_nbrPos (hY v hv)]
  rw [hetProb_eq_prob, hetProb_eq_prob, hset]
  refine key.trans_eq ?_
  simp_rw [cutPos_nbrPos]

end Anchors

end GraphLinear
