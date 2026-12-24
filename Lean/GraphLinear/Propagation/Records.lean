import GraphLinear.Random.Blocks
import GraphLinear.Random.Subgraphs
import GraphLinear.Refine.Rectangles
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Union bounds over records and first moments of disjoint tests

Two tools shared by propagation lem::high and lem::half.

* The union over finitely many records: if every record of a finite set `R` has probability at
  most `β`, the event that some record occurs has probability at most `|R| β`. The records of
  lem::high and lem::half are a vertex set `I` with `|I| ≤ s` and a list of at most `t` pairs;
  there are at most `(n + 1)^{s + 2t}` of them (`card_recordsUpTo_le`).
* The first moment of disjoint tests (model lem::tails): for `N` tests on pairwise disjoint
  blocks of `r` potential edges each, at least `s` tests have all their edges present with
  probability at most `C(N, s) p^{r s}`.
* The geometric tail `∑_{L < a ≤ N} e^{-a} ≤ e^{-L}` that ends the sums over the sizes `a > L`.
-/

namespace GraphLinear.Propagation

open Finset Real GraphLinear.Random GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-! ### Counting records -/

section Lists

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- The lists of length at most `t` over a finite type. -/
def listsUpTo : ℕ → Finset (List α)
  | 0 => {[]}
  | t + 1 => insert [] ((univ ×ˢ listsUpTo t).image fun x => x.1 :: x.2)

variable {α}

theorem mem_listsUpTo {t : ℕ} {l : List α} : l ∈ listsUpTo α t ↔ l.length ≤ t := by
  induction t generalizing l with
  | zero => simp [listsUpTo]
  | succ t ih =>
    cases l with
    | nil => simp [listsUpTo]
    | cons a l => simp [listsUpTo, ih]

/-- There are at most `(|α| + 1)^t` lists of length at most `t`. -/
theorem card_listsUpTo_le (t : ℕ) : #(listsUpTo α t) ≤ (Fintype.card α + 1) ^ t := by
  induction t with
  | zero => simp [listsUpTo]
  | succ t ih =>
    rw [listsUpTo]
    refine (card_insert_le _ _).trans ?_
    have h1 : #((univ ×ˢ listsUpTo α t).image fun x : α × List α => x.1 :: x.2) ≤
        Fintype.card α * (Fintype.card α + 1) ^ t := by
      refine card_image_le.trans ?_
      rw [card_product, card_univ]
      exact Nat.mul_le_mul_left _ ih
    have h2 : 1 ≤ (Fintype.card α + 1) ^ t := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [pow_succ]
    nlinarith

end Lists

/-- The vertex sets with at most `s` elements. -/
def setsUpTo (n s : ℕ) : Finset (Finset (Fin n)) := (listsUpTo (Fin n) s).image List.toFinset

theorem mem_setsUpTo {s : ℕ} {I : Finset (Fin n)} (h : #I ≤ s) : I ∈ setsUpTo n s :=
  mem_image.2 ⟨I.toList, mem_listsUpTo.2 (by simpa using h), I.toList_toFinset⟩

/-- There are at most `(n + 1)^s` vertex sets with at most `s` elements. -/
theorem card_setsUpTo_le (n s : ℕ) : #(setsUpTo n s) ≤ (n + 1) ^ s :=
  card_image_le.trans (by simpa using card_listsUpTo_le (α := Fin n) s)

/-- The records `(I, prs)` with `|I| ≤ s` and at most `t` pairs. -/
def recordsUpTo (n s t : ℕ) : Finset (Finset (Fin n) × List (Fin n × Fin n)) :=
  setsUpTo n s ×ˢ listsUpTo (Fin n × Fin n) t

theorem mem_recordsUpTo {s t : ℕ} {I : Finset (Fin n)} {prs : List (Fin n × Fin n)}
    (hI : #I ≤ s) (hprs : prs.length ≤ t) : (I, prs) ∈ recordsUpTo n s t :=
  mem_product.2 ⟨mem_setsUpTo hI, mem_listsUpTo.2 hprs⟩

/-- There are at most `(n + 1)^{s + 2t}` records with `|I| ≤ s` and at most `t` pairs. -/
theorem card_recordsUpTo_le (n s t : ℕ) : #(recordsUpTo n s t) ≤ (n + 1) ^ (s + 2 * t) := by
  rw [recordsUpTo, card_product, pow_add, pow_mul]
  refine Nat.mul_le_mul (card_setsUpTo_le n s) ((card_listsUpTo_le t).trans ?_)
  refine Nat.pow_le_pow_left ?_ t
  rw [Fintype.card_prod, Fintype.card_fin]
  nlinarith

/-- A pairing whose endpoints lie in `I` has at most `|I| / 2` pairs. -/
theorem two_mul_length_le {prs : List (Fin n × Fin n)} (hprs : IsPairing prs)
    {I : Finset (Fin n)} (hI : ∀ xy ∈ prs, xy.1 ∈ I ∧ xy.2 ∈ I) : 2 * prs.length ≤ #I := by
  rw [← card_endpoints hprs]
  refine card_le_card fun v hv => ?_
  simp only [endpoints, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hv
  obtain ⟨xy, hxy, rfl | rfl⟩ := hv
  · exact (hI xy hxy).1
  · exact (hI xy hxy).2

/-! ### The union over records -/

variable {p : ℝ}

/-- The union bound over a finite set of records: if every record has probability at most `β`,
the union has probability at most `|R| β`. -/
theorem prob_biUnion_le_card_mul (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type*} (R : Finset ι)
    (E : ι → Set (Graph n)) {β : ℝ} (h : ∀ r ∈ R, prob n p (E r) ≤ β) :
    prob n p (⋃ r ∈ R, E r) ≤ #R * β :=
  (prob_biUnion_le hp0 hp1 _ _).trans ((sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))

/-- The event that some admissible record occurs: if the admissible records lie in the finite
set `R` and each has probability at most `β ≥ 0`, the event has probability at most `|R| β`. -/
theorem prob_exists_record_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type*} (R : Finset ι)
    (Rec : ι → Prop) (E : ι → Set (Graph n)) (hR : ∀ r, Rec r → r ∈ R) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ r, Rec r → prob n p (E r) ≤ β) :
    prob n p {G | ∃ r, Rec r ∧ G ∈ E r} ≤ #R * β := by
  classical
  calc prob n p {G | ∃ r, Rec r ∧ G ∈ E r} ≤ prob n p (⋃ r ∈ R.filter Rec, E r) := by
        refine prob_mono hp0 hp1 fun G ⟨r, hr, hG⟩ => ?_
        exact Set.mem_iUnion₂.2 ⟨r, mem_filter.2 ⟨hR r hr, hr⟩, hG⟩
    _ ≤ #(R.filter Rec) * β :=
        prob_biUnion_le_card_mul hp0 hp1 _ _ fun r hr => h r (mem_filter.1 hr).2
    _ ≤ #R * β := mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) hβ

/-! ### First moments of disjoint tests -/

/-- Whether a fixed graph `A` is contained in `G` is determined by the block `A`. -/
theorem determinedBy_le (A : Graph n) : DeterminedBy A (· ∈ {G : Graph n | A ≤ G}) := by
  intro G H h
  show (A ≤ G) = (A ≤ H)
  have hG : A ≤ G ↔ A ≤ G ⊓ A := by simp
  have hH : A ≤ H ↔ A ≤ H ⊓ A := by simp
  rw [propext hG, propext hH, h]

/-- The first moment of disjoint tests (model lem::tails): for `N` tests on pairwise disjoint
blocks `A i` of `r` potential edges each, at least `s` tests have all their edges present with
probability at most `C(N, s) p^{r s}`. -/
theorem prob_le_card_tests (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type*} (T : Finset ι)
    (A : ι → Graph n) (hA : (T : Set ι).PairwiseDisjoint A) {r : ℕ}
    (hr : ∀ i ∈ T, (A i).edgeSet.ncard = r) (s : ℕ) :
    prob n p {G | s ≤ #(T.filter fun i => A i ≤ G)} ≤ (#T).choose s * p ^ (r * s) := by
  classical
  have hsub : {G : Graph n | s ≤ #(T.filter fun i => A i ≤ G)} ⊆
      ⋃ S ∈ T.powersetCard s, ⋂ i ∈ S, {G : Graph n | A i ≤ G} := by
    intro G hG
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (s := T.filter fun i => A i ≤ G) hG
    exact Set.mem_iUnion₂.2 ⟨S, mem_powersetCard.2 ⟨hS.trans (filter_subset _ _), hcard⟩,
      Set.mem_iInter₂.2 fun i hi => (mem_filter.1 (hS hi)).2⟩
  refine (prob_mono hp0 hp1 hsub).trans ((prob_biUnion_le hp0 hp1 _ _).trans ?_)
  have hterm : ∀ S ∈ T.powersetCard s,
      prob n p (⋂ i ∈ S, {G : Graph n | A i ≤ G}) = p ^ (r * s) := by
    intro S hS
    obtain ⟨hST, hcard⟩ := mem_powersetCard.1 hS
    rw [prob_biInter_of_disjoint S A (hA.subset (coe_subset.2 hST)) _
      fun i _ => determinedBy_le (A i)]
    rw [prod_congr rfl fun i hi => by rw [prob_le, hr i (hST hi)], prod_const, hcard,
      ← pow_mul]
  rw [sum_congr rfl hterm, sum_const, card_powersetCard, nsmul_eq_mul]

/-- The first moment of disjoint tests in the form `(e N p^r / s)^s`. -/
theorem prob_le_card_tests_exp (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type*} (T : Finset ι)
    (A : ι → Graph n) (hA : (T : Set ι).PairwiseDisjoint A) {r : ℕ}
    (hr : ∀ i ∈ T, (A i).edgeSet.ncard = r) (s : ℕ) :
    prob n p {G | s ≤ #(T.filter fun i => A i ≤ G)} ≤ (exp 1 * #T * p ^ r / s) ^ s := by
  refine (prob_le_card_tests hp0 hp1 T A hA hr s).trans ?_
  rw [pow_mul]
  exact cast_choose_mul_pow_le _ _ (pow_nonneg hp0 r)

/-! ### The geometric tail -/

/-- The geometric tail `∑_{L < a ≤ N} e^{-a} ≤ e^{-L}`. -/
theorem sum_Ioc_exp_neg_le (L N : ℕ) : ∑ a ∈ Ioc L N, exp (-(a : ℝ)) ≤ exp (-(L : ℝ)) := by
  have hx0 : (0 : ℝ) ≤ exp (-1) := (exp_pos _).le
  have h2 : exp (-1 : ℝ) ≤ 1 / 2 := by
    have he : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    rw [exp_neg, one_div]
    exact inv_anti₀ two_pos he
  have hx1 : exp (-1 : ℝ) < 1 := by linarith
  have he : ∀ a : ℕ, exp (-(a : ℝ)) = exp (-1) ^ a := fun a => by
    rw [← exp_nat_mul]; ring_nf
  calc ∑ a ∈ Ioc L N, exp (-(a : ℝ)) = ∑ a ∈ Ico (L + 1) (N + 1), exp (-1) ^ a := by
        rw [Finset.Ico_add_one_add_one_eq_Ioc]
        exact sum_congr rfl fun a _ => he a
    _ ≤ exp (-1) ^ (L + 1) / (1 - exp (-1)) := geom_sum_Ico_le_of_lt_one hx0 hx1
    _ ≤ exp (-(L : ℝ)) := by
        rw [div_le_iff₀ (by linarith), pow_succ, ← he]
        have := (exp_pos (-(L : ℝ))).le
        nlinarith

end GraphLinear.Propagation
