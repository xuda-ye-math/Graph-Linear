import GraphLinear.Transfer.RowsDet
import GraphLinear.Trials.LowerTail
import GraphLinear.Trials.ParityCount

/-!
# The estimates for one row of a good choice (`anchors prop::transfer`, steps X5 and X7)

For a good choice the tree names of each side number more than `3 n / (16 / η)`, so the row of an
unnamed vertex has mean `α m ≥ 750` (`alpha_mul_card_lset_ge`). Hence its prescribed parity has
probability at least `1/3` (`prob_ok_ge`, bias `(1 - 2 α)^m ≤ e^(-2 α m)`), the row has fewer
than twelve ones with probability at most `e^(-62)` (`prob_bad_le`, the lower tail), and given
every other bit a collision of `v` with another unnamed vertex together with a good row of `v`
prescribes at least twelve ones of the row, so it has conditional probability at most `α^12`
(`condExpect_coll_le`).
-/

namespace GraphLinear

open Finset

namespace Transfer

namespace RowsBounds

open Random Samples Trials Real
open Anchors (Bits graphOf rowAt)
open scoped Classical

variable {n : ℕ}

/-- The degree parities of a choice are bits. -/
theorem par_lt_two {k : ℕ} {c : Choice n} (hc : c ∈ Good k) (v : Fin n) : c.par v < 2 := by
  obtain ⟨⟨y, rfl⟩, -, -⟩ := hc
  show Naming.sideOf (graphOf y) v < 2
  exact Nat.mod_lt _ (by norm_num)

/-- The chosen piece of the mask of a good choice is a tree in the sense of `Choice.IsTree`. -/
theorem comp_isTree {k : ℕ} {c : Choice n} (hc : c ∈ Good k) : c.IsTree k (c.comp k) := by
  have h : ∃ C, c.IsTree k C := hc.2.2
  unfold Choice.comp
  split_ifs
  exact h.choose_spec

/-- Each side of a good choice has at least `η n / 4` names (`Naming.sides_names_card`). -/
theorem names_card {k : ℕ} {c : Choice n} (hc : c ∈ Good k) {j : ℕ} (hj : j < 2) :
    n ≤ 4 * Naming.etaInv * #(namesOf c.par c.inp j) := by
  obtain ⟨⟨y, rfl⟩, hsome, -⟩ := hc
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 hsome
  have hI' : Naming.sides (graphOf y) = some I := hI
  have hinp : (choice y).inp = I := by
    unfold Choice.inp
    rw [hI]
    rfl
  have h1 := (Naming.sides_names_card hI').2 j hj
  have e : namesOf (choice y).par (choice y).inp j =
      (Naming.sideSet (graphOf y) j).filter (· ∈ I.names) := by
    rw [hinp]
    ext v
    simp only [namesOf, Naming.sideSet, mem_filter, mem_univ, true_and]
    exact and_comm
  rw [e]
  exact h1

/-- The tree misses fewer than `k` names of each side. -/
theorem card_namesOf_lt {k : ℕ} {c : Choice n} (hc : c ∈ Good k) {j : ℕ} (hj : j < 2) :
    #(namesOf c.par c.inp j) < #(c.lset k j) + k := by
  have ht := (comp_isTree hc).2.2 j hj
  have e := card_inter_add_card_sdiff (namesOf c.par c.inp j) (c.comp k)
  have e2 : c.lset k j = namesOf c.par c.inp j ∩ c.comp k := inter_comm _ _
  rw [e2]
  omega

/-- With `k = kMask n` the tree names of each side number more than `3 n / (16 / η)`. -/
theorem three_mul_le {c : Choice n} (hc : c ∈ Good (kMask n)) {j : ℕ} (hj : j < 2) :
    3 * n ≤ 16 * Naming.etaInv * #(c.lset (kMask n) j) := by
  have h1 := names_card hc hj
  have h2 := Nat.succ_le_of_lt (card_namesOf_lt hc hj)
  have h3 : kMask n * (16 * Naming.etaInv) ≤ n := Nat.div_mul_le_self _ _
  generalize #(c.lset (kMask n) j) = m at h2 ⊢
  generalize #(namesOf c.par c.inp j) = N at h1 h2
  generalize kMask n = k at h2 h3
  generalize Naming.etaInv = E at h1 h3 ⊢
  have h4 := Nat.mul_le_mul_left (16 * E) h2
  nlinarith

/-- The mean of a row: `α m ≥ 750` when `16 m / η ≥ 3 n`. -/
theorem alpha_mul_ge {m : ℕ} (hn : 0 < n) (h : 3 * n ≤ 16 * Naming.etaInv * m) :
    (750 : ℝ) ≤ alpha n * m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h' : (3 : ℝ) * n ≤ 16 * (Naming.etaInv : ℝ) * m := by exact_mod_cast h
  have e : alpha n = 4000 * (Naming.etaInv : ℝ) / n := by
    unfold alpha dMark
    push_cast
    rfl
  rw [e]
  generalize (Naming.etaInv : ℝ) = E at h' ⊢
  rw [div_mul_eq_mul_div, le_div_iff₀ hn']
  linarith

/-- The mean of the row of an unnamed vertex of a good choice. -/
theorem alpha_mul_card_lset_ge {c : Choice n} (hc : c ∈ Good (kMask n)) (hn : 0 < n)
    (v : Fin n) : (750 : ℝ) ≤ alpha n * #(c.lset (kMask n) (1 - c.par v)) :=
  alpha_mul_ge hn (three_mul_le hc (by have := par_lt_two hc v; omega))

/-- The positions of a row are auxiliary positions, of rate `α`. -/
theorem rates_of_mem_rowBits (pe : Sym2 (Fin n) → ℝ) {c : Choice n} {k : ℕ} {v : Fin n}
    {z : Layer × Pair n} (hz : z ∈ c.rowBits k v) : rates pe z = alpha n := by
  obtain ⟨l, e⟩ := z
  have hl : l = Layer.aux := (mem_filter.1 hz).2.1
  subst hl
  rfl

theorem card_rowBits {c : Choice n} {k : ℕ} {v : Fin n} (hv : v ∈ Residual.rest c.inp) :
    #(c.rowBits k v) = #(c.lset k (1 - c.par v)) := by
  rw [RowsDet.rowBits_eq c k hv, Anchors.card_rowAt (RowsDet.not_mem_lset c hv)]

/-- The bias of a row of mean at least one: `(1 - 2 α)^m ≤ e^(-2 α m) ≤ 1/3`. -/
theorem bias_le {α : ℝ} {m : ℕ} (h1 : α ≤ 1 / 2) (hm : 1 ≤ α * m) :
    (1 - 2 * α) ^ m ≤ 1 / 3 := by
  have h2 : (1 - 2 * α) ^ m ≤ Real.exp (-(2 * α)) ^ m :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) m
  rw [← Real.exp_nat_mul] at h2
  refine h2.trans ?_
  have h4 : Real.exp (↑m * -(2 * α)) ≤ Real.exp (-2) :=
    Real.exp_le_exp.2 (by nlinarith)
  refine h4.trans ?_
  have he : (3 : ℝ) ≤ Real.exp 2 := by
    have h5 := Real.exp_one_gt_d9
    have h6 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h6]
    nlinarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) he

/-- **The prescribed parity of a row** has probability at least `1/3` when the bias of the row is
at most `1/3`. -/
theorem prob_ok_ge {k : ℕ} {c : Choice n} (hc : c ∈ Good k) (pe : Sym2 (Fin n) → ℝ)
    (x : Bits n) {v : Fin n} (hv : v ∈ Residual.rest c.inp) (hb0 : 0 ≤ 1 - 2 * alpha n)
    (hb : (1 - 2 * alpha n) ^ #(c.lset k (1 - c.par v)) ≤ 1 / 3) :
    1 / 3 ≤ Trials.prob (rates pe) ((c.rows k x).ok v) := by
  have hset : (c.rows k x).ok v =
      {y | Even (count (c.rowBits k v) y) ↔ RowsDet.OkReq c k x v} := by
    ext y
    exact RowsDet.mem_okSet_patch c k x hv (par_lt_two hc v) y
  have hrow := RowsDet.rowBits_eq c k hv
  have he := Anchors.prob_even_row (alpha n) (beta n) pe
    (RowsDet.not_mem_lset c (k := k) (i := 1 - c.par v) hv)
  have ht : rates pe = Anchors.rates (alpha n) (beta n) pe := rfl
  have h0 := pow_nonneg hb0 #(c.lset k (1 - c.par v))
  rw [hset, ht, hrow]
  by_cases hq : RowsDet.OkReq c k x v
  · have e : {y : Bits n | Even (count (rowAt v (c.lset k (1 - c.par v))) y) ↔
        RowsDet.OkReq c k x v} = {y | Even (count (rowAt v (c.lset k (1 - c.par v))) y)} := by
      ext y
      simp only [Set.mem_ofPred_eq, hq, iff_true]
    rw [e, he]
    linarith
  · have e : {y : Bits n | Even (count (rowAt v (c.lset k (1 - c.par v))) y) ↔
        RowsDet.OkReq c k x v} = {y | Even (count (rowAt v (c.lset k (1 - c.par v))) y)}ᶜ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, hq, iff_false]
    rw [e, Trials.prob_compl, he]
    linarith

/-- `e^(-62) ≤ 10^(-8) / 3`. -/
theorem exp_neg_62_le : Real.exp (-62) ≤ (1 - unionRate) * (1 / 3) := by
  have h1 : (2 : ℝ) ^ 62 ≤ Real.exp 62 := by
    have e : Real.exp 62 = Real.exp 1 ^ 62 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [e]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 62
  have h2 : Real.exp (-62) ≤ ((2 : ℝ) ^ 62)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) h1
  refine h2.trans ?_
  unfold unionRate
  norm_num

/-- **A bad row** (`step X5`): with mean at least `496` a row has fewer than twelve ones with
probability at most `e^(-62)`. -/
theorem prob_bad_le {k : ℕ} {c : Choice n} (pe : Sym2 (Fin n) → ℝ) (hθ : IsRates (rates pe))
    (x : Bits n) {v : Fin n} (hv : v ∈ Residual.rest c.inp)
    (hμ : 496 ≤ alpha n * #(c.lset k (1 - c.par v))) :
    Trials.prob (rates pe) ((c.rows k x).ok v \ (c.rows k x).good v) ≤ Real.exp (-62) := by
  have hsub : (c.rows k x).ok v \ (c.rows k x).good v ⊆
      {y | (count (c.rowBits k v) y : ℝ) ≤ 496 / 2} := by
    rintro y ⟨-, hg⟩
    have hg' : ¬ 12 ≤ count (c.rowBits k v) (patch (c.allRows k) x y) := hg
    rw [RowsDet.count_patch (RowsDet.rowBits_subset c k hv)] at hg'
    have h1 : count (c.rowBits k v) y ≤ 11 := by omega
    have h2 : (count (c.rowBits k v) y : ℝ) ≤ 11 := by exact_mod_cast h1
    show (count (c.rowBits k v) y : ℝ) ≤ 496 / 2
    linarith
  have hsum : ∑ z ∈ c.rowBits k v, rates pe z = alpha n * #(c.lset k (1 - c.par v)) := by
    rw [sum_congr rfl fun z hz => rates_of_mem_rowBits pe hz, sum_const, nsmul_eq_mul,
      card_rowBits hv]
    ring
  have h := lower_tail hθ (c.rowBits k v) (μ := 496) (by norm_num) (by rw [hsum]; exact hμ)
  refine (prob_mono hθ hsub).trans (h.trans (le_of_eq ?_))
  congr 1
  norm_num

/-- All trials of `T` succeed with probability `∏_{i ∈ T} θ i`. -/
theorem prob_forall_true {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) (T : Finset ι) :
    Trials.prob θ {y | ∀ i ∈ T, y i = true} = ∏ i ∈ T, θ i := by
  have e : ({y | ∀ i ∈ T, y i = true} : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) =
      fun y => ∏ i, if y i then (1 : ℝ) else (if i ∈ T then 0 else 1) := by
    funext y
    by_cases h : ∀ i ∈ T, y i = true
    · rw [ind_one_of_mem (show y ∈ {y : ι → Bool | ∀ i ∈ T, y i = true} from h)]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hi : i ∈ T
      · simp [h i hi]
      · cases y i <;> simp [hi]
    · rw [ind_one_of_not_mem (show y ∉ {y : ι → Bool | ∀ i ∈ T, y i = true} from h)]
      simp only [not_forall] at h
      obtain ⟨i, hi, hyi⟩ := h
      symm
      refine Finset.prod_eq_zero (mem_univ i) ?_
      simp [hyi, hi]
  rw [prob_eq_expect_indicator, e,
    expect_prod θ (fun _ => 1) (fun i => if i ∈ T then (0 : ℝ) else 1)]
  rw [← Finset.prod_subset (subset_univ T) fun i _ hi => by simp [hi]]
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [hi]

/-- **A collision** (`step X7`): given every bit outside the row of `v`, the row of `v` meets
its requirement, is good and collides with the row of another unnamed vertex `w` with
probability at most `α^12`: the collision prescribes every bit of the row, and a good row has at
least twelve ones. -/
theorem condExpect_coll_le {k : ℕ} {c : Choice n} (pe : Sym2 (Fin n) → ℝ)
    (hθ : IsRates (rates pe)) (hα0 : 0 ≤ alpha n) (hα1 : alpha n ≤ 1) (x : Bits n)
    {v w : Fin n} (hv : v ∈ Residual.rest c.inp) (hw : w ∈ Residual.rest c.inp) (hvw : v ≠ w)
    (x' : Bits n) :
    condExpect (rates pe) (c.rowBits k v)
      (((c.rows k x).ok v ∩ (c.rows k x).good v ∩ (c.rows k x).coll v w).indicator 1) x' ≤
      alpha n ^ 12 := by
  by_cases hex : ∃ y₀ : Bits n, (∀ i, i ∉ c.rowBits k v → y₀ i = x' i) ∧
      y₀ ∈ (c.rows k x).good v ∧ y₀ ∈ (c.rows k x).coll v w
  · obtain ⟨y₀, hy₀, hg, hco⟩ := hex
    have hT : 12 ≤ #((c.rowBits k v).filter fun i => y₀ i = true) := by
      have h1 : 12 ≤ count (c.rowBits k v) (patch (c.allRows k) x y₀) := hg
      rw [RowsDet.count_patch (RowsDet.rowBits_subset c k hv)] at h1
      exact h1
    set T := (c.rowBits k v).filter fun i => y₀ i = true with hTdef
    have hTsub : T ⊆ c.rowBits k v := filter_subset _ _
    set S : Set (Bits n) := {y | ∀ i ∈ T, y i = true} with hS
    refine (condExpect_mono_fibre hθ (c.rowBits k v) x' (g' := S.indicator 1)
      fun y hy => ?_).trans ?_
    · by_cases hm : y ∈ (c.rows k x).ok v ∩ (c.rows k x).good v ∩ (c.rows k x).coll v w
      · have hag := RowsDet.eq_of_coll c x hv hw hvw (y₀ := y₀) (y := y)
          (fun z hz => (hy z hz).trans (hy₀ z hz).symm) hco hm.2
        have hcyl : y ∈ S := by
          intro i hi
          obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
          rw [hag i hi1]
          exact hi2
        rw [ind_one_of_mem hm, ind_one_of_mem hcyl]
      · rw [ind_one_of_not_mem hm]
        exact indicator_one_nonneg _ _
    · rw [condExpect_eq_expect_patch]
      have e : (fun y => S.indicator (1 : Bits n → ℝ) (patch (c.rowBits k v) x' y)) =
          S.indicator 1 := by
        funext y
        have hiff : patch (c.rowBits k v) x' y ∈ S ↔ y ∈ S := by
          show (∀ i ∈ T, patch (c.rowBits k v) x' y i = true) ↔ (∀ i ∈ T, y i = true)
          exact forall₂_congr fun i hi => by rw [patch_of_mem x' y (hTsub hi)]
        by_cases h : y ∈ S
        · rw [ind_one_of_mem h, ind_one_of_mem (hiff.2 h)]
        · rw [ind_one_of_not_mem h, ind_one_of_not_mem fun h' => h (hiff.1 h')]
      rw [e, ← prob_eq_expect_indicator, hS, prob_forall_true,
        prod_congr rfl fun i hi => rates_of_mem_rowBits pe (hTsub hi), prod_const]
      exact pow_le_pow_of_le_one hα0 hα1 hT
  · refine (condExpect_mono_fibre hθ (c.rowBits k v) x' (g' := fun _ => (0 : ℝ))
      fun y hy => ?_).trans ?_
    · have hn : y ∉ (c.rows k x).ok v ∩ (c.rows k x).good v ∩ (c.rows k x).coll v w :=
        fun hm => hex ⟨y, hy, hm.1.2, hm.2⟩
      rw [ind_one_of_not_mem hn]
    · rw [condExpect_const]
      positivity

end RowsBounds

end Transfer

end GraphLinear
