import GraphLinear.Random.SeqTail
import GraphLinear.Trials.Fibre

/-!
# Conditional one-bit bounds for trials

`propagation def::reservoir`: the law of the auxiliary bits is known only through one-bit
conditional bounds: given all the other bits, each bit is one with probability in `[lo, hi]`
(`CondBdd`, stated for a nonnegative weight that need not sum to one). The bounds are
inherited by the restriction to an event that does not depend on the bits concerned
(`CondBdd.restrict`), product weights satisfy them (`condBdd_weight`), and they bound the
weight of a pattern of bits (`CondBdd.pattern_le`, `CondBdd.pattern_ge`). For rows of trials
the sequential bounds give `seq_prod_le` and `seq_lower_tail`.
-/

namespace GraphLinear

open Finset

namespace Trials

open Random Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### One-bit conditional bounds -/

/-- **Conditional one-bit bounds** (`propagation def::reservoir`, hypothesis `H(μ)`): `w` is
a nonnegative weight on the outcomes and, for every trial `i ∈ s` and every configuration of
the other trials, the conditional probability that trial `i` succeeds is in `[lo, hi]`:
`lo (w(x₀) + w(x₁)) ≤ w(x₁) ≤ hi (w(x₀) + w(x₁))`, where `x_b` is `x` with trial `i` set to
`b`. Homogeneous in `w`. -/
def CondBdd (s : Set ι) (w : (ι → Bool) → ℝ) (lo hi : ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∀ i ∈ s, ∀ x : ι → Bool,
    lo * (w (Function.update x i false) + w (Function.update x i true)) ≤
        w (Function.update x i true) ∧
      w (Function.update x i true) ≤
        hi * (w (Function.update x i false) + w (Function.update x i true))

omit [Fintype ι] in
theorem CondBdd.mono_set {s s' : Set ι} {w : (ι → Bool) → ℝ} {lo hi : ℝ}
    (h : CondBdd s w lo hi) (hs : s' ⊆ s) : CondBdd s' w lo hi :=
  ⟨h.1, fun i hi x => h.2 i (hs hi) x⟩

omit [Fintype ι] in
theorem CondBdd.mono_bounds {s : Set ι} {w : (ι → Bool) → ℝ} {lo hi lo' hi' : ℝ}
    (h : CondBdd s w lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : CondBdd s w lo' hi' := by
  refine ⟨h.1, fun i hi x => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 i hi x
  have h3 : 0 ≤ w (Function.update x i false) + w (Function.update x i true) :=
    add_nonneg (h.1 _) (h.1 _)
  exact ⟨(mul_le_mul_of_nonneg_right hlo h3).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right hhi h3)⟩

omit [Fintype ι] in
/-- **Restriction** (`propagation lem::renew`, step R1: "given `Hist`"): the bounds are
inherited by the restriction of the weight to an event that does not depend on the trials of
`s`. -/
theorem CondBdd.restrict {s : Set ι} {w : (ι → Bool) → ℝ} {lo hi : ℝ} (h : CondBdd s w lo hi)
    {A : Set (ι → Bool)} (hA : DetBy sᶜ (· ∈ A)) :
    CondBdd s (fun x => w x * A.indicator 1 x) lo hi := by
  refine ⟨fun x => mul_nonneg (h.1 x) (indicator_one_nonneg A x), fun i hi x => ?_⟩
  have key : ∀ b, (Function.update x i b ∈ A) = (x ∈ A) :=
    fun b => hA.update (fun h' => absurd hi h') x b
  by_cases hx : x ∈ A
  · have e : ∀ b, A.indicator (1 : (ι → Bool) → ℝ) (Function.update x i b) = 1 := fun b => by
      have hb : Function.update x i b ∈ A := by rw [key b]; exact hx
      simp [hb]
    simp only [e, mul_one]
    exact h.2 i hi x
  · have e : ∀ b, A.indicator (1 : (ι → Bool) → ℝ) (Function.update x i b) = 0 := fun b => by
      have hb : Function.update x i b ∉ A := by rw [key b]; exact hx
      simp [hb]
    simp only [e, mul_zero, add_zero, le_refl, and_self]

private theorem weight_update (θ : ι → ℝ) (x : ι → Bool) (i : ι) (b : Bool) :
    weight θ (Function.update x i b) =
      (if b then θ i else 1 - θ i) * ∏ j ∈ univ \ {i}, (if x j then θ j else 1 - θ j) := by
  unfold weight
  rw [prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i), Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := by simpa using hj
  rw [Function.update_of_ne hji]

/-- Product weights satisfy the conditional bounds with their own rates: independent trials
with `lo ≤ θ_i ≤ hi` on `s`. -/
theorem condBdd_weight {θ : ι → ℝ} (hθ : IsRates θ) {s : Set ι} {lo hi : ℝ}
    (h : ∀ i ∈ s, lo ≤ θ i ∧ θ i ≤ hi) : CondBdd s (weight θ) lo hi := by
  refine ⟨weight_nonneg hθ, fun i hi x => ?_⟩
  have hR : 0 ≤ ∏ j ∈ univ \ {i}, (if x j then θ j else 1 - θ j) :=
    prod_nonneg fun j _ => by
      have := hθ j
      split_ifs <;> linarith
  rw [weight_update, weight_update]
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨h1, h2⟩ := h i hi
  constructor <;> nlinarith

/-- The bound for one bit (`propagation lem::renew`, step R2 for one position): inside an
event `A` that does not depend on trial `i ∈ s`, trial `i` succeeds with conditional weight
in `[lo, hi]`. -/
theorem CondBdd.bit {s : Set ι} {w : (ι → Bool) → ℝ} {lo hi : ℝ} (h : CondBdd s w lo hi)
    {i : ι} (his : i ∈ s) {A : Set (ι → Bool)} (hA : DetBy ({i} : Set ι)ᶜ (· ∈ A)) :
    lo * wprob w A ≤ wprob w ({x | x i = true} ∩ A) ∧
      wprob w ({x | x i = true} ∩ A) ≤ hi * wprob w A := by
  have hA' : DetBy (↑({i} : Finset ι))ᶜ (· ∈ A) := by rwa [Finset.coe_singleton]
  have key : ∀ x, fibreSum {i}
      (fun y => w y * ({x | x i = true} : Set (ι → Bool)).indicator 1 y) x =
        w (Function.update x i true) := by
    intro x
    have m1 : Function.update x i true ∈ ({x | x i = true} : Set (ι → Bool)) := by simp
    have m0 : Function.update x i false ∉ ({x | x i = true} : Set (ι → Bool)) := by simp
    rw [fibreSum_singleton]
    simp [m1, m0]
  have key2 : ∀ x, fibreSum {i} w x =
      w (Function.update x i false) + w (Function.update x i true) :=
    fun x => fibreSum_singleton i w x
  constructor
  · refine wprob_inter_ge_of_fibre {i} hA' fun x _ => ?_
    rw [key, key2]
    exact (h.2 i his x).1
  · refine wprob_inter_le_of_fibre {i} hA' fun x _ => ?_
    rw [key, key2]
    exact (h.2 i his x).2

/-- The outcomes with the pattern `pat` on the positions `I`. -/
def cyl (I : Finset ι) (pat : ι → Bool) : Set (ι → Bool) := {x | ∀ i ∈ I, x i = pat i}

omit [Fintype ι] in
private theorem cyl_insert_inter (i : ι) (I : Finset ι) (pat : ι → Bool) (A : Set (ι → Bool)) :
    cyl (insert i I) pat ∩ A = {x | x i = pat i} ∩ (cyl I pat ∩ A) := by
  ext x
  simp only [cyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
  tauto

omit [Fintype ι] in
/-- Inside an event that does not depend on `insert i I`, the cylinder of a pattern on `I`
does not depend on trial `i`. -/
private theorem detBy_cyl_inter {i : ι} {I : Finset ι} (hiI : i ∉ I) {pat : ι → Bool}
    {A : Set (ι → Bool)} (hA : DetBy (↑(insert i I) : Set ι)ᶜ (· ∈ A)) :
    DetBy ({i} : Set ι)ᶜ (· ∈ cyl I pat ∩ A) := by
  intro x y hxy
  have hA' : (x ∈ A) = (y ∈ A) :=
    hA.mono (Set.compl_subset_compl.2 (by simp)) x y hxy
  have hc : (x ∈ cyl I pat) = (y ∈ cyl I pat) := by
    have hI : ∀ j ∈ I, x j = y j := fun j hj => hxy j (by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rintro rfl
      exact hiI hj)
    simp only [cyl, Set.mem_ofPred_eq]
    exact propext (forall₂_congr fun j hj => by rw [hI j hj])
  show (x ∈ cyl I pat ∩ A) = (y ∈ cyl I pat ∩ A)
  simp only [Set.mem_inter_iff]
  rw [hc, hA']

/-- **The pattern bound, upper part** (`propagation lem::renew`, step R2): inside an event
that does not depend on the positions `I ⊆ s`, a pattern on `I` has conditional weight at
most `hi ^ (number of ones)`. (Induction on `I` with `CondBdd.bit`.) -/
theorem CondBdd.pattern_le {s : Set ι} {w : (ι → Bool) → ℝ} {lo hi : ℝ}
    (h : CondBdd s w lo hi) (hhi : 0 ≤ hi) (I : Finset ι) (hI : ↑I ⊆ s) (pat : ι → Bool)
    {A : Set (ι → Bool)} (hA : DetBy (↑I)ᶜ (· ∈ A)) :
    wprob w (cyl I pat ∩ A) ≤ hi ^ #(I.filter fun i => pat i = true) * wprob w A := by
  induction I using Finset.induction_on generalizing A with
  | empty => simp [cyl]
  | insert i I hiI ih =>
    have his : i ∈ s := hI (by simp)
    have hI' : (↑I : Set ι) ⊆ s := fun j hj => hI (by simp [Finset.mem_coe.1 hj])
    have hAI : DetBy (↑I : Set ι)ᶜ (· ∈ A) :=
      hA.mono (Set.compl_subset_compl.2 (Finset.coe_subset.2 (Finset.subset_insert i I)))
    have hB := detBy_cyl_inter (pat := pat) hiI hA
    have ih' := ih hI' hAI
    rw [cyl_insert_inter, filter_insert]
    by_cases hp : pat i = true
    · rw [ite_eq_left hp, card_insert_of_notMem (fun hm => hiI (mem_filter.1 hm).1), pow_succ, hp]
      calc wprob w ({x | x i = true} ∩ (cyl I pat ∩ A))
          ≤ hi * wprob w (cyl I pat ∩ A) := (h.bit his hB).2
        _ ≤ hi * (hi ^ #(I.filter fun i => pat i = true) * wprob w A) :=
          mul_le_mul_of_nonneg_left ih' hhi
        _ = _ := by ring
    · rw [ite_eq_right hp]
      exact (wprob_mono h.1 Set.inter_subset_right).trans ih'

/-- **The pattern bound, lower part** (`propagation lem::renew`, step R2): inside an event
that does not depend on the positions `I ⊆ s`, a pattern on `I` has conditional weight at
least `lo ^ (number of ones) * (1 - hi) ^ (number of zeros)`. -/
theorem CondBdd.pattern_ge {s : Set ι} {w : (ι → Bool) → ℝ} {lo hi : ℝ}
    (h : CondBdd s w lo hi) (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (I : Finset ι) (hI : ↑I ⊆ s)
    (pat : ι → Bool) {A : Set (ι → Bool)} (hA : DetBy (↑I)ᶜ (· ∈ A)) :
    lo ^ #(I.filter fun i => pat i = true) * (1 - hi) ^ #(I.filter fun i => pat i = false) *
      wprob w A ≤ wprob w (cyl I pat ∩ A) := by
  have hhi' : 0 ≤ 1 - hi := by linarith
  induction I using Finset.induction_on generalizing A with
  | empty => simp [cyl]
  | insert i I hiI ih =>
    have his : i ∈ s := hI (by simp)
    have hI' : (↑I : Set ι) ⊆ s := fun j hj => hI (by simp [Finset.mem_coe.1 hj])
    have hAI : DetBy (↑I : Set ι)ᶜ (· ∈ A) :=
      hA.mono (Set.compl_subset_compl.2 (Finset.coe_subset.2 (Finset.subset_insert i I)))
    have hB := detBy_cyl_inter (pat := pat) hiI hA
    have ih' := ih hI' hAI
    have hnot : ∀ p : ι → Prop, ∀ [DecidablePred p], i ∉ I.filter p :=
      fun p _ hm => hiI (mem_filter.1 hm).1
    rw [cyl_insert_inter, filter_insert, filter_insert]
    by_cases hp : pat i = true
    · have hpf : ¬ pat i = false := by simp [hp]
      rw [ite_eq_left hp, ite_eq_right hpf, card_insert_of_notMem (hnot _), pow_succ, hp]
      calc lo ^ #(I.filter fun i => pat i = true) * lo *
            (1 - hi) ^ #(I.filter fun i => pat i = false) * wprob w A
          = lo * (lo ^ #(I.filter fun i => pat i = true) *
            (1 - hi) ^ #(I.filter fun i => pat i = false) * wprob w A) := by ring
        _ ≤ lo * wprob w (cyl I pat ∩ A) := mul_le_mul_of_nonneg_left ih' hlo
        _ ≤ _ := (h.bit his hB).1
    · have hpf : pat i = false := by simpa using hp
      rw [ite_eq_right hp, ite_eq_left hpf, card_insert_of_notMem (hnot _), pow_succ, hpf]
      have hsplit : wprob w ({x | x i = false} ∩ (cyl I pat ∩ A)) =
          wprob w (cyl I pat ∩ A) - wprob w ({x | x i = true} ∩ (cyl I pat ∩ A)) := by
        unfold wprob
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        by_cases hb : x ∈ cyl I pat ∩ A <;> cases hx : x i <;> simp [hb, hx]
      have hbit := (h.bit his hB).2
      calc lo ^ #(I.filter fun i => pat i = true) *
            ((1 - hi) ^ #(I.filter fun i => pat i = false) * (1 - hi)) * wprob w A
          = (1 - hi) * (lo ^ #(I.filter fun i => pat i = true) *
            (1 - hi) ^ #(I.filter fun i => pat i = false) * wprob w A) := by ring
        _ ≤ (1 - hi) * wprob w (cyl I pat ∩ A) := mul_le_mul_of_nonneg_left ih' hhi'
        _ ≤ _ := by rw [hsplit]; linarith

/-! ### The two sequential tools for rows -/

/-- **The sequential product bound for rows** (`propagation prop::names` step N9,
`anchors prop::transfer` step X7): the rows `R k` are sets of trials; if `E k` has conditional
weight at most `β` given everything outside the row `R k`, and the earlier events `E j`,
`j < k`, do not depend on the row `R k`, then the intersection of `E 0, …, E (m - 1)` has
weight at most `β^m` times the total. -/
theorem seq_prod_le {w : (ι → Bool) → ℝ} (m : ℕ) (R : ℕ → Finset ι)
    (E : ℕ → Set (ι → Bool)) {β : ℝ} (hβ : 0 ≤ β)
    (hdet : ∀ k < m, ∀ j < k, DetBy (↑(R k))ᶜ (· ∈ E j))
    (hE : ∀ k < m, ∀ x,
      fibreSum (R k) (fun y => w y * (E k).indicator 1 y) x ≤ β * fibreSum (R k) w x) :
    wprob w (⋂ j ∈ Finset.range m, E j) ≤ β ^ m * ∑ x, w x := by
  refine wprob_iInter_le_pow m E hβ fun k hk => ?_
  refine wprob_inter_le_of_fibre (R k) ?_ (fun x _ => hE k hk x)
  intro x y hxy
  have key : ∀ j, j < k → ((x ∈ E j) = (y ∈ E j)) := fun j hj => hdet k hk j hj x y hxy
  show (x ∈ ⋂ j ∈ Finset.range k, E j) = (y ∈ ⋂ j ∈ Finset.range k, E j)
  simp only [Set.mem_iInter, Finset.mem_range]
  exact propext ⟨fun h j hj => (key j hj).mp (h j hj), fun h j hj => (key j hj).mpr (h j hj)⟩

/-- **The sequential lower tail for rows** (`propagation lem::renew` step R6, `prop::names`
step N7): if `E k` has conditional weight at least `q` given everything outside the row `R k`,
and the earlier events do not depend on the row `R k`, then at most `m q / 2` of the events
`E 0, …, E (m - 1)` occur with weight at most `exp (-m q / 8)` times the total. -/
theorem seq_lower_tail {w : (ι → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x) (m : ℕ) (R : ℕ → Finset ι)
    (E : ℕ → Set (ι → Bool)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hdet : ∀ k < m, ∀ j < k, DetBy (↑(R k))ᶜ (· ∈ E j))
    (hE : ∀ k < m, ∀ x,
      q * fibreSum (R k) w x ≤ fibreSum (R k) (fun y => w y * (E k).indicator 1 y) x) :
    wprob w {x | (occurN E m x : ℝ) ≤ m * q / 2} ≤ exp (-(m * q) / 8) * ∑ x, w x := by
  refine wprob_occurN_le_of_seq hw m E hq0 hq1 fun k hk T => ?_
  refine wprob_inter_ge_of_fibre (R k) ?_ (fun x _ => hE k hk x)
  intro x y hxy
  have key : ∀ j, j < k → ((x ∈ E j) = (y ∈ E j)) := fun j hj => hdet k hk j hj x y hxy
  show (∀ j < k, (x ∈ E j ↔ j ∈ T)) = (∀ j < k, (y ∈ E j ↔ j ∈ T))
  exact propext (forall₂_congr fun j hj => by rw [key j hj])

end Trials

end GraphLinear
