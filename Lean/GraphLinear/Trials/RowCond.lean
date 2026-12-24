import GraphLinear.Trials.CondWeights

/-!
# Conditional weights given the trials outside a row

For a set `R` of trials (a row), the fibre `fib R x` consists of the outcomes that agree with
`x` outside `R`. `CondGE R w E q` and `CondLE R w E β` say that in every such fibre the event `E`
has at least the fraction `q`, respectively at most the fraction `β`, of the weight: for a
probability weight, the conditional probability of `E` given the trials outside `R` is at least
`q`, respectively at most `β` (propagation lem::renew, "even given every other receiver row").

The module gives the rules (monotonicity, union bounds, removal of an event of small
conditional weight, disjoint unions, proofs fibre by fibre) and the conditional pattern bounds
of a weight with one-bit conditional bounds (`CondBdd.condLE_cyl`, `CondBdd.condGE_cyl`,
`CondBdd.exists_one_le`).
-/

namespace GraphLinear

open Finset
open scoped Classical

namespace Trials

open Random Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The fibre of `x` over the trials outside `R`: the outcomes that agree with `x` outside
`R`. -/
def fib (R : Finset ι) (x : ι → Bool) : Set (ι → Bool) := {y | ∀ i, i ∉ R → y i = x i}

omit [Fintype ι] [DecidableEq ι] in
theorem mem_fib_self (R : Finset ι) (x : ι → Bool) : x ∈ fib R x := fun _ _ => rfl

omit [Fintype ι] [DecidableEq ι] in
/-- A fibre over the trials outside `R` does not depend on the trials of `R`. -/
theorem detBy_fib (R : Finset ι) (x : ι → Bool) : DetBy (↑R : Set ι)ᶜ (· ∈ fib R x) := by
  intro y y' h
  apply propext
  constructor
  · intro hy i hi
    rw [← h i (by simpa using hi)]
    exact hy i hi
  · intro hy i hi
    rw [h i (by simpa using hi)]
    exact hy i hi

/-- The library's fibre sum is the weight of the fibre. -/
theorem fibreSum_eq_wprob_fib (R : Finset ι) (w : (ι → Bool) → ℝ) (x : ι → Bool) :
    fibreSum R w x = wprob w (fib R x) := by
  unfold fibreSum wprob
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : ∀ i, i ∉ R → y i = x i
  · have hm : y ∈ fib R x := h
    rw [ite_eq_left h]
    simp [hm]
  · have hm : y ∉ fib R x := h
    rw [ite_eq_right h]
    simp [hm]

/-- The fibre sum of a weight restricted to an event is the weight of the event inside the
fibre. -/
theorem fibreSum_indicator_eq_wprob (R : Finset ι) (w : (ι → Bool) → ℝ) (E : Set (ι → Bool))
    (x : ι → Bool) :
    fibreSum R (fun y => w y * E.indicator 1 y) x = wprob w (E ∩ fib R x) := by
  unfold fibreSum wprob
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : ∀ i, i ∉ R → y i = x i
  · have hm : y ∈ fib R x := h
    rw [ite_eq_left h]
    by_cases hE : y ∈ E <;> simp [hm, hE]
  · have hm : y ∉ fib R x := h
    rw [ite_eq_right h]
    simp [hm]

/-- **Conditional lower bound given the trials outside `R`**: in every fibre of the trials
outside `R`, the event `E` has at least the fraction `q` of the weight. (For a probability
weight: `Pr(E | trials outside R) ≥ q` for every value of these trials.) -/
def CondGE (R : Finset ι) (w : (ι → Bool) → ℝ) (E : Set (ι → Bool)) (q : ℝ) : Prop :=
  ∀ x, q * wprob w (fib R x) ≤ wprob w (E ∩ fib R x)

/-- **Conditional upper bound given the trials outside `R`**: in every fibre of the trials
outside `R`, the event `E` has at most the fraction `β` of the weight. -/
def CondLE (R : Finset ι) (w : (ι → Bool) → ℝ) (E : Set (ι → Bool)) (β : ℝ) : Prop :=
  ∀ x, wprob w (E ∩ fib R x) ≤ β * wprob w (fib R x)

section Rules

variable {R : Finset ι} {w : (ι → Bool) → ℝ} {E E' : Set (ι → Bool)} {q q' β β' : ℝ}

theorem CondLE.mono (hw : ∀ x, 0 ≤ w x) (h : CondLE R w E β) (hE : E' ⊆ E) :
    CondLE R w E' β :=
  fun x => (wprob_mono hw (Set.inter_subset_inter_left _ hE)).trans (h x)

theorem CondLE.mono_bound (hw : ∀ x, 0 ≤ w x) (h : CondLE R w E β) (hβ : β ≤ β') :
    CondLE R w E β' :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hβ (wprob_nonneg hw _))

theorem CondGE.mono (hw : ∀ x, 0 ≤ w x) (h : CondGE R w E q) (hE : E ⊆ E') :
    CondGE R w E' q :=
  fun x => (h x).trans (wprob_mono hw (Set.inter_subset_inter_left _ hE))

theorem CondGE.mono_bound (hw : ∀ x, 0 ≤ w x) (h : CondGE R w E q) (hq : q' ≤ q) :
    CondGE R w E q' :=
  fun x => (mul_le_mul_of_nonneg_right hq (wprob_nonneg hw _)).trans (h x)

/-- The union bound for conditional upper bounds. -/
theorem CondLE.union (hw : ∀ x, 0 ≤ w x) (h : CondLE R w E β) (h' : CondLE R w E' β') :
    CondLE R w (E ∪ E') (β + β') := by
  intro x
  rw [Set.union_inter_distrib_right, add_mul]
  exact (wprob_union_le hw _ _).trans (add_le_add (h x) (h' x))

/-- The union bound over a finite family. -/
theorem CondLE.biUnion {κ : Type*} (hw : ∀ x, 0 ≤ w x) (J : Finset κ)
    (Ev : κ → Set (ι → Bool)) (b : κ → ℝ) (h : ∀ j ∈ J, CondLE R w (Ev j) (b j)) :
    CondLE R w (⋃ j ∈ J, Ev j) (∑ j ∈ J, b j) := by
  intro x
  rw [Set.iUnion₂_inter, Finset.sum_mul]
  exact (wprob_biUnion_le hw J _).trans (Finset.sum_le_sum fun j hj => h j hj x)

/-- Removing an event of small conditional weight (lem::renew, step R5: "good and avoiding
the exposed words"). -/
theorem CondGE.sdiff (hw : ∀ x, 0 ≤ w x) (h : CondGE R w E q) {B : Set (ι → Bool)}
    (h' : CondLE R w B β) : CondGE R w (E \ B) (q - β) := by
  intro x
  have hsub : E ∩ fib R x ⊆ (E \ B) ∩ fib R x ∪ B ∩ fib R x := by
    intro y hy
    by_cases hB : y ∈ B
    · exact Or.inr ⟨hB, hy.2⟩
    · exact Or.inl ⟨⟨hy.1, hB⟩, hy.2⟩
  have h1 := (wprob_mono hw hsub).trans (wprob_union_le hw _ _)
  have h2 := h x
  have h3 := h' x
  linarith

/-- A conditional upper bound may be proved fibre by fibre with an event that depends on the
fibre (used for targets that are functions of the trials outside the row). -/
theorem CondLE.of_fib (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x₀, ∃ E₀, CondLE R w E₀ β ∧ E ∩ fib R x₀ ⊆ E₀) : CondLE R w E β := by
  intro x₀
  obtain ⟨E₀, h1, h2⟩ := h x₀
  refine (wprob_mono hw ?_).trans (h1 x₀)
  exact fun y hy => ⟨h2 hy, hy.2⟩

/-- The same for conditional lower bounds. -/
theorem CondGE.of_fib (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x₀, ∃ E₀, CondGE R w E₀ q ∧ E₀ ∩ fib R x₀ ⊆ E) : CondGE R w E q := by
  intro x₀
  obtain ⟨E₀, h1, h2⟩ := h x₀
  refine (h1 x₀).trans (wprob_mono hw ?_)
  exact fun y hy => ⟨h2 hy, hy.2⟩

end Rules

/-- The weight of a union of pairwise disjoint events is at least the sum of the weights. -/
theorem sum_wprob_le_biUnion {κ : Type*} {w : (ι → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x)
    (J : Finset κ) (Ev : κ → Set (ι → Bool))
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Ev i) (Ev j)) :
    ∑ j ∈ J, wprob w (Ev j) ≤ wprob w (⋃ j ∈ J, Ev j) := by
  unfold wprob
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hw x)
  by_cases hx : ∃ j ∈ J, x ∈ Ev j
  · obtain ⟨j, hj, hxj⟩ := hx
    have h1 : ∑ i ∈ J, (Ev i).indicator (1 : (ι → Bool) → ℝ) x = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [hxj]
      · intro i hi hij
        have : x ∉ Ev i := fun hxi => Set.disjoint_left.1 (hd i hi j hj hij) hxi hxj
        simp [this]
      · intro h
        exact absurd hj h
    have h2 : x ∈ ⋃ j ∈ J, Ev j := Set.mem_biUnion hj hxj
    rw [h1]
    simp [h2]
  · have h1 : ∑ i ∈ J, (Ev i).indicator (1 : (ι → Bool) → ℝ) x = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have : x ∉ Ev i := fun hxi => hx ⟨i, hi, hxi⟩
      simp [this]
    rw [h1]
    exact indicator_one_nonneg _ x

/-- Conditional lower bounds add up over pairwise disjoint events (lem::renew, step R3: the
patterns of a good row). -/
theorem CondGE.biUnion_disjoint {κ : Type*} {R : Finset ι} {w : (ι → Bool) → ℝ}
    (hw : ∀ x, 0 ≤ w x) (J : Finset κ) (Ev : κ → Set (ι → Bool)) {q : ℝ}
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Ev i) (Ev j))
    (h : ∀ j ∈ J, CondGE R w (Ev j) q) : CondGE R w (⋃ j ∈ J, Ev j) (#J * q) := by
  intro x
  rw [Set.iUnion₂_inter]
  refine le_trans ?_ (sum_wprob_le_biUnion hw J (fun j => Ev j ∩ fib R x) ?_)
  · calc (#J : ℝ) * q * wprob w (fib R x) = ∑ j ∈ J, q * wprob w (fib R x) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := Finset.sum_le_sum fun j hj => h j hj x
  · intro i hi j hj hij
    exact (hd i hi j hj hij).mono Set.inter_subset_left Set.inter_subset_left

/-- lem::renew, step R2 (upper part) in a fibre: given the trials outside the row `R`, a
pattern on positions `I ⊆ R` with one-bit bounds has conditional weight at most
`hi ^ (number of ones)`. -/
theorem CondBdd.condLE_cyl {s : Set ι} {w : (ι → Bool) → ℝ} {lo hi : ℝ}
    (h : CondBdd s w lo hi) (hhi : 0 ≤ hi) {R I : Finset ι} (hIR : I ⊆ R) (hI : ↑I ⊆ s)
    (pat : ι → Bool) : CondLE R w (cyl I pat) (hi ^ #(I.filter fun i => pat i = true)) := by
  intro x
  refine h.pattern_le hhi I hI pat ((detBy_fib R x).mono ?_)
  exact Set.compl_subset_compl.2 (Finset.coe_subset.2 hIR)

/-- lem::renew, step R2 (lower part) in a fibre: given the trials outside the row `R`, a
pattern on positions `I ⊆ R` has conditional weight at least
`lo ^ (number of ones) * (1 - hi) ^ (number of zeros)`. -/
theorem CondBdd.condGE_cyl {s : Set ι} {w : (ι → Bool) → ℝ} {lo hi : ℝ}
    (h : CondBdd s w lo hi) (hlo : 0 ≤ lo) (hhi : hi ≤ 1) {R I : Finset ι} (hIR : I ⊆ R)
    (hI : ↑I ⊆ s) (pat : ι → Bool) :
    CondGE R w (cyl I pat)
      (lo ^ #(I.filter fun i => pat i = true) * (1 - hi) ^ #(I.filter fun i => pat i = false)) := by
  intro x
  refine h.pattern_ge hlo hhi I hI pat ((detBy_fib R x).mono ?_)
  exact Set.compl_subset_compl.2 (Finset.coe_subset.2 hIR)

/-- One of the positions of `I` is a one: inside an event that does not depend on `I`, the
conditional weight is at most `|I| hi` (union bound over `CondBdd.bit`). -/
theorem CondBdd.exists_one_le {s : Set ι} {w : (ι → Bool) → ℝ} {lo hi : ℝ}
    (h : CondBdd s w lo hi) (I : Finset ι) (hI : ↑I ⊆ s) {A : Set (ι → Bool)}
    (hA : DetBy (↑I)ᶜ (· ∈ A)) :
    wprob w ({x | ∃ e ∈ I, x e = true} ∩ A) ≤ #I * hi * wprob w A := by
  have hsub : {x : ι → Bool | ∃ e ∈ I, x e = true} ∩ A ⊆ ⋃ e ∈ I, ({x | x e = true} ∩ A) := by
    rintro x ⟨⟨e, he, hx⟩, hxA⟩
    exact Set.mem_biUnion he ⟨hx, hxA⟩
  refine (wprob_mono h.1 hsub).trans ((wprob_biUnion_le h.1 I _).trans ?_)
  calc ∑ e ∈ I, wprob w ({x | x e = true} ∩ A) ≤ ∑ e ∈ I, hi * wprob w A := by
        refine Finset.sum_le_sum fun e he => ?_
        refine (h.bit (hI (Finset.mem_coe.2 he)) (hA.mono ?_)).2
        exact Set.compl_subset_compl.2 (by simpa using he)
    _ = #I * hi * wprob w A := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end Trials

end GraphLinear
