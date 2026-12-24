import GraphLinear.Random.Flips

/-!
# Finite weighted sums

`wexpect w g` and `wprob w S` are the weighted sum of a real function and the weight of a set
for an arbitrary real weight `w` on a finite type. `hetProb pe` and `prob n p` are instances by
definition. The elementary rules are proved once: monotonicity, the union bound, the
complement, Markov's inequality and its exponential form, the split by the value of a choice,
Fubini for a product of two weights, two stages, and the expectation through tail sums.
-/

namespace GraphLinear

open Finset

namespace Random

section Weights

variable {α β γ : Type*} [Fintype α] [Fintype β]

/-- The weighted sum of a real function on a finite type: the expectation when the weights
are a probability law. -/
noncomputable def wexpect (w : α → ℝ) (g : α → ℝ) : ℝ := ∑ x, w x * g x

/-- The weight of a set. `hetProb pe S` is `wprob (hetWeight pe) S` and `prob n p S` is
`wprob (weight n p) S`, by definition. -/
noncomputable def wprob (w : α → ℝ) (S : Set α) : ℝ := ∑ x, w x * S.indicator 1 x

theorem wprob_eq_wexpect (w : α → ℝ) (S : Set α) : wprob w S = wexpect w (S.indicator 1) := rfl

theorem hetProb_eq_wprob {n : ℕ} (pe : Sym2 (Fin n) → ℝ) (S : Set (Graph n)) :
    hetProb pe S = wprob (hetWeight pe) S := rfl

theorem prob_eq_wprob {n : ℕ} (p : ℝ) (S : Set (Graph n)) :
    prob n p S = wprob (weight n p) S := rfl

omit [Fintype α] in
theorem indicator_one_nonneg (S : Set α) (x : α) : (0 : ℝ) ≤ S.indicator 1 x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

omit [Fintype α] in
theorem indicator_one_le_one (S : Set α) (x : α) : S.indicator (1 : α → ℝ) x ≤ 1 := by
  by_cases h : x ∈ S <;> simp [h]

theorem wprob_nonneg {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (S : Set α) : 0 ≤ wprob w S :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (indicator_one_nonneg S x)

theorem wprob_mono {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {S T : Set α} (h : S ⊆ T) :
    wprob w S ≤ wprob w T :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) x) (hw x)

theorem wprob_empty (w : α → ℝ) : wprob w ∅ = 0 := by simp [wprob]

theorem wprob_univ (w : α → ℝ) : wprob w Set.univ = ∑ x, w x := by simp [wprob]

theorem wprob_le_total {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (S : Set α) : wprob w S ≤ ∑ x, w x :=
  sum_le_sum fun x _ => by
    have := mul_le_mul_of_nonneg_left (indicator_one_le_one S x) (hw x)
    simpa using this

theorem wprob_union_le {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (S T : Set α) :
    wprob w (S ∪ T) ≤ wprob w S + wprob w T := by
  unfold wprob
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw x)
  by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp [h1, h2]

theorem wprob_biUnion_le {ι : Type*} {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (s : Finset ι)
    (S : ι → Set α) : wprob w (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, wprob w (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wprob_empty]
  | insert i s hi ih =>
    rw [sum_insert hi, Finset.set_biUnion_insert]
    exact (wprob_union_le hw _ _).trans (by linarith)

theorem wprob_compl (w : α → ℝ) (S : Set α) : wprob w Sᶜ = ∑ x, w x - wprob w S := by
  unfold wprob
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ S <;> simp [h]

/-- Markov's inequality for a weighted sum. -/
theorem wprob_markov {w g : α → ℝ} (hw : ∀ x, 0 ≤ w x) (hg : ∀ x, 0 ≤ g x) {a : ℝ}
    (ha : 0 < a) : wprob w {x | a ≤ g x} ≤ wexpect w g / a := by
  rw [le_div_iff₀ ha, wprob, wexpect, sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases h : a ≤ g x
  · have : ({x | a ≤ g x} : Set α).indicator (1 : α → ℝ) x = 1 := by simp [h]
    rw [this, mul_one]
    exact mul_le_mul_of_nonneg_left h (hw x)
  · have : ({x | a ≤ g x} : Set α).indicator (1 : α → ℝ) x = 0 := by simp [h]
    rw [this, mul_zero, zero_mul]
    exact mul_nonneg (hw x) (hg x)

/-- The exponential form of Markov's inequality (the step of every Chernoff bound). -/
theorem wprob_le_exp_mul_wexpect_exp {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (g : α → ℝ) (c : ℝ) :
    wprob w {x | c ≤ g x} ≤ Real.exp (-c) * wexpect w (fun x => Real.exp (g x)) := by
  have hsub : {x | c ≤ g x} ⊆ {x | Real.exp c ≤ Real.exp (g x)} :=
    fun x hx => Real.exp_le_exp.2 hx
  refine (wprob_mono hw hsub).trans ?_
  refine (wprob_markov hw (fun x => (Real.exp_pos _).le) (Real.exp_pos c)).trans ?_
  rw [Real.exp_neg, div_eq_inv_mul]

theorem wexpect_mono {w g g' : α → ℝ} (hw : ∀ x, 0 ≤ w x) (h : ∀ x, g x ≤ g' x) :
    wexpect w g ≤ wexpect w g' :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x)

theorem wexpect_const (w : α → ℝ) (c : ℝ) : wexpect w (fun _ => c) = (∑ x, w x) * c := by
  rw [wexpect, sum_mul]

/-- The weight of a set is the sum of the weights of its parts over the values of a choice. -/
theorem wprob_eq_sum_fibre [DecidableEq γ] (w : α → ℝ) (choice : α → γ) (S : Set α) :
    wprob w S = ∑ c ∈ univ.image choice, wprob w (S ∩ {x | choice x = c}) := by
  unfold wprob
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  congr 1
  rw [sum_eq_single (choice x)]
  · by_cases h : x ∈ S <;> simp [h]
  · intro c _ hc
    have : x ∉ S ∩ {x | choice x = c} := fun h => hc h.2.symm
    simp [this]
  · intro h
    exact absurd (mem_image_of_mem choice (mem_univ x)) h

/-- **The split by the value of a choice**: if
for every value `c` of a choice the part of `E` on which the choice is `c` has weight at most
`ε` times the weight of `{choice = c}` plus `δ c`, then `E` has weight at most `ε` times the
total plus `∑ δ c`. The events `{choice = c}` are disjoint, so nothing is lost, and every term
may be bounded with its own representation of the law. -/
theorem wprob_le_of_choice [DecidableEq γ] (w : α → ℝ) (choice : α → γ)
    (E : Set α) {ε : ℝ} (δ : γ → ℝ)
    (h : ∀ c, wprob w (E ∩ {x | choice x = c}) ≤ ε * wprob w {x | choice x = c} + δ c) :
    wprob w E ≤ ε * ∑ x, w x + ∑ c ∈ univ.image choice, δ c := by
  have h1 := wprob_eq_sum_fibre w choice Set.univ
  simp only [Set.univ_inter, wprob_univ] at h1
  rw [wprob_eq_sum_fibre w choice E, h1, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun c _ => h c

/-- Fubini for a product of two weights. -/
theorem wprob_prod (u : α → ℝ) (v : β → ℝ) (S : Set (α × β)) :
    wprob (fun z : α × β => u z.1 * v z.2) S = ∑ a, u a * wprob v {b | (a, b) ∈ S} := by
  unfold wprob
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_assoc]
  congr 2

/-- **Two stages**: for a product of two laws,
`Pr(S) ≤ Pr(first stage bad) + sup over the good first stages of Pr(S | first stage)`. -/
theorem wprob_prod_le_stage {u : α → ℝ} {v : β → ℝ} (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b)
    (hu1 : ∑ a, u a ≤ 1) (hv1 : ∑ b, v b ≤ 1) (S : Set (α × β)) (B : Set α) {ε₁ ε₂ : ℝ}
    (hε₂ : 0 ≤ ε₂) (hB : wprob u B ≤ ε₁) (h : ∀ a, a ∉ B → wprob v {b | (a, b) ∈ S} ≤ ε₂) :
    wprob (fun z : α × β => u z.1 * v z.2) S ≤ ε₁ + ε₂ := by
  rw [wprob_prod]
  have key : ∀ a, u a * wprob v {b | (a, b) ∈ S} ≤ u a * B.indicator 1 a + u a * ε₂ := by
    intro a
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hu a)
    by_cases ha : a ∈ B
    · have : B.indicator (1 : α → ℝ) a = 1 := by simp [ha]
      rw [this]
      linarith [(wprob_le_total hv {b | (a, b) ∈ S}).trans hv1]
    · have : B.indicator (1 : α → ℝ) a = 0 := by simp [ha]
      rw [this, zero_add]
      exact h a ha
  refine (sum_le_sum fun a _ => key a).trans ?_
  rw [sum_add_distrib, ← sum_mul]
  have : (∑ a, u a) * ε₂ ≤ ε₂ := by nlinarith
  exact add_le_add hB this

/-- **Expectation by tail sums**: for a variable
`Z` with values in `{0, …, T}` and a nonnegative `f`,
`E f(Z) ≤ ∑_{t ≤ T} f(t) Pr(Z ≥ t)`. -/
theorem wexpect_comp_le_sum_tail {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (Z : α → ℕ) (T : ℕ)
    (hZ : ∀ x, Z x ≤ T) (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) :
    wexpect w (fun x => f (Z x)) ≤ ∑ t ∈ range (T + 1), f t * wprob w {x | t ≤ Z x} := by
  unfold wexpect wprob
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hx : Z x ∈ range (T + 1) := mem_range.2 (Nat.lt_succ_of_le (hZ x))
  refine le_trans ?_ (single_le_sum (f := fun t => f t * (w x * ({x | t ≤ Z x} : Set α).indicator
    1 x)) (fun t _ => mul_nonneg (hf t) (mul_nonneg (hw x) (indicator_one_nonneg _ x))) hx)
  have : ({y | Z x ≤ Z y} : Set α).indicator (1 : α → ℝ) x = 1 := by simp
  simp only [this, mul_one]
  exact le_of_eq (mul_comm _ _)

end Weights
end Random

end GraphLinear
